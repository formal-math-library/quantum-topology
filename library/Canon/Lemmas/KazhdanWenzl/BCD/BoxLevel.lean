/-
A category with a one-box labelling has a Pieri system: the simple constituents of the tensor
powers of the object of the one-box diagram, level by level.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.KazhdanWenzl.PieriFinrank
import Canon.Lemmas.KazhdanWenzl.PieriPower
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The tensor powers of the object of the one-box diagram

Let the simple objects of a braided category be labelled by a set `S` of Young diagrams under the
one-box rule, and let `X₁` be the object of the one-box diagram.

* `TubaWenzl.BoxLevel S m`: the diagrams of `S` with at most `m` boxes and the parity of `m`, the
  labels that can occur in the `m`-th tensor power of `X₁`.
* `TubaWenzl.boxPieri`: they form a Pieri system for `X₁` along adjacency of diagrams.
* `TubaWenzl.hom_lpow_eq_zero_of_not_modEq`: powers of different parity have no morphisms between
  them.
* `TubaWenzl.exists_retract_lpow`: if `S` is closed under taking smaller diagrams, every simple
  object is a retract of a power of `X₁`.
* `TubaWenzl.finrank_end_lpow`: the dimension of the endomorphisms of a power is the sum of the
  squares of the numbers of paths of diagrams.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe w v u

/-- The diagram with one box. -/
abbrev oneBox : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by decide)

/-- The diagrams of `S` with at most `m` boxes and the parity of `m`. -/
def BoxLevel (S : Set YoungDiagram) (m : ℕ) : Type :=
  {μ : YoungDiagram // μ ∈ S ∧ μ.card ≤ m ∧ μ.card % 2 = m % 2}

namespace BoxLevel

variable (S : Set YoungDiagram) (m : ℕ)

/-- There are finitely many labels at a level. -/
noncomputable instance fintype : Fintype (BoxLevel S m) :=
  Set.Finite.fintype (s := {μ : YoungDiagram | μ ∈ S ∧ μ.card ≤ m ∧ μ.card % 2 = m % 2})
    ((YoungDiagram.finite_setOf_cells_subset (Finset.range m ×ˢ Finset.range m)).subset
    fun μ hμ c hc => by
      have h1 := YoungDiagram.fst_lt_card_of_mem ((YoungDiagram.mem_cells _).mp hc)
      have h2 := YoungDiagram.snd_lt_card_of_mem ((YoungDiagram.mem_cells _).mp hc)
      have h3 := hμ.2.1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega)

/-- Two labels are joined when their diagrams differ by one box. -/
def edge (i : BoxLevel S m) (j : BoxLevel S (m + 1)) : Prop :=
  Adjacent i.1 j.1

variable {S} {m}

/-- A diagram of `S` one box away from a label is a label of the next level. -/
theorem mem_succ (i : BoxLevel S m) {ν : YoungDiagram} (hν : ν ∈ S) (h : Adjacent i.1 ν) :
    ν ∈ S ∧ ν.card ≤ m + 1 ∧ ν.card % 2 = (m + 1) % 2 := by
  refine ⟨hν, ?_⟩
  obtain ⟨-, hc, hp⟩ := i.2
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

end BoxLevel

/-- A diagram that is not empty has one box more than one of the diagrams below it. -/
theorem exists_lower_adjacent {μ : YoungDiagram} (h : μ.card ≠ 0) :
    ∃ ν : YoungDiagram, ν ≤ μ ∧ μ.card = ν.card + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
  obtain ⟨ν, hν⟩ := YDn.exists_edge (μ.colLen 0) m ⟨μ, hm, le_rfl⟩
  exact ⟨ν.1, hν, by rw [hm, ν.2.1]⟩

/-- Below every diagram of `S` that is not empty there is one of `S` with one box less. -/
def IsConnectedBelow (S : Set YoungDiagram) : Prop :=
  ∀ μ ∈ S, μ.card ≠ 0 → ∃ ν ∈ S, ν ≤ μ ∧ μ.card = ν.card + 1

/-- A set closed under taking smaller diagrams is connected below. -/
theorem IsConnectedBelow.of_le {S : Set YoungDiagram} (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) :
    IsConnectedBelow S := fun μ hμ h =>
  let ⟨ν, hle, hc⟩ := exists_lower_adjacent h
  ⟨ν, hS μ hμ ν hle, hle, hc⟩

/-- It stays connected below when a diagram with one of them a box below it is added. -/
theorem IsConnectedBelow.insert {S : Set YoungDiagram} (hS : IsConnectedBelow S)
    {μ ν : YoungDiagram} (hν : ν ∈ S) (hle : ν ≤ μ) (hc : μ.card = ν.card + 1) :
    IsConnectedBelow (insert μ S) := by
  rintro lam (rfl | hlam) h
  · exact ⟨ν, Or.inr hν, hle, hc⟩
  · obtain ⟨ρ, hρ, hle', hc'⟩ := hS lam hlam h
    exact ⟨ρ, Or.inr hρ, hle', hc'⟩

/-- In a set connected below every diagram is reached by a path. -/
theorem nonempty_boxPath {S : Set YoungDiagram} (hS : IsConnectedBelow S) :
    ∀ (m : ℕ) (i : BoxLevel S m), i.1.card = m → Nonempty (PieriPath (BoxLevel.edge S) m i)
  | 0, _, _ => ⟨()⟩
  | m + 1, i, hi => by
    obtain ⟨ν, hνS, hle, hc⟩ := hS i.1 i.2.1 (by omega)
    have hν : ν.card = m := by omega
    obtain ⟨p⟩ := nonempty_boxPath hS m ⟨ν, hνS, hν.le, by rw [hν]⟩ hν
    exact ⟨⟨⟨_, Or.inl ⟨hle, hc⟩⟩, p⟩⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasKernels C] [∀ Y Z : C, FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory C]
  [BraidedCategory C] {S : Set YoungDiagram} {X : YoungDiagram → C}

omit [Linear k C] [HasKernels C] [∀ Y Z : C, FiniteDimensional k (Y ⟶ Z)] [BraidedCategory C] in
/-- The one-box rule as two families of morphisms to and from a product with the object of the
one-box diagram. -/
theorem exists_boxDecomposition (h : IsBoxRuleLabelling S X) {m : ℕ} (i : BoxLevel S m) :
    ∃ (s : ∀ j : BoxLevel S (m + 1), X j.1 ⟶ X i.1 ⊗ X oneBox)
      (r : ∀ j : BoxLevel S (m + 1), X i.1 ⊗ X oneBox ⟶ X j.1),
      (∀ j, BoxLevel.edge S m i j → s j ≫ r j = 𝟙 (X j.1)) ∧
      (∀ j, ¬ BoxLevel.edge S m i j → s j = 0 ∧ r j = 0) ∧ ∑ j, r j ≫ s j = 𝟙 _ := by
  classical
  obtain ⟨-, -, -, -, -, hrule⟩ := h
  obtain ⟨hb, ⟨e⟩⟩ := hrule i.1 i.2.1
  have : Finite {ν // ν ∈ S ∧ Adjacent i.1 ν} :=
    ((YoungDiagram.finite_setOf_oneBox i.1).subset fun ν hν => hν.2).to_subtype
  have : Fintype {ν // ν ∈ S ∧ Adjacent i.1 ν} := Fintype.ofFinite _
  let f := fun ν : {ν // ν ∈ S ∧ Adjacent i.1 ν} => X ν.1
  refine ⟨fun j => if hj : Adjacent i.1 j.1 then biproduct.ι f ⟨j.1, j.2.1, hj⟩ ≫ e.inv else 0,
    fun j => if hj : Adjacent i.1 j.1 then e.hom ≫ biproduct.π f ⟨j.1, j.2.1, hj⟩ else 0,
    fun j hj => ?_, fun j hj => ⟨dif_neg hj, dif_neg hj⟩, ?_⟩
  · simp only [BoxLevel.edge] at hj
    simp [dif_pos hj]
    rfl
  · let g : {ν // ν ∈ S ∧ Adjacent i.1 ν} ↪ BoxLevel S (m + 1) :=
      ⟨fun ν => ⟨ν.1, i.mem_succ ν.2.1 ν.2.2⟩, fun ν ν' hν =>
        Subtype.ext (congrArg (fun j : BoxLevel S (m + 1) => j.1) hν)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) fun j _ hj => ?_]
    · rw [Finset.sum_map]
      have h1 : ∀ ν : {ν // ν ∈ S ∧ Adjacent i.1 ν},
          (e.hom ≫ biproduct.π f ν) ≫ biproduct.ι f ν ≫ e.inv =
            e.hom ≫ (biproduct.π f ν ≫ biproduct.ι f ν) ≫ e.inv := fun ν => by
        simp only [Category.assoc]
      calc _ = ∑ ν : {ν // ν ∈ S ∧ Adjacent i.1 ν},
            (e.hom ≫ biproduct.π f ν) ≫ biproduct.ι f ν ≫ e.inv :=
            Finset.sum_congr rfl fun ν _ => by
              simp only [dif_pos (show Adjacent i.1 (g ν).1 from ν.2.2)]
              rfl
        _ = 𝟙 _ := by
            simp only [h1]
            rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
              e.hom_inv_id]
    · have : ¬ Adjacent i.1 j.1 := fun hadj =>
        hj (Finset.mem_map.mpr ⟨⟨j.1, j.2.1, hadj⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp only [dif_neg this, comp_zero]

variable (k) in
/-- The diagrams of a labelling, level by level, form a Pieri system for the object of the one-box
diagram. -/
noncomputable def boxPieri (h : IsBoxRuleLabelling S X) :
    PieriSystem k (X oneBox) (BoxLevel S) (BoxLevel.edge S) where
  T _ i := X i.1
  orth m i j hij := by
    have := h.2.2.2.1 i.1 i.2.1
    have := h.2.2.2.1 j.1 j.2.1
    refine subsingleton_of_forall_eq 0 fun f => by_contra fun hf => ?_
    have := isIso_of_hom_simple hf
    obtain ⟨_, -, huniq⟩ := h.2.2.2.2.1 (X i.1) inferInstance
    exact hij (Subtype.ext ((huniq i.1 ⟨i.2.1, ⟨Iso.refl _⟩⟩).trans
      (huniq j.1 ⟨j.2.1, ⟨asIso f⟩⟩).symm))
  scalar m i f := by
    have := h.2.2.2.1 i.1 i.2.1
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, hc.symm⟩
  ne_zero m i := by
    have := h.2.2.2.1 i.1 i.2.1
    exact id_nonzero _
  root := ⟨⊥, h.1, by simp [YoungDiagram.card_bot]⟩
  root_unique i := Subtype.ext (YoungDiagram.eq_bot_of_card_eq_zero (Nat.le_zero.mp i.2.2.1))
  unitIso := h.2.2.1.some.symm
  inclR i j := (exists_boxDecomposition h i).choose j
  projR i j := (exists_boxDecomposition h i).choose_spec.choose j
  inclR_projR i j hij := (exists_boxDecomposition h i).choose_spec.choose_spec.1 j hij
  inclR_eq_zero i j hij := ((exists_boxDecomposition h i).choose_spec.choose_spec.2.1 j hij).1
  projR_eq_zero i j hij := ((exists_boxDecomposition h i).choose_spec.choose_spec.2.1 j hij).2
  sum_projR_inclR i := (exists_boxDecomposition h i).choose_spec.choose_spec.2.2
  inclL i j := (exists_boxDecomposition h i).choose j ≫ (β_ (X i.1) (X oneBox)).hom
  projL i j := (β_ (X i.1) (X oneBox)).inv ≫ (exists_boxDecomposition h i).choose_spec.choose j
  inclL_projL i j hij := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (exists_boxDecomposition h i).choose_spec.choose_spec.1 j hij
  inclL_eq_zero i j hij := by
    rw [((exists_boxDecomposition h i).choose_spec.choose_spec.2.1 j hij).1, zero_comp]
  projL_eq_zero i j hij := by
    rw [((exists_boxDecomposition h i).choose_spec.choose_spec.2.1 j hij).2, comp_zero]
  sum_projL_inclL i := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc ((exists_boxDecomposition h i).choose_spec.choose _)]
    rw [← Preadditive.sum_comp, (exists_boxDecomposition h i).choose_spec.choose_spec.2.2,
      Category.id_comp, Iso.inv_hom_id]

variable [MonoidalPreadditive C]

variable (k) in
include k in
/-- Powers of the object of the one-box diagram of different parity have no nonzero morphisms
between them. -/
theorem hom_lpow_eq_zero_of_not_modEq (h : IsBoxRuleLabelling S X) {m m' : ℕ}
    (hm : ¬ m ≡ m' [MOD 2]) (f : lpow (X oneBox) m ⟶ lpow (X oneBox) m') : f = 0 := by
  refine (boxPieri k h).hom_lpow_eq_zero (fun i i' g => by_contra fun hg => ?_) f
  change X i.1 ⟶ X i'.1 at g
  have := h.2.2.2.1 i.1 i.2.1
  have := h.2.2.2.1 i'.1 i'.2.1
  have := isIso_of_hom_simple hg
  obtain ⟨_, -, huniq⟩ := h.2.2.2.2.1 (X i.1) inferInstance
  have he : i.1 = i'.1 :=
    (huniq i.1 ⟨i.2.1, ⟨Iso.refl _⟩⟩).trans (huniq i'.1 ⟨i'.2.1, ⟨asIso g⟩⟩).symm
  have h1 := i.2.2.2
  have h2 := i'.2.2.2
  rw [he, h2] at h1
  exact hm h1.symm

variable (k) in
include k in
/-- If the label set is connected below, every simple object is a retract of a power of the
object of the one-box diagram. -/
theorem exists_retract_lpow (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S) (Y : C)
    (hY : Simple Y) : ∃ m, Nonempty (Retract Y (lpow (X oneBox) m)) := by
  obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, -⟩ := h.2.2.2.2.1 Y hY
  obtain ⟨p⟩ := nonempty_boxPath hS μ.card ⟨μ, hμ, le_rfl, rfl⟩ rfl
  exact ⟨μ.card, ⟨(Retract.ofIso e).trans ((boxPieri k h).retract p)⟩⟩

variable (k) in
/-- The endomorphisms of a power of the object of the one-box diagram have as dimension the sum
of the squares of the numbers of paths of diagrams. -/
theorem finrank_end_lpow (h : IsBoxRuleLabelling S X) (m : ℕ) :
    Module.finrank k (End (lpow (X oneBox) m)) =
      ∑ i : BoxLevel S m, Fintype.card (PieriPath (BoxLevel.edge S) m i) ^ 2 :=
  (boxPieri k h).finrank_end_lpow m

end TubaWenzl
