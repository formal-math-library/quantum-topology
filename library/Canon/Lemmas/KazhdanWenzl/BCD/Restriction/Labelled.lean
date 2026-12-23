/-
The minimal idempotents of the tower of a category with the one-box rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Vertex
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence

/-!
# The idempotents of the labels in the tensor powers

Let the simple objects of a semisimple braided tensor category be labelled under the one-box
rule, let `X` be the object of one box and `T` a power tower of `X`. A retract of a power of `X`
with label `μ` gives an idempotent with a line as corner; the diagrams one box away from `μ`
give the retracts one level up that split it.

* `CategoryTheory.Retract.idem`: the idempotent of a retract.
* `TubaWenzl.IsBoxRuleLabelling.boxRetract`, `TubaWenzl.pushRetract`: one more strand.
* `TubaWenzl.Tower.isSplitting_boxRetract`: they split the idempotent.
* `TubaWenzl.Tower.incl_incl_idem_mul`: one path between labels two boxes apart.
* `TubaWenzl.Tower.incl_idem_mul_eq_zero`: the idempotents of labels that are not one box apart
  are not linked.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u

namespace CategoryTheory.Retract

variable {C : Type u} [Category.{v} C] {Z W : C}

/-- The idempotent of a retract. -/
def idem (r : Retract Z W) : End W :=
  End.of (r.r ≫ r.i)

/-- The idempotent of a retract is idempotent. -/
theorem idem_mul_idem (r : Retract Z W) : r.idem * r.idem = r.idem := by
  simp [idem, End.mul_def]

end CategoryTheory.Retract

namespace TubaWenzl

/-- The diagrams of `S` one box away from `μ`. -/
abbrev BoxNbr (S : Set YoungDiagram) (μ : YoungDiagram) : Type :=
  {ν : YoungDiagram // ν ∈ S ∧ Adjacent μ ν}

/-- There are finitely many of them. -/
noncomputable instance BoxNbr.fintype (S : Set YoungDiagram) (μ : YoungDiagram) :
    Fintype (BoxNbr S μ) :=
  have : Finite (BoxNbr S μ) :=
    ((YoungDiagram.finite_setOf_oneBox μ).subset fun _ hν => hν.2).to_subtype
  Fintype.ofFinite _

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- A retract of `Z ⊗ X` for a retract `Z` of a power of `X` is one of the next power. -/
def pushRetract {X Z W : C} {n : ℕ} (r : Retract Z (lpow X n)) (s : Retract W (Z ⊗ X)) :
    Retract W (lpow X (n + 1)) where
  i := s.i ≫ r.i ▷ X
  r := r.r ▷ X ≫ s.r
  retract := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, r.retract]
    simp

namespace IsBoxRuleLabelling

variable {S : Set YoungDiagram} {Y : YoungDiagram → C}

omit [IsAlgClosed k] [Linear k C] in
/-- The labels one box away give retracts of the product with one box that add up to the identity.
-/
theorem exists_boxRetracts (h : IsBoxRuleLabelling S Y) {μ : YoungDiagram} (hμ : μ ∈ S) :
    ∃ s : ∀ ν : BoxNbr S μ, Retract (Y ν.1) (Y μ ⊗ Y oneBox),
      ∑ ν, (s ν).r ≫ (s ν).i = 𝟙 (Y μ ⊗ Y oneBox) := by
  classical
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 μ hμ
  let f := fun ν : BoxNbr S μ => Y ν.1
  refine ⟨fun ν => ⟨biproduct.ι f ν ≫ e.inv, e.hom ≫ biproduct.π f ν, by simp [f]⟩, ?_⟩
  calc ∑ ν, (e.hom ≫ biproduct.π f ν) ≫ biproduct.ι f ν ≫ e.inv
      = e.hom ≫ (∑ ν, biproduct.π f ν ≫ biproduct.ι f ν) ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 𝟙 _ := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]

/-- The summand of a diagram one box away in the product with the object of one box. -/
noncomputable def boxRetract (h : IsBoxRuleLabelling S Y) {μ : YoungDiagram} (hμ : μ ∈ S)
    (ν : BoxNbr S μ) : Retract (Y ν.1) (Y μ ⊗ Y oneBox) :=
  (exists_boxRetracts h hμ).choose ν

omit [IsAlgClosed k] [Linear k C] in
/-- The chosen box retracts add up to the identity. -/
theorem sum_boxRetract (h : IsBoxRuleLabelling S Y) {μ : YoungDiagram} (hμ : μ ∈ S) :
    ∑ ν, (boxRetract h hμ ν).r ≫ (boxRetract h hμ ν).i = 𝟙 (Y μ ⊗ Y oneBox) :=
  (exists_boxRetracts h hμ).choose_spec

variable (k) [IsTensor k C]

include k in
/-- There are no morphisms between different labels. -/
theorem hom_eq_zero (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (hne : μ ≠ ν) (f : Y μ ⟶ Y ν) : f = 0 := by
  classical
  have := IsLocallyFinite.finite_hom (k := k) (Y μ) (Y ν)
  have h0 := finrank_hom_label k h hμ hν
  rw [if_neg hne] at h0
  exact (Module.finrank_zero_iff.1 h0).elim f 0

include k in
/-- A diagram that is not one box away does not occur in the product with the object of one
box. -/
theorem hom_box_eq_zero (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hμ : μ ∈ S)
    (hν : ν ∈ S) (hne : ¬ Adjacent μ ν) :
    (∀ f : Y ν ⟶ Y μ ⊗ Y oneBox, f = 0) ∧ ∀ f : Y μ ⊗ Y oneBox ⟶ Y ν, f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  constructor <;> intro f
  · calc f = ∑ ρ, (f ≫ (boxRetract h hμ ρ).r) ≫ (boxRetract h hμ ρ).i := by
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum, sum_boxRetract, Category.comp_id]
      _ = 0 := Finset.sum_eq_zero fun ρ _ => by
          rw [hom_eq_zero k h hν ρ.2.1 (fun he => hne (he ▸ ρ.2.2))
            (f ≫ (boxRetract h hμ ρ).r), zero_comp]
  · calc f = ∑ ρ, (boxRetract h hμ ρ).r ≫ (boxRetract h hμ ρ).i ≫ f := by
          simp only [← Category.assoc]
          rw [← Preadditive.sum_comp, sum_boxRetract, Category.id_comp]
      _ = 0 := Finset.sum_eq_zero fun ρ _ => by
          rw [hom_eq_zero k h ρ.2.1 hν (fun he => hne (he ▸ ρ.2.2)) ((boxRetract h hμ ρ).i ≫ f),
            comp_zero]

end IsBoxRuleLabelling

namespace Tower

variable [IsTensor k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {S : Set YoungDiagram} {Y : YoungDiagram → C} (h : IsBoxRuleLabelling S Y) {P : Param k}
  {T : Tower P fun n => End (lpow (Y oneBox) n)}
  {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : k} (hT : T.IsPowerTower p γ)

include h in
omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of a labelled retract has a line as corner. -/
theorem isLineIdempotent_idem {n : ℕ} {μ : YoungDiagram} (hμ : μ ∈ S)
    (r : Retract (Y μ) (lpow (Y oneBox) n)) : IsLineIdempotent k r.idem where
  idem := r.idem_mul_idem
  ne_zero h0 := by
    have := h.2.2.2.1 μ hμ
    refine id_nonzero (Y μ) ?_
    calc 𝟙 (Y μ) = r.i ≫ r.idem ≫ r.r := by simp [Retract.idem]
      _ = 0 := by rw [h0]; exact (congrArg (r.i ≫ ·) zero_comp).trans comp_zero
  corner a := by
    have := h.2.2.2.1 μ hμ
    have := IsLocallyFinite.hasKernels k C
    have := IsLocallyFinite.finite_hom (k := k) (Y μ) (Y μ)
    obtain ⟨l, hl⟩ := endomorphism_simple_eq_smul_id k (r.i ≫ a ≫ r.r)
    refine ⟨l, ?_⟩
    simp only [Retract.idem, End.mul_def, Category.assoc]
    rw [← reassoc_of% hl, Linear.smul_comp, Category.id_comp]
    exact Linear.comp_smul ..

omit [IsTensor k C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Idempotents of retracts with unlinked objects. -/
theorem idem_mul_mul_idem {n : ℕ} {W W' : C} (r : Retract W (lpow (Y oneBox) n))
    (r' : Retract W' (lpow (Y oneBox) n)) (hW : ∀ f : W' ⟶ W, f = 0)
    (a : End (lpow (Y oneBox) n)) : r.idem * a * r'.idem = 0 := by
  simp only [Retract.idem, End.mul_def, Category.assoc]
  rw [← Category.assoc a, ← Category.assoc r'.i, hW (r'.i ≫ a ≫ r.r), zero_comp, comp_zero]

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The diagrams one box away split the idempotent of a labelled retract. -/
theorem isSplitting_boxRetract {n : ℕ} {μ : YoungDiagram} (hμ : μ ∈ S)
    (r : Retract (Y μ) (lpow (Y oneBox) n)) :
    T.IsSplitting r.idem fun ν : BoxNbr S μ =>
      (pushRetract r (IsBoxRuleLabelling.boxRetract h hμ ν)).idem where
  line ν := isLineIdempotent_idem h ν.2.1 _
  sum := by
    rw [hT.incl_eq]
    simp only [Retract.idem, pushRetract, Category.assoc]
    calc ∑ ν : BoxNbr S μ, r.r ▷ Y oneBox ≫ (IsBoxRuleLabelling.boxRetract h hμ ν).r ≫
          (IsBoxRuleLabelling.boxRetract h hμ ν).i ≫ r.i ▷ Y oneBox
        = r.r ▷ Y oneBox ≫ (∑ ν, (IsBoxRuleLabelling.boxRetract h hμ ν).r ≫
            (IsBoxRuleLabelling.boxRetract h hμ ν).i) ≫ r.i ▷ Y oneBox := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = (r.r ≫ r.i) ▷ Y oneBox := by
          rw [IsBoxRuleLabelling.sum_boxRetract h hμ, Category.id_comp, comp_whiskerRight]
  ortho i j hij := idem_mul_mul_idem _ _
    (IsBoxRuleLabelling.hom_eq_zero k h j.2.1 i.2.1 fun he => hij (Subtype.ext he.symm))

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Labels that are not one box apart are not linked across one strand. -/
theorem incl_idem_mul_eq_zero {n : ℕ} {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (hne : ¬ Adjacent μ ν) (r : Retract (Y μ) (lpow (Y oneBox) n))
    (t : Retract (Y ν) (lpow (Y oneBox) (n + 1))) (a : End (lpow (Y oneBox) (n + 1))) :
    T.incl n r.idem * a * t.idem = 0 ∧ t.idem * a * T.incl n r.idem = 0 := by
  obtain ⟨h1, h2⟩ := IsBoxRuleLabelling.hom_box_eq_zero k h hμ hν hne
  let r' : Retract (Y μ ⊗ Y oneBox) (lpow (Y oneBox) (n + 1)) :=
    pushRetract r (Retract.refl _)
  have e : T.incl n r.idem = r'.idem := by
    simp [hT.incl_eq, Retract.idem, r', pushRetract]
  exact ⟨e ▸ idem_mul_mul_idem _ _ h1 a, e ▸ idem_mul_mul_idem _ _ h2 a⟩

omit [IsTensor k C] [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
include hT in
/-- Above the idempotent of a retract the cup over a cap passes through the retract. -/
theorem exists_e_mul_factor {n : ℕ} {W : C} (r : Retract W (lpow (Y oneBox) n)) :
    ∃ (a : lpow (Y oneBox) (n + 2) ⟶ W) (b : W ⟶ lpow (Y oneBox) (n + 2)),
      T.e n * T.incl (n + 1) (T.incl n r.idem) = End.of (a ≫ b) := by
  refine ⟨γ ^ 2 • (r.r ▷ (Y oneBox) ▷ (Y oneBox) ≫ (α_ W (Y oneBox) (Y oneBox)).hom ≫
      W ◁ p.evaluation' ≫ (ρ_ W).hom),
    ((ρ_ W).inv ≫ W ◁ p.coevaluation' ≫ (α_ W (Y oneBox) (Y oneBox)).inv) ≫
      r.i ▷ (Y oneBox) ▷ (Y oneBox), ?_⟩
  rw [hT.e_eq, hT.incl_eq, hT.incl_eq]
  change (r.r ≫ r.i) ▷ (Y oneBox) ▷ (Y oneBox) ≫
    (γ ^ 2 • lastTwo (p.evaluation' ≫ p.coevaluation') _) = _
  rw [Linear.comp_smul, Linear.smul_comp]
  congr 1
  simp only [comp_whiskerRight, Category.assoc]
  rw [lastTwo_comm]
  simp [lastTwo]

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of another label does not meet the cup over a cap above a label. -/
theorem e_mul_idem_eq_zero {n : ℕ} {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (hne : μ ≠ ν) (r : Retract (Y μ) (lpow (Y oneBox) n))
    (t : Retract (Y ν) (lpow (Y oneBox) (n + 2))) :
    t.idem * (T.e n * T.incl (n + 1) (T.incl n r.idem)) = 0 ∧
      T.e n * T.incl (n + 1) (T.incl n r.idem) * t.idem = 0 := by
  obtain ⟨a, b, hab⟩ := exists_e_mul_factor hT r
  rw [hab]
  simp only [Retract.idem, End.mul_def, End.of, Category.assoc]
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc b, IsBoxRuleLabelling.hom_eq_zero k h hμ hν hne (b ≫ t.r), zero_comp,
      comp_zero]
  · rw [← Category.assoc t.i,
      IsBoxRuleLabelling.hom_eq_zero k h hν hμ (Ne.symm hne) (t.i ≫ a), zero_comp, comp_zero]

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Where one diagram is between two labels two boxes apart, the compression to the lower one
is the one to the path through it. -/
theorem incl_incl_idem_mul {n : ℕ} {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (r : Retract (Y μ) (lpow (Y oneBox) n)) (ρ : BoxNbr S μ)
    (huniq : ∀ σ : BoxNbr S μ, σ ≠ ρ → ¬ Adjacent σ.1 ν)
    (t : Retract (Y ν) (lpow (Y oneBox) (n + 2))) (a : End (lpow (Y oneBox) (n + 2))) :
    T.incl (n + 1) (T.incl n r.idem) * a * t.idem =
      T.incl (n + 1) (pushRetract r (IsBoxRuleLabelling.boxRetract h hμ ρ)).idem * a * t.idem := by
  rw [← (isSplitting_boxRetract h hT hμ r).sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_eq_single ρ]
  · exact fun σ _ hσ => (incl_idem_mul_eq_zero h hT σ.2.1 hν (huniq σ hσ) _ t a).1
  · exact fun hc => absurd (Finset.mem_univ ρ) hc

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Before a label one box away only that summand of a compression remains. -/
theorem incl_idem_mul_eq_child {n : ℕ} {μ : YoungDiagram} (hμ : μ ∈ S)
    (r : Retract (Y μ) (lpow (Y oneBox) n)) (ν : BoxNbr S μ)
    (t : Retract (Y ν.1) (lpow (Y oneBox) (n + 1))) (a : End (lpow (Y oneBox) (n + 1))) :
    T.incl n r.idem * a * t.idem =
      (pushRetract r (IsBoxRuleLabelling.boxRetract h hμ ν)).idem * a * t.idem := by
  rw [← (isSplitting_boxRetract h hT hμ r).sum, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_eq_single ν]
  · exact fun σ _ hσ => idem_mul_mul_idem _ _
      (IsBoxRuleLabelling.hom_eq_zero k h ν.2.1 σ.2.1 fun he => hσ (Subtype.ext he.symm)) a
  · exact fun hc => absurd (Finset.mem_univ ν) hc

include h hT in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Above a label the cup over a cap does not reach another label. -/
theorem e_mul_mul_idem_eq_zero {n : ℕ} {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (hne : μ ≠ ν) (r : Retract (Y μ) (lpow (Y oneBox) n))
    (t : Retract (Y ν) (lpow (Y oneBox) (n + 2))) (x : End (lpow (Y oneBox) (n + 2))) :
    T.e n * T.incl (n + 1) (T.incl n r.idem) * x * t.idem = 0 := by
  obtain ⟨a, b, hab⟩ := exists_e_mul_factor hT r
  rw [hab]
  simp only [Retract.idem, End.mul_def, End.of, Category.assoc]
  rw [← Category.assoc x a b, ← Category.assoc t.i,
    IsBoxRuleLabelling.hom_eq_zero k h hν hμ (Ne.symm hne) (t.i ≫ x ≫ a), zero_comp, comp_zero]

end Tower

end TubaWenzl
