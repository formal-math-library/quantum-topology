/-
Chains of labels in the powers of a self-dual object.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Character
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualPower
import Canon.TensorCat.RSymbol

/-!
# The line of a chain of labels

Let the simple objects of a semisimple tensor category be labelled, with a length that tensoring
with a self-dual object `X` changes by at most `1`.  Take a chain of labels that starts at the unit
object and in which each member has only the one before it as a shorter neighbour.  Then its `j`-th
member occurs once in the `j`-th power of `X`, and the first crossing of a power tower has one value
on all of them.

* `TubaWenzl.IsLabelLength`: lengths of labels.
* `TubaWenzl.IsLabelChain`: chains of labels.
* `TubaWenzl.IsLabelLength.finrank_hom_lpow_chain`: the members of a chain occur once.
* `TubaWenzl.IsLabelLength.exists_isTangleLine`: the last member of a chain spans a line that the
  tangles keep.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat Module

universe w v u

namespace TubaWenzl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {ι : Type*} {S : Set ι} {Z : ι → C} {X : C} {len : ι → ℕ}

variable (k) in
/-- The simple objects are the `Z x` for `x` in `S`, and `len x` is a length that is `0` for the
unit object and that tensoring with `X` changes by at most `1`. -/
structure IsLabelLength (S : Set ι) (Z : ι → C) (X : C) (len : ι → ℕ) : Prop where
  /-- The labelled objects are simple. -/
  simple : ∀ x ∈ S, Simple (Z x)
  /-- Every simple object has a label. -/
  exists_iso : ∀ T : C, Simple T → ∃ x ∈ S, Nonempty (T ≅ Z x)
  /-- The unit object has length `0`. -/
  unit : ∀ x ∈ S, Nonempty (𝟙_ C ≅ Z x) → len x = 0
  /-- Tensoring with `X` changes the length by at most `1`. -/
  le_succ : ∀ x ∈ S, ∀ y ∈ S, finrank k (Z x ⟶ Z y ⊗ X) ≠ 0 → len y ≤ len x + 1

variable [IsAlgClosed k] [IsTensor k C] [IsSemisimple C]

/-- A label longer than `m` does not occur in the `m`-th power of a self-dual object. -/
theorem IsLabelLength.finrank_hom_lpow [ExactPairing X X] (h : IsLabelLength k S Z X len) {m : ℕ}
    {y : ι} (hy : y ∈ S) (hm : m < len y) : finrank k (Z y ⟶ lpow X m) = 0 := by
  have := h.simple y hy
  induction m generalizing y with
  | zero =>
    have : Simple (𝟙_ C) := simple_unit k
    exact finrank_hom_simple_eq_zero k (T := 𝟙_ C) ⟨fun e => hm.ne' (h.unit y hy ⟨e.symm⟩)⟩
  | succ m ih =>
    have : ∀ i : Empty, Simple (Empty.elim i : C) := nofun
    refine (finrank_hom_tensor_right k (Z y) X X (lpow X m)).symm.trans
      (finrank_hom_eq_sum_mul k (S := (Empty.elim : Empty → C)) nofun fun T hT _ => ?_)
    obtain ⟨x, hx, ⟨e⟩⟩ := h.exists_iso T hT
    rw [(Linear.homCongr k e (Iso.refl (Z y ⊗ X))).finrank_eq,
      (Linear.homCongr k e (Iso.refl (lpow X m))).finrank_eq]
    by_contra! h1
    exact h1.2 (ih hx (by have := h.le_succ x hx y hy h1.1; omega) (h.simple x hx))

variable (k) in
/-- A chain `c 0, …, c m` of labels that starts at the unit object, in which `c j` is the only
neighbour of `c (j + 1)` of length at most `j`. -/
structure IsLabelChain (S : Set ι) (Z : ι → C) (X : C) (len : ι → ℕ) (m : ℕ) (c : ℕ → ι) :
    Prop where
  /-- The members are labels. -/
  mem : ∀ j ≤ m, c j ∈ S
  /-- The first member labels the unit object. -/
  unit : Nonempty (𝟙_ C ≅ Z (c 0))
  /-- Each member is a neighbour of the next one. -/
  finrank_hom : ∀ j < m, finrank k (Z (c j) ⟶ Z (c (j + 1)) ⊗ X) = 1
  /-- The next one has no other neighbour that is so short. -/
  finrank_hom_of_ne : ∀ j < m, ∀ x ∈ S, x ≠ c j → len x ≤ j →
    finrank k (Z x ⟶ Z (c (j + 1)) ⊗ X) = 0

/-- The member `c j` of a chain occurs once in the `j`-th power. -/
theorem IsLabelLength.finrank_hom_lpow_chain [ExactPairing X X] (h : IsLabelLength k S Z X len)
    {c : ℕ → ι} {m : ℕ} (hc : IsLabelChain k S Z X len m c) {j : ℕ} (hj : j ≤ m) :
    finrank k (Z (c j) ⟶ lpow X j) = 1 := by
  induction j with
  | zero =>
    have := h.simple _ (hc.mem 0 hj)
    obtain ⟨e⟩ := hc.unit
    exact (Linear.homCongr k (Iso.refl (Z (c 0))) e).finrank_eq.trans (finrank_end_simple k _)
  | succ j ih =>
    have := h.simple _ (hc.mem j (by omega))
    have h2 := finrank_hom_eq_sum_mul k (S := fun _ : Unit => Z (c j)) (fun _ _ _ => rfl)
      (Y := Z (c (j + 1)) ⊗ X) (Z := lpow X j) fun T hT h3 => by
        obtain ⟨x, hx, ⟨e⟩⟩ := h.exists_iso T hT
        rw [(Linear.homCongr k e (Iso.refl (Z (c (j + 1)) ⊗ X))).finrank_eq,
          (Linear.homCongr k e (Iso.refl (lpow X j))).finrank_eq]
        by_cases hxj : len x ≤ j
        · refine Or.inl (hc.finrank_hom_of_ne j (by omega) x hx ?_ hxj)
          rintro rfl
          exact (h3 ()).false e
        · exact Or.inr (h.finrank_hom_lpow hx (by omega))
    refine (finrank_hom_tensor_right k (Z (c (j + 1))) X X (lpow X j)).symm.trans (h2.trans ?_)
    simp [hc.finrank_hom j (by omega), ih (by omega)]

variable [BraidedCategory C] {P : Param k} {γ b : k} {p : ExactPairing X X}
  {T : Tower P fun n => End (lpow X n)}

/-- The first crossing has one value on all members of a chain. -/
theorem IsLabelLength.comp_gAt (h : IsLabelLength k S Z X len) {c : ℕ → ι} {m : ℕ}
    (hc : IsLabelChain k S Z X len m c) (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hb : rSymbol k X X (Z (c 2)) = (γ * b) • LinearMap.id) {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ m)
    (f : Z (c j) ⟶ lpow X j) : f ≫ (T.gAt j 0 : End (lpow X j)) = b • f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  let _ := p
  induction j, h2 using Nat.le_induction with
  | base =>
    have h1 := LinearMap.congr_fun hb (f ≫ (λ_ X).hom ▷ X)
    change (f ≫ (λ_ X).hom ▷ X) ≫ (β_ X X).hom = (γ * b) • (f ≫ (λ_ X).hom ▷ X) at h1
    rw [T.gAt_last 0, hT.g_eq, Linear.comp_smul, lastTwo_tensorUnit, ← Category.assoc,
      ← Category.assoc, h1, Linear.smul_comp, smul_smul, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id, inv_mul_cancel_left₀ hγ]
  | succ j h2 ih =>
    have hsj := h.simple _ (hc.mem j (by omega))
    obtain ⟨g, hg, -⟩ := finrank_eq_one_iff'.1 (h.finrank_hom_lpow_chain hc (show j ≤ m by omega))
    obtain ⟨r, hr⟩ := exists_retraction hg
    obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 <| (finrank_hom_tensor_right k _ X X _).symm.trans <|
      (finrank_hom_symm k _ _).trans (hc.finrank_hom j (by omega))
    have h3 : v ≫ g ▷ X ≠ 0 := fun h0 => hv <| by
      have := congrArg (· ≫ r ▷ X) h0
      simpa [← comp_whiskerRight, hr] using this
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one (h.finrank_hom_lpow_chain hc hj) h3 f
    rw [T.coe_gAt_succ h2, hT.incl_eq, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
      ih (by omega), MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_comm]

/-- **The line of a chain.**  The last member of a chain spans a line that tangles keep. -/
theorem IsLabelLength.exists_isTangleLine (h : IsLabelLength k S Z X len) {c : ℕ → ι} {m : ℕ}
    (hc : IsLabelChain k S Z X len (m + 2) c) (hm : m < len (c (m + 2))) (hT : T.IsPowerTower p γ)
    (hγ : γ ≠ 0) (hb : rSymbol k X X (Z (c 2)) = (γ * b) • LinearMap.id) :
    ∃ f : Z (c (m + 2)) ⟶ lpow X (m + 2), T.IsTangleLine p f b := by
  let _ := p
  have := IsLocallyFinite.finite_hom (k := k) (Z (c (m + 2))) (lpow X m)
  have h1 := h.finrank_hom_lpow_chain hc le_rfl
  obtain ⟨f, hf, -⟩ := finrank_eq_one_iff'.1 h1
  have h2 := finrank_zero_iff.1 (h.finrank_hom_lpow (hc.mem _ le_rfl) hm)
  exact ⟨f, T.isTangleLine_of_finrank p hf h1 (fun g => h2.elim g 0)
    (h.comp_gAt hc hT hγ hb (by omega) le_rfl f)⟩

end TubaWenzl
