/-
Numbers modulo two of solutions on cycles and cocycles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Values

/-!
# Numbers modulo two of bordisms on cycles and cocycles

The numbers modulo two of the solutions on a bordism are evaluated on cycles at its incoming ends
and cocycles at its outgoing ends.  The value does not depend on the metric and the perturbation.
Cylinders see homology.  A bordism which is cut in two along an exact slice sees nothing.  If it is
cut along a slice with one generator, then it sees what both parts see.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsSeenModTwo`

## Main results

* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.isSeenModTwo_iff`: isomorphic bordisms.
* `FurtherProofs.Orbifold.Bordism.IsCylinder.isSeenModTwo`: cylinders.
* `FurtherProofs.Orbifold.Bordism.IsComposite.not_isSeenModTwo`: **exact slices**.
* `FurtherProofs.Orbifold.Bordism.IsComposite.isSeenModTwo_iff`: **slices with one generator**.
-/

open scoped Quaternion
open Function Matrix Finset

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open ModTwoSlice ModTwoSlice.EndFunction SliceType

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice}

/-- No automorphisms. -/
private def noSymmetries (e : ι ⊕ κ) : (slice N N' e).Symmetries Empty :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

omit [Fintype ι] [Fintype κ] in
private theorem detects_noSymmetries (e : ι ⊕ κ) :
    (noSymmetries (N := N) (N' := N') e).Detects :=
  (noSymmetries e).detects_of_isEmpty
    ((Sum.elim N N' e).exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩)

variable (X : Bordism N N')

omit [Fintype ι] [Fintype κ] in
private theorem isSymmetry_noSymmetries : X.IsSymmetry isEmptyElim noSymmetries :=
  ⟨isEmptyElim, fun _ => ⟨0, isEmptyElim⟩, fun _ => ⟨0, isEmptyElim⟩⟩

private theorem exists_isKeptCount : ∃ c, X.IsKeptCount (isEmptyElim : Empty → _) c ∧
    boundary (endSign ι κ) c = 0 :=
  X.isSymmetry_noSymmetries.exists_isKeptCount detects_noSymmetries

omit [Fintype ι] [Fintype κ] in
variable {X} in
private theorem IsKeptCount.of_isEmpty {U U' : Empty → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : EndFunction (Sum.elim N N')} (h : X.IsKeptCount U c) : X.IsKeptCount U' c := by
  rwa [Subsingleton.elim U' U]

variable {X} [DecidableEq ι] [DecidableEq κ] {a : ∀ i, (N i).Generator → ZMod 2}
  {φ : ∀ k, (N' k).Generator → ZMod 2} {X' : Bordism N N'}

variable (X a φ) in
/-- The numbers modulo two of the solutions on the bordism `X` do not vanish on the cycles `a` and
the cocycles `φ`. -/
def IsSeenModTwo : Prop :=
  ∃ c, X.IsKeptCount (isEmptyElim : Empty → _) c ∧ value (Sum.rec a φ) c ≠ 0

theorem IsIsomorphism.isSeenModTwo_iff_value {j V} (h : X.IsIsomorphism X' j V)
    {c : EndFunction (Sum.elim N N')} (hc : X'.IsKeptCount (isEmptyElim : Empty → _) c)
    (ha : ∀ i, (N i).IsCycle (a i)) (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    X.IsSeenModTwo a φ ↔ value (Sum.rec a φ) c ≠ 0 := by
  have key {c₁} (h₁ : X.IsKeptCount (isEmptyElim : Empty → _) c₁) :
      value (Sum.rec a φ) c₁ = value (Sum.rec a φ) c := by
    obtain ⟨b, -, hb⟩ := h.exists_boundary_eq X.isSymmetry_noSymmetries X'.isSymmetry_noSymmetries
      isEmptyElim detects_noSymmetries h₁ hc
    have h2 := value_boundary_eq_zero ha hφ b
    rw [← hb, value_add] at h2
    exact eq_of_sub_eq_zero ((ZModModule.sub_eq_add _ _).trans h2)
  refine ⟨fun ⟨_, h₁, h2⟩ => key h₁ ▸ h2, fun h2 => ?_⟩
  obtain ⟨c₁, h₁, -⟩ := X.exists_isKeptCount
  exact ⟨_, h₁, (key h₁).symm ▸ h2⟩

theorem IsIsomorphism.isSeenModTwo_iff {j V} (h : X.IsIsomorphism X' j V)
    (ha : ∀ i, (N i).IsCycle (a i)) (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    X.IsSeenModTwo a φ ↔ X'.IsSeenModTwo a φ := by
  obtain ⟨c, hc, -⟩ := X'.exists_isKeptCount
  exact (h.isSeenModTwo_iff_value hc ha hφ).trans
    (X'.isIsomorphism_refl.isSeenModTwo_iff_value hc ha hφ).symm

/-- **Other numberings of the ends** change nothing. -/
theorem isSeenModTwo_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    [DecidableEq κ'] (f : ι' ≃ ι) (f' : κ' ≃ κ) (ha : ∀ i, (N i).IsCycle (a i))
    (hφ : ∀ k, (N' k).IsCocycle (φ k)) :
    (X.reindex f f').IsSeenModTwo (fun i => a (f i)) (fun k => φ (f' k)) ↔
      X.IsSeenModTwo a φ := by
  obtain ⟨c, hc, -⟩ := (X.reindex f f').exists_isKeptCount
  rw [X.isIsomorphism_refl.isSeenModTwo_iff_value hc.of_reindex ha hφ]
  refine ((X.reindex f f').isIsomorphism_refl.isSeenModTwo_iff_value hc (fun i => ha (f i))
    fun k => hφ (f' k)).trans (not_congr (Eq.congr_left ?_))
  rw [value, value, sum_sum_pi, sum_sum_pi]
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun i => (N i).Generator) f).symm _ _ fun x =>
    Fintype.sum_equiv (Equiv.piCongrLeft (fun k => (N' k).Generator) f').symm _ _ fun y => ?_).symm
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← f.prod_comp, ← f'.prod_comp]
  rfl

end

/-- **Cylinders** see homology. -/
theorem IsCylinder.isSeenModTwo {N : ModTwoSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (h : X.IsCylinder)
    {a φ : N.Generator → ZMod 2} (ha : N.IsCycle a) (hφ : N.IsCocycle φ) (haφ : a ⬝ᵥ φ ≠ 0) :
    X.IsSeenModTwo (fun _ => a) fun _ => φ := by
  obtain ⟨c, hc, -⟩ := X.exists_isKeptCount
  refine ⟨c, hc, fun h1 => haφ ?_⟩
  obtain ⟨b, hb⟩ := h.exists_boundary_eq hc
  have h2 := value_boundary_eq_zero (fun _ => ha) (fun _ => hφ) b
  rw [← hb, value_add, h1, zero_add, value, sum_sum_pi] at h2
  refine Eq.trans ?_ h2
  refine Fintype.sum_equiv (Equiv.funUnique Unit N.Generator).symm _ _ fun s => ?_
  refine ((Fintype.sum_equiv (Equiv.funUnique Unit N.Generator) _
    (fun t => a s * φ t * (1 : Matrix N.Generator N.Generator (ZMod 2)) s t) fun y => ?_).trans
      (by simp [one_apply])).symm
  rw [Fintype.prod_sum_type, univ_unique, prod_singleton, prod_singleton]
  rfl

namespace IsComposite

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁]
  [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] {N₁ : ι₁ → ModTwoSlice}
  {N₂ : ι₂ → ModTwoSlice} {N₁' : κ₁ → ModTwoSlice} {N₂' : κ₂ → ModTwoSlice} {K : ModTwoSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K)}
  {R : Bordism (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice)} {left right c c'}
  (h : X.IsComposite L R left right c c') {a₁ : ∀ i, (N₁ i).Generator → ZMod 2}
  {a₂ : ∀ i, (N₂ i).Generator → ZMod 2} {φ₁ : ∀ k, (N₁' k).Generator → ZMod 2}
  {φ₂ : ∀ k, (N₂' k).Generator → ZMod 2} (ha₁ : ∀ i, (N₁ i).IsCycle (a₁ i))
  (ha₂ : ∀ i, (N₂ i).IsCycle (a₂ i)) (hφ₁ : ∀ k, (N₁' k).IsCocycle (φ₁ k))
  (hφ₂ : ∀ k, (N₂' k).IsCocycle (φ₂ k))
include h ha₁ ha₂ hφ₁ hφ₂

private theorem isSeenModTwo_iff_dotProduct
    {A : EndFunction (Sum.elim (Sum.elim N₁ noSlice) (Sum.elim N₁' fun _ : Unit => K))}
    {B : EndFunction (Sum.elim (Sum.elim N₂ fun _ : Unit => K) (Sum.elim N₂' noSlice))}
    (hA : L.IsKeptCount (isEmptyElim : Empty → _) A)
    (hB : R.IsKeptCount (isEmptyElim : Empty → _) B) :
    X.IsSeenModTwo (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) ↔
      restLeft a₁ φ₁ A ⬝ᵥ restRight a₂ φ₂ B ≠ 0 := by
  have h1 := h.isKeptCount (U := (isEmptyElim : Empty → _)) isEmptyElim hA.of_isEmpty hB.of_isEmpty
  have h2 : X.IsSeenModTwo (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) ↔ _ :=
    X.isIsomorphism_refl.isSeenModTwo_iff_value h1 (Sum.rec ha₁ ha₂) (Sum.rec hφ₁ hφ₂)
  exact h2.trans (not_congr (Eq.congr_left (value_composite a₁ a₂ φ₁ φ₂ A B)))

/-- **Composites along an exact slice** see nothing. -/
theorem not_isSeenModTwo (hK : K.IsExact) :
    ¬ X.IsSeenModTwo (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) := by
  obtain ⟨A, hA, hA'⟩ := L.exists_isKeptCount
  obtain ⟨B, hB, hB'⟩ := R.exists_isKeptCount
  rw [h.isSeenModTwo_iff_dotProduct ha₁ ha₂ hφ₁ hφ₂ hA hB, not_not]
  obtain ⟨b, hb⟩ := hK.exists_eq_vecMul (isCycle_restLeft ha₁ hφ₁ hA')
  rw [hb, ← dotProduct_mulVec, isCocycle_restRight ha₂ hφ₂ hB', dotProduct_zero]

/-- **Composites along a slice with one generator** see what both parts see. -/
theorem isSeenModTwo_iff (hK : Nat.card K.Generator = 1) :
    X.IsSeenModTwo (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) ↔
      L.IsSeenModTwo (Sum.rec a₁ isEmptyElim) (Sum.rec φ₁ fun _ _ => 1) ∧
        R.IsSeenModTwo (Sum.rec a₂ fun _ _ => 1) (Sum.rec φ₂ isEmptyElim) := by
  obtain ⟨A, hA, -⟩ := L.exists_isKeptCount
  obtain ⟨B, hB, -⟩ := R.exists_isKeptCount
  obtain ⟨s, hs⟩ := Nat.card_eq_one_iff_exists.1 hK
  have h1 (f g : K.Generator → ZMod 2) : f ⬝ᵥ g = f s * g s :=
    Fintype.sum_eq_single s fun t ht => absurd (hs t) ht
  have h2 : L.IsSeenModTwo (Sum.rec a₁ isEmptyElim) (Sum.rec φ₁ fun _ _ => 1) ↔ _ :=
    L.isIsomorphism_refl.isSeenModTwo_iff_value hA (Sum.rec ha₁ fun i => i.elim)
      (Sum.rec hφ₁ fun _ => K.isCocycle_of_card hK _)
  have h3 : R.IsSeenModTwo (Sum.rec a₂ fun _ _ => 1) (Sum.rec φ₂ isEmptyElim) ↔ _ :=
    R.isIsomorphism_refl.isSeenModTwo_iff_value hB (Sum.rec ha₂ fun _ => K.isCycle_of_card hK _)
      (Sum.rec hφ₂ fun i => i.elim)
  refine (h.isSeenModTwo_iff_dotProduct ha₁ ha₂ hφ₁ hφ₂ hA hB).trans (Iff.trans ?_ (and_congr
    (h2.trans (not_congr (Eq.congr_left (value_left a₁ φ₁ A fun _ => 1))))
    (h3.trans (not_congr (Eq.congr_left (value_right a₂ φ₂ B fun _ => 1))))).symm)
  rw [h1, h1, h1, mul_one, one_mul, ← mul_ne_zero_iff]

end IsComposite

end FurtherProofs.Orbifold.Bordism
