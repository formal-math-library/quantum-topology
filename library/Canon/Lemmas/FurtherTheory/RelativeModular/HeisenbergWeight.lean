/-
The weight and the multiplicities of the representations of the Heisenberg group of order 27.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.HeisenbergRep
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalWeight

/-!
# The weight and the multiplicities of the representations of the Heisenberg group

In each degree other than zero there is one simple representation, of dimension three, and three
simple representations of such degrees whose sum is zero have a multiplicity space of dimension
three. A ninth of the dimension is a weight for the state sum.

* `FurtherTheory.HeisenbergRep.isStateSumWeight`: the weight.
* `FurtherTheory.HeisenbergRep.finrank_eq_three`: the multiplicities.
-/

open CategoryTheory MonoidalCategory Hopf RelativeModular PivotalCategoryB
open ModifiedTrace (IsSimple)

namespace FurtherTheory.HeisenbergRep

open GradedSpherical

theorem scalarDim_eq (V : Rep) :
    scalarDim ℂ (show HeisenbergRep from V) = Module.finrank ℂ V.V :=
  FDRep.scalarDim_one (isInvolutory_monoidAlgebra ℂ HeisenbergThree) V

/-- A ninth of the dimension is a weight for the state sum. -/
theorem isStateSumWeight :
    IsStateSumWeight ℂ degree ∅ fun V : HeisenbergRep => scalarDim ℂ V / 9 := by
  have h := GradedSpherical.isStateSumWeight isFiniteSemisimpleSpherical.1 isGrading exists_degree
    exists_isSimple (by rw [categoryDim_eq]; norm_num)
  convert h using 2 with V
  rw [categoryDim_eq, Nat.card_zmod]
  push_cast
  ring

variable (A : RepresentativeSystem ℂ degree ∅)

/-- The squares of the dimensions in a degree add up to nine. -/
theorem sum_sq_eq_nine (g : ZMod 3) : ∑ V ∈ members A g, scalarDim ℂ V ^ 2 = 9 := by
  have h := card_mul_sum_eq isFiniteSemisimpleSpherical.1 isGrading exists_degree A
    exists_isSimple g
  rw [categoryDim_eq, Nat.card_zmod] at h
  push_cast at h
  linear_combination h / 3

/-- In a degree `g ≠ 0` there is one member, and it has dimension three. -/
theorem members_eq {g : ZMod 3} (hg : g ≠ 0) {V : HeisenbergRep} (hV : V ∈ members A g) :
    scalarDim ℂ V = 3 ∧ members A g = {V} := by
  classical
  let f (W : HeisenbergRep) : ℕ := Module.finrank ℂ (FDRep.V (show Rep from W))
  have h9 : ∑ W ∈ members A g, f W ^ 2 = 9 := by
    have h := sum_sq_eq_nine A g
    simp only [fun W : HeisenbergRep => scalarDim_eq (show Rep from W)] at h
    exact_mod_cast h
  have h3 (W : HeisenbergRep) (hW : W ∈ members A g) : 3 ≤ f W := by
    obtain ⟨hd, hs⟩ := A.mem g W (mem_members.1 hW)
    have := FDRep.nontrivial_of_id_ne_zero (M := show Rep from W) hs.id_ne_zero
    exact Nat.le_of_dvd Module.finrank_pos (three_dvd_finrank hg hd)
  have hle := Finset.single_le_sum (f := fun W => f W ^ 2) (fun _ _ => Nat.zero_le _) hV
  rw [h9] at hle
  have hf : f V = 3 := le_antisymm (by nlinarith) (h3 V hV)
  refine ⟨(scalarDim_eq (show Rep from V)).trans (by exact_mod_cast hf), ?_⟩
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hV, fun W hW => by_contra fun hne => ?_⟩
  have h2 := Finset.add_sum_erase _ (fun W => f W ^ 2) hV
  have h1 := Finset.single_le_sum (f := fun W => f W ^ 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.2 ⟨hne, hW⟩)
  have := h3 W hW
  rw [h9, hf] at h2
  nlinarith

include A in
/-- Simple representations `U`, `V`, `W` of degrees other than zero whose sum is zero have a
multiplicity space of dimension three. -/
theorem finrank_eq_three {g h i : ZMod 3} (hg : g ≠ 0) (hh : h ≠ 0) (hi : i ≠ 0)
    (hs : g + h + i = 0) {U V W : HeisenbergRep} (hU : degree g U ∧ IsSimple ℂ U) (hV : degree h V ∧ IsSimple ℂ V)
    (hW : degree i W ∧ IsSimple ℂ W) : Module.finrank ℂ (𝟙_ HeisenbergRep ⟶ U ⊗ (V ⊗ W)) = 3 := by
  rw [← (Semisimple.tensorLeftHomLinearEquiv (k := ℂ) (𝟙_ HeisenbergRep) U Uᘁ (V ⊗ W)).finrank_eq]
  have hU' : degree (h + i) (Uᘁ : HeisenbergRep) ∧ IsSimple ℂ (Uᘁ : HeisenbergRep) :=
    ⟨by rw [← neg_eq_of_add_eq_zero_right (show g + (h + i) = 0 by rw [← add_assoc, hs])]
        exact isGrading.rightDual_mem hU.1, StateSum.isSimpleObject_rightDual hU.2⟩
  obtain ⟨U', hU'm, ⟨eU⟩⟩ := A.exists_iso _ (Set.notMem_empty _) _ hU'.1 hU'.2
  obtain ⟨V', hV'm, ⟨eV⟩⟩ := A.exists_iso _ (Set.notMem_empty _) _ hV.1 hV.2
  obtain ⟨W', hW'm, ⟨eW⟩⟩ := A.exists_iso _ (Set.notMem_empty _) _ hW.1 hW.2
  rw [(Linear.homCongr ℂ (ρ_ _ ≪≫ eU) (eV ⊗ᵢ eW)).finrank_eq]
  have hsum := (sum_finrank isFiniteSemisimpleSpherical.1 isGrading exists_degree A
    (mem_members.2 hU'm) (mem_members.2 hW'm)).1
  have hhi : h + i ≠ 0 := fun h0 => hg (by rwa [add_assoc, h0, add_zero] at hs)
  rw [(members_eq A hh (mem_members.2 hV'm)).2, Finset.sum_singleton,
    (members_eq A hh (mem_members.2 hV'm)).1, (members_eq A hi (mem_members.2 hW'm)).1,
    (members_eq A hhi (mem_members.2 hU'm)).1] at hsum
  have : (3 * Module.finrank ℂ (U' ⟶ V' ⊗ W') : ℂ) = 3 * (3 : ℕ) := hsum.trans (by norm_num)
  exact_mod_cast mul_left_cancel₀ three_ne_zero this

end FurtherTheory.HeisenbergRep
