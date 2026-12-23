/-
1-morphisms that commute with endomorphisms of the unit: direct sums.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum

/-!
# Sums of 1-morphisms that commute with endomorphisms of the unit

In a linear monoidal bicategory the 1-morphisms that commute with a class of endomorphisms of the
unit are closed under direct sums.

## Main results

* `CommutesWith.of_sum`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} {a a' : M}
  {h : BraidFamily MC.toTensorAssociator a} {h' : BraidFamily MC.toTensorAssociator a'}
  {n : FamilySquares MC.toTensorAssociator h} {n' : FamilySquares MC.toTensorAssociator h'}

/-- **A sum of 1-morphisms that commute with `N` commutes with `N`.** -/
theorem CommutesWith.of_sum
    (e : Nonempty (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a))
    (e' : Nonempty (h' MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a' ≅ MC.tensorUnit.rApp a'))
    {f : a ⟶ a'} {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] (hM : MC.IsLinear k) {ι : Type*} (s : Finset ι)
    {g : ι → (a ⟶ a')} (i : ∀ j, g j ⟶ f) (p : ∀ j, f ⟶ g j) (hs : ∑ j ∈ s, p j ≫ i j = 𝟙 f)
    (hg : ∀ j ∈ s, CommutesWith N n n' (g j)) : CommutesWith N n n' f := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit e
  obtain ⟨φ'⟩ := nonempty_iso_passUnit e'
  have := hM.toLocallyLinear
  refine (commutesWith_iff φ φ' f).2 fun q hq => ?_
  let F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit
  let F' := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit
  refine squareComm_of_cover (k := k) (s := s.attach) (u := fun j => F.map (g j))
    (v := fun j => F'.map (g j)) (r := fun j => F.map₂ (i j)) (t := fun j => F'.map₂ (i j))
    (j := fun j => F.map₂ (p j)) ?_
    (fun j => (tensorEndRight q ≫ passUnit MC).naturality_naturality (i j))
    (fun j => (passUnit MC ≫ tensorEndLeft q).naturality_naturality (i j))
    fun j => (commutesWith_iff φ φ' (g j)).1 (hg j j.2) q hq
  simp only [← PrelaxFunctor.map₂_comp]
  rw [Finset.sum_attach s fun j => F.map₂ (p j ≫ i j)]
  exact (rightMap₂_sum hM s _ _).symm.trans ((congrArg F.map₂ hs).trans (F.map₂_id f))

end FurtherProofs.EmergentFermions

end
