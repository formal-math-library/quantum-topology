import Canon.Lemmas.HigherCat.BoundaryFilling
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.EquivalentLoops
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitBimodules
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.UnitFunctors

/-!
# The loops at the unit of the 4-category of braided fusion categories

In the 4-category of braided fusion categories let every invertible fusion category over the vector
spaces be trivial. Then the loops at the unit have homotopy in the top dimension only: invertible
module categories and invertible functors between vector spaces are trivial, and every non-zero
scalar has roots.

## Main results

* `FurtherProofs.WittPowers.hasOnlyTopLoops_unitObj`
-/

open CategoryTheory HigherCat Simplicial NUpleSimplicialSpace PrTensor TensorCat
open BraidedDualizability.Reading

universe u

namespace FurtherProofs.WittPowers

/-- An object whose invertible endomorphisms have the class of the identity. -/
theorem hasTrivialAutomorphisms_of_class {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj)
    (h : ∀ f : hoCat.mk x ⟶ hoCat.mk x, IsIso f → f = 𝟙 (hoCat.mk x)) :
    HasTrivialAutomorphisms X x :=
  fun _ hf => π₀_mk_eq_of_homMk_eq hX ((h _ hf).trans (hoCat.homMk_idHom x).symm)

/-- In a homotopy discrete space all boundaries of dimension other than one can be filled. -/
theorem fills_of_isHomotopyDiscrete {K : SSet.{0}} [SSet.KanComplex K] (h : IsHomotopyDiscrete K)
    (x : K _⦋0⦌) {m : ℕ} (hm : m ≠ 1) : Fills K m := by
  obtain ⟨S, φ, hφ⟩ := h
  have : SSet.KanComplex ((SimplicialObject.const (Type)).obj S) := discrete_kanComplex S
  rcases m with _ | m
  · exact fun f => ⟨SSet.const x, by ext⟩
  · exact (hφ.exists_comp_eq_iff _).2 fun a => exists_boundary_ι_comp_eq_discrete (by omega) a

/-- The top dimension: discrete endomorphisms, and automorphisms with roots. -/
theorem hasOnlyTopLoops_one {X : NUpleSimplicialSpace.{0} 1} (hX : IsCompleteNFoldSegal X)
    {x : X.Obj} (h : IsHomotopyDiscrete (X.homSpace x x).core)
    (h' : ∀ N : ℕ, N ≠ 0 → ∀ f : Aut (hoCat.mk x), ∃ g : Aut (hoCat.mk x), g ^ N = f) :
    HasOnlyTopLoops (n := 0) X x :=
  have : SSet.KanComplex (X.homSpace x x).core := (isCompleteNFoldSegal_homSpace hX x x).2.1 _
  ⟨fun _ hm => fills_of_isHomotopyDiscrete h (X.idHom x) hm, h'⟩

/-- One dimension more: an object whose invertible endomorphisms have the class of the identity. -/
theorem hasOnlyTopLoops_succ {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x : X.Obj}
    (h : ∀ f : hoCat.mk x ⟶ hoCat.mk x, IsIso f → f = 𝟙 (hoCat.mk x))
    {i : (X.homSpace x x).Obj} (hi : IsEquivalentObj (X.homSpace x x) i (X.idHom x))
    (h' : HasOnlyTopLoops (X.homSpace x x) i) : HasOnlyTopLoops X x :=
  ⟨hasTrivialAutomorphisms_of_class hX x h,
    h'.of_isEquivalentObj (isCompleteNFoldSegal_homSpace hX x x) hi⟩

/-- The case of 2-fold spaces. -/
theorem hasOnlyTopLoops_two {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    {x : X.Obj} (h : ∀ f : hoCat.mk x ⟶ hoCat.mk x, IsIso f → f = 𝟙 (hoCat.mk x))
    {i : (X.homSpace x x).Obj} (hi : IsEquivalentObj (X.homSpace x x) i (X.idHom x))
    (h' : HasOnlyTopLoops (n := 0) (X.homSpace x x) i) : HasOnlyTopLoops (n := 1) X x :=
  hasOnlyTopLoops_succ (n := 0) hX h hi h'

variable {k : Type u} [Field k] [IsAlgClosed k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4} (P : BrTensPresentation S B)

/-- The loops at the third iterated identity. -/
theorem hasOnlyTopLoops_unitThree : HasOnlyTopLoops (n := 0)
    ((((B.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
      (P.one (unitOne S)) (P.one (unitOne S))).homSpace (P.two (unitTwo S)) (P.two (unitTwo S)))
    (P.three (unitThree S)) :=
  hasOnlyTopLoops_one (isCompleteNFoldSegal_homSpace (isComplete_twoHom P (unitOne S) (unitOne S))
    (P.two (unitTwo S)) (P.two (unitTwo S))) (P.four_discrete _ _)
    fun _ hN f => exists_pow_eq P hN f

/-- The loops at the second iterated identity. -/
theorem hasOnlyTopLoops_unitTwo : HasOnlyTopLoops (n := 1)
    (((B.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
      (P.one (unitOne S)) (P.one (unitOne S))) (P.two (unitTwo S)) :=
  hasOnlyTopLoops_two (isComplete_twoHom P (unitOne S) (unitOne S)) (fun f hf => by
    obtain ⟨f, rfl⟩ := exists_threeClass_eq P f
    exact threeClass_eq_id P hf) (P.three_id (unitTwo S)) (hasOnlyTopLoops_unitThree P)

/-- The loops at the identity of the unit. -/
theorem hasOnlyTopLoops_unitOne (hS : S.IsBrFus) : HasOnlyTopLoops (n := 2)
    ((B.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))) (P.one (unitOne S)) :=
  hasOnlyTopLoops_succ (n := 1) (isComplete_oneHom P (unitObj S) (unitObj S)) (fun f hf => by
    obtain ⟨f, rfl⟩ := exists_twoClass_eq P f
    exact twoClass_eq_id P hS hf) (P.two_regular (unitOne S)) (hasOnlyTopLoops_unitTwo P)

/-- The loops at the unit, if every invertible 1-endomorphism of it is the identity. -/
theorem hasOnlyTopLoops_unitObj (hS : S.IsBrFus)
    (h : ∀ C : S.One (unitObj S) (unitObj S), IsIso (hoCat.homMk (P.one C)) →
      hoCat.homMk (P.one C) = 𝟙 (hoCat.mk (P.obj (unitObj S)))) :
    HasOnlyTopLoops (n := 3) (B.obj (1 : ℕ)) (P.obj (unitObj S)) :=
  hasOnlyTopLoops_succ (n := 2) P.complete (fun f hf => by
    obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq P.complete.1.isSegalSpace_zeroSlice f
    obtain ⟨C, hC⟩ := P.one_essSurj x
    rw [← hoCat.homMk_eq_of_isEquivalentObj hC] at hf ⊢
    exact h C hf) (P.one_regular _) (hasOnlyTopLoops_unitOne P hS)

end FurtherProofs.WittPowers
