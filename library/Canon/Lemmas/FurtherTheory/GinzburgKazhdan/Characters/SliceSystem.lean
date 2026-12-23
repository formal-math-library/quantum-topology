/-
The weight system of the centraliser sections along a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.Character
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.DominantSystem
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.TorusKilling

/-!
# The weight system of a Kostant slice

For every coset of the root lattice the characters of the symmetric algebra of the centraliser
sections that belong to its dominant weights form a weight system.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_weightSystem_kostantSlice`: the weight system.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f) {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [Finite ι]
  [AddCommGroup Y] {P : RootDatum ι X Y} [P.IsReduced] (F : RootDecomposition φ P) (b : P.Base)

include F in
/-- The Weyl group of the root datum acts on the vectors of the weights through that of the
torus. -/
theorem exists_smul_weightVector_eq {v : X ≃ₗ[ℤ] X} (hv : v ∈ b.flip.coweightWeyl) :
    ∃ w : torusWeylGroup φ, ∀ m, w • weightVector F m = weightVector F (v m) := by
  have hadd (m m' : X) : weightVector F (m + m') = weightVector F m + weightVector F m' :=
    sub_eq_zero.1 (torusKilling_separatingLeft F _ fun y ↦ by
      rw [map_sub, map_add, torusKilling_weightVector, torusKilling_weightVector,
        torusKilling_weightVector]
      exact LinearMap.congr_fun (sub_eq_zero.2 (map_add (differentialHom ℂ X) m m')) y)
  obtain ⟨s, hs⟩ := exists_isWeightRealisation F b (torusKilling_separatingLeft F)
    torusKilling_smul_smul (v := AddMonoidHom.mk' _ hadd) (torusKilling_weightVector F)
  obtain ⟨w, hw⟩ := hs.exists_group hv
  refine ⟨w, fun m ↦ ?_⟩
  have h : w⁻¹ • weightVector F (v m) = weightVector F m :=
    eval_apply_injective ℂ (LinearMap.ext fun q ↦ LinearMap.congr_fun (hw m) q)
  rw [← h, smul_inv_smul]

/-- **The weight system of a Kostant slice**, for the dominant weights in a coset of the root
lattice. -/
theorem exists_weightSystem_kostantSlice [Fintype (torusWeylGroup φ)] (c : X) :
    ∃ S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
        (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c), ∀ i,
      S.char i = character hehf φ (weightVector F i.1) ∧
        S.denom i = ∏ᶠ a, CartanRing.linear hehf φ (characterDifferential (P.root a)) ^
          (P.coroot' a i.1).toNat := by
  let V := PointDerivation ℂ (AddMonoidAlgebra ℂ X)
  let : Algebra (SliceRing (kostantSlice hehf)) (FunctionRing ℂ V) :=
    inferInstanceAs (Algebra (SliceRing (kostantSlice hehf)) (CartanRing hehf φ))
  have : SMulCommClass (torusWeylGroup φ) (SliceRing (kostantSlice hehf)) (FunctionRing ℂ V) :=
    inferInstanceAs (SMulCommClass _ (SliceRing (kostantSlice hehf)) (CartanRing hehf φ))
  have : Algebra.IsInvariant (SliceRing (kostantSlice hehf)) (FunctionRing ℂ V)
    (torusWeylGroup φ) := CartanRing.isInvariant hehf F
  let char (m : X) : CentraliserAlgebra (kostantSlice hehf) →ₐ[SliceRing (kostantSlice hehf)]
    FunctionRing ℂ V := character hehf φ (weightVector F m)
  exact exists_weightSystem F b (torusKilling_separatingLeft F) torusKilling_smul_smul
    (torusKilling_weightVector F) char
    (fun w m m' h ↦ (conjChar_character hehf φ w _).trans (congrArg (character hehf φ) h))
    (fun a ha ↦ (exists_forall_character_eq hehf F ha).imp fun x hx m ↦ hx _) c

end FurtherTheory.GinzburgKazhdan
