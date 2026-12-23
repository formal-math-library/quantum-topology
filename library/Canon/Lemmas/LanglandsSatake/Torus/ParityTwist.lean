import Canon.Lemmas.CategoryTheory.GradedTwist.Comparison
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.Torus.Stalks

/-!
# The Satake category of a torus with a twisted associativity isomorphism

Three parities of the rational points of the affine Grassmannian of a torus give a 3-cocycle of
signs.  With the associativity isomorphism twisted by it the families of stalks form another
monoidal category, and for a torus of rank three taking stalks is no longer monoidal for the tensor
product of graded spaces.

## Main statements

* `LanglandsSatake.Torus.ParityTwist.isMulCocycle₃OnProd_paritySign`: the signs form a cocycle.
* `LanglandsSatake.Torus.ParityTwist.exists_parities`: independent parities exist in rank three.
* `LanglandsSatake.Torus.ParityTwist.isEmpty_stalks_monoidal`: if taking stalks is monoidal to the
  twisted tensor product of graded spaces, it is not monoidal to the plain one.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 2000

universe u

open CategoryTheory MonoidalCategory LanglandsStatement
open scoped Classical

namespace LanglandsSatake.Torus.ParityTwist

section Sign

variable {k G : Type*} [Field k] [CommGroup G]

/-- The sign of three parities on a triple: `-1` if the first is odd on the first entry, the second
on the second and the third on the third, and `1` otherwise. -/
def paritySign (k : Type*) [Field k] (χ : Fin 3 → Additive G →+ ZMod 2) (p : G × G × G) : kˣ :=
  if χ 0 (.ofMul p.1) * χ 1 (.ofMul p.2.1) * χ 2 (.ofMul p.2.2) = 0 then 1 else -1

/-- The signs of three parities form a 3-cocycle. -/
theorem isMulCocycle₃OnProd_paritySign (χ : Fin 3 → Additive G →+ ZMod 2) :
    groupCohomology.IsMulCocycle₃OnProd (paritySign k χ) := by
  have h0 : ∀ x y : ZMod 2, x + y = 0 ↔ (x = 0 ↔ y = 0) := by decide
  have h : ∀ x y : ZMod 2, (if x + y = 0 then 1 else -1 : kˣ) =
      (if x = 0 then 1 else -1) * if y = 0 then 1 else -1 := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [h0, hx, hy]
  intro a b c d
  simp only [paritySign, ofMul_mul, map_add, ← h]
  congr 2
  ring

/-- The alternating product of the signs over the permutations of three points dual to the parities
is not one. -/
theorem paritySign_ne (hk : (2 : k) ≠ 0) {χ : Fin 3 → Additive G →+ ZMod 2}
    {a : Fin 3 → Additive G} (h : ∀ i j, χ i (a j) = if i = j then 1 else 0) :
    paritySign k χ ((a 0).toMul, (a 1).toMul, (a 2).toMul) *
        paritySign k χ ((a 1).toMul, (a 2).toMul, (a 0).toMul) *
        paritySign k χ ((a 2).toMul, (a 0).toMul, (a 1).toMul) ≠
      paritySign k χ ((a 1).toMul, (a 0).toMul, (a 2).toMul) *
        paritySign k χ ((a 0).toMul, (a 2).toMul, (a 1).toMul) *
        paritySign k χ ((a 2).toMul, (a 1).toMul, (a 0).toMul) := by
  simp only [paritySign, ofMul_toMul, h]
  intro e
  apply hk
  have := congrArg Units.val e
  simp at this
  linear_combination -this

end Sign

/-- For the torus with character lattice `ℤ³` there are three parities of the rational points with
dual points. -/
theorem exists_parities (k : Type) [Field k] :
    ∃ (χ : Fin 3 → TorusGrassmannianPoints k (Fin 3 → ℤ) →+ ZMod 2)
      (a : Fin 3 → TorusGrassmannianPoints k (Fin 3 → ℤ)),
      ∀ i j, χ i (a j) = if i = j then 1 else 0 := by
  let e := cocharacterEquiv k (Fin 3 → ℤ)
  refine ⟨fun i => ((Int.castAddHom (ZMod 2)).comp
    (AddMonoidHom.eval (Pi.single i (1 : ℤ)))).comp e.symm.toAddMonoidHom,
    fun j => e (Pi.evalAddMonoidHom (fun _ => ℤ) j), fun i j => ?_⟩
  change ((e.symm (e (Pi.evalAddMonoidHom (fun _ => ℤ) j)) (Pi.single i 1) : ℤ) : ZMod 2) = _
  rw [e.symm_apply_apply, Pi.evalAddMonoidHom_apply, Pi.single_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm, Int.cast_one]
  · rw [if_neg h, if_neg (Ne.symm h), Int.cast_zero]

/-- The families of stalks among the graded spaces on which the signs of three parities twist the
associativity isomorphism. -/
def twistedFamily {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (χ : Fin 3 → TorusGrassmannianPoints k M →+ ZMod 2) :
    ObjectProperty (TwistedGradedObject k (paritySign k χ)) :=
  IsTorusSatakeFamily (k := k) (M := M)

/-- The families of stalks are closed under the twisted tensor product. -/
theorem isMonoidal_twistedFamily {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (χ : Fin 3 → TorusGrassmannianPoints k M →+ ZMod 2) :
    letI := TwistedMonoidGradedVect k (paritySign k χ) (isMulCocycle₃OnProd_paritySign χ)
    (twistedFamily χ).IsMonoidal :=
  letI := TwistedMonoidGradedVect k (paritySign k χ) (isMulCocycle₃OnProd_paritySign χ)
  { prop_unit := isTorusSatakeFamily_tensorUnit
    prop_tensor := fun _ _ hA hB => IsTorusSatakeFamily.tensor hA hB }

/-- **Let taking stalks be monoidal from some tensor product on the Satake category of a torus to
the tensor product of graded spaces twisted by the signs of three parities that have dual points.
Then it is not monoidal to the plain tensor product of graded spaces.** -/
theorem isEmpty_stalks_monoidal {k : Type} [Field k] (hk : (2 : k) ≠ 0) {M : Type}
    [AddCommGroup M] [MonoidalCategory (TorusSatakeCat k M)]
    {χ : Fin 3 → TorusGrassmannianPoints k M →+ ZMod 2}
    {a : Fin 3 → TorusGrassmannianPoints k M} (h : ∀ i j, χ i (a j) = if i = j then 1 else 0)
    (hF : letI := TwistedMonoidGradedVect k (paritySign k χ) (isMulCocycle₃OnProd_paritySign χ)
      (GradedTwist.twistedFunctor (paritySign k χ)
        (TorusSatakeCat.stalks (k := k) (M := M))).Monoidal) :
    IsEmpty (TorusSatakeCat.stalks (k := k) (M := M)).Monoidal := by
  refine ⟨fun hS => paritySign_ne hk h ?_⟩
  have hδ : ∀ i, GradedTwist.IsLineAt ((TorusSatakeCat.stalks (k := k) (M := M)).obj
      (TorusSatakeCat.delta (a i))) (a i) := fun i =>
    (GradedTwist.isLineAt_single (a i)).of_iso (TorusSatakeCat.stalksDeltaIso (a i)).symm
  exact GradedTwist.eq_of_monoidal (isMulCocycle₃OnProd_paritySign χ) hF (hδ 0) (hδ 1) (hδ 2)

/-- **Let the tensor product of the Satake category of a torus be that of the families of stalks,
twisted by the signs of three parities that have dual points.  Then taking stalks is not monoidal to
the plain tensor product of graded spaces.** -/
theorem isEmpty_stalks_monoidal_transport {k : Type} [Field k] (hk : (2 : k) ≠ 0) {M : Type}
    [AddCommGroup M] {χ : Fin 3 → TorusGrassmannianPoints k M →+ ZMod 2}
    {a : Fin 3 → TorusGrassmannianPoints k M} (h : ∀ i j, χ i (a j) = if i = j then 1 else 0) :
    letI := TwistedMonoidGradedVect k (paritySign k χ) (isMulCocycle₃OnProd_paritySign χ)
    letI := isMonoidal_twistedFamily χ
    letI : MonoidalCategory (TorusSatakeCat k M) :=
      Monoidal.transport (C := (twistedFamily χ).FullSubcategory) (familyEquivalence k M)
    IsEmpty (TorusSatakeCat.stalks (k := k) (M := M)).Monoidal := by
  let := TwistedMonoidGradedVect k (paritySign k χ) (isMulCocycle₃OnProd_paritySign χ)
  have := isMonoidal_twistedFamily χ
  let e : (twistedFamily χ).FullSubcategory ≌ TorusSatakeCat k M := familyEquivalence k M
  let : MonoidalCategory (TorusSatakeCat k M) := Monoidal.transport e
  let : e.inverse.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Monoidal)
  let m : (e.inverse ⋙ (twistedFamily χ).ι).Monoidal := inferInstance
  exact isEmpty_stalks_monoidal hk h m

end LanglandsSatake.Torus.ParityTwist

end
