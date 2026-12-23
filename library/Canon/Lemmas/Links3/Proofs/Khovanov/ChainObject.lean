/-
The objects and the shift of the complex of a tangle diagram, in two versions.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.MatrixComplex
import Canon.Published3.Khovanov.ChainObject
import Canon.Published3.Khovanov.InternalShift

/-!
# The objects and the shift of the complex of a tangle diagram

The resolutions of a tangle diagram with `k` crossings resolved by `1` give a graded bimodule.  In
some proofs this is the biproduct `KhovanovArc.layer D e k`, in which all degrees are raised by `e`;
officially it is the direct sum `Published3.Khovanov.chainObject D k`, without this shift.

## Main results

* `exists_iso_layer`: the two are isomorphic after the shift by `e`, compatibly with the summands.
* `internalShift_eq`: the shifts for an oriented diagram are the same number.
-/

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovArc

namespace Published3.Links.ChainObject

variable {m n : ℕ} (D : PD (2 * n) (2 * m))

/-- **The direct sum of the resolutions with `k` crossings resolved by `1` is the same**, with the
same summands, when its degrees are raised by `e`. -/
theorem exists_iso_layer (e k : ℤ) :
    ∃ φ : (Khovanov.chainObject D k).shift e ≅ layer D e k,
      ∀ (L : {L : Finset D.Crossing // (L.card : ℤ) = k})
        (v : Generator D (resolutionAt D L.1) → ℤ),
        φ.hom.1 (DirectSum.of _ L v) =
          (biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = k} =>
            (tangleCube D e).obj L.1) L).1 v := by
  let G := fun L : {L : Finset D.Crossing // (L.card : ℤ) = k} => (tangleCube D e).obj L.1
  have h (z : ℤ) (L : {L : Finset D.Crossing // (L.card : ℤ) = k}) :
      (resolutionBimodule D (resolutionAt D L.1)).deg (z - e - -k) = (G L).deg z :=
    congrArg _ (by rw [L.2]; ring)
  let ψ : (Khovanov.chainObject D k).shift e ≅ GradedBimodule.sum G :=
    { hom := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun z x hx L => (h z L).le (hx L)⟩
      inv := ⟨.id _, fun _ _ => rfl, fun _ _ => rfl, fun z x hx L => (h z L).ge (hx L)⟩ }
  refine ⟨ψ ≪≫ (GradedBimodule.sumIsColimit G).coconePointUniqueUpToIso (biproduct.isColimit G),
    fun L v => ?_⟩
  exact congrArg (fun f => f.1 v) ((GradedBimodule.sumIsColimit G).comp_coconePointUniqueUpToIso_hom
    (biproduct.isColimit G) ⟨L⟩)

/-- **The internal shifts are equal.** -/
theorem internalShift_eq (o : D.Orientation) : Khovanov.internalShift D o = shiftDegree o :=
  rfl

end Published3.Links.ChainObject
