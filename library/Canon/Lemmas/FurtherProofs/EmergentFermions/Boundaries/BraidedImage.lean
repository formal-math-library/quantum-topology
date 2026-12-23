/-
Half-braided objects that centralize are images when the objects below are.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.BraidingOverExists
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizedHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TensorLiftsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageOfHom

/-!
# Images of half-braided objects that centralize

Let `H` and `K` be central homomorphisms from the same braided monoidal bicategory and let an
equivalence `Φ` of their targets carry `H` to `K`. The images of `K` are dense. Then the images of
half-braided objects that centralize `H` centralize `K`. If a half-braided object that centralizes
`K` is equivalent to the image of one that centralizes `H`, then it is its image as a half-braided
object.

* `FurtherProofs.EmergentFermions.exists_braidedImage_centralizes`
* `FurtherProofs.EmergentFermions.isBraidedImage_of_equivalence`
-/

universe w₀ w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MD : MonoidalBicategory D}
  {H : CentralHomomorphism Br C} {K : CentralHomomorphism Br MD}
  {Φ : MonoidalHomomorphismData C.tensorUnit MD.tensorUnit}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp Φ.toPseudofunctor} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

variable (T : TensorOver (Descent.hom H) (Descent.hom K) Φ τ) (hH : Φ.HTA1 C MD)
  (hΦ : Φ.toPseudofunctor.IsBiequivalence) (hD : MD.IsLinear k)
  (hcov : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
  (hmor : ∀ {a b : Z} (x : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (K.map f)))
  (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) {X : HalfBraided C} (hX : Centralizes H X)
include T hH hΦ hD hcov hmor hτ hX

/-- The images of half-braided objects that centralize do so. -/
theorem exists_braidedImage_centralizes {P : D} {y : P ⟶ Φ.obj X.obj}
    (hy : Bicategory.IsEquivalence y) :
    ∃ h : TwoHalfBraiding MD P, IsBraidedImage Φ X ⟨P, h⟩ ∧ Centralizes K ⟨P, h⟩ := by
  have := hΦ.2
  have S (a : Z) : BraidingOver T a := (nonempty_braidingOver T hH hΦ hD hcov hmor hτ a).some
  choose o e using hΦ.1
  let E : Pseudofunctor.Ends Φ.toPseudofunctor (Pseudofunctor.id D) :=
    ⟨o, fun c => (e c).some.inv, fun c => ⟨_, ⟨(e c).some.counit.symm⟩, ⟨(e c).some.unit.symm⟩⟩⟩
  have hi : IsBraidedImage Φ X ⟨P, pushHalfBraiding E hy X.braiding hH⟩ :=
    ⟨y, pushSquare E hy X.braiding, hy, squaresNatural_push E hy X.braiding,
      squaresMonoidal_push E hy X.braiding⟩
  exact ⟨_, hi, hX.image S hτ (BraidingOver.cellsOver S hD hcov hτ)
    (BraidingOver.tensorOver S hD hcov hτ) hi⟩

/-- **The images of objects that centralize.** An equivalence from an object that centralizes to the
image of one that does makes it the image as a half-braided object. -/
theorem isBraidedImage_of_equivalence {Y : HalfBraided MD} (hY : Centralizes K Y)
    {y : Y.obj ⟶ Φ.obj X.obj} (hy : Bicategory.IsEquivalence y) : IsBraidedImage Φ X Y := by
  have := hΦ.2
  obtain ⟨h, hi, _, hc⟩ := exists_braidedImage_centralizes T hH hΦ hD hcov hmor hτ hX hy
  obtain ⟨_, hY⟩ := hY
  obtain ⟨f, hf, -⟩ := hY.exists_hom hD hcov hmor hc (𝟙 Y.obj)
  exact hi.of_hom f (hf ▸ .id Y.obj)

end FurtherProofs.EmergentFermions

end
