/-
Classes of a surgery with prescribed values on the meridians.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Classes of a surgery with prescribed values on the meridians

* `Kirby.exists_isSurgeryExterior_isMeridianClassValue`: every framed link of the 3-sphere has a
  surgery, and the degrees of the components that the linking matrix kills are the values on the
  meridians of a class of it.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

namespace Kirby

/-- Every framed link of the 3-sphere has a connected result of surgery, on which all degrees `d`
with `∏ i, d i ^ l j i = 1` for every `j`, where `l` is the linking matrix, are the values of a
class on the meridians. -/
theorem exists_isSurgeryExterior_isMeridianClassValue {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡 3) M)
      (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      IsSurgeryExterior L T M o g ∧
        ∀ (x₀ : M) {G : Type*} [CommGroup G] (d : Fin n → G),
          (∀ j, ∏ i, d i ^ L.toLink.linkingMatrix L.framing j i = 1) →
            ∃ h : FundamentalGroup M x₀ →* G, ∀ i, IsMeridianClassValue h g T i (d i) := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := 0) (q := 1) (r := -1) (s := 0) fun _ => by norm_num
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hs.pathConnectedSpace
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hs
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, o, T, φ,
    hφ.isSurgeryExterior hlk, fun x₀ G _ d hd => ?_⟩
  obtain ⟨c, hc⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero
    (fun i => Additive.ofMul (d i)) fun j => by
      rw [funext hlk]
      exact (ofMul_prod _ _).symm.trans (congrArg Additive.ofMul (hd j))
  refine ⟨MonoidHom.toAdditive.symm
    (AlgebraicTopology.singularCohomologyOneEquivHom ℤ _ (Additive G) x₀ c), fun i => ?_⟩
  obtain ⟨μ, γ, hμ, hγ, hh⟩ := hφ.exists_positiveMeridian_homotopic i
  obtain ⟨u, hu⟩ := exists_representsLoop x₀ γ
  exact ⟨γ, u, hγ, hu, congrArg Additive.toMul
    ((Manifold3.evalLoop_circleLoop_eq_of_representsLoop c
      (hu.of_homotopic hh.symm)).symm.trans (hc i μ hμ))⟩

end Kirby
