/-
Links of the sphere made vertical by isotopies.
-/
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Models.FurtherTheory.FoamHomology.FramedLinks

/-!
# Links of the sphere and drawn links

The end of an isotopy of the sphere takes every framed link to a drawn link with the vertical
framing: a rotation moves the pole off the link, and the framed link of space that is left has a
blackboard diagram.

## Main result

* `FurtherTheory.TreeChart.exists_isotopyEnd_isVerticalLink`: the isotopy and the drawn link.
-/

open FoamCat Knot Lasagna Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.TreeChart

/-- **The vertical framing of a drawn link**: the image in the sphere of a framed link with the
blackboard framing is vertical. -/
theorem isVerticalLink_of_isSphereImage {n m : ℕ}
    {M : FramedLink (EuclideanSpace ℝ (Fin 3)) n} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hM : M.IsBlackboard) (e : Fin n ≃ Fin m) (he : ∀ i, M.toFun i = L (e i)) {K : SphereLink}
    (hK : IsSphereImage K M) : IsVerticalLink K L := by
  have hp (i t) (v : EuclideanSpace ℝ (Fin 3)) :
      (⟨M.toFun i t, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨L (e i) t, v⟩ :=
    Bundle.TotalSpace.ext (congrFun (he i) t) HEq.rfl
  constructor
  · simp only [hK.1, toSphere_velocity, e.surjective.exists, hp, he]
  · simp only [hK.2, e.surjective.exists, hp, hM _ _]

/-- **Every framed link of the sphere is made vertical by an isotopy**: the end of the isotopy takes
it to a drawn link. -/
theorem exists_isotopyEnd_isVerticalLink (L : SphereLink) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K : SphereLink) (X : DrawnLink),
      (∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
        (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g x) ∧
      L.IsMappedTo g K ∧ IsVerticalLink K X.link := by
  obtain ⟨g, L₁, n, C, V, hg, hL, hV, hf⟩ := exists_isotopic_isFramedBy L
  let M : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    { toLink := C
      framing := V
      contDiff_framing' := hV.contDiff
      periodic_framing' := hV.periodic
      not_tangent' := fun i t c h => hV.smul_deriv_ne i t c h.symm }
  obtain ⟨P, M', e, hiso, hb, he⟩ := FurtherTheory.FoamHomology.exists_isBlackboardDiagram M
  obtain ⟨Θ, hΘ, hmap⟩ := hiso.exists_supportedFamily
  obtain ⟨-, Ξ, -, hΞ, hΞΘ⟩ := hΘ.exists_sphereEnd
  obtain ⟨K, hK⟩ := exists_isSphereImage M'
  exact ⟨g.trans Ξ, K, P.target, (hg.trans hΞ).exists_family,
    isMappedTo_trans hL (hmap Ξ hΞΘ ⟨hf.1, hf.2⟩ hK), isVerticalLink_of_isSphereImage hb e he hK⟩

end FurtherTheory.TreeChart

end
