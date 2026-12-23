/-
Lasagna diagrams of any 4-ball read in the unit ball.
-/
import Canon.Lemmas.Lasagna.EverySphere.Diagram
import Canon.Lemmas.Lasagna.Proofs.StandardBall
import Canon.Lemmas.Lasagna.Transport.MappedLink
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.OutwardMap
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Models.LasagnaBall.Transfer
import Canon.Models.FurtherNotions.BareSkein

/-!
# Readings of lasagna diagrams

Every lasagna diagram of a 4-ball can be read in the unit ball of `ℝ⁴`, for any identification of
the ball with it and any parametrisations of the removed balls.

## Main results

* `Lasagna.IsUnitBall.exists_sphere_diffeomorph`: the boundary of a 4-ball is read on the sphere.
* `Lasagna.Filling.exists_reparametrisation`: a filling with other parametrisations of its balls.
* `Lasagna.BallDiagram.exists_isReading`: readings exist.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function FurtherTheorems.LinksInSpheres FurtherNotions.LasagnaBalls

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The boundary sphere.**  If `i` places an oriented 3-manifold as the boundary of a 4-ball, then
each identification of the ball with the unit ball restricts to an orientation-preserving
diffeomorphism of the 3-manifold with `S³`. -/
theorem IsUnitBall.exists_sphere_diffeomorph {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → E4} (hj : IsUnitBall o j) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {i : M → W} (hi : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i)
    (hb : oM.IsBoundary i o) :
    ∃ g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, oM.Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ x, j (i x) = g x := by
  obtain ⟨e, he, hej⟩ := isUnitBall_iff_exists_diffeomorph.1 hj
  have hs := Manifold.ClosedBall.isBoundary_sphereInclusion 3
  have hed : MDifferentiable (𝓡∂ 4) (𝓡∂ 4) e := e.mdifferentiable (by simp)
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_of_range_eq (ι := e ∘ i)
    (ι' := Manifold.ClosedBall.sphereInclusion 3) (e.contMDiff.comp hi)
    (Manifold.ClosedBall.contMDiff_sphereInclusion 3)
    (e.toHomeomorph.isEmbedding.comp hb.2.1) hs.2.1 (fun x => by
      rw [mfderiv_comp x (hed _) (hi.mdifferentiableAt (by simp))]
      exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hb.2.2.2.1 x))
    hs.2.2.2.1 (by
      rw [range_comp, hb.2.2.1, hs.2.2.1, Manifold.ClosedBall.boundary_eq]
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        show ‖(e x).val‖ = 1
        rw [hej]
        exact (hj.isBoundaryPoint_iff x).1 hx
      · intro hp
        refine ⟨e.symm p, (hj.isBoundaryPoint_iff _).2 ?_, e.apply_symm_apply p⟩
        rw [← hej, e.apply_symm_apply]
        exact hp)
  refine ⟨g, Manifold.Orientation.IsBoundary.preserves_of_comp hb hs hed he
    (g.mdifferentiable (by simp)) (funext fun x => (hg x).symm), fun x => ?_⟩
  rw [← hej, ← comp_apply (f := e), ← hg]
  rfl

section Reparametrisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink}

/-- **Other parametrisations.**  The balls of a filling may be parametrised in any other way; the
input links change with the parametrisations. -/
theorem Filling.exists_reparametrisation (F : Filling o bd L) (b : ι → Ball o)
    (hb : ∀ i, (b i).image = (F.ball i).image) :
    ∃ (L' : ι → SphereLink) (F' : Filling o bd L'), F'.ball = b ∧ F'.surface = F.surface ∧
      ∀ i, ∃ h : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h ∧
        (L i).IsMappedTo h (L' i) ∧ ∀ p, (b i).sphereMap (h p) = (F.ball i).sphereMap p := by
  choose h hho hhb using fun i => exists_diffeomorph (F.ball i) (b i) (hb i)
  have hr : ∀ i, range (tangentMap (𝓡 3) I (b i).sphereMap) =
      range (tangentMap (𝓡 3) I (F.ball i).sphereMap) := fun i => by
    have e : tangentMap (𝓡 3) I (F.ball i).sphereMap =
        tangentMap (𝓡 3) I (b i).sphereMap ∘ tangentMap (𝓡 3) (𝓡 3) (h i) := funext fun v => by
      rw [comp_apply, ← tangentMap_comp_at v ((b i).mdifferentiableAt_sphereMap _)
        ((h i).mdifferentiable (by simp) _)]
      exact congrArg (fun k => tangentMap (𝓡 3) I k v) (funext (hhb i)).symm
    have hs : Surjective (tangentMap (𝓡 3) (𝓡 3) (h i)) :=
      fun v => ⟨_, tangentMap_symm_tangentMap (h i).symm v⟩
    rw [e, hs.range_comp]
  have hF : IsBareSkein F.ball F.surface bd := isBareSkein_iff.2 ⟨L, ⟨F, rfl, rfl⟩,
    fun L' ⟨F', hb', hS'⟩ => funext fun i => FurtherNotions.CrossingLink.eq_of_crosses
      (hS' ▸ hb' ▸ F'.crosses' i) (F.crosses' i)⟩
  obtain ⟨L', ⟨F', rfl, hS⟩, -⟩ := isBareSkein_iff.1 (⟨by simpa only [hb] using hF.disjoint,
    by simpa only [hb] using hF.disjoint_interior, by simpa only [hb] using hF.inter_eq_boundary,
    hF.inter_boundary, hF.crosses_boundary, hF.framing_boundary,
    by simpa only [hb, hr] using hF.transverse, by simpa only [hb, hr] using hF.framing_tangent⟩ :
      IsBareSkein b F.surface bd)
  exact ⟨L', F', rfl, hS, fun i => ⟨h i, hho i,
    isMappedTo (F.crosses' i) (hS ▸ F'.crosses' i) (hb i) (hhb i), hhb i⟩⟩

end Reparametrisation

namespace BallDiagram

variable {ι : Type} [Finite ι] {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere}

/-- The removed balls of a diagram have positive parametrisations. -/
theorem exists_ball (D : BallDiagram B X Y) :
    ∃ b : ι → Ball B.orientation, ∀ i, (b i).image = D.removed i :=
  let ⟨_, _, F, _, _, h⟩ := D.exists_filling'
  ⟨F.ball, fun i => (h i).1⟩

/-- **Readings exist.**  A diagram can be read in the unit ball of `ℝ⁴` by any identification of its
ball with it and with any parametrisations of the removed balls. -/
theorem exists_isReading (D : BallDiagram B X Y) {j : B.carrier → E4}
    (hj : IsUnitBall B.orientation j) {b : ι → Ball B.orientation}
    (hb : ∀ i, (b i).image = D.removed i) :
    ∃ (g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (L : ι → SphereLink) (T : SphereLink)
      (D₀ : Diagram L T), D.IsReading j g g₀ D₀ ∧
      ∀ i, ∀ p ∈ closedBall (0 : E4) 1, (D₀.ball i).toFun p = j ((b i).toFun p) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨bd, L, F, hFS, hY, hF⟩ := D.exists_filling'
  choose hFi g hg hgX hgi using hF
  obtain ⟨L', F', rfl, hS, h⟩ := F.exists_reparametrisation b fun i => (hb i).trans (hFi i).symm
  choose h hh hhL hhb using h
  obtain ⟨g₀, hg₀, hjg₀⟩ := hj.exists_sphere_diffeomorph D.isBoundary'.1 D.isBoundary'.2
  obtain ⟨T, hT⟩ := Y.link.exists_isMappedTo g₀
  obtain ⟨K, hK⟩ := T.exists_isMappedTo_of_injOn (f := ((↑) : S3 → E4)) isOpen_univ
    (subset_univ _) contMDiff_coe_sphere.contMDiffOn Subtype.val_injective.injOn
    fun x _ => injective_mvfderiv_subtypeVal_sphere x
  have hbd : bd.IsMappedTo j K := by
    rw [← hY.comp_iff (D.isBoundary'.1.mdifferentiable (by simp))
      fun x => hj.contMDiff.mdifferentiableAt (by simp),
      show j ∘ D.outer = ((↑) : S3 → E4) ∘ g₀ from funext hjg₀,
      hT.comp_iff (g₀.mdifferentiable (by simp))
        fun x => (contMDiff_coe_sphere (m := ∞) (g₀ x)).mdifferentiableAt (by simp)]
    exact hK
  obtain ⟨D₀, hb₀, hc, hf, hn⟩ := hj.exists_diagram hbd hK F'
  refine ⟨fun i => (g i).trans (h i), g₀, L', T, D₀, ⟨hj, fun i => ⟨?_, ?_, fun x => ?_⟩,
    ⟨hg₀, hT, hjg₀⟩, fun i => ?_, ?_⟩, hb₀⟩
  · exact (hg i).diffeomorph_trans (hh i)
  · exact (hgX i).diffeomorph_trans (hhL i)
  · rw [hgi, ← hhb]
    exact (hb₀ i _ (sphere_subset_closedBall (h i (g i x)).2)).symm
  · rw [← hb, Ball.image, Ball.image, image_image]
    exact (image_congr fun p hp => hb₀ i p hp).symm
  · rw [← hFS, ← hS]
    exact ⟨hc, hf, hn⟩

end BallDiagram

end Lasagna

end
