/-
Balls and crossings read through a chart.
-/
import Canon.Lemmas.Lasagna.Cutting.Surface
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Balls in a chart

A positive chart carries balls of `ℝ⁴` in its domain to balls, and where it carries the points,
positive bases and framing of a surface of `ℝ⁴` to those of a surface, it carries crossings to
crossings.

## Main results

* `Lasagna.Ball.exists_comp`: the image ball.
* `Lasagna.Surface.Crosses.comp`: the image crossing.
* `Lasagna.Ball.image_affine`: the image of an affine ball.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W}
  {q : EuclideanSpace ℝ (Fin 4) → W} {U : Set (EuclideanSpace ℝ (Fin 4))}

/-- An affine ball is the closed ball with its centre and radius. -/
theorem Ball.image_affine (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 < r) :
    (Ball.affine c r hr).image = closedBall c r := by
  have h := affinity_unitClosedBall hr.le c
  rw [← h]
  ext x
  simp [Ball.image, Ball.affine, mem_smul_set, vadd_eq_add, Set.mem_vadd_set]

/-- **A ball in a chart**: the image of a ball of `ℝ⁴` in the domain of a positive chart. -/
theorem Ball.exists_comp [T2Space W] (hU : IsOpen U) (hq : ContMDiffOn (𝓡 4) I ∞ q U)
    (hqi : InjOn q U)
    (hqo : ∀ x ∈ U, (Manifold.Orientation.euclidean 4).PreservesAt o q x)
    (hqint : ∀ x ∈ U, I.IsInteriorPoint (q x))
    (B : Ball (Manifold.Orientation.euclidean 4)) (hB : B.image ⊆ U) :
    ∃ b : Ball o, b.toFun = q ∘ B.toFun := by
  obtain ⟨V, hV, hcV, hBs, hBi, hBo, -⟩ := B.exists_open'
  refine ⟨{ toFun := q ∘ B.toFun
            exists_open' := ⟨V ∩ B.toFun ⁻¹' U,
              hBs.continuousOn.isOpen_inter_preimage hV hU,
              fun p hp => ⟨hcV hp, hB (mem_image_of_mem _ hp)⟩,
              hq.comp (hBs.mono inter_subset_left) fun p hp => hp.2,
              hqi.comp (hBi.mono inter_subset_left) fun p hp => hp.2,
              fun p hp => (hqo _ hp.2).comp (hBo p hp.1)
                ((hq.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
                ((hBs.contMDiffAt (hV.mem_nhds hp.1)).mdifferentiableAt (by simp)),
              fun p hp => hqint _ hp.2⟩ }, rfl⟩

/-- **Crossings in a chart.**  If the chart carries the points of `T` on the sphere of a ball to
points of `S` and no others of the sphere, and the positive bases and framing vectors of `T`
there to those of `S`, then `S` crosses the image of the ball along the same link. -/
theorem Surface.Crosses.comp [T2Space W] {T : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    {B : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink} (hT : T.Crosses B K)
    (hU : IsOpen U) (hq : ContMDiffOn (𝓡 4) I ∞ q U) (hB : B.image ⊆ U) {b : Ball o}
    (hb : b.toFun = q ∘ B.toFun) {S : Surface I W}
    (hS : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      q (B.sphereMap p) ∈ S.carrier ↔ B.sphereMap p ∈ T.carrier)
    (hfr : ∀ Q ∈ T.frames, Q.1.proj ∈ range B.sphereMap →
      Prod.map (tangentMap (𝓡 4) I q) (tangentMap (𝓡 4) I q) Q ∈ S.frames)
    (hn : ∀ v ∈ T.normal, v.proj ∈ range B.sphereMap →
      tangentMap (𝓡 4) I q v ∈ S.normal) :
    S.Crosses b K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm : b.sphereMap = q ∘ B.sphereMap := funext fun p => congrFun hb p
  have hmem : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, B.sphereMap p ∈ U := fun p =>
    hB (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hqd : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      MDifferentiableAt (𝓡 4) I q (B.sphereMap p) := fun p =>
    (hq.contMDiffAt (hU.mem_nhds (hmem p))).mdifferentiableAt (by simp)
  have htan : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMap (𝓡 3) I b.sphereMap v =
        tangentMap (𝓡 4) I q (tangentMap (𝓡 3) (𝓡 4) B.sphereMap v) := fun v => by
    rw [hsm, tangentMap_comp_at v (hqd v.proj) (B.mdifferentiableAt_sphereMap v.proj)]
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      rw [hsm] at hx ⊢
      obtain ⟨p', hp', e⟩ := hT.1.le ⟨(hS p).1 hx, mem_range_self p⟩
      exact ⟨p', hp', congrArg q e⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, mem_range_self p⟩
      rw [hsm]
      exact (hS p).2 (hT.1.ge (mem_image_of_mem _ hp)).1
  · obtain ⟨a, ha, hf⟩ := hT.2.1 v hv
    refine ⟨a, ha, ?_⟩
    have h := hfr _ hf ⟨v.proj, rfl⟩
    rw [htan, hb]
    convert h using 1
    refine Prod.ext ?_ rfl
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact mfderiv_comp_apply (v.proj : EuclideanSpace ℝ (Fin 4)) (hqd v.proj)
      (B.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) a
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan]
    exact hn _ (hT.2.2 (mem_image_of_mem _ hv)) ⟨v.proj, rfl⟩

end Lasagna

end
