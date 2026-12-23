/-
Surfaces cross transverse spheres along links.
-/
import Canon.Lemmas.Lasagna.Cutting.Outside
import Canon.Models.FurtherNotions.BareSkein

/-!
# Transverse spheres are crossed along links

A framed oriented surface in `ℝ⁴` whose boundary misses the sphere of a ball, which is transverse to
this sphere and whose framing is tangent to it there crosses the sphere along a link: without the
open ball it is a surface again, with the points on the sphere in its boundary.

## Main result

* `Lasagna.Surface.exists_crosses_of_transverse`: the link.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A surface that is transverse to the sphere of a ball at a point is cut there by the complement
of the open ball. -/
private theorem Surface.isCutAt_of_transverse {S : Surface (𝓡 4) E4}
    {b : Ball (Manifold.Orientation.euclidean 4)} {p : S3} (hbd : b.sphereMap p ∉ S.boundary)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames)
    (hqp : q.1.proj = b.sphereMap p) (hqn : q.1 ∉ range (tangentMap (𝓡 3) (𝓡 4) b.sphereMap)) :
    S.IsCutAt (b.toFun '' Metric.ball 0 1)ᶜ (b.sphereMap p) := by
  obtain ⟨U, V, f, hU, hcU, hV, hVU, hf, -, hfb, -, -, -, -, hTb⟩ := b.exists_inverse
  have hpU : (p : E4) ∈ U := hcU (sphere_subset_closedBall p.2)
  have hpV : b.sphereMap p ∈ V := hVU ▸ mem_image_of_mem _ hpU
  have hfp : f (b.sphereMap p) = p := hfb _ hpU
  refine ⟨hbd, fun y => ‖f y‖ ^ 2 - 1, V, hV.mem_nhds hpV,
    ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hf).sub contMDiffOn_const, ?_, fun y hy => ?_,
    q, hq, hqp, Or.inl fun h0 => hqn ?_⟩
  · beta_reduce
    rw [hfp, norm_eq_of_mem_sphere]
    norm_num
  · obtain ⟨u, hu, rfl⟩ := hVU ▸ hy.2
    beta_reduce
    rw [hfb u hu, mem_compl_iff]
    constructor
    · intro h
      have h1 : 1 ≤ ‖u‖ := not_lt.1 fun hlt => h ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
      nlinarith
    · rintro h ⟨u', hu', e⟩
      have e1 : u' = u := by
        rw [← hfb u hu, ← e, hfb u' (hcU (ball_subset_closedBall hu'))]
      have h1 := mem_ball_zero_iff.1 hu'
      rw [e1] at h1
      nlinarith [norm_nonneg u]
  · have hT := hTb q.1 (hqp ▸ hpV)
    obtain ⟨⟨x, v⟩, q'⟩ := q
    change x = b.sphereMap p at hqp
    subst hqp
    have hfd : MDifferentiableAt (𝓡 4) (𝓡 4) f (b.sphereMap p) :=
      (hf.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt (by simp)
    let a : E4 := mfderiv (𝓡 4) (𝓡 4) f (b.sphereMap p) v
    have ha : inner ℝ a (p : E4) = 0 := by
      have h1 : HasFDerivAt (fun y => ‖f y‖ ^ 2 - 1) _ (b.sphereMap p) :=
        (hfd.differentiableAt.hasFDerivAt.norm_sq).sub_const 1
      change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ‖f y‖ ^ 2 - 1) (b.sphereMap p) v = 0 at h0
      rw [mfderiv_eq_fderiv, h1.fderiv] at h0
      have h2 : (2 : ℕ) • inner ℝ (f (b.sphereMap p)) a = 0 := by
        rwa [show a = fderiv ℝ f (b.sphereMap p) v from
          congrArg (fun A : E4 →L[ℝ] E4 => A v) mfderiv_eq_fderiv]
      rw [hfp, smul_eq_zero, real_inner_comm] at h2
      exact h2.resolve_left two_ne_zero
    obtain ⟨w, hw⟩ := FurtherNotions.LasagnaBalls.mem_range_mfderiv_sphereMap b p ha
    have h : ∀ u : E4, u = p →
        (⟨b.toFun p, mfderiv (𝓡 4) (𝓡 4) b.toFun p a⟩ : TangentBundle (𝓡 4) E4) =
          ⟨b.toFun u, mfderiv (𝓡 4) (𝓡 4) b.toFun u a⟩ := by
      rintro _ rfl
      rfl
    have e : tangentMap (𝓡 3) (𝓡 4) b.sphereMap ⟨p, w⟩ =
        (⟨b.toFun p, mfderiv (𝓡 4) (𝓡 4) b.toFun p a⟩ : TangentBundle (𝓡 4) E4) :=
      Bundle.TotalSpace.ext rfl (heq_of_eq hw)
    exact ⟨⟨p, w⟩, e.trans ((h _ hfp).trans hT)⟩

/-- **Transverse spheres are crossed along links.**  If the boundary of a surface misses the sphere
of a ball, the surface is transverse to the sphere and its framing is tangent to the sphere, then
the surface crosses the sphere along a link. -/
theorem Surface.exists_crosses_of_transverse (S : Surface (𝓡 4) E4)
    (b : Ball (Manifold.Orientation.euclidean 4))
    (hbd : Disjoint S.boundary (range b.sphereMap))
    (ht : ∀ x ∈ S.carrier ∩ range b.sphereMap, ∃ f ∈ S.frames, f.1.proj = x ∧
      f.1 ∉ range (tangentMap (𝓡 3) (𝓡 4) b.sphereMap))
    (hn : ∀ v ∈ S.normal, v.proj ∈ range b.sphereMap →
      v ∈ range (tangentMap (𝓡 3) (𝓡 4) b.sphereMap)) :
    ∃ K : SphereLink, S.Crosses b K := by
  set O := b.toFun '' Metric.ball 0 1
  have hO : IsOpen O := b.isOpen_image_ball
  have hOb : O ⊆ b.image := image_mono ball_subset_closedBall
  have hsph : ∀ x ∈ b.image, x ∉ O → x ∈ range b.sphereMap := by
    rintro _ ⟨p, hp, rfl⟩ h
    exact ⟨⟨p, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hp).eq_of_not_lt fun hlt =>
      h ⟨p, mem_ball_zero_iff.2 hlt, rfl⟩)⟩, rfl⟩
  have hcut : ∀ x ∈ S.carrier ∩ range b.sphereMap, S.IsCutAt Oᶜ x := by
    rintro _ ⟨hx, p, rfl⟩
    obtain ⟨q, hq, hqp, hqn⟩ := ht _ ⟨hx, mem_range_self p⟩
    exact isCutAt_of_transverse (fun h => disjoint_left.1 hbd h (mem_range_self p)) hq hqp hqn
  have hlies : ∀ x ∉ b.image, S.LiesInAt Oᶜ x := fun x hx =>
    ⟨_, b.isCompact_image.isClosed.isOpen_compl.mem_nhds hx, fun y hy h => hy.2 (hOb h)⟩
  have hcl : IsClosed S.boundary := by
    obtain ⟨X, _, _, _, _, _, _, j, _, hj, _, _, _, _, _, _, hbdy, _⟩ := S.exists_parametrization'
    rw [hbdy]
    exact (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact.image hj.continuous).isClosed
  -- the part outside the open ball
  obtain ⟨S', hc, hb, hf, hn'⟩ := S.exists_cut hO.isClosed_compl fun x hx => by
    by_cases hxb : x ∈ b.image
    · exact Or.inr (hcut x ⟨hx.1, hsph x hxb hx.2⟩)
    · exact Or.inl (hlies x hxb)
  have hin : S'.carrier ∩ b.image ⊆ S.carrier ∩ range b.sphereMap := fun x hx => by
    rw [hc] at hx
    exact ⟨hx.1.1, hsph x hx.2 hx.1.2⟩
  obtain ⟨K, hK⟩ := FurtherNotions.LasagnaBalls.exists_crosses b S' (C := S.boundary ∩ Oᶜ)
    (hcl.inter hO.isClosed_compl)
    (disjoint_left.2 fun x hx hxb => disjoint_left.1 hbd hx.1 (hsph x hxb hx.2))
    (by
      rw [hb]
      refine union_subset_union_right _ fun x hx => ?_
      by_contra hxb
      exact hx.2 (hlies x hxb))
    (fun x hx => by
      rw [hb]
      exact Or.inr ⟨hc ▸ hx.1, (hcut x (hin hx)).not_liesInAt⟩)
    (fun x hx => (hin hx).2)
    (fun x hx => by
      obtain ⟨f, hfS, hfx, hfn⟩ := ht x (hin hx)
      rw [hf]
      exact ⟨f, ⟨hfS, hfx ▸ (hc ▸ hx.1 : x ∈ S.carrier ∩ Oᶜ).2⟩, hfx, hfn⟩)
    fun v hv hvb => by
      rw [hn'] at hv
      exact hn v hv.1 (hsph _ hvb hv.2)
  refine ⟨K, ?_, fun v hv => ?_, ?_⟩
  · rw [← hK.1, hc]
    refine Subset.antisymm ?_ (inter_subset_inter_left _ inter_subset_left)
    rintro _ ⟨hx, p, rfl⟩
    exact ⟨⟨hx, b.sphereMap_notMem_image_ball p⟩, mem_range_self p⟩
  · obtain ⟨a, ha, h⟩ := hK.2.1 v hv
    rw [hf] at h
    exact ⟨a, ha, h.1⟩
  · refine hK.2.2.trans ?_
    rw [hn']
    exact fun v hv => hv.1

end Lasagna

end
