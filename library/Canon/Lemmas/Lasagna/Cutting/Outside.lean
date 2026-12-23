/-
The part of a surface outside a ball whose sphere it crosses.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball

/-!
# The part of a surface outside a crossed ball

If a surface crosses the sphere of a ball along a link and has no boundary on that sphere, then
taking away the open ball leaves a surface that crosses the sphere along the same link and every
sphere off the open ball along the links it had.

## Main results

* `Lasagna.Surface.exists_cut_outside`: the surface outside a crossed ball.
* `Lasagna.Surface.Crosses.of_cut`: crossings off the open ball are kept.
* `Lasagna.Surface.isUnionAlong_of_cut`: a surface is the union of its parts outside and inside.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- Crossings of spheres in a closed set are kept when the surface is cut to it. -/
theorem Surface.Crosses.of_cut {S S' : Surface I W} {c : Set W} {φ : Ball o} {L : SphereLink}
    (h : S.Crosses φ L) (hc : S'.carrier = S.carrier ∩ c)
    (hf : S'.frames = {q | q ∈ S.frames ∧ q.1.proj ∈ c})
    (hn : S'.normal = {v | v ∈ S.normal ∧ v.proj ∈ c}) (hφ : range φ.sphereMap ⊆ c) :
    S'.Crosses φ L := by
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [hc, inter_assoc, inter_eq_self_of_subset_right hφ]
    exact h.1
  · obtain ⟨a, ha, hfr⟩ := h.2.1 v hv
    exact ⟨a, ha, hf ▸ ⟨hfr, hφ (mem_range_self v.proj)⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hn ▸ ⟨h.2.2 (mem_image_of_mem _ hv), hφ (mem_range_self v.proj)⟩

/-- **A surface is the union of its parts.**  If `S₂` is the part of `S` off an open ball and `S₁`
is carried by the ball to the part in the closed ball, then `S` is their union along the ball. -/
theorem Surface.isUnionAlong_of_cut (b : Ball o) {S S₂ : Surface I W}
    {S₁ : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hc : S₂.carrier = S.carrier \ b.toFun '' Metric.ball 0 1)
    (hf : S₂.frames = {q | q ∈ S.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1})
    (hn : S₂.normal = {v | v ∈ S.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1})
    (hc₁ : b.toFun '' S₁.carrier = S.carrier ∩ b.image)
    (hf₁ : Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) '' S₁.frames =
      {q | q ∈ S.frames ∧ q.1.proj ∈ b.image})
    (hn₁ : tangentMap (𝓡 4) I b.toFun '' S₁.normal = {v | v ∈ S.normal ∧ v.proj ∈ b.image}) :
    Surface.IsUnionAlong b S₂ S₁ S := by
  have h : ∀ x : W, x ∉ b.toFun '' Metric.ball 0 1 ∨ x ∈ b.image := fun x =>
    (em _).symm.imp_right fun h => image_mono ball_subset_closedBall h
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, hc₁, Set.sdiff_eq, ← inter_union_distrib_left]
    exact (inter_eq_self_of_subset_left fun x _ => h x).symm
  · rw [hf, hf₁]
    ext q
    exact ⟨fun hq => (h q.1.proj).imp (And.intro hq) (And.intro hq),
      fun hq => hq.elim And.left And.left⟩
  · rw [hn, hn₁]
    ext v
    exact ⟨fun hv => (h v.proj).imp (And.intro hv) (And.intro hv),
      fun hv => hv.elim And.left And.left⟩

variable [FiniteDimensional ℝ E]

/-- **The surface outside a crossed ball.**  If a surface crosses the sphere of a ball along a link
and has no boundary on that sphere, then without the open ball it is again a surface, with the
link as new boundary, and it meets the closed ball in the link only. -/
theorem Surface.exists_cut_outside (S : Surface I W) (b : Ball o) (K : SphereLink)
    (hb : S.boundary ∩ b.image ⊆ b.toFun '' Metric.ball 0 1) (hK : S.Crosses b K) :
    ∃ S' : Surface I W, S'.carrier = S.carrier \ b.toFun '' Metric.ball 0 1 ∧
      S'.boundary = S.boundary \ b.image ∪ b.sphereMap '' K.carrier ∧
      S'.frames = {q | q ∈ S.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1} ∧
      S'.normal = {v | v ∈ S.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1} ∧
      S'.carrier ∩ b.image = b.sphereMap '' K.carrier ∧ S'.Crosses b K := by
  have hcut := S.mem_or_isCutAt_of_crosses b K hb hK
  set B := b.toFun '' Metric.ball 0 1 with hB
  have hBb : B ⊆ b.image := image_mono ball_subset_closedBall
  have hsphB := b.sphereMap_notMem_image_ball
  have hlies : ∀ x ∈ S.carrier, x ∉ b.image → S.LiesInAt Bᶜ x := fun x _ hxb =>
    ⟨_, b.isCompact_image.isClosed.isOpen_compl.mem_nhds hxb, fun y hy h => hy.2 (hBb h)⟩
  have hc : ∀ x ∈ S.carrier ∩ Bᶜ, S.LiesInAt Bᶜ x ∨ S.IsCutAt Bᶜ x := fun x hx => by
    by_cases hxb : x ∈ b.image
    · exact Or.inr ((hcut x ⟨hx.1, hxb⟩).resolve_left hx.2).2.2
    · exact Or.inl (hlies x hx.1 hxb)
  have hsK : ∀ p ∈ K.carrier, b.sphereMap p ∈ S.carrier ∩ Bᶜ ∧ b.sphereMap p ∈ b.image :=
    fun p hp => ⟨⟨((hK.1.symm ▸ mem_image_of_mem _ hp :
      b.sphereMap p ∈ S.carrier ∩ range b.sphereMap)).1, hsphB p⟩,
      mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
  obtain ⟨S', hSc, hSb, hSf, hSn⟩ := S.exists_cut b.isOpen_image_ball.isClosed_compl hc
  refine ⟨S', hSc.trans (Set.sdiff_eq _ _).symm, ?_, hSf, hSn, ?_,
    hK.of_cut hSc hSf hSn (range_subset_iff.2 hsphB)⟩
  · rw [hSb]
    ext x
    constructor
    · rintro (⟨hx, hxB⟩ | ⟨hx, hl⟩)
      · exact Or.inl ⟨hx, fun hxb => hxB (hb ⟨hx, hxb⟩)⟩
      · exact Or.inr ((hcut x ⟨hx.1, of_not_not fun hxb => hl (hlies x hx.1 hxb)⟩).resolve_left
          hx.2).1
    · rintro (⟨hx, hxb⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨hx, fun h => hxb (hBb h)⟩
      · exact Or.inr ⟨(hsK p hp).1,
          ((hcut _ ⟨(hsK p hp).1.1, (hsK p hp).2⟩).resolve_left (hsphB p)).2.2.not_liesInAt⟩
  · rw [hSc]
    refine Subset.antisymm (fun x hx => ((hcut x ⟨hx.1.1, hx.2⟩).resolve_left hx.1.2).1) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hsK p hp

end Lasagna

end
