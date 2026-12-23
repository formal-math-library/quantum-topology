/-
The part of a filling inside a ball whose sphere it crosses.
-/
import Canon.Lemmas.Lasagna.Cutting.Surface
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The part of a filling inside a ball

If a ball holds all input balls of a filling in its interior and the surface crosses its sphere
along a link, then the part of the filling inside the ball is the image of a lasagna diagram with
that link as output.

## Main results

* `Lasagna.Ball.exists_inverse`: balls have smooth inverses on open sets.
* `Lasagna.Ball.isOpen_image_ball`: the interior of a ball is open.
* `Lasagna.Surface.mem_or_isCutAt_of_crosses`: crossed spheres cut the surface regularly.
* `Lasagna.Surface.exists_diagram_of_crosses`: the diagram inside a ball, for a surface with
  balls; in particular for fillings:
* `Lasagna.Filling.exists_diagram_of_crosses`: the diagram inside a ball.
* `Lasagna.Filling.exists_diagram_of_crosses_subfamily`: the same with balls outside as well.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Metric Filter

noncomputable section

namespace Lasagna

universe u

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

variable [FiniteDimensional ℝ E]

omit [T2Space W] in
/-- **Balls have inverses.**  On an open set containing it a ball has a smooth inverse, which
preserves orientation and undoes the differential of the ball. -/
theorem Ball.exists_inverse (b : Ball o) :
    ∃ (U : Set E4) (V : Set W) (f : W → E4), IsOpen U ∧ closedBall 0 1 ⊆ U ∧ IsOpen V ∧
      V = b.toFun '' U ∧ ContMDiffOn I (𝓡 4) ∞ f V ∧ InjOn f V ∧ (∀ p ∈ U, f (b.toFun p) = p) ∧
      (∀ x ∈ V, I.IsInteriorPoint x) ∧
      (∀ p ∈ U, MDifferentiableAt (𝓡 4) I b.toFun p) ∧
      (∀ x ∈ V, o.PreservesAt (Manifold.Orientation.euclidean 4) f x) ∧
      (∀ u : TangentBundle (𝓡 4) E4, u.proj ∈ U →
        tangentMap I (𝓡 4) f (tangentMap (𝓡 4) I b.toFun u) = u) ∧
      ∀ v : TangentBundle I W, v.proj ∈ V →
        tangentMap (𝓡 4) I b.toFun (tangentMap I (𝓡 4) f v) = v := by
  obtain ⟨U, hU, hcU, hb, hinj, hpres, hint⟩ := b.exists_open'
  have : IsManifold I 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hld : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 4) I ∞ b.toFun p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hU.mem_nhds hp] with q hq
      exact hb.contMDiffAt (hU.mem_nhds hq)
    · obtain ⟨A, hA, -⟩ := hpres p hp
      rw [show ⇑(mfderiv (𝓡 4) I b.toFun p) = ⇑A from funext fun v => (hA v).symm]
      exact A.bijective
  have hV : IsOpen (b.toFun '' U) := Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hld
  set f : W → E4 := invFunOn b.toFun U
  have hfb : ∀ p ∈ U, f (b.toFun p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  have hbf : ∀ x ∈ b.toFun '' U, b.toFun (f x) = x := fun x hx => invFunOn_eq hx
  have hfld : ∀ x ∈ b.toFun '' U, IsLocalDiffeomorphAt I (𝓡 4) ∞ f x := by
    rintro _ ⟨p, hp, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hp (hld p hp)
  have hbd : ∀ p ∈ U, MDifferentiableAt (𝓡 4) I b.toFun p := fun p hp =>
    (hb.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfd : ∀ x ∈ b.toFun '' U, MDifferentiableAt I (𝓡 4) f x := fun x hx =>
    (hfld x hx).contMDiffAt.mdifferentiableAt (by simp)
  have hfU : ∀ x ∈ b.toFun '' U, f x ∈ U := fun x hx => invFunOn_mem hx
  have hev₁ : ∀ p ∈ U, f ∘ b.toFun =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hfb q hq
  have hev₂ : ∀ x ∈ b.toFun '' U, b.toFun ∘ f =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hbf y hy
  refine ⟨U, b.toFun '' U, f, hU, hcU, hV, rfl,
    fun x hx => (hfld x hx).contMDiffAt.contMDiffWithinAt,
    fun x hx y hy h => by rw [← hbf x hx, ← hbf y hy, h], hfb,
    by rintro _ ⟨p, hp, rfl⟩; exact hint p hp, hbd, ?_, fun u hu => ?_, fun v hv => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hpres p hp).of_comp_right
      ((Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq (hev₁ p hp).symm)
      (hfd _ (mem_image_of_mem _ hp)) (hbd p hp)
  · rw [← tangentMap_comp_at u (hfd _ (mem_image_of_mem _ hu)) (hbd _ hu)]
    show (⟨(f ∘ b.toFun) u.proj, mfderiv (𝓡 4) (𝓡 4) (f ∘ b.toFun) u.proj u.snd⟩ :
      TangentBundle (𝓡 4) E4) = u
    rw [(hev₁ _ hu).mfderiv_eq, mfderiv_id, comp_apply, hfb _ hu]
    rfl
  · rw [← tangentMap_comp_at v (hbd _ (hfU _ hv)) (hfd _ hv)]
    show (⟨(b.toFun ∘ f) v.proj, mfderiv I I (b.toFun ∘ f) v.proj v.snd⟩ : TangentBundle I W) = v
    rw [(hev₂ _ hv).mfderiv_eq, mfderiv_id, comp_apply, hbf _ hv]
    rfl

omit [T2Space W] [FiniteDimensional ℝ E] in
/-- The sphere of a ball misses its interior. -/
theorem Ball.sphereMap_notMem_image_ball (b : Ball o) (p : sphere (0 : E4) 1) :
    b.sphereMap p ∉ b.toFun '' Metric.ball 0 1 := by
  rintro ⟨q, hq, hqp⟩
  obtain ⟨U, hU, hcU, -, hinj, -⟩ := b.exists_open'
  rw [hinj (hcU (ball_subset_closedBall hq)) (hcU (sphere_subset_closedBall p.2)) hqp,
    mem_ball_zero_iff, norm_eq_of_mem_sphere] at hq
  exact lt_irrefl _ hq

omit [T2Space W] in
/-- The interior of a ball is open. -/
theorem Ball.isOpen_image_ball (b : Ball o) : IsOpen (b.toFun '' Metric.ball 0 1) := by
  obtain ⟨U, V, f, -, hcU, hV, hVU, hf, -, hfb, -⟩ := b.exists_inverse
  have : b.toFun '' Metric.ball 0 1 = V ∩ f ⁻¹' Metric.ball 0 1 := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hVU ▸ mem_image_of_mem _ (hcU (ball_subset_closedBall hp)),
        by rwa [mem_preimage, hfb p (hcU (ball_subset_closedBall hp))]⟩
    · rintro ⟨hx, hx'⟩
      rw [hVU] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, by rwa [mem_preimage, hfb p hp] at hx', rfl⟩
  rw [this]
  exact hf.continuousOn.isOpen_inter_preimage hV isOpen_ball

variable {bd : OrientedFramedLink I W} {ι : Type} [Finite ι] {L : ι → SphereLink}

/-- **A crossed sphere cuts the surface regularly.**  A point of the surface in a crossed ball is
in the open ball, or it is a point of the link on the sphere, at which both the closed ball and
the outside of the open ball are cut out regularly on the surface. -/
theorem Surface.mem_or_isCutAt_of_crosses (S : Surface I W) (b : Ball o) (K : SphereLink)
    (hb : S.boundary ∩ b.image ⊆ b.toFun '' Metric.ball 0 1) (hK : S.Crosses b K) :
    ∀ x ∈ S.carrier ∩ b.image, x ∈ b.toFun '' Metric.ball 0 1 ∨
      x ∈ b.sphereMap '' K.carrier ∧ S.IsCutAt b.image x ∧
        S.IsCutAt (b.toFun '' Metric.ball 0 1)ᶜ x := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨U, V, f, hU, hcU, hV, hVU, hf, hfinj, hfb, hVint, hbd', hfp, hTf, hTb⟩ := b.exists_inverse
  have hbV : b.image ⊆ V := hVU ▸ image_mono hcU
  have hbU : ∀ p ∈ closedBall (0 : E4) 1, p ∈ U := fun p hp => hcU hp
  have hbf : ∀ x ∈ V, b.toFun (f x) = x := by
    rw [hVU]
    rintro _ ⟨p, hp, rfl⟩
    rw [hfb p hp]
  have hmem : ∀ x ∈ V, x ∈ b.image ↔ ‖f x‖ ≤ 1 := fun x hx => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hfb p (hbU p hp)]
      exact mem_closedBall_zero_iff.1 hp
    · exact fun h => ⟨f x, mem_closedBall_zero_iff.2 h, hbf x hx⟩
  rintro x ⟨hxS, p, hp, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
  · exact Or.inl ⟨p, mem_ball_zero_iff.2 h, rfl⟩
  have hx : b.toFun p ∈ b.sphereMap '' K.carrier :=
    hK.1 ▸ ⟨hxS, ⟨p, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
  obtain ⟨s, ⟨v, hv, hvs⟩, hsp⟩ := hx
  obtain rfl : (s : E4) = p := by
    have h1 := congrArg f hsp
    rwa [show b.sphereMap s = b.toFun s from rfl,
      hfb _ (hbU _ (sphere_subset_closedBall s.2)), hfb _ (hbU _ hp)] at h1
  obtain ⟨hnb, hcm, h0, P, hP, hPx, hne⟩ : b.toFun s ∉ S.boundary ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => 1 - ‖f y‖ ^ 2) V ∧ 1 - ‖f (b.toFun s)‖ ^ 2 = 0 ∧
      ∃ P ∈ S.frames, P.1.proj = b.toFun s ∧
        mfderiv I 𝓘(ℝ, ℝ) (fun y => 1 - ‖f y‖ ^ 2) P.1.proj P.1.2 ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun hb' => b.sphereMap_notMem_image_ball s (hb ⟨hb', mem_image_of_mem _ hp⟩)
    · exact contMDiffOn_const.sub
        ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hf)
    · simp only [hfb _ (hbU _ hp), h]
      norm_num
    · obtain ⟨a, ha, hfr⟩ := hK.2.1 v hv
      subst hvs
      refine ⟨_, hfr, rfl, ?_⟩
      show mfderiv I 𝓘(ℝ, ℝ) (fun y => 1 - ‖f y‖ ^ 2) (b.toFun (v.proj : E4))
        (mfderiv (𝓡 4) I b.toFun (v.proj : E4) a) ≠ 0
      have hd1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => 1 - ‖f y‖ ^ 2) (b.toFun (v.proj : E4)) :=
        ((contMDiffOn_const.sub ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hf)).contMDiffAt
          (hV.mem_nhds (hbV (mem_image_of_mem _ hp)))).mdifferentiableAt (by simp)
      erw [← mfderiv_comp_apply _ hd1 (hbd' _ (hbU _ hp))]
      have hev : (fun y => 1 - ‖f y‖ ^ 2) ∘ b.toFun =ᶠ[𝓝 (v.proj : E4)]
          fun q => 1 - ‖q‖ ^ 2 := by
        filter_upwards [hU.mem_nhds (hbU _ hp)] with q hq
        simp only [comp_apply, hfb q hq]
      rw [hev.mfderiv_eq, mfderiv_eq_fderiv, fderiv_const_sub,
        ((hasStrictFDerivAt_norm_sq _).hasFDerivAt).fderiv]
      intro h0
      have h1 : (2 : ℕ) • inner ℝ (v.proj : E4) a = 0 := neg_eq_zero.1 h0
      rw [smul_eq_zero, real_inner_comm] at h1
      exact h1.elim two_ne_zero ha.ne'
  refine Or.inr ⟨⟨s, ⟨v, hv, hvs⟩, rfl⟩, ⟨hnb, _, V, hV.mem_nhds (hbV (mem_image_of_mem _ hp)),
    hcm, h0, fun y hy => ?_, P, hP, hPx, Or.inl hne⟩, hnb, fun y => ‖f y‖ ^ 2 - 1, V,
    hV.mem_nhds (hbV (mem_image_of_mem _ hp)), ?_, ?_, fun y hy => ?_, P, hP, hPx, Or.inl ?_⟩
  · rw [hmem y hy.2, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
  · exact (hcm.neg).congr fun y _ => (neg_sub _ _).symm
  · linarith
  · rw [mem_compl_iff, sub_nonneg, one_le_sq_iff₀ (norm_nonneg _)]
    constructor
    · exact fun h1 => not_lt.1 fun h2 => h1 ⟨f y, mem_ball_zero_iff.2 h2, hbf y hy.2⟩
    · rintro h1 ⟨q, hq, rfl⟩
      rw [hfb q (hbU q (ball_subset_closedBall hq))] at h1
      exact absurd (mem_ball_zero_iff.1 hq) (not_lt.2 h1)
  · have hd1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => 1 - ‖f y‖ ^ 2) P.1.proj :=
      (hcm.contMDiffAt (hV.mem_nhds (hPx ▸ hbV (mem_image_of_mem _ hp)))).mdifferentiableAt
        (by simp)
    rw [show (fun y => ‖f y‖ ^ 2 - 1) = -(fun y => 1 - ‖f y‖ ^ 2) from
      funext fun y => (neg_sub _ _).symm, mfderiv_neg]
    exact fun h1 => hne (neg_eq_zero.1 h1)

/-- **The diagram inside a ball.**  If some disjoint balls lie in the interior of a ball, a
surface is proper outside them inside the ball and crosses its sphere along a link, then the part
of it inside the ball is the image of a diagram. -/
theorem Surface.exists_diagram_of_crosses (S₀ : Surface I W) {κ : Type} [Finite κ]
    {L : κ → SphereLink} (φ : κ → Ball o) (b : Ball o) (K : SphereLink)
    (hd : Pairwise fun i k => Disjoint (φ i).image (φ k).image)
    (hinter : ∀ j, S₀.carrier ∩ (φ j).image = (φ j).sphereMap '' (L j).carrier)
    (hcross : ∀ j, S₀.Crosses (φ j) (L j))
    (hin : ∀ j, (φ j).image ⊆ b.toFun '' Metric.ball 0 1)
    (hb : S₀.boundary ∩ b.image = ⋃ j, (φ j).sphereMap '' (L j).carrier)
    (hK : S₀.Crosses b K) :
    ∃ D : Diagram L K,
      (∀ j, ∀ p ∈ closedBall (0 : E4) 1, (φ j).toFun p = b.toFun ((D.ball j).toFun p)) ∧
      b.toFun '' D.surface.carrier = S₀.carrier ∩ b.image ∧
      Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) '' D.surface.frames =
        {q | q ∈ S₀.frames ∧ q.1.proj ∈ b.image} ∧
      tangentMap (𝓡 4) I b.toFun '' D.surface.normal =
        {v | v ∈ S₀.normal ∧ v.proj ∈ b.image} := by
  have hbS : S₀.boundary ∩ b.image ⊆ b.toFun '' Metric.ball 0 1 := hb ▸ iUnion_subset fun j =>
    image_subset_iff.2 fun p _ => hin j (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨U, V, f, hU, hcU, hV, hVU, hf, hfinj, hfb, hVint, hbd', hfp, hTf, hTb⟩ := b.exists_inverse
  have hbV : b.image ⊆ V := hVU ▸ image_mono hcU
  have hbU : ∀ p ∈ closedBall (0 : E4) 1, p ∈ U := fun p hp => hcU hp
  have hbf : ∀ x ∈ V, b.toFun (f x) = x := by
    rw [hVU]
    rintro _ ⟨p, hp, rfl⟩
    rw [hfb p hp]
  have hball := b.isOpen_image_ball
  have hmem : ∀ x ∈ V, x ∈ b.image ↔ ‖f x‖ ≤ 1 := fun x hx => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hfb p (hbU p hp)]
      exact mem_closedBall_zero_iff.1 hp
    · exact fun h => ⟨f x, mem_closedBall_zero_iff.2 h, hbf x hx⟩
  -- the surface is cut regularly at the sphere
  have hcut := S₀.mem_or_isCutAt_of_crosses b K hbS hK
  have hc : ∀ x ∈ S₀.carrier ∩ b.image,
      S₀.LiesInAt b.image x ∨ S₀.IsCutAt b.image x := fun x hx =>
    (hcut x hx).imp (fun h => ⟨_, hball.mem_nhds h, fun y hy =>
      image_mono ball_subset_closedBall hy.2⟩) fun h => h.2.1
  obtain ⟨S₁, hS₁c, hS₁b, hS₁f, hS₁n⟩ := S₀.exists_cut b.isCompact_image.isClosed hc
  have hS₁V : S₁.carrier ⊆ V := hS₁c ▸ inter_subset_right.trans hbV
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := S₁.exists_image hV.uniqueMDiffOn hS₁V hf (hfinj.mono hS₁V)
    fun x hx => by
      have h := hS₁V hx
      rw [mfderivWithin_of_isOpen hV h]
      obtain ⟨A, hA, -⟩ := hfp x h
      rw [show ⇑(mfderiv I (𝓡 4) f x) = ⇑A from funext fun v => (hA v).symm]
      exact A.injective
  have hframe : ∀ q ∈ S₀.frames, q.2.proj = q.1.proj := fun q hq => by
    obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, -, -, hfr, -⟩ :=
      S₀.exists_parametrization'
    rw [hfr] at hq
    obtain ⟨r, e, -, rfl⟩ := hq
    rfl
  have hSf' : S.frames = Prod.map (tangentMap I (𝓡 4) f) (tangentMap I (𝓡 4) f) ''
      {q | q ∈ S₀.frames ∧ q.1.proj ∈ b.image} := by
    rw [hSf, hS₁f]
    exact image_congr fun q hq => Prod.ext
      (tangentMapWithin_eq_tangentMap (hV.uniqueMDiffWithinAt (hbV hq.2))
        ((hf.contMDiffAt (hV.mem_nhds (hbV hq.2))).mdifferentiableAt (by simp)))
      (tangentMapWithin_eq_tangentMap (hV.uniqueMDiffWithinAt (hbV (hframe q hq.1 ▸ hq.2)))
        ((hf.contMDiffAt (hV.mem_nhds (hbV (hframe q hq.1 ▸ hq.2)))).mdifferentiableAt (by simp)))
  have hSn' : S.normal = tangentMap I (𝓡 4) f ''
      {v | v ∈ S₀.normal ∧ v.proj ∈ b.image} := by
    rw [hSn, hS₁n]
    exact image_congr fun v hv =>
      tangentMapWithin_eq_tangentMap (hV.uniqueMDiffWithinAt (hbV hv.2))
        ((hf.contMDiffAt (hV.mem_nhds (hbV hv.2))).mdifferentiableAt (by simp))
  have hjV : ∀ j, (φ j).image ⊆ V := fun j =>
    (hin j).trans ((image_mono ball_subset_closedBall).trans hbV)
  choose B hB using fun j => (φ j).exists_image (o' := Manifold.Orientation.euclidean 4) hV
    (hjV j) hf hfinj (fun x hx _ => hfp x hx)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have himg : ∀ j, (B j).image = f '' (φ j).image := fun j => by
    rw [Ball.image, Ball.image, hB, image_comp]
  have hsph : ∀ j, (B j).sphereMap = f ∘ (φ j).sphereMap := fun j => by
    funext p
    show (B j).toFun p = _
    rw [hB]
    rfl
  have hjb : ∀ j, (φ j).image ⊆ b.image := fun j =>
    (hin j).trans (image_mono ball_subset_closedBall)
  have hsub : ∀ j q, (φ j).sphereMap q ∈ b.image := fun j q =>
    hjb j (mem_image_of_mem _ (sphere_subset_closedBall q.2))
  have hfS : ∀ q : sphere (0 : E4) 1, f (b.sphereMap q) = q := fun q =>
    hfb _ (hbU _ (sphere_subset_closedBall q.2))
  refine ⟨{
    ball := B
    surface := S
    disjoint' := fun i k h => by
      show Disjoint (B i).image (B k).image
      rw [himg, himg, disjoint_iff_inter_eq_empty, ← hfinj.image_inter (hjV i) (hjV k),
        (hd h).inter_eq, image_empty]
    inter_image' := fun i => by
      rw [hSc, himg, ← hfinj.image_inter hS₁V (hjV i), hS₁c, inter_assoc,
        inter_eq_self_of_subset_right (hjb i), hinter i, hsph, image_comp]
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    image_subset' := fun i => ?_
    carrier_subset' := ?_
    crosses_standard' := ⟨?_, fun v hv => ?_, ?_⟩
    boundary_eq' := ?_ }, fun j p hp => ?_, ?_, ?_, ?_⟩
  · have hr : range (φ i).sphereMap ⊆ V := range_subset_iff.2 fun q => hbV (hsub i q)
    rw [hSc, hsph, range_comp, ← hfinj.image_inter hS₁V hr, hS₁c, inter_assoc,
      inter_eq_self_of_subset_right (range_subset_iff.2 (hsub i)), (hcross i).1, image_comp]
  · obtain ⟨a, ha, hfr⟩ := (hcross i).2.1 v hv
    have hx : (φ i).toFun (v.proj : E4) ∈ V := hbV (hsub i v.proj)
    have hd := (hf.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    refine ⟨a, ha, hSf' ▸ ⟨_, ⟨hfr, hsub i v.proj⟩, Prod.ext ?_ ?_⟩⟩
    · rw [hB]
      exact (tangentMap_comp_at (I := 𝓡 4)
        (⟨(v.proj : E4), a⟩ : TangentBundle (𝓡 4) E4) hd
        ((φ i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
    · rw [hsph]
      exact (tangentMap_comp_at v hd ((φ i).mdifferentiableAt_sphereMap v.proj)).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [hsph, hSn']
    exact ⟨_, ⟨(hcross i).2.2 ⟨v, hv, rfl⟩, hsub i v.proj⟩,
      (tangentMap_comp_at v ((hf.contMDiffAt (hV.mem_nhds (hbV (hsub i v.proj)))).mdifferentiableAt
        (by simp)) ((φ i).mdifferentiableAt_sphereMap v.proj)).symm⟩
  · rw [himg]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hin i hx
    rwa [hfb p (hbU p (ball_subset_closedBall hp))]
  · rw [hSc, hS₁c]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.2 ((hmem x (hbV hx.2)).1 hx.2)
  · rw [hSc, hS₁c, show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      rcases hcut x hx with ⟨p, hp, rfl⟩ | ⟨⟨q, hq, rfl⟩, -⟩
      · rw [hfb p (hbU p (ball_subset_closedBall hp)), mem_sphere_zero_iff_norm] at hz
        exact absurd hz (mem_ball_zero_iff.1 hp).ne
      · exact ⟨q, hq, (hfS q).symm⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨b.sphereMap q, ⟨?_, mem_image_of_mem _ (sphere_subset_closedBall q.2)⟩, hfS q⟩, q.2⟩
      have h : b.sphereMap q ∈ S₀.carrier ∩ range b.sphereMap :=
        hK.1 ▸ mem_image_of_mem _ hq
      exact h.1
  · obtain ⟨a, ha, hfr⟩ := hK.2.1 v hv
    have hq : (v.proj : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall v.proj.2
    refine ⟨a, ha, hSf' ▸ ⟨_, ⟨hfr, mem_image_of_mem _ hq⟩, Prod.ext ?_ ?_⟩⟩
    · refine (hTf ⟨(v.proj : E4), a⟩ (hbU _ hq)).trans ?_
      show _ = (⟨(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : E4) a⟩ :
        TangentBundle (𝓡 4) E4)
      rw [mfderiv_id]
      rfl
    · show tangentMap I (𝓡 4) f (tangentMap (𝓡 3) I b.sphereMap v) = _
      rw [show b.sphereMap = b.toFun ∘ Subtype.val from rfl, tangentMap_comp_at v (hbd' _ (hbU _ hq))
        ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).mdifferentiableAt (by simp))]
      exact hTf _ (hbU _ hq)
  · rintro _ ⟨v, hv, rfl⟩
    have hq : (v.proj : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall v.proj.2
    rw [hSn']
    refine ⟨_, ⟨hK.2.2 ⟨v, hv, rfl⟩, mem_image_of_mem _ hq⟩, ?_⟩
    rw [show b.sphereMap = b.toFun ∘ Subtype.val from rfl, tangentMap_comp_at v (hbd' _ (hbU _ hq))
      ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).mdifferentiableAt (by simp))]
    exact hTf _ (hbU _ hq)
  · rw [hSb, hS₁b, hb, show Ball.standard.sphereMap = Subtype.val from rfl]
    ext z
    constructor
    · rintro ⟨x, hx | ⟨hx, hl⟩, rfl⟩
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨j, q, hq, by rw [hsph]; rfl⟩)
      · rcases hcut x hx with h | ⟨⟨q, hq, rfl⟩, -⟩
        · exact absurd ⟨_, hball.mem_nhds h, fun y hy =>
            image_mono ball_subset_closedBall hy.2⟩ hl
        · exact Or.inl ⟨q, hq, (hfS q).symm⟩
    · rintro (⟨q, hq, rfl⟩ | hz)
      · have hq' : b.sphereMap q ∈ S₀.carrier ∩ b.image := by
          have h : b.sphereMap q ∈ S₀.carrier ∩ range b.sphereMap :=
            hK.1 ▸ mem_image_of_mem _ hq
          exact ⟨h.1, mem_image_of_mem _ (sphere_subset_closedBall q.2)⟩
        refine ⟨_, Or.inr ⟨hq', ?_⟩, hfS q⟩
        rcases hcut _ hq' with ⟨p, hp, hpq⟩ | ⟨-, h⟩
        · have h1 := congrArg f hpq
          rw [hfb p (hbU p (ball_subset_closedBall hp)), hfS q] at h1
          rw [h1, mem_ball_zero_iff, norm_eq_of_mem_sphere] at hp
          exact absurd hp (lt_irrefl _)
        · exact h.1.not_liesInAt
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hz
        exact ⟨(φ j).sphereMap q, Or.inl (mem_iUnion.2 ⟨j, q, hq, rfl⟩), by rw [hsph]; rfl⟩
  · show _ = b.toFun ((B j).toFun p)
    rw [hB]
    exact (hbf _ (hjV j (mem_image_of_mem _ hp))).symm
  · show b.toFun '' S.carrier = _
    rw [hSc, hS₁c, image_image]
    exact (image_congr fun x hx => hbf x (hbV hx.2)).trans (image_id' _)
  · show _ '' S.frames = _
    rw [hSf', image_image]
    exact (image_congr fun q hq => Prod.ext (hTb _ (hbV hq.2))
      (hTb _ (hbV (hframe q hq.1 ▸ hq.2)))).trans (image_id' _)
  · show _ '' S.normal = _
    rw [hSn', image_image]
    exact (image_congr fun v hv => hTb _ (hbV hv.2)).trans (image_id' _)


omit [FiniteDimensional ℝ E] in
/-- Inside a ball the boundary of a filling lies on the spheres of the balls within. -/
theorem Filling.boundary_inter_image (F : Filling o bd L) {κ : Type} (e : κ ↪ ι) (b : Ball o)
    (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.ball (e j)).image ⊆ b.toFun '' Metric.ball 0 1)
    (hout : ∀ i, i ∉ range e → Disjoint (F.ball i).image b.image) :
    F.surface.boundary ∩ b.image = ⋃ j, (F.ball (e j)).sphereMap '' (L (e j)).carrier := by
  rw [F.boundary_eq']
  refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
  · rintro x ⟨hx | hx, hxb⟩
    · exact absurd hxb (hbd x hx)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, rfl⟩ : i ∈ range e := by
        by_contra hi
        exact disjoint_left.1 (hout i hi) (mem_image_of_mem _ (sphere_subset_closedBall q.2)) hxb
      exact mem_iUnion.2 ⟨j, q, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨Or.inr (mem_iUnion.2 ⟨e j, q, hq, rfl⟩), image_mono ball_subset_closedBall
      (hin j (mem_image_of_mem _ (sphere_subset_closedBall q.2)))⟩

/-- **A crossed sphere cuts the surface of a filling regularly**, if the boundary link and the
balls of the filling keep off the sphere. -/
theorem Filling.mem_or_isCutAt_of_crosses (F : Filling o bd L) {κ : Type} (e : κ ↪ ι) (b : Ball o)
    (K : SphereLink) (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.ball (e j)).image ⊆ b.toFun '' Metric.ball 0 1)
    (hout : ∀ i, i ∉ range e → Disjoint (F.ball i).image b.image) (hK : F.surface.Crosses b K) :
    ∀ x ∈ F.surface.carrier ∩ b.image, x ∈ b.toFun '' Metric.ball 0 1 ∨
      x ∈ b.sphereMap '' K.carrier ∧ F.surface.IsCutAt b.image x ∧
        F.surface.IsCutAt (b.toFun '' Metric.ball 0 1)ᶜ x :=
  F.surface.mem_or_isCutAt_of_crosses b K (F.boundary_inter_image e b hbd hin hout ▸
    iUnion_subset fun j => image_subset_iff.2 fun _ _ =>
      hin j (mem_image_of_mem _ (sphere_subset_closedBall (Subtype.prop _)))) hK

/-- **The diagram inside a ball, for some of the balls.**  If some balls of a filling lie in the
interior of a ball, the others are disjoint from it, and the surface crosses its sphere along a
link, then the part of the filling inside the ball is the image of a diagram. -/
theorem Filling.exists_diagram_of_crosses_subfamily (F : Filling o bd L) {κ : Type} [Finite κ]
    (e : κ ↪ ι) (b : Ball o) (K : SphereLink) (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.ball (e j)).image ⊆ b.toFun '' Metric.ball 0 1)
    (hout : ∀ i, i ∉ range e → Disjoint (F.ball i).image b.image) (hK : F.surface.Crosses b K) :
    ∃ D : Diagram (fun j => L (e j)) K,
      (∀ j, ∀ p ∈ closedBall (0 : E4) 1,
        (F.ball (e j)).toFun p = b.toFun ((D.ball j).toFun p)) ∧
      b.toFun '' D.surface.carrier = F.surface.carrier ∩ b.image ∧
      Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) '' D.surface.frames =
        {q | q ∈ F.surface.frames ∧ q.1.proj ∈ b.image} ∧
      tangentMap (𝓡 4) I b.toFun '' D.surface.normal =
        {v | v ∈ F.surface.normal ∧ v.proj ∈ b.image} :=
  F.surface.exists_diagram_of_crosses (fun j => F.ball (e j)) b K
    (fun _ _ h => F.disjoint' (e.injective.ne h)) (fun j => F.inter_image' (e j))
    (fun j => F.crosses' (e j)) hin (F.boundary_inter_image e b hbd hin hout) hK

/-- **The diagram inside a ball.**  A filling whose balls lie in the interior of a ball, and whose
surface crosses its sphere along a link, is inside this ball the image of a diagram. -/
theorem Filling.exists_diagram_of_crosses (F : Filling o bd L) (b : Ball o) (K : SphereLink)
    (hbd : ∀ x ∈ bd.carrier, x ∉ b.image)
    (hin : ∀ j, (F.ball j).image ⊆ b.toFun '' Metric.ball 0 1) (hK : F.surface.Crosses b K) :
    ∃ D : Diagram L K,
      (∀ j, ∀ p ∈ closedBall (0 : E4) 1, (F.ball j).toFun p = b.toFun ((D.ball j).toFun p)) ∧
      b.toFun '' D.surface.carrier = F.surface.carrier ∩ b.image ∧
      Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) '' D.surface.frames =
        {q | q ∈ F.surface.frames ∧ q.1.proj ∈ b.image} ∧
      tangentMap (𝓡 4) I b.toFun '' D.surface.normal =
        {v | v ∈ F.surface.normal ∧ v.proj ∈ b.image} := by
  obtain ⟨D, hD⟩ := F.exists_diagram_of_crosses_subfamily (Function.Embedding.refl ι) b K hbd hin
    (fun i hi => absurd ⟨i, rfl⟩ hi) hK
  exact ⟨D, hD⟩

end Lasagna

end
