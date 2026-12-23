/-
A trace less a cocore mapped into four-space: the ball, with a collar over the attaching tube.
-/
import Canon.Lemmas.Kirby.ExoticTrace.CocoreSurface.SignedCount
import Canon.Lemmas.Kirby.ZeroTrace.CollarMap
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The projection of a trace less a cocore to four-space

The handle less a cocore is laid along the collar `(a, b) ↦ (2 - ‖a‖) • T (arg a, b)` outside the
unit ball, after a given map of handle coordinates which is the identity near the attaching
region, and the ball is moved by a diffeomorphism of four-space which keeps it, so that the two
maps fit smoothly along the part of the attaching region of radius `r`.

## Main results

* `Kirby.ExoticTrace.exists_diffeomorph_germ_collar`: the diffeomorphism of four-space.
* `Kirby.ExoticTrace.exists_ballProjection`: the projection.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace ComplexConjugate
open Kirby.HandleMap

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- Along the collar the outward part of the differential is minus the radial part of the
vector. -/
theorem inner_fderiv_collarMap {q : ℂ × ℂ} (hq : ‖q.1‖ = 1) (u : ℂ × ℂ) :
    ⟪collarMap T 0 q, fderiv ℝ (collarMap T 0) q u⟫_ℝ = -(conj q.1 * u.1).re := by
  have h0 : q.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)
  have hl : HasDerivAt (fun t : ℝ => q + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  have hf : HasFDerivAt (collarMap T 0) (fderiv ℝ (collarMap T 0) q) (q + (0 : ℝ) • u) := by
    simpa using ((contDiffAt_collarMap T 0 h0).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hf.comp_hasDerivAt (0 : ℝ) hl).norm_sq
  have ha : HasDerivAt (fun t : ℝ => ‖q.1 + t • u.1‖ ^ 2) (2 * ⟪q.1, u.1⟫_ℝ) 0 := by
    have hla : HasDerivAt (fun t : ℝ => q.1 + t • u.1) u.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u.1).const_add q.1
    simpa using hla.norm_sq
  have h2 : HasDerivAt (fun t : ℝ => (2 - Real.sqrt (‖q.1 + t • u.1‖ ^ 2)) ^ 2)
      (-2 * ⟪q.1, u.1⟫_ℝ) 0 := by
    refine (((ha.sqrt ?_).const_sub 2).pow 2).congr_deriv ?_
    · simp [hq]
    · simp [hq]
      ring
  have hev : (fun t : ℝ => ‖collarMap T 0 (q + t • u)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => (2 - Real.sqrt (‖q.1 + t • u.1‖ ^ 2)) ^ 2 := by
    have hc : Continuous fun t : ℝ => ‖(q + t • u).1‖ := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (show ‖(q + (0 : ℝ) • u).1‖ < 2 by simp [hq])] with t ht
    rw [norm_collarMap T 0 ht.le, Real.sqrt_sq (norm_nonneg _)]
    simp
  have h := h1.unique (h2.congr_of_eventuallyEq hev)
  simp only [comp_apply, zero_smul, add_zero] at h
  rw [Complex.inner] at h
  rw [mul_comm]
  linarith

/-- The outward part of the differential at every point of the seam. -/
theorem inner_fderiv_eq_shift {F : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hF : ContDiff ℝ ∞ F)
    {ρ : ℝ} (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ → ‖F ((a : ℂ), b)‖ = 1) (a : Circle) {b : ℂ}
    (hb : ‖b‖ < ρ) (u : ℂ × ℂ) :
    ⟪F ((a : ℂ), b), fderiv ℝ F ((a : ℂ), b) u⟫_ℝ =
      (conj (a : ℂ) * u.1).re * ⟪F ((a : ℂ), b), fderiv ℝ F ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ := by
  have hF' : ContDiff ℝ ∞ fun q : ℂ × ℂ => F (q + (0, b)) :=
    hF.comp (contDiff_id.add contDiff_const)
  have h := inner_fderiv_eq hF' (ρ := ρ - ‖b‖) (sub_pos.2 hb) (fun c w hw => by
    simp only [Prod.mk_add_mk, add_zero]
    exact hn c _ ((norm_add_le w b).trans (by linarith))) a u
  rw [fderiv_comp_add_right] at h
  simpa using h

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G in
/-- **The fitting diffeomorphism.**  Along the part of radius `r` of the attaching region there is
a seam inverse of the ball whose composite with the handle a diffeomorphism of four-space, which
keeps the ball, turns into the collar. -/
theorem exists_diffeomorph_germ_collar {r : ℝ} (hr : r < 1) :
    ∃ (L : W → EuclideanSpace ℝ (Fin 4)) (O : Set W)
      (Θ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen O ∧ (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L x) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, G.ball p ∈ O → L (G.ball p) = p) ∧
      ContDiff ℝ ∞ Θ ∧ Injective Θ ∧ (∀ x, Bijective (fderiv ℝ Θ x)) ∧
      (∀ x, ‖Θ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → G.ball (tubePoint T (a, b)) ∈ O ∧
        ∀ᶠ q in 𝓝 ((a : ℂ), b), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
          G.handle q ∈ O ∧ Θ (L (G.handle q)) = collarMap T 0 q := by
  have := G.t2Space
  have := G.compactSpace
  set r' := (1 + r) / 2 with hr'
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'1 : r' < 1 := by rw [hr']; linarith
  obtain ⟨L, O, hL, hO, -, hLi, hLd, hseam, hLg, hout⟩ := G.exists_seamInverse hr'1
  obtain ⟨Λ, U, hU, hΛ, hΛU, hΛeq, hΛT, hΛd⟩ :=
    G.exists_handleGerm hr'1 hL hO hLd hseam hLg hout
  have hΛv : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r' → Λ ((a : ℂ), b) = tubePoint T (a, b) :=
    fun a b hb => hΛT a b (hΛU a b hb) (hb.trans hr'1.le)
  have hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r' → ‖Λ ((a : ℂ), b)‖ = 1 := fun a b hb => by
    rw [hΛv a b hb, norm_tubePoint]
  obtain ⟨d, hd0, hd1, hd⟩ := exists_radial hΛ r' hn fun a b hb => (hΛd a b hb).2
  set K₁ : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r
  have hK₁ : IsCompact K₁ := (isCompact_sphere 0 1).prod (isCompact_closedBall 0 r)
  have hK₁mem : ∀ q ∈ K₁, ∃ a : Circle, q = ((a : ℂ), q.2) ∧ ‖q.2‖ ≤ r := fun q hq =>
    ⟨⟨q.1, hq.1⟩, rfl, mem_closedBall_zero_iff.1 hq.2⟩
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ K₁, InjOn Λ t := by
    refine InjOn.exists_mem_nhdsSet ?_ hK₁ (fun q _ => hΛ.continuous.continuousAt) fun q hq => ?_
    · intro q hq q' hq' e
      obtain ⟨a, ea, hb⟩ := hK₁mem q hq
      obtain ⟨a', ea', hb'⟩ := hK₁mem q' hq'
      rw [ea, ea', hΛv a _ (hb.trans hrr'.le), hΛv a' _ (hb'.trans hrr'.le)] at e
      have h := injective_tubePoint T e
      have e2 : ((a : ℂ), q.2) = ((a' : ℂ), q'.2) :=
        Prod.ext (congrArg (fun z : Circle × ℂ => (z.1 : ℂ)) h) (congrArg Prod.snd h :)
      exact ea.trans (e2.trans ea'.symm)
    · obtain ⟨a, ea, hb⟩ := hK₁mem q hq
      obtain ⟨Γ, h1, -, h3, -⟩ := exists_localInverse hΛ
        (show Bijective (fderiv ℝ Λ q) by rw [ea]; exact (hΛd a _ (hb.trans hrr'.le)).1)
        isOpen_univ (mem_univ _)
      exact ⟨Γ.source, Γ.open_source.mem_nhds h1,
        fun x hx y hy e => Γ.injOn hx hy (by rw [h3, h3, e])⟩
  have hbev : {q | Bijective (fderiv ℝ Λ q)} ∈ 𝓝ˢ K₁ := mem_nhdsSet_iff_forall.2 fun q hq => by
    obtain ⟨a, ea, hb⟩ := hK₁mem q hq
    rw [ea]
    exact eventually_bijective_fderiv hΛ (hΛd a _ (hb.trans hrr'.le)).1
  have hUK : U ∈ 𝓝ˢ K₁ := hU.mem_nhdsSet.2 fun q hq => by
    obtain ⟨a, ea, hb⟩ := hK₁mem q hq
    rw [ea]
    exact hΛU a _ (hb.trans hrr'.le)
  obtain ⟨O₁, hO₁, hK₁O₁, hO₁t⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem ht hbev) hUK)
  set V := O₁ ∩ {q : ℂ × ℂ | (1 - d < ‖q.1‖ ∧ ‖q.1‖ < 1 + d) ∧ ‖q.2‖ < r'}
  have hV : IsOpen V := hO₁.inter (((isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)).inter
    (isOpen_lt continuous_snd.norm continuous_const))
  have hK₁V : K₁ ⊆ V := fun q hq => by
    have h1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
    have h2 : ‖q.2‖ ≤ r := mem_closedBall_zero_iff.1 hq.2
    exact ⟨hK₁O₁ hq, ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩, h2.trans_lt hrr'⟩
  have hiV : InjOn Λ V := hti.mono fun q hq => (hO₁t hq.1).1.1
  obtain ⟨hUo, hinv⟩ := isOpen_image_and_contDiffOn_invFunOn hΛ hV hiV
    fun q hq => (hO₁t hq.1).1.2
  set f := fun x => collarMap T 0 (invFunOn Λ V x) with hfdef
  have hf : ∀ q ∈ V, f (Λ q) = collarMap T 0 q := fun q hq =>
    congrArg (collarMap T 0) (hiV.leftInvOn_invFunOn hq)
  have hV0 : ∀ q ∈ V, q.1 ≠ 0 := fun q hq => norm_ne_zero_iff.1 (by linarith [hq.2.1.1])
  have hfs : ContDiffOn ℝ ∞ f (Λ '' V) := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hx
    refine ((contDiffAt_collarMap T 0 (hV0 _ ?_)).comp (Λ q)
      (hinv.contDiffAt (hUo.mem_nhds ⟨q, hq, rfl⟩))).contDiffWithinAt
    rw [hiV.leftInvOn_invFunOn hq]
    exact hq
  have hv : tubePoint T (1, ((r' : ℝ) : ℂ)) ∉ Λ '' K₁ := by
    rintro ⟨q, hq, e⟩
    obtain ⟨a, ea, hb⟩ := hK₁mem q hq
    rw [ea, hΛv a _ (hb.trans hrr'.le)] at e
    rw [congrArg Prod.snd (injective_tubePoint T e), Complex.norm_real, Real.norm_eq_abs] at hb
    linarith [le_abs_self r']
  obtain ⟨Θ, hΘ, hΘb, hΘd, hΘle, -, hΘf⟩ := Knot.exists_diffeomorph_extending_sphereGerm
    (hK₁.image hΛ.continuous) hUo (image_mono hK₁V)
    (fun x ⟨q, hq, e⟩ => by
      obtain ⟨a, ea, hb⟩ := hK₁mem q hq
      exact mem_sphere_zero_iff_norm.2 (e ▸ ea ▸ hn a _ (hb.trans hrr'.le)))
    (v := tubePoint T (1, ((r' : ℝ) : ℂ))) (norm_tubePoint T _) hv (f := f) hfs
    (fun x ⟨q, hq, e⟩ hx => by
      subst e
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq.2
      have h1a : ‖q.1‖ = 1 := by
        rcases lt_trichotomy ‖q.1‖ 1 with h | h | h
        · exact absurd hx ((hd q h3.le h1 h2).1 h).ne'
        · exact h
        · exact absurd hx ((hd q h3.le h1 h2).2 h).ne
      have e' : Λ q = tubePoint T (⟨q.1, mem_sphere_zero_iff_norm.2 h1a⟩, q.2) :=
        hΛv ⟨q.1, mem_sphere_zero_iff_norm.2 h1a⟩ q.2 h3.le
      rw [hf q hq, e', collarMap]
      simp only [h1a, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      rfl)
    (fun x ⟨q, hq, e⟩ => by
      subst e
      obtain ⟨a, ea, hb⟩ := hK₁mem q hq
      have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
      have hfd : DifferentiableAt ℝ f (Λ q) :=
        (hfs.contDiffAt (hUo.mem_nhds ⟨_, hK₁V hq, rfl⟩)).differentiableAt (by simp)
      have heq : (fderiv ℝ f (Λ q)).comp (fderiv ℝ Λ q) = fderiv ℝ (collarMap T 0) q := by
        rw [← fderiv_comp _ hfd (hΛ.differentiable (by simp) _)]
        exact (Filter.eventuallyEq_of_mem (hV.mem_nhds (hK₁V hq)) fun y hy => hf y hy).fderiv_eq
      have hbij : Bijective (fderiv ℝ Λ q) := by rw [ea]; exact (hΛd a _ (hb.trans hrr'.le)).1
      obtain ⟨u, hu⟩ := hbij.2 (Λ q)
      have h1 : ⟪Λ q, fderiv ℝ Λ q u⟫_ℝ = 1 := by
        rw [hu, real_inner_self_eq_norm_sq, ea, hn a _ (hb.trans hrr'.le), one_pow]
      have h2 : fderiv ℝ f (Λ q) (Λ q) = fderiv ℝ (collarMap T 0) q u := by
        rw [← heq, ContinuousLinearMap.comp_apply, hu]
      have hcol : collarMap T 0 q = Λ q := by
        rw [ea, hΛv a _ (hb.trans hrr'.le), collarMap]
        simp only [Circle.norm_coe]
        norm_num
        rfl
      have h3 : ⟪Λ q, fderiv ℝ Λ q u⟫_ℝ =
          (conj q.1 * u.1).re * ⟪Λ q, fderiv ℝ Λ q (q.1, 0)⟫_ℝ := by
        have h := inner_fderiv_eq_shift hΛ hn a (hb.trans_lt hrr') u
        rw [ea]
        exact h
      have h4 : ⟪Λ q, fderiv ℝ Λ q (q.1, 0)⟫_ℝ < 0 := by
        have h := (hΛd a _ (hb.trans hrr'.le)).2
        rw [ea]
        exact h
      rw [h2, real_inner_comm, ← hcol, inner_fderiv_collarMap hq1]
      nlinarith)
  refine ⟨L, O, Θ, hO, hLd, hLg, hΘ, hΘb.1, hΘd, hΘle, fun a b hb => ?_⟩
  have hq : ((a : ℂ), b) ∈ K₁ := ⟨a.2, mem_closedBall_zero_iff.2 hb⟩
  refine ⟨hseam _ ⟨(a, b), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hb.trans hrr'.le)⟩, rfl⟩, ?_⟩
  filter_upwards [hΛ.continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.1 hΘf _ ⟨_, hq, rfl⟩), hV.mem_nhds (hK₁V hq)] with y hy hyV h1 h2
  obtain ⟨h3, h4⟩ := hΛeq y (hO₁t hyV.1).2 h1 h2
  exact ⟨h3, by rw [← h4, hy, hf y hyV]⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A local diffeomorphism followed by an immersion is an immersion. -/
theorem contMDiffAt_and_injective_of_eventuallyEq {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : W → E} {f : V → E} {h : W → V}
    {x : W} (hh : IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, V) ∞ h x) (hf : ContDiffAt ℝ ∞ f (h x))
    (hfi : Injective (fderiv ℝ f (h x))) (e : g =ᶠ[𝓝 x] f ∘ h) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, E) ∞ g x ∧ Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) g x) := by
  refine ⟨(hf.contMDiffAt.comp x hh.contMDiffAt).congr_of_eventuallyEq e, ?_⟩
  rw [e.mfderiv_eq, mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp))
    (hh.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hfi.comp (hh.mfderivToContinuousLinearEquiv (by simp)).injective

include G in
/-- In the open ball the map of the ball is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ball {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ G.ball p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with y hy
    exact (goodAt_ball G (mem_ball_zero_iff.1 hy)).1
  · have hinj := (goodAt_ball G hp).2
    let A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) G.ball p).toLinearMap
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) rfl).1 hinj⟩

include G in
/-- **The projection.**  Let `M` be an injective immersion of the handle coordinates which is the
identity outside the middle half of the first disc and keeps that disc.  A trace less the points
which `M` sends over the origin has a map to four-space: the collar after `M` on the handle, an
injective map into the closed ball on the ball, and an immersion at the interior points which do
not lie in the outer part, of radius above `r`, of the attaching region. -/
theorem exists_ballProjection {r : ℝ} (hr : r < 1) {M : ℂ × ℂ → ℂ × ℂ}
    (hM : ContDiff ℝ ∞ M) (hMi : ∀ q, Injective (fderiv ℝ M q))
    (hMid : ∀ q, 1 / 2 ≤ ‖q.1‖ → M q = q) (hMlt : ∀ q, ‖q.1‖ < 1 → ‖(M q).1‖ < 1) :
    ∃ P : W → EuclideanSpace ℝ (Fin 4),
      (∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 → P (G.handle q) = collarMap T 0 (M q)) ∧
      (∀ p p', ‖p‖ ≤ 1 → ‖p'‖ ≤ 1 →
        ‖P (G.ball p)‖ ≤ 1 ∧ (P (G.ball p) = P (G.ball p') → p = p')) ∧
      ∀ x : W, (𝓡∂ 4).IsInteriorPoint x →
        (∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 → G.handle q = x → (M q).1 ≠ 0) →
        (∀ (a : Circle) (b : ℂ), ‖b‖ ≤ 1 → G.ball (tubePoint T (a, b)) = x → ‖b‖ ≤ r) →
        ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ P x ∧
          Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) P x) := by
  classical
  have := G.t2Space
  obtain ⟨L, O, Θ, hO, hLd, hLg, hΘ, hΘi, hΘd, hΘle, hband⟩ :=
    exists_diffeomorph_germ_collar G hr
  set P : W → EuclideanSpace ℝ (Fin 4) := fun x => if x ∈ G.handle '' freeBox
    then collarMap T 0 (M (handleInv G x)) else Θ (invFunOn G.ball (closedBall 0 1) x) with hP
  have hPh : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 → P (G.handle q) = collarMap T 0 (M q) :=
    fun q h1 h2 => by
      rw [hP]
      simp only
      rw [if_pos ⟨q, ⟨mem_ball_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, rfl⟩,
        handleInv_handle G h1.le h2]
  have hnot : ∀ p, ‖p‖ ≤ 1 → G.ball p ∉ G.handle '' freeBox := fun p hp ⟨q, ⟨h1, h2⟩, e⟩ =>
    G.ball_ne_handle hp (mem_ball_zero_iff.1 h1) (mem_closedBall_zero_iff.1 h2) e.symm
  have hPb : ∀ p, ‖p‖ ≤ 1 → P (G.ball p) = Θ p := fun p hp => by
    rw [hP]
    simp only
    rw [if_neg (hnot p hp), G.injOn_ball.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hp)]
  refine ⟨P, hPh, fun p p' hp hp' => ⟨by rw [hPb p hp]; exact (hΘle p).2 hp, fun e => ?_⟩,
    fun x hx hM0 hxr => ?_⟩
  · rw [hPb p hp, hPb p' hp'] at e
    exact hΘi e
  rcases G.interior_cases hx with ⟨p, hp, rfl⟩ | ⟨a, b, hb, rfl⟩ | ⟨q, h1, h2, rfl⟩
  · -- in the open ball
    have hinv := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball
      (G.injOn_ball.mono ball_subset_closedBall) (mem_ball_zero_iff.2 hp)
      (isLocalDiffeomorphAt_ball G hp)
    refine contMDiffAt_and_injective_of_eventuallyEq hinv hΘ.contDiffAt (hΘd _).1 ?_
    filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball
      fun y hy => isLocalDiffeomorphAt_ball G (mem_ball_zero_iff.1 hy)).mem_nhds
      ⟨p, mem_ball_zero_iff.2 hp, rfl⟩] with y hy
    obtain ⟨p', hp', rfl⟩ := hy
    rw [hPb p' (mem_ball_zero_iff.1 hp').le, comp_apply,
      (G.injOn_ball.mono ball_subset_closedBall).leftInvOn_invFunOn hp']
  · -- on the seam
    obtain ⟨hxO, hev⟩ := hband a b (hxr a b hb.le rfl)
    refine contMDiffAt_and_injective_of_eventuallyEq (hLd _ hxO) hΘ.contDiffAt (hΘd _).1 ?_
    have hx' : G.handle ((a : ℂ), b) = G.ball (tubePoint T (a, b)) :=
      (G.ball_tubePoint hb.le).symm
    have hbox : G.ball (tubePoint T (a, b)) ∈ G.handle '' closedBox :=
      ⟨((a : ℂ), b), ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_zero_iff.2 hb.le⟩,
        hx'⟩
    have hnear : ∀ᶠ y in 𝓝 (G.ball (tubePoint T (a, b))), y ∈ G.handle '' closedBox →
        (1 / 2 ≤ ‖(handleInv G y).1‖ ∧ (‖(handleInv G y).1‖ ≤ 1 → ‖(handleInv G y).2‖ ≤ 1 →
          G.handle (handleInv G y) ∈ O ∧
            Θ (L (G.handle (handleInv G y))) = collarMap T 0 (handleInv G y))) := by
      have hc := (continuousOn_handleInv G _ hbox).tendsto
      rw [← hx', handleInv_handle G a.norm_coe.le hb.le] at hc
      rw [← eventually_nhdsWithin_iff, ← hx']
      exact (hc.eventually ((continuousAt_const.eventually_lt continuous_fst.norm.continuousAt
        (show (1 / 2 : ℝ) < ‖((a : ℂ), b).1‖ by simp only [Circle.norm_coe]; norm_num)).and hev)).mono
        fun y hy => ⟨hy.1.le, hy.2⟩
    filter_upwards [hnear, hO.mem_nhds hxO] with y hy hyO
    by_cases hyf : y ∈ G.handle '' freeBox
    · obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hyf
      have h1' := mem_ball_zero_iff.1 h1
      have h2' := mem_closedBall_zero_iff.1 h2
      obtain ⟨hhalf, heq⟩ := hy ⟨q, ⟨ball_subset_closedBall h1, h2⟩, rfl⟩
      rw [handleInv_handle G h1'.le h2'] at hhalf heq
      rw [hPh q h1' h2', hMid q hhalf, comp_apply, (heq h1'.le h2').2]
    · obtain ⟨p', hp', rfl⟩ : ∃ p, ‖p‖ ≤ 1 ∧ G.ball p = y := by
        rcases G.exists_ball_or_handle y with h | ⟨q, h1, h2, rfl⟩
        · exact h
        · rcases h1.lt_or_eq with h | h
          · exact absurd ⟨q, ⟨mem_ball_zero_iff.2 h, mem_closedBall_zero_iff.2 h2⟩, rfl⟩ hyf
          · exact ⟨_, (norm_tubePoint T _).le,
              G.ball_tubePoint (a := ⟨q.1, mem_sphere_zero_iff_norm.2 h⟩) (b := q.2) h2⟩
      rw [hPb p' hp', comp_apply, hLg p' (mem_closedBall_zero_iff.2 hp') hyO]
  · -- in the open handle
    have hxo : G.handle q ∈ G.handle '' openBox :=
      ⟨q, ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩, rfl⟩
    have hne := hM0 q h1 h2.le rfl
    have hlt : ‖(M q).1‖ < 2 := (hMlt q h1).trans one_lt_two
    have hf : ContDiffAt ℝ ∞ (collarMap T 0 ∘ M) q :=
      (contDiffAt_collarMap T 0 hne).comp q hM.contDiffAt
    have hfi : Injective (fderiv ℝ (collarMap T 0 ∘ M) q) := by
      rw [fderiv_comp q ((contDiffAt_collarMap T 0 hne).differentiableAt (by simp))
        (hM.differentiable (by simp) q)]
      exact (bijective_fderiv_collarMap T 0 hne hlt).1.comp (hMi q)
    rw [← handleInv_handle G h1.le h2.le] at hf hfi
    refine contMDiffAt_and_injective_of_eventuallyEq (isLocalDiffeomorphAt_handleInv G hxo) hf hfi ?_
    filter_upwards [(isOpen_image_openBox G).mem_nhds hxo] with y hy
    obtain ⟨q', ⟨h1', h2'⟩, rfl⟩ := hy
    rw [hPh q' (mem_ball_zero_iff.1 h1') (mem_ball_zero_iff.1 h2').le, comp_apply, comp_apply,
      handleInv_handle G (mem_ball_zero_iff.1 h1').le (mem_ball_zero_iff.1 h2').le]

end Kirby.ExoticTrace

end
