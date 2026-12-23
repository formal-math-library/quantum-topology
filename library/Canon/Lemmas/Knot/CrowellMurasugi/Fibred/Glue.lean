/-
A link whose exterior has a regular circle-valued map that turns once around each meridian has a
binding function.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AngleLift
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Criterion
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# From a map of the exterior to a binding function

Let `T` be a tube of a link `L` of the 3-sphere and `P` a function of modulus one on the exterior,
smooth off the closed tube with angle without critical points there, smooth up to the boundary
tori with angle regular along them, and turning once around each meridian.  Capping `P` off in
each solid torus gives a complex function on the sphere that vanishes exactly on the link and
has regular angle; extended radially to `ℝ⁴` it is a binding function of the link.

## Main results

* `Knot.exists_radialExtension`: the radial extension of a smooth function on the sphere.
* `Knot.Link.exists_isBindingFunction_of_exteriorAngle`: the binding function.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **Radial extension.**  A smooth function on the 3-sphere extends to a smooth function on
`ℝ⁴` that is constant on the rays near the sphere. -/
theorem exists_radialExtension {g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ} (hg : ContMDiff
    (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) :
    ∃ Φ : (EuclideanSpace ℝ (Fin 4)) → ℂ, ContDiff ℝ ∞ Φ ∧ (∀ x : (sphere (0 : EuclideanSpace ℝ
        (Fin 4)) 1), Φ x = g x) ∧ ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), fderiv ℝ Φ x x =
        0 := by
  classical
  set base : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  set nu : (EuclideanSpace ℝ (Fin 4)) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun y =>
    if h : y = 0 then base else ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩ with hnu
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hO : ∀ y : O, (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun y => y.2
  have hnuv : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → (nu y : EuclideanSpace ℝ (Fin 4)) = ‖y‖⁻¹ •
      y := fun hy => by simp [hnu, hy]
  have hnus : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ≠ 0 → ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin
      4))) (𝓡 3) ∞ nu y := fun {y} hy => by
    refine (contMDiffAt_subtype_iff (U := O) (x := ⟨y, hy⟩)).1 (ContMDiff.contMDiffAt ?_)
    have h : ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) ∞ fun u :
        O => ‖(u : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (u : EuclideanSpace ℝ (Fin 4)) := fun u =>
      (contMDiffAt_subtype_iff (U := O) (x := u) (f := fun y : (EuclideanSpace ℝ (Fin 4)) => ‖y‖⁻¹
          • y)).2
        ((((contDiffAt_norm ℝ (hO u)).inv (norm_ne_zero_iff.2 (hO u))).smul
          contDiffAt_id).contMDiffAt)
    have h' := h.codRestrict_sphere (n := 3) fun u => by
      simp [norm_smul, norm_ne_zero_iff.2 (hO u)]
    exact h'.congr fun u => Subtype.ext (hnuv (hO u))
  set χ : (EuclideanSpace ℝ (Fin 4)) → ℝ := fun y => Real.smoothTransition (4 * ‖y‖ ^ 2 - 1) with hχ
  set Φ : (EuclideanSpace ℝ (Fin 4)) → ℂ := fun y => χ y • g (nu y) with hΦ
  have hΦ0 : ∀ y : (EuclideanSpace ℝ (Fin 4)), ‖y‖ < 1 / 2 → Φ y = 0 := fun y hy => by
    have : χ y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y])
    simp [hΦ, this]
  have hΦs : ContDiff ℝ ∞ Φ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (show (0 : ℝ) < 1 / 2 by
          norm_num)] with u hu
      exact hΦ0 u (mem_ball_zero_iff.1 hu)
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contDiffAt.smul
          (contMDiffAt_iff_contDiffAt.1 (hg.contMDiffAt.comp y (hnus hy)))
  have hone : ∀ y : (EuclideanSpace ℝ (Fin 4)), 3 / 4 ≤ ‖y‖ → χ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by nlinarith)
  have hval : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = g x := fun x => by
    have hx : nu x = x := Subtype.ext (by
      rw [hnuv (ne_zero_of_mem_unit_sphere x), norm_eq_of_mem_sphere, inv_one, one_smul])
    simp [hΦ, hone x (by rw [norm_eq_of_mem_sphere]; norm_num), hx]
  refine ⟨Φ, hΦs, hval, fun x hx => ?_⟩
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hd : HasDerivAt (fun t : ℝ => Φ (t • x)) (fderiv ℝ Φ x x) 1 := by
    have h := (hΦs.differentiable (by simp) ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simpa [Function.comp_def] using h
  refine hd.unique ((hasDerivAt_const (1 : ℝ) (Φ x)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
  have hnt : ‖t • x‖ = t := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
  have hne : t • x ≠ 0 := norm_ne_zero_iff.1 (by rw [hnt]; linarith)
  have hnu' : nu (t • x) = ⟨x, hx⟩ := Subtype.ext (by
    rw [hnuv hne, hnt, smul_smul, inv_mul_cancel₀ (by linarith), one_smul])
  rw [show Φ x = g ⟨x, hx⟩ from hval ⟨x, hx⟩]
  simp [hΦ, hone _ (hnt.symm ▸ ht.le), hnu']

variable {n : ℕ}

/-- Two coordinates of one point of a tube give the same value to a periodic function. -/
theorem Tube.eq_of_apply_eq_of_periodic {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    n} (T : Tube L) {i : Fin n}
    {F : ℝ × ℂ → ℂ} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) {p q : ℝ × ℂ}
    (h : T i p = T i q) : F p = F q := by
  obtain ⟨s, w⟩ := p
  obtain ⟨t, w'⟩ := q
  obtain ⟨-, rfl, m, hm⟩ := T.injective h
  have hp : Function.Periodic (fun u => F (u, w)) (2 * Real.pi) := fun u => hF u w
  have := hp.int_mul m t
  rwa [show t + m * (2 * Real.pi) = s by linarith] at this

/-- Four vectors, the middle two written in the frame of the last three: the determinant. -/
theorem det_frame_expand (x D₁ D₂ D₃ : EuclideanSpace ℝ (Fin 4)) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    (Matrix.of ![x.ofLp, (a₀ • x + a₁ • D₁ + a₂ • D₂ + a₃ • D₃).ofLp,
      (b₀ • x + b₁ • D₁ + b₂ • D₂ + b₃ • D₃).ofLp, D₁.ofLp]).det =
      (a₂ * b₃ - a₃ * b₂) *
        (Matrix.of fun (a b : Fin 4) => (![x, D₁, D₂, D₃] a) b).det := by
  rw [Tube.det_rows]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **A link with a regular circle-valued map on its exterior has a binding function.**  Let `T` be
a tube of a link of the 3-sphere, all components with the same orientation sign, and `P` a function
of modulus one on the exterior that is smooth off the closed tube with regular angle, smooth up to
the boundary tori with angle regular along them, and turns once along each meridian.  Then the link
has a binding function. -/
theorem Link.exists_isBindingFunction_of_exteriorAngle
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hn : 0 < n) (T : Tube L)
    {P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hPc : ContinuousOn P T.exterior)
    (hP1 : ∀ x ∈ T.exterior, ‖P x‖ = 1)
    (hPs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ P T.closedTubeᶜ)
    (hPreg : ∀ x ∈ T.closedTubeᶜ, ∃ v : TangentSpace (𝓡 3) x,
      (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P (T i (q.1, Complex.exp q.2)))
      {q | 0 ≤ q.2.re})
    (htan : ∀ i, ∀ q : ℝ × ℂ, q.2.re = 0 → ∃ v : ℝ × ℂ, v.2.re = 0 ∧
      (conj (P (T i (q.1, Complex.exp q.2))) * fderivWithin ℝ
        (fun q : ℝ × ℂ => P (T i (q.1, Complex.exp q.2))) {q | 0 ≤ q.2.re} q v).im ≠ 0)
    (hdeg : ∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + 2 * Real.pi ∧
      ∀ s : ℝ, P (T i (0, Complex.exp (s * Complex.I))) = Complex.exp (θ s * Complex.I))
    (hsign : ∀ i j, 0 < Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) *
      Tube.frameDet (fun p => (T j p : EuclideanSpace ℝ (Fin 4))) (0, 0)) :
    ∃ Φ, L.IsBindingFunction Φ := by
  classical
  have hout : ∀ {i p}, 1 < ‖(p : ℝ × ℂ).2‖ → T i p ∈ T.closedTubeᶜ := fun {i p} hp h => by
    obtain ⟨j, ⟨s, w⟩, ⟨-, hw⟩, h'⟩ := mem_iUnion.1 h
    rw [(T.injective (show T j (s, w) = T i (p.1, p.2) from h')).2.1] at hw
    exact (mem_closedBall_zero_iff.1 hw).not_gt hp
  have hcap : ∀ i, ∃ (k : ℤ) (b c : ℝ) (F : ℝ × ℂ → ℂ), 1 < b ∧ b < c ∧ ContDiff ℝ ∞ F ∧
      (∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) ∧ (∀ p, F p = 0 ↔ p.2 = 0) ∧
      (∀ t v, fderiv ℝ F (t, 0) v = Complex.exp ((k * t : ℝ) * Complex.I) * v.2) ∧
      (∀ p : ℝ × ℂ, b ≤ ‖p.2‖ → F p = P (T i p)) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ c → ∃ v, (conj (F p) * fderiv ℝ F p v).im ≠ 0 := fun i => by
    refine exists_angleCap (G := fun p => P (T i p)) (fun t w => by rw [T.periodic])
      (hPc.comp (T.contMDiff i).continuous.continuousOn fun p hp => T.apply_mem_exterior_iff.2 hp)
      (fun p hp => hP1 _ (T.apply_mem_exterior_iff.2 hp)) ?_ (hdeg i) (hb i) (htan i)
    exact contMDiffOn_iff_contDiffOn.1
      (hPs.comp (T.contMDiff_self i).contMDiffOn fun p hp => hout hp)
  choose k b c F hb1 hbc hFs hFper hF0 hFd hFG hFreg using hcap
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ)
      (b i)) with hKdef
  have hKcl : IsClosed K := by
    refine (isCompact_iUnion fun i => ?_).isClosed
    have h : T i '' (univ ×ˢ closedBall (0 : ℂ) (b i)) =
        T i '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) (b i)) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
      rw [zero_add] at hm
      have hp : Function.Periodic (fun u => T i (u, w)) (2 * Real.pi) := fun u => T.periodic i u w
      exact ⟨(t + m • (2 * Real.pi), w), ⟨⟨hm.1, hm.2.le⟩, hw⟩, hp.zsmul m t⟩
    rw [h]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.contMDiff i).continuous
  have hKsub : T.closedTube ⊆ K := iUnion_mono fun i =>
    image_mono (prod_mono Subset.rfl (closedBall_subset_closedBall (hb1 i).le))
  -- the function on the sphere
  set g : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ := fun x => if h : ∃ i p, ‖(p : ℝ × ℂ).2‖ <
      c i ∧ T i p = x then
    F h.choose h.choose_spec.choose else P x with hg
  have hgT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < c i → g (T i p) = F i p := fun i p hp => by
    have h : ∃ j q, ‖(q : ℝ × ℂ).2‖ < c j ∧ T j q = T i p := ⟨i, p, hp, rfl⟩
    simp only [hg, dif_pos h]
    obtain ⟨-, he⟩ := h.choose_spec.choose_spec
    have hij : h.choose = i := (T.injective (s := h.choose_spec.choose.1)
      (w := h.choose_spec.choose.2) (t := p.1) (w' := p.2) he).1
    generalize h.choose_spec.choose = q at he
    generalize h.choose = j at hij he
    subst hij
    exact T.eq_of_apply_eq_of_periodic (hFper _) he
  have hgK : ∀ x ∉ K, g x = P x := fun x hx => by
    by_cases h : ∃ i p, ‖(p : ℝ × ℂ).2‖ < c i ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hgT i p hp, hFG]
      by_contra hcon
      exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hcon).le⟩,
        rfl⟩)
    · simp only [hg, dif_neg h]
  have hcases : ∀ x, (∃ i p, ‖(p : ℝ × ℂ).2‖ < c i ∧ T i p = x) ∨ x ∉ K := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl ⟨i, p, (mem_closedBall_zero_iff.1 hp).trans_lt (hbc i), rfl⟩
    · exact Or.inr hx
  have hevT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < c i → ∀ᶠ q in 𝓝 p, g (T i q) = F i q := fun i p hp =>
    ((isOpen_lt continuous_snd.norm continuous_const).eventually_mem hp).mono fun q hq => hgT i q hq
  have hevK : ∀ x ∉ K, g =ᶠ[𝓝 x] P := fun x hx =>
    (hKcl.isOpen_compl.eventually_mem hx).mono fun y hy => hgK y hy
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g := fun x => by
    rcases hcases x with ⟨i, p, hp, rfl⟩ | hx
    · exact Manifold.contMDiffAt_of_comp_eventuallyEq (f' := F i) (by simp)
        ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
        (hFs i).contMDiff.contMDiffAt (hevT i p hp)
    · exact ((hPs x fun h => hx (hKsub h)).contMDiffAt
        (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
          fun h => hx (hKsub h))).congr_of_eventuallyEq (hevK x hx)
  obtain ⟨Φ, hΦ, hΦg, hrad⟩ := exists_radialExtension hgs
  have hzero : ∀ x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 ↔ x ∈ L.carrier :=
      fun x => by
    rw [hΦg]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases x with ⟨i, ⟨t, w⟩, hp, rfl⟩ | hx
      · rw [hgT i _ hp, hF0] at h
        obtain rfl : w = 0 := h
        rw [T.core]
        exact L.apply_mem_carrier i t
      · rw [hgK x hx] at h
        have hxe : x ∈ T.exterior := fun h' => hx (hKsub (by rw [T.closedTube_eq]; exact Or.inl h'))
        simpa [h] using hP1 x hxe
    · obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 h
      rw [← T.core, hgT i _ (by simpa using zero_lt_one.trans ((hb1 i).trans (hbc i))), hF0]
  -- the differential in the coordinates of the tubes
  set D : Fin n → ℝ × ℂ → (ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 4))) := fun i p => fderiv ℝ (fun q =>
      (T i q : EuclideanSpace ℝ (Fin 4))) p
    with hD
  have hdT : ∀ i (p : ℝ × ℂ), ‖p.2‖ < c i →
      ∀ v, fderiv ℝ Φ (T i p) (D i p v) = fderiv ℝ (F i) p v := fun i p hp v => by
    have h := fderiv_comp p (hΦ.differentiable (by simp) (T i p : EuclideanSpace ℝ (Fin 4)))
      ((T.contDiff_coe i).differentiable (by simp) p)
    have he : (Φ ∘ fun q => (T i q : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 p] F i :=
      (hevT i p hp).mono fun q hq => (hΦg _).trans hq
    rw [he.fderiv_eq] at h
    exact (congrArg (fun A => A v) h).symm
  have hsub : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Function.Surjective
      (fderiv ℝ Φ x) := fun x hx h z => by
    obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 ((hzero ⟨x, hx⟩).1 h)
    refine ⟨D i (t, 0) (0, (Complex.exp ((k i * t : ℝ) * Complex.I))⁻¹ * z), ?_⟩
    have he : x = (T i (t, 0) : EuclideanSpace ℝ (Fin 4)) := by rw [T.core, hit]
    rw [he, hdT i _ (by simpa using zero_lt_one.trans ((hb1 i).trans (hbc i))), hFd,
      mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
  have hreg : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv
      ℝ Φ x v).im ≠ 0 := fun x hx h => by
    rcases hcases ⟨x, hx⟩ with ⟨i, p, hp, hpx⟩ | hxK
    · have he : x = (T i p : EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val hpx.symm
      rw [he] at h ⊢
      rw [hΦg, hgT i p hp] at h ⊢
      obtain ⟨v, hv⟩ := hFreg i p (fun h0 => h ((hF0 i p).2 h0)) hp.le
      exact ⟨D i p v, by rwa [hdT i p hp]⟩
    · obtain ⟨u, hu⟩ := hPreg ⟨x, hx⟩ fun h' => hxK (hKsub h')
      refine ⟨mfderiv (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) (Subtype.val : (sphere (0 :
          EuclideanSpace ℝ (Fin 4)) 1) → (EuclideanSpace ℝ (Fin 4))) ⟨x, hx⟩ u, ?_⟩
      have hc := mfderiv_comp (⟨x, hx⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (hΦ.differentiable (by simp) x).mdifferentiableAt
        ((contMDiff_coe_sphere (m := ∞) (n := 3) (⟨x, hx⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4))
            1))).mdifferentiableAt (by simp))
      have hev : (Φ ∘ Subtype.val : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ) =ᶠ[𝓝 ⟨x, hx⟩] P
          :=
        (hevK _ hxK).mono fun y hy => (hΦg y).trans hy
      rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hc
      rw [hΦg ⟨x, hx⟩, hgK _ hxK]
      intro h'
      refine hu (Eq.trans ?_ h')
      have e : mvfderiv (𝓡 3) P ⟨x, hx⟩ u = fderiv ℝ Φ x
          (mfderiv (𝓡 3) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 4))) (Subtype.val : (sphere (0 :
              EuclideanSpace ℝ (Fin 4)) 1) → (EuclideanSpace ℝ (Fin 4))) ⟨x, hx⟩ u) :=
        congrArg (fun A : TangentSpace (𝓡 3) (⟨x, hx⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
            →L[ℝ] ℂ => A u) hc
      exact congrArg (fun z => (conj (P ⟨x, hx⟩) * z).im) e
  -- the orientation
  have hfd : ∀ i t, 0 < Tube.frameDet (fun p => (T ⟨0, hn⟩ p : EuclideanSpace ℝ (Fin 4))) (0, 0) *
      Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (t, 0) := fun i t => by
    set f : ℝ → ℝ := fun s => Tube.frameDet (fun p => (T ⟨0, hn⟩ p : EuclideanSpace ℝ (Fin 4))) (0,
        0) *
      Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (s, 0) with hf
    have hfc : Continuous f := by
      refine continuous_const.mul ?_
      have hD' : Continuous fun s : ℝ => D i (s, 0) :=
        ((T.contDiff_coe i).continuous_fderiv (by simp)).comp (by fun_prop)
      have hv : Continuous fun s : ℝ => (T i (s, 0) : EuclideanSpace ℝ (Fin 4)) :=
        (T.contDiff_coe i).continuous.comp (by fun_prop)
      refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
      have h1 : ∀ v, Continuous fun s : ℝ => (D i (s, 0) v) b := fun v =>
        (PiLp.continuous_apply 2 _ b).comp (hD'.clm_apply continuous_const)
      fin_cases a
      · exact (PiLp.continuous_apply 2 _ b).comp hv
      · exact h1 (1, 0)
      · exact h1 (0, 1)
      · exact h1 (0, Complex.I)
    by_contra hcon
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hfc (c := (0 : ℝ))
      ⟨t, not_lt.1 hcon⟩ ⟨0, (hsign ⟨0, hn⟩ i).le⟩
    exact mul_ne_zero (T.frameDet_ne_zero ⟨0, hn⟩ _) (T.frameDet_ne_zero i _) hs
  refine ⟨Φ, hΦ, hrad, hzero, hsub, hreg, _, T.frameDet_ne_zero ⟨0, hn⟩ (0, 0),
    fun i t => ⟨_, hfd i t, fun a' b' => ?_⟩⟩
  set x : (EuclideanSpace ℝ (Fin 4)) := (L i t : EuclideanSpace ℝ (Fin 4)) with hx
  have hxT : x = (T i (t, 0) : EuclideanSpace ℝ (Fin 4)) := by rw [T.core]
  have hL' : deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t = D i (t, 0) (1, 0) :=
      by
    have h : HasDerivAt (fun s => (T i (s, 0) : EuclideanSpace ℝ (Fin 4))) (D i (t, 0) (1, 0)) t :=
        by
      have h' := ((T.contDiff_coe i).differentiable (by simp) (t, 0)).hasFDerivAt
      exact h'.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℂ))) t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    simp only [T.core] at h
    exact h.deriv
  -- decompose a vector of `ℝ⁴` at the link
  have hdec : ∀ a : (EuclideanSpace ℝ (Fin 4)), ∃ (a₀ a₁ : ℝ) (z : ℂ),
      a = a₀ • x + a₁ • D i (t, 0) (1, 0) + z.re • D i (t, 0) (0, 1) +
        z.im • D i (t, 0) (0, Complex.I) ∧
      fderiv ℝ Φ x a = Complex.exp ((k i * t : ℝ) * Complex.I) * z := fun a => by
    have hle : LinearMap.range (D i (t, 0)).toLinearMap ≤ (ℝ ∙ x)ᗮ := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hxT]
      exact T.inner_coe_fderiv_coe i (t, 0) v
    have hx0 : x ≠ 0 := ne_zero_of_mem_unit_sphere _
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rw [LinearMap.finrank_range_of_inj (T.fderiv_coe_injective i (t, 0))]
      have := Submodule.finrank_orthogonal_span_singleton (n := 3) (𝕜 := ℝ) hx0
      simp [this, Complex.finrank_real_complex])
    have hxx : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, hx, norm_eq_of_mem_sphere, one_pow]
    obtain ⟨⟨α, z⟩, hv⟩ : a - inner ℝ x a • x ∈ LinearMap.range (D i (t, 0)).toLinearMap := by
      rw [heq, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        inner_smul_right, hxx, mul_one, sub_self]
    refine ⟨inner ℝ x a, α, z, ?_, ?_⟩
    · have hsplit : ((α, z) : ℝ × ℂ) = α • ((1, 0) : ℝ × ℂ) + z.re • ((0, 1) : ℝ × ℂ) +
          z.im • ((0, Complex.I) : ℝ × ℂ) := by
        refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
      have hv' : D i (t, 0) (α, z) = a - inner ℝ x a • x := hv
      rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul] at hv'
      rw [add_assoc (inner ℝ x a • x), add_assoc (inner ℝ x a • x), hv']
      abel
    · have ha : a = inner ℝ x a • x + D i (t, 0) (α, z) := by
        change a = inner ℝ x a • x + (D i (t, 0)).toLinearMap (α, z)
        rw [hv]
        abel
      rw [ha, map_add, map_smul, hrad x (L i t).2, smul_zero, zero_add, hxT,
        hdT i _ (by simpa using zero_lt_one.trans ((hb1 i).trans (hbc i))), hFd]
  obtain ⟨a₀, a₁, za, ha, hΦa⟩ := hdec a'
  obtain ⟨b₀, b₁, zb, hb', hΦb⟩ := hdec b'
  rw [hL', hΦa, hΦb]
  conv_lhs => rw [ha, hb']
  rw [det_frame_expand, map_mul, mul_mul_mul_comm, Complex.conj_mul',
    Complex.norm_exp_ofReal_mul_I]
  simp only [Complex.ofReal_one, one_pow, one_mul, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, hxT]
  change _ = _ * (Matrix.of fun (a b : Fin 4) =>
    (![(T i (t, 0) : EuclideanSpace ℝ (Fin 4)), D i (t, 0) (1, 0), D i (t, 0) (0, 1),
      D i (t, 0) (0, Complex.I)] a) b).det * _
  ring

end Knot
