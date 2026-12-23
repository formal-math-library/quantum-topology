/-
The pairing of two maps of a closed surface to the circle has the parity of the number of their
common points over minus one.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Lemmas.Topology.CircleSignChanges
import Mathlib.Topology.Covering.Basic

/-!
# The parity of the pairing

Two smooth maps of a closed oriented surface to the circle have a whole pairing.  If their
differentials are independent wherever both maps are `-1`, the number of these points has the
parity of the pairing: one counts them on the circles of a regular level close to `-1` of the first
map, where the second one has degrees.  So the pairing on the fibre of three maps of odd degree is
odd.

## Main results

* `FurtherProofs.PropertyP.HasDegree.even_ncard_add`: the parity of a degree.
* `FurtherProofs.PropertyP.even_ncard_add_of_circlePairing_eq`: the parity of the pairing.
* `FurtherProofs.PropertyP.IsOddFibre.exists_odd_circlePairing_eq`
-/

noncomputable section

open Set Filter Topology Function Complex
open scoped Manifold ContDiff Real
open Canon.IsAnnularBand (dualMap)

namespace FurtherProofs.PropertyP

/-- A function that is injective near a point takes values on both sides of its value there. -/
theorem exists_lt_and_gt_of_injOn {θ : ℝ → ℝ} (hθ : Continuous θ) {t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (hi : InjOn θ U) : (∃ x ∈ U, θ x < θ t) ∧ ∃ x ∈ U, θ t < θ x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  rw [Real.closedBall_eq_Icc] at hεU
  have h1 : t - ε ≤ t + ε := by linarith
  rcases hθ.continuousOn.strictMonoOn_of_injOn_Icc' h1 (hi.mono hεU) with h | h
  · exact ⟨⟨t - ε, hεU ⟨le_rfl, h1⟩, h ⟨le_rfl, h1⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩,
      t + ε, hεU ⟨h1, le_rfl⟩, h ⟨by linarith, by linarith⟩ ⟨h1, le_rfl⟩ (by linarith)⟩
  · exact ⟨⟨t + ε, hεU ⟨h1, le_rfl⟩, h ⟨by linarith, by linarith⟩ ⟨h1, le_rfl⟩ (by linarith)⟩,
      t - ε, hεU ⟨le_rfl, h1⟩, h ⟨le_rfl, h1⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩

/-- **The parity of a degree**: a map to the circle which is injective along a simple closed curve
near each point where it is `-1` has a degree of the parity of the number of these points. -/
theorem HasDegree.even_ncard_add {X : Type*} {f : X → ℂ} {c : ℝ → X} {n : ℤ}
    (h : HasDegree f c n) (hp : Periodic c 1) (hi : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k)
    (hfin : {x | x ∈ range c ∧ f x = -1}.Finite)
    (hloc : ∀ t, f (c t) = -1 → ∃ U ∈ 𝓝 t, InjOn (fun s => f (c s)) U) :
    Even (({x | x ∈ range c ∧ f x = -1}.ncard : ℤ) + n) := by
  obtain ⟨θ, hθ, hθ1, hfθ⟩ := h
  let g : ℝ → ℝ := fun t => Real.cos (θ t * π)
  have hg : Continuous g := Real.continuous_cos.comp (hθ.mul continuous_const)
  have hg0 (t) : g t = 0 ↔ f (c t) = -1 := by
    rw [hfθ, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int, Real.cos_eq_zero_iff]
    refine exists_congr fun k => ?_
    rw [show π * I + k * (2 * π * I) = ((2 * k + 1) * π / 2 * 2 : ℝ) * I by push_cast; ring,
      show 2 * π * θ t * I = (θ t * π * 2 : ℝ) * I by push_cast; ring,
      mul_left_inj' I_ne_zero, ofReal_inj, mul_left_inj' two_ne_zero]
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ 0 := by
    by_contra! h0
    obtain ⟨U, hU, hUi⟩ := hloc 0 ((hg0 0).1 (h0 0))
    have h1 : U.Subsingleton := fun s hs t ht =>
      hUi hs ht (((hg0 s).1 (h0 s)).trans ((hg0 t).1 (h0 t)).symm)
    exact (infinite_of_mem_nhds 0 hU) h1.finite
  have ha1 : g (a + 1) = (-1) ^ n * g a := by
    simp only [g, hθ1, add_mul, Real.cos_add_int_mul_pi]
  have ha1' : g (a + 1) ≠ 0 := by
    rw [ha1]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) ha
  have hbij : BijOn c {t | t ∈ Icc a (a + 1) ∧ g t = 0} {x | x ∈ range c ∧ f x = -1} := by
    refine ⟨fun t ht => ⟨mem_range_self t, (hg0 t).1 ht.2⟩, ?_, ?_⟩
    · intro s hs t ht hst
      obtain ⟨k, hk⟩ := hi s t hst
      have hs1 : a < s := hs.1.1.lt_of_ne fun e => ha (e ▸ hs.2)
      have ht1 : a < t := ht.1.1.lt_of_ne fun e => ha (e ▸ ht.2)
      have h1 : (k : ℝ) < 1 := by linarith [ht.1.2]
      have h2 : (-1 : ℝ) < k := by linarith [hs.1.2]
      have h3 : k = 0 := by
        have h4 : k < 1 := by exact_mod_cast h1
        have h5 : -1 < k := by exact_mod_cast h2
        omega
      rw [hk, h3, Int.cast_zero, add_zero]
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      have h1 : c (s - ⌊s - a⌋) = c s := by simpa using hp.sub_int_mul_eq ⌊s - a⌋ (x := s)
      exact ⟨s - ⌊s - a⌋, ⟨⟨by linarith [Int.floor_le (s - a)],
        by linarith [Int.lt_floor_add_one (s - a)]⟩, (hg0 _).2 (by rw [h1, hs])⟩, h1⟩
  have h1 := Surface.TorusEven.neg_one_pow_mul_pos_of_sign_changes hg ha _ (a + 1) (by linarith)
    ha1' ?_ rfl ?_
  · rw [ha1, hbij.ncard_eq] at h1
    by_contra h2
    have h3 : (-1 : ℝ) ^ {x | x ∈ range c ∧ f x = -1}.ncard * (-1) ^ n = -1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), (Int.not_even_iff_odd.1 h2).neg_one_zpow]
    rw [show ∀ u v w : ℝ, u * w * (v * w) = u * v * (w * w) by intros; ring, h3] at h1
    nlinarith [mul_self_nonneg (g a)]
  · exact hbij.finite_iff_finite.2 hfin
  · intro t _ ht0 U hU
    obtain ⟨V, hV, hVi⟩ := hloc t ((hg0 t).1 ht0)
    have hW : {s | |θ s - θ t| < 1} ∈ 𝓝 t :=
      (by fun_prop : Continuous fun s => |θ s - θ t|).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have hadd (x) : g x = -(Real.sin (θ t * π) * Real.sin ((θ x - θ t) * π)) := by
      have h2 := Real.cos_add (θ t * π) ((θ x - θ t) * π)
      rw [show Real.cos (θ t * π) = 0 from ht0, ← add_mul, add_sub_cancel] at h2
      simpa using h2
    have hsin : Real.sin (θ t * π) ≠ 0 := fun h => by
      have h2 := Real.sin_sq_add_cos_sq (θ t * π)
      rw [h, show Real.cos (θ t * π) = 0 from ht0] at h2
      norm_num at h2
    obtain ⟨⟨x, ⟨⟨hxU, -⟩, hx1⟩, hx⟩, y, ⟨⟨hyU, -⟩, hy1⟩, hy⟩ := exists_lt_and_gt_of_injOn hθ
      (inter_mem (inter_mem hU hV) hW) fun s hs s' hs' hss => hVi hs.1.2 hs'.1.2 (by
        simp only [hfθ, hss])
    have hx3 : |θ x - θ t| < 1 := hx1
    have hy3 : |θ y - θ t| < 1 := hy1
    have hx2 : Real.sin ((θ x - θ t) * π) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, (abs_lt.1 hx3).1])
    have hy2 : 0 < Real.sin ((θ y - θ t) * π) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, (abs_lt.1 hy3).2])
    rcases hsin.lt_or_gt with h | h
    · exact ⟨⟨y, hyU, by rw [hadd]; nlinarith⟩, x, hxU, by rw [hadd]; nlinarith⟩
    · exact ⟨⟨x, hxU, by rw [hadd]; nlinarith⟩, y, hyU, by rw [hadd]; nlinarith⟩

/-- A continuous map of a compact space that is a local homeomorphism near a fibre takes the values
close by as often, and is a local homeomorphism there. -/
theorem exists_isLocalHomeomorphOn_ncard {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) {y : Y}
    (h : IsLocalHomeomorphOn f (f ⁻¹' {y})) :
    ∃ U ∈ 𝓝 y, IsLocalHomeomorphOn f (f ⁻¹' U) ∧ ∀ z ∈ U, (f ⁻¹' {z}).Finite ∧
      (f ⁻¹' {z}).ncard = (f ⁻¹' {y}).ncard := by
  have h1 : IsEvenlyCovered f y (f ⁻¹' {y}) := IsCoveringMapOn.of_isLocalHomeomorphOn hf h y rfl
  have hfin : (f ⁻¹' {y}).Finite := (isClosed_singleton.preimage hf).isCompact.finite ⟨h1.1⟩
  obtain ⟨hI, U, hyU, hU, hfU, H, hH⟩ := h1
  have h2 : ∀ z ∈ U, IsEvenlyCovered f z (f ⁻¹' {y}) := fun z hz => ⟨hI, U, hz, hU, hfU, H, hH⟩
  refine ⟨U, hU.mem_nhds hyU, IsCoveringMapOn.isLocalHomeomorphOn fun z hz =>
    (h2 z hz).to_isEvenlyCovered_preimage, fun z hz => ⟨?_, ?_⟩⟩
  · have := hfin.to_subtype
    exact Finite.of_equiv _ (h2 z hz).fiberHomeomorph.toEquiv
  · exact (Nat.card_congr (h2 z hz).fiberHomeomorph.toEquiv).symm

/-- The imaginary part is a local homeomorphism of the circle near `-1`. -/
theorem isLocalHomeomorphOn_im : IsLocalHomeomorphOn (fun z : Circle => (z : ℂ).im) {-1} := by
  have h1 : IsLocalHomeomorphOn (fun t : ℝ => ((Circle.exp t : Circle) : ℂ).im) {π} := by
    have h2 : (fun t : ℝ => ((Circle.exp t : Circle) : ℂ).im) = Real.sin := funext fun t => by
      rw [Circle.coe_exp, exp_ofReal_mul_I_im]
    rw [h2]
    rintro _ rfl
    have h3 := (Real.hasStrictDerivAt_sin π).hasStrictFDerivAt_equiv (by simp)
    exact ⟨h3.toOpenPartialHomeomorph Real.sin, h3.mem_toOpenPartialHomeomorph_source, rfl⟩
  have h4 := IsLocalHomeomorphOn.of_comp_right (g := fun z : Circle => (z : ℂ).im) h1
    (isLocalHomeomorph_circleExp.isLocalHomeomorphOn)
  rwa [image_singleton, Circle.exp_eq_neg_one_iff.2 ⟨0, by ring⟩] at h4

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {a b E : N → ℂ}
  {J : S × ℝ → N} {ρ : ℝ}

/-- Directions in which a function of the height of a collar does not change are directions of the
surface. -/
theorem IsCollar.exists_mfderiv_eq (hJ : IsCollar E J ρ) {s : S} {g : N → ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (J (s, 0))) {φ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c 0)
    (hc : c ≠ 0) (hgφ : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, g (J (s, t)) = φ t)
    {w : TangentSpace (𝓡 3) (J (s, 0))} (hw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (J (s, 0)) w = (0 : ℝ)) :
    ∃ v, mfderiv (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s v = w := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hJs := hJ.isLocalDiffeomorphAt s 0 h0
  have hJd := (hJs.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨⟨v, τ⟩, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv hJs (by simp)).2 w
  have h1 := hφ.hasFDerivAt.hasMFDerivAt.comp (s, (0 : ℝ))
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (s, (0 : ℝ)))
  have h2 : φ ∘ Prod.snd =ᶠ[𝓝 (s, (0 : ℝ))] g ∘ J := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds h0.1 h0.2)] with p hp
    exact (hgφ p.1 p.2 hp).symm
  have h3 : τ * c = 0 := (DFunLike.congr_fun (hasMFDerivAt_unique
    (h1.congr_of_eventuallyEq h2.symm) (hg.hasMFDerivAt.comp (s, (0 : ℝ)) hJd)) (v, τ)).trans hw
  obtain rfl := (mul_eq_zero.1 h3).resolve_right hc
  exact ⟨v, DFunLike.congr_fun (hJd.comp s ((hasMFDerivAt_id (I := 𝓡 2) s).prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) 0 s))).mfderiv v⟩

/-- The maps `a` and `b` have surjective differential together along the fibre, where they are
both `-1`. -/
theorem IsOddFibre.surjective_mfderiv_comp (H : IsOddFibre a b E) (hJ : IsCollar E J ρ) {s : S}
    (h1 : a (J (s, 0)) = -1) (h2 : b (J (s, 0)) = -1) :
    Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((a (J (y, 0))).im, (b (J (y, 0))).im)) s) := by
  intro u
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hE1 : E (J (s, 0)) = 1 := by simp [hJ.apply_eq s 0 h0]
  let F : N → ℝ × ℝ × ℝ := fun y => ((a y).im, (b y).im, (E y).im)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F :=
    (imCLM.contDiff.contMDiff.comp H.contMDiff_left).prodMk_space
      ((imCLM.contDiff.contMDiff.comp H.contMDiff_right).prodMk_space
        (imCLM.contDiff.contMDiff.comp H.contMDiff))
  have hFs := (hF.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt
  obtain ⟨w, hw⟩ := H.surjective_mfderiv _ hE1 h1 h2 (u.1, u.2, 0)
  have h3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.hasMFDerivAt.comp (J (s, 0)) hFs
  obtain ⟨v, rfl⟩ := hJ.exists_mfderiv_eq (s := s) (g := fun x => (E x).im) (w := w)
    h3.mdifferentiableAt (Real.hasDerivAt_sin 0) (by simp)
    (fun s t ht => by rw [hJ.apply_eq s t ht, exp_ofReal_mul_I_im])
    ((DFunLike.congr_fun h3.mfderiv w).trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hw))
  have h4 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.hasMFDerivAt.comp (J (s, 0)) hFs
  have h5 := h4.comp s ((hJ.contMDiff.comp (contMDiff_id.prodMk
    contMDiff_const)).mdifferentiableAt (x := s) (by simp)).hasMFDerivAt
  exact ⟨v, (DFunLike.congr_fun h5.mfderiv v).trans
    (congrArg (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) hw)⟩

variable [IsManifold (𝓡 2) ∞ S] {α β : C(S, Circle)}

/-- Two smooth maps of a surface to the circle are a local homeomorphism together near the points
where both are `-1`, if the differential of the pair is surjective there. -/
theorem isLocalHomeomorphOn_prodMk (hα : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (α s : ℂ))
    (hβ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (β s : ℂ))
    (hr : ∀ s, α s = -1 → β s = -1 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((α y : ℂ).im, (β y : ℂ).im)) s)) :
    IsLocalHomeomorphOn (fun s => (α s, β s)) ((fun s => (α s, β s)) ⁻¹' {(-1, -1)}) := by
  have hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => ((α y : ℂ).im, (β y : ℂ).im) :=
    (imCLM.contDiff.contMDiff.comp hα).prodMk_space (imCLM.contDiff.contMDiff.comp hβ)
  refine IsLocalHomeomorphOn.of_comp_left (g := Prod.map (fun z : Circle => (z : ℂ).im)
    fun z : Circle => (z : ℂ).im) ?_ ?_ fun s _ => by fun_prop
  · refine IsLocalHomeomorphOn.mk _ _ fun s hs => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    have h3 := hr s h1 h2
    have h4 : Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((α y : ℂ).im, (β y : ℂ).im)) s) := by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((α y : ℂ).im, (β y : ℂ).im)) s
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
        (by simp)).2 h3, h3⟩
    obtain ⟨Φ, hs, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      (BoundarylessManifold.isInteriorPoint) (.of_forall fun y => hG y) h4
    exact ⟨Φ.toOpenPartialHomeomorph, hs, hΦ⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hs
    obtain ⟨Φ, hΦ, h⟩ := isLocalHomeomorphOn_im (-1) rfl
    refine ⟨Φ.prod Φ, ?_, ?_⟩
    · rw [hs]
      exact ⟨hΦ, hΦ⟩
    · rw [h]
      rfl

/-- A smooth map of a surface to the circle has regular values as close to `-1` as we like. -/
theorem exists_regularValue_lt [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
    (hα : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (α s : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, |c - 1 / 2| < ε ∧ ∀ x, α x = Circle.exp (2 * π * c) →
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (Canon.offValue α c y).im) x ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk0 : (0 : ℝ) < 2 * k + 1 := by positivity
  have hpow : ContDiff ℝ ∞ fun z : ℂ => z ^ (2 * k + 1) := contDiff_id.pow _
  have hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => ((α ^ (2 * k + 1) : C(S, Circle)) s : ℂ) :=
    hpow.contMDiff.comp hα
  obtain ⟨c, hc, hr⟩ := Canon.exists_regularValue_offValue
    { carrier := S, orientation := o.toOther } (θ := α ^ (2 * k + 1)) hθ
  have h1 : Circle.exp (2 * π * (1 / 2 + (c - 1 / 2) / (2 * k + 1))) ^ (2 * k + 1) =
      Circle.exp (2 * π * c) := by
    rw [← Circle.exp_nsmul, Circle.exp_eq_exp]
    refine ⟨k, ?_⟩
    rw [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h2 : Canon.offValue (α ^ (2 * k + 1) : C(S, Circle)) c =
      fun y => Canon.offValue α (1 / 2 + (c - 1 / 2) / (2 * k + 1)) y ^ (2 * k + 1) := by
    funext y
    simp only [Canon.offValue, ← h1, ContinuousMap.pow_apply, ← div_pow, Circle.coe_pow]
  refine ⟨1 / 2 + (c - 1 / 2) / (2 * k + 1), ?_, fun x hx h0 => ?_⟩
  · rw [add_sub_cancel_left, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
    have h3 : 1 < ε * k := by rwa [inv_lt_iff_one_lt_mul₀ hε, mul_comm] at hk
    linarith
  · have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
        (Canon.offValue α (1 / 2 + (c - 1 / 2) / (2 * k + 1))) := by
      rw [Canon.offValue_eq]
      exact (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun z : ℂ => z * _).contMDiff.comp hα
    have h4 := h3.mdifferentiableAt (x := x) (by simp)
    have h5 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ)
        (Canon.offValue α (1 / 2 + (c - 1 / 2) / (2 * k + 1))) x = 0 := by
      by_contra h6
      refine mfderiv_im_ne_zero h4 (fun y => Circle.norm_coe _) ?_ h6 h0
      rw [Canon.offValue_eq_one_iff.2 hx, one_im]
    refine hr x ?_ ?_
    · rw [ContinuousMap.pow_apply, hx, h1]
    · rw [h2]
      have h7 := ((imCLM.hasFDerivAt.comp _ ((hpow.differentiable (by simp)
        (Canon.offValue α (1 / 2 + (c - 1 / 2) / (2 * k + 1)) x)).hasFDerivAt)).hasMFDerivAt.comp x
          h4.hasMFDerivAt).mfderiv
      rw [h5] at h7
      exact h7.trans (ContinuousLinearMap.comp_zero _)

/-- **The parity of the pairing**: the number of points of a closed surface where two smooth maps
to the circle are both `-1`, with surjective differential, has the parity of their pairing. -/
theorem even_ncard_add_of_circlePairing_eq [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {a b : S → ℂ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a)
    (ha1 : ∀ s, ‖a s‖ = 1) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (hr : ∀ s, a s = -1 → b s = -1 →
      Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun y => ((a y).im, (b y).im)) s))
    {m : ℤ} (hm : circlePairing o a b = m) :
    Even (({s | a s = -1 ∧ b s = -1}.ncard : ℤ) + m) := by
  let α : C(S, Circle) := ⟨fun x => ⟨a x, mem_sphere_zero_iff_norm.2 (ha1 x)⟩,
    ha.continuous.subtype_mk _⟩
  let β : C(S, Circle) := ⟨fun x => ⟨b x, mem_sphere_zero_iff_norm.2 (hb1 x)⟩,
    hb.continuous.subtype_mk _⟩
  have hneg : ∀ {θ : C(S, Circle)} {x}, θ x = -1 ↔ (θ x : ℂ) = -1 := fun {θ x} => by
    rw [← Circle.coe_inj]
    rfl
  obtain ⟨U, hU, hloc, hcard⟩ := exists_isLocalHomeomorphOn_ncard (f := fun s => (α s, β s))
    (by fun_prop) (isLocalHomeomorphOn_prodMk (α := α) (β := β) ha hb
      fun s h1 h2 => hr s (hneg.1 h1) (hneg.1 h2))
  -- a regular value of the first map close to `-1`
  have hcont : ContinuousAt (fun c : ℝ => (Circle.exp (2 * π * c), (-1 : Circle))) (1 / 2) := by
    fun_prop
  have hπ : Circle.exp (2 * π * (1 / 2)) = -1 := Circle.exp_eq_neg_one_iff.2 ⟨0, by ring_nf⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (by rwa [hπ]))
  obtain ⟨c, hc, hreg⟩ := exists_regularValue_lt o (α := α) ha hε
  obtain ⟨hfin, hcard⟩ := hcard _ (hεU (show c ∈ Metric.ball (1 / 2) ε from hc))
  obtain ⟨n, e, he, hd, hfib, hsum⟩ := exists_circlePairing_eq_sum o (θ := α) ha hreg hb hb1
  -- the points on the circles of this level
  let Z : Fin n → Set S := fun i => {x | x ∈ range (fun t => e i (t, 0)) ∧ b x = -1}
  have hZ : (fun s => (α s, β s)) ⁻¹' {(Circle.exp (2 * π * c), -1)} = ⋃ i, Z i := by
    ext x
    rw [mem_preimage, mem_singleton_iff, Prod.mk_inj, hfib, hneg, mem_iUnion]
    exact ⟨fun ⟨⟨i, t, ht⟩, hx⟩ => ⟨i, ⟨t, ht⟩, hx⟩, fun ⟨i, ⟨t, ht⟩, hx⟩ => ⟨⟨i, t, ht⟩, hx⟩⟩
  rw [hZ] at hfin
  have hZfin : ∀ i, (Z i).Finite := fun i => hfin.subset (subset_iUnion Z i)
  have hcore : ∀ i, Continuous fun t : ℝ => e i (t, 0) := fun i =>
    (he i).contMDiff.continuous.comp (by fun_prop)
  have hper : ∀ i, Periodic (fun t : ℝ => e i (t, 0)) 1 := fun i t => (he i).periodic t 0
  have hinj : ∀ i (s t : ℝ), e i (s, 0) = e i (t, 0) → ∃ k : ℤ, t = s + k := fun i s t hst =>
    ((he i).injective_mod _ _ hst).2
  have hex : ∀ i, ∃ k : ℤ, circlePairing o (fun x => (dualMap (e i) x : ℂ)) b = k ∧
      Even (((Z i).ncard : ℤ) + k) := fun i => by
    obtain ⟨k, hk⟩ := exists_hasDegree (f := b) (c := fun t => e i (t, 0))
      (hb.continuous.comp (hcore i)) (fun t => hb1 _) (hper i)
    have h1 := hk.even_ncard_add (hper i) (hinj i) (hZfin i) fun t ht => by
      have hα (s) : α (e i (s, 0)) = Circle.exp (2 * π * c) := (hfib _).2 ⟨i, s, rfl⟩
      obtain ⟨Φ, hΦ, h⟩ := hloc (e i (t, 0)) (show (α _, β _) ∈ U by
        rw [hα, hneg.2 ht]
        exact hεU hc)
      refine ⟨(fun s => e i (s, 0)) ⁻¹' Φ.source ∩ Metric.ball t (1 / 2),
        inter_mem ((hcore i).continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ))
          (Metric.ball_mem_nhds _ (by norm_num)), fun s hs s' hs' hss => ?_⟩
      obtain ⟨l, hl⟩ := hinj i s s' (Φ.injOn hs.1 hs'.1 (by
        rw [← h]
        exact Prod.ext ((hα s).trans (hα s').symm) (Subtype.ext hss)))
      have h1 := hs.2
      have h2 := hs'.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2
      have h3 : l < 1 := by exact_mod_cast (by linarith : (l : ℝ) < 1)
      have h4 : -1 < l := by exact_mod_cast (by linarith : (-1 : ℝ) < l)
      rw [hl, show l = 0 by omega, Int.cast_zero, add_zero]
    rcases abs_eq_abs.1 (abs_circlePairing_dualMap o (he i) hb hb1 hk) with h | h
    · exact ⟨k, h, h1⟩
    · exact ⟨-k, by rw [h, Int.cast_neg], by rwa [← sub_eq_add_neg, Int.even_sub, ← Int.even_add]⟩
  choose k hk hkZ using hex
  have hsub : ∀ i, Z i ⊆ range (e i) := fun i => by
    rintro _ ⟨⟨t, rfl⟩, -⟩
    exact mem_range_self _
  have hdisj : Pairwise (Disjoint on Z) := fun i j hij => (hd hij).mono (hsub i) (hsub j)
  have hset : {s | a s = -1 ∧ b s = -1} = (fun s => (α s, β s)) ⁻¹' {(-1, -1)} := by
    ext s
    rw [mem_preimage, mem_singleton_iff, Prod.mk_inj, hneg, hneg]
    rfl
  have hm' : m = ∑ i, k i := by
    have h1 : (m : ℝ) = ∑ i, (k i : ℝ) := (hm.symm.trans hsum).trans (Finset.sum_congr rfl
      fun i _ => hk i)
    exact_mod_cast h1
  rw [hset, ← hcard, hZ, ncard_iUnion_of_finite hZfin hdisj, finsum_eq_sum_of_fintype, hm',
    Nat.cast_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_induction _ Even (fun _ _ => Even.add) Even.zero fun i _ => hkZ i

/-- **The pairing on an odd fibre is odd.** -/
theorem IsOddFibre.exists_odd_circlePairing_eq [T2Space S] [CompactSpace S]
    (H : IsOddFibre a b E) (hJ : IsCollar E J ρ) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ m : ℤ, Odd m ∧ circlePairing o (fun s => a (J (s, 0))) (fun s => b (J (s, 0))) = m := by
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have ha := H.contMDiff_left.comp hj
  have hb := H.contMDiff_right.comp hj
  obtain ⟨m, hm⟩ := exists_int_circlePairing_eq o ha (fun s => H.norm_left _) hb
    fun s => H.norm_right _
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hbij : BijOn (fun s => J (s, 0)) {s | a (J (s, 0)) = -1 ∧ b (J (s, 0)) = -1}
      {x | E x = 1 ∧ a x = -1 ∧ b x = -1} := by
    refine ⟨fun s hs => ⟨by simp [hJ.apply_eq s 0 h0], hs⟩, fun s _ t _ hst =>
      (Prod.mk.inj (hJ.injOn ⟨mem_univ s, h0⟩ ⟨mem_univ t, h0⟩ hst)).1, fun x ⟨hx, hx'⟩ => ?_⟩
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by simpa [hx] using hJ.pos)
    rw [hx, arg_one] at hs
    exact ⟨s, by simpa [hs] using hx', hs⟩
  have h := even_ncard_add_of_circlePairing_eq o ha (fun s => H.norm_left _) hb
    (fun s => H.norm_right _) (fun s => H.surjective_mfderiv_comp hJ) hm
  have h1 := H.odd_ncard
  rw [← hbij.ncard_eq] at h1
  exact ⟨m, Int.not_even_iff_odd.1 fun h2 => Nat.not_even_iff_odd.2 h1
    ((Int.even_coe_nat _).1 ((Int.even_add.1 h).2 h2)), hm⟩

end FurtherProofs.PropertyP
