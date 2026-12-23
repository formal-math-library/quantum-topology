/-
Transverse parallel copies of paired circles and the symmetry of their dual maps.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.DualMaps
import Canon.Lemmas.Surface.PairedCurves.Basic

/-!
# Dual maps of transverse circles

A map to the circle is dual to an embedded circle when it is `-1` on the circle only and its
degree along curves crossing it transversally is the signed number of crossings.  For two circles
that cross transversally these degrees are opposite.  A dual map can be taken one outside any
neighbourhood of its circle, and paired circles have parallel copies transverse to given circles.
So paired circles give loops and maps, dual to these loops, whose matrix of degrees is
antisymmetric with non-zero determinant.

## Main definitions

* `FloerAnalysis.GenusDetection.IsDualMap`

## Main results

* `FloerAnalysis.GenusDetection.IsDualMap.degree_swap`
* `FloerAnalysis.GenusDetection.exists_pairingMaps_isDualMap`
* `FloerAnalysis.GenusDetection.exists_transverse_dualLoops`
-/

open Set Filter Topology Function
open HeegaardFloer HeegaardFloer.ClassMaslov
  FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S]

/-- A map that is `-1` exactly on a circle, with imaginary part changing sign at a crossing as
its sign says, and counting the crossings of curves with it. -/
structure IsDualMap (c : Circle → S) (u : C(S, Circle)) : Prop where
  /-- It is `-1` on the circle only. -/
  eq_neg_one_iff : ∀ x, u x = -1 ↔ x ∈ range c
  /-- At a transverse crossing the imaginary part changes sign as the sign of the crossing says. -/
  sign_change : ∀ (δ : C(Circle, S)),
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
    ∀ (a v : Circle), c a = δ v → (conj (velocity c a) * velocity δ v).im ≠ 0 →
      ∀ t, Circle.exp t = v → ∀ᶠ w in 𝓝[≠] t,
        ((lineSign (velocity c a) (velocity δ v) : ℤ) : ℝ) * (w - t) *
          (u (δ (Circle.exp w)) : ℂ).im < 0
  /-- Along a transverse curve its degree is the sum of the signs of the crossings. -/
  degree_eq : ∀ (δ : C(Circle, S)),
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
    ∀ (P : Finset Circle) (σ : Circle → Circle), (∀ v, δ v ∈ range c ↔ v ∈ P) →
      (∀ v ∈ P, c (σ v) = δ v ∧ (conj (velocity c (σ v)) * velocity δ v).im ≠ 0) →
      Circle.degree (u.comp δ) = ∑ v ∈ P, (lineSign (velocity c (σ v)) (velocity δ v) : ℤ)

/-- An embedded circle has a dual map. -/
theorem exists_isDualMap {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) : ∃ u, IsDualMap c u := by
  obtain ⟨u, h1, -, h2, h3⟩ := exists_dualMaps (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨u 0, h1 0, h2 0, h3 0⟩

namespace IsDualMap

variable {c δ : Circle → S} {u v : C(S, Circle)}

omit [RiemannSurface S] [CompactSpace S] in
/-- A dual map is constant on its circle. -/
theorem degree_self (hu : IsDualMap c u) (hc : Continuous c) :
    Circle.degree (u.comp ⟨c, hc⟩) = 0 := by
  rw [show u.comp ⟨c, hc⟩ = ContinuousMap.const _ (-1) from
    ContinuousMap.ext fun z => (hu.eq_neg_one_iff _).2 (mem_range_self z), Circle.degree_const]

omit [RiemannSurface S] [CompactSpace S] in
/-- A dual map has degree zero along a curve that misses its circle. -/
theorem degree_of_disjoint (hu : IsDualMap c u) (hδ : Continuous δ)
    (hdis : Disjoint (range δ) (range c)) : Circle.degree (u.comp ⟨δ, hδ⟩) = 0 :=
  Circle.degree_eq_zero_of_ne_neg_one fun z hz =>
    disjoint_left.1 hdis (mem_range_self z) ((hu.eq_neg_one_iff _).1 hz)

omit [RiemannSurface S] [CompactSpace S] in
/-- The degree along a simple transverse curve, as a sum over the common points. -/
theorem degree_eq_sum (hu : IsDualMap c u) (hδ : Continuous δ)
    (hδ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) (hδi : Injective δ)
    (hcross : ∀ s t, c s = δ t → (conj (velocity c s) * velocity δ t).im ≠ 0)
    {C : Finset S} (hC : ∀ p, p ∈ C ↔ p ∈ range c ∧ p ∈ range δ) {ν : S → ℤˣ}
    (hν : ∀ s t, c s = δ t → ν (c s) = lineSign (velocity c s) (velocity δ t)) :
    Circle.degree (u.comp ⟨δ, hδ⟩) = ∑ p ∈ C, (ν p : ℤ) := by
  classical
  let P : Finset Circle := C.preimage δ hδi.injOn
  have hP : ∀ t, δ t ∈ range c ↔ t ∈ P := fun t => by
    simp [P, hC]
  rw [hu.degree_eq ⟨δ, hδ⟩ hδ1 P (fun t => invFun c (δ t)) hP fun t ht =>
    ⟨invFun_eq ((hP t).2 ht), hcross _ _ (invFun_eq ((hP t).2 ht))⟩]
  refine Finset.sum_bij (fun t _ => δ t) (fun t ht => Finset.mem_preimage.1 ht)
    (fun t _ t' _ h => hδi h) (fun p hp => ?_) fun t ht => ?_
  · obtain ⟨t, rfl⟩ := ((hC p).1 hp).2
    exact ⟨t, Finset.mem_preimage.2 hp, rfl⟩
  · have h := invFun_eq ((hP t).2 ht)
    show (lineSign (velocity c (invFun c (δ t))) (velocity δ t) : ℤ) = (ν (δ t) : ℤ)
    rw [← hν _ t h, h]

omit [CompactSpace S] in
/-- **Symmetry.**  The dual maps of two circles that cross transversally have opposite degrees
along each other's circle. -/
theorem degree_swap (hu : IsDualMap c u) (hv : IsDualMap δ v)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (hcross : ∀ s t, c s = δ t → (conj (velocity c s) * velocity δ t).im ≠ 0) :
    Circle.degree (u.comp ⟨δ, hδ.isEmbedding.continuous⟩) =
      -Circle.degree (v.comp ⟨c, hc.isEmbedding.continuous⟩) := by
  classical
  have hf : ∀ {e : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      CurveFamily.IsCurveFamily fun _ : Fin 1 => e := fun he =>
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => he)
      fun i j hij => absurd (Subsingleton.elim i j) hij
  have hfc := hf hc
  have hfδ := hf hδ
  have hfin : (range c ∩ range δ).Finite :=
    (finite_curves_inter hfc hfδ fun _ _ s t h => hcross s t h).subset fun p hp =>
      ⟨mem_iUnion.2 ⟨0, hp.1⟩, mem_iUnion.2 ⟨0, hp.2⟩⟩
  let ν : S → ℤˣ := fun p =>
    lineSign (velocity c (invFun c p)) (velocity δ (invFun δ p))
  have hci := hc.isEmbedding.injective
  have hδi := hδ.isEmbedding.injective
  have hν : ∀ s t, c s = δ t → ν (c s) = lineSign (velocity c s) (velocity δ t) := fun s t h => by
    simp only [ν, leftInverse_invFun hci s]
    rw [h, leftInverse_invFun hδi t]
  have hswap : ∀ s t, c s = δ t → (conj (velocity δ t) * velocity c s).im ≠ 0 := fun s t h h0 =>
    hcross s t h (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith)
  rw [hu.degree_eq_sum hδ.isEmbedding.continuous (hfδ.contMDiff 0) hδi hcross
      (C := hfin.toFinset) (fun p => hfin.mem_toFinset) hν,
    hv.degree_eq_sum hc.isEmbedding.continuous (hfc.contMDiff 0) hci
      (fun t s h => hswap s t h.symm) (C := hfin.toFinset) (ν := fun p => -ν p)
      (fun p => hfin.mem_toFinset.trans and_comm) fun t s h => by
        rw [h, hν s t h.symm, lineSign_swap (hcross s t h.symm)]]
  simp

omit [RiemannSurface S] in
/-- A dual map can be taken one off any neighbourhood of its circle. -/
theorem exists_eq_one_off (hu : IsDualMap c u) {U : Set S} (hU : IsOpen U) (hcU : range c ⊆ U) :
    ∃ (w : C(S, Circle)) (K : Set S), IsCompact K ∧ K ⊆ U ∧ (∀ x ∉ K, w x = 1) ∧
      ∀ δ : C(Circle, S), Circle.degree (w.comp δ) = Circle.degree (u.comp δ) := by
  have hre : Continuous fun x => (u x : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp u.continuous)
  have hgt : ∀ x, x ∉ range c → -1 < (u x : ℂ).re := fun x hx => by
    refine lt_of_le_of_ne ?_ fun h => hx ((hu.eq_neg_one_iff x).1 ?_)
    · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe (u x)))).1
      linarith
    · refine Circle.ext (Complex.ext ?_ ?_)
      · simpa using h.symm
      · have h1 : (u x : ℂ).re ^ 2 + (u x : ℂ).im ^ 2 = 1 := by
          have := Circle.normSq_coe (u x)
          rw [Complex.normSq_apply] at this
          nlinarith
        rw [← h] at h1
        simp
        nlinarith
  obtain ⟨η, hη0, hη, hηU⟩ : ∃ η, 0 < η ∧ η ≤ π / 2 ∧
      ∀ x ∉ U, -Real.cos η < (u x : ℂ).re := by
    have h : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ Uᶜ, -Real.cos η < (u x : ℂ).re :=
      hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun x hx => by
        have hc : Continuous fun p : ℝ × S => (u p.2 : ℂ).re + Real.cos p.1 :=
          (hre.comp continuous_snd).add (Real.continuous_cos.comp continuous_fst)
        have h0 : (0 : ℝ) < (u x : ℂ).re + Real.cos 0 := by
          rw [Real.cos_zero]
          linarith [hgt x fun h => hx (hcU h)]
        exact Filter.Eventually.mono
          (hc.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x)) (Ioi_mem_nhds h0))
          fun p (hp : 0 < (u p.2 : ℂ).re + Real.cos p.1) => by linarith
    obtain ⟨η, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity))).exists
    exact ⟨η, h2.1, h2.2.le, h1⟩
  -- the change of angle that flattens the map away from `-1`
  set d : ℝ → ℝ := fun θ => max (-π) (min π (θ * (π / η))) - θ with hd
  set D : Circle → ℝ := fun z => d (Complex.arg (-(z : ℂ))) with hD
  have hπ := Real.pi_pos
  have hflat : ∀ θ, η ≤ |θ| → d θ = (if 0 < θ then π else -π) - θ := fun θ hθ => by
    have h1 : π ≤ |θ| * (π / η) := by
      rw [← mul_div_assoc, le_div_iff₀ hη0]
      nlinarith
    rcases lt_or_ge 0 θ with h | h
    · rw [abs_of_pos h] at h1
      simp [d, h, min_eq_left h1, hπ.le]
    · rw [abs_of_nonpos h] at h1
      have h2 : θ * (π / η) ≤ -π := by linarith
      simp [d, h.not_gt, min_eq_right (h2.trans (by linarith : -π ≤ π)), h2]
  have harg : ∀ z : Circle, |Complex.arg (-(z : ℂ))| = Real.arccos (-(z : ℂ).re) := fun z => by
    rw [← Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _), Real.cos_abs,
      Complex.cos_arg (neg_ne_zero.2 z.coe_ne_zero)]
    simp [Circle.norm_coe]
  have hDc : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 1
    · subst hz
      have hlim : Tendsto (fun w : Circle => π - Real.arccos (-(w : ℂ).re)) (𝓝 1) (𝓝 0) := by
        refine ((continuous_const.sub (Real.continuous_arccos.comp
          (Complex.continuous_re.comp continuous_subtype_val).neg)).tendsto' _ _ ?_)
        show π - Real.arccos (-((1 : Circle) : ℂ).re) = 0
        rw [Circle.coe_one, Complex.one_re, Real.arccos_neg_one, sub_self]
      have hnear : ∀ᶠ w : Circle in 𝓝 1,
          |D w| ≤ π - Real.arccos (-(w : ℂ).re) := by
        filter_upwards [(hlim.eventually (eventually_lt_nhds (half_pos hπ)))] with w hw
        rw [← harg] at hw ⊢
        have h1 := Complex.abs_arg_le_pi (-(w : ℂ))
        show |d _| ≤ _
        rw [hflat _ (by linarith : η ≤ |Complex.arg (-(w : ℂ))|)]
        split_ifs with h
        · rw [abs_of_pos h] at h1 ⊢
          rw [abs_of_nonneg (by linarith)]
        · rw [abs_of_nonpos (not_lt.1 h)] at h1 ⊢
          rw [abs_of_nonpos (by linarith)]
          linarith
      have h0 : D 1 = 0 := by
        simp only [hD, Circle.coe_one, Complex.arg_neg_one]
        rw [hflat π (by rw [abs_of_pos hπ]; linarith), if_pos hπ, sub_self]
      show Tendsto D _ (𝓝 (D 1))
      rw [h0]
      exact squeeze_zero_norm' hnear hlim
    · refine ((by fun_prop : Continuous d).continuousAt.comp
        ((Complex.continuousAt_arg ?_).comp (f := fun w : Circle => -(w : ℂ))
          continuous_subtype_val.neg.continuousAt))
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      refine hz (Circle.ext ?_)
      have hre0 : 0 ≤ (z : ℂ).re := by simpa using h.1
      have him : (z : ℂ).im = 0 := by simpa using h.2
      have h1 : (z : ℂ).re * (z : ℂ).re = 1 := by
        have := Circle.normSq_coe z
        rwa [Complex.normSq_apply, him, mul_zero, add_zero] at this
      refine Complex.ext ?_ (by simp [him])
      rw [Circle.coe_one, Complex.one_re]
      nlinarith
  let w : C(S, Circle) := ⟨fun x => u x * Circle.exp (D (u x)),
    u.continuous.mul (Circle.exp.continuous.comp (hDc.comp u.continuous))⟩
  refine ⟨w, {x | (u x : ℂ).re ≤ -Real.cos η},
    (isClosed_le hre continuous_const).isCompact, fun x hx => ?_, fun x hx => ?_, fun δ => ?_⟩
  · by_contra h
    exact (hηU x h).not_ge hx
  · have hθ : η < |Complex.arg (-(u x : ℂ))| := by
      rw [harg, ← Real.arccos_cos hη0.le (by linarith)]
      refine Real.arccos_lt_arccos ?_ ?_ (Real.cos_le_one η)
      · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe (u x)))).2
        linarith
      · simp only [mem_ofPred_eq, not_le] at hx
        linarith
    set θ := Complex.arg (-(u x : ℂ))
    have hu' : u x = Circle.exp (θ + π) := Circle.ext <| by
      rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      have h := Complex.norm_mul_exp_arg_mul_I (-(u x : ℂ))
      rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
      rw [h]
      ring
    show u x * Circle.exp (D (u x)) = 1
    rw [show D (u x) = d θ from rfl, hflat θ hθ.le, hu', ← Circle.exp_add]
    split_ifs
    · rw [show θ + π + (π - θ) = 2 * π by ring, Circle.exp_two_pi]
    · rw [show θ + π + (-π - θ) = 0 by ring, Circle.exp_zero]
  · obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp δ)
    refine Circle.degree_eq_of_lift (F := fun t => F t + D (u (δ (Circle.exp t))))
      (F.continuous.add (hDc.comp (u.continuous.comp (δ.continuous.comp Circle.exp.continuous))))
      (fun t => ?_) (t := 0) ?_
    · rw [Circle.exp_add, hF]
      rfl
    · rw [Circle.lift_add_two_pi F.continuous hF]
      simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
      ring

end IsDualMap

/-- The dual maps of the two families of a diagram, with their pairing. -/
theorem exists_pairingMaps_isDualMap (D : PointedDiagram) {C : Fin D.d → Fin D.d → Finset D.Surface}
    {ν : D.Surface → ℤˣ}
    (hC : ∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b))
    (hν : ∀ a b s t, D.lower a s = D.upper b t →
      ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t)) :
    ∃ u v : Fin D.d → C(D.Surface, Circle),
      (∀ a, IsDualMap (D.lower a) (u a)) ∧ (∀ b, IsDualMap (D.upper b) (v b)) ∧
      (∀ a a', Circle.degree
        ((u a).comp ⟨D.lower a', D.isCurveFamily_lower.continuous a'⟩) = 0) ∧
      (∀ b b', Circle.degree
        ((v b).comp ⟨D.upper b', D.isCurveFamily_upper.continuous b'⟩) = 0) ∧
      (∀ a b, Circle.degree ((u a).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) =
        ∑ p ∈ C a b, (ν p : ℤ)) ∧
      ∀ a b, Circle.degree ((v b).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) =
        -∑ p ∈ C a b, (ν p : ℤ) := by
  choose u hu using fun a => exists_isDualMap (D.lower_isSmoothEmbedding a)
  choose v hv using fun b => exists_isDualMap (D.upper_isSmoothEmbedding b)
  have hL := D.isCurveFamily_lower
  have hU := D.isCurveFamily_upper
  have hsum : ∀ a b, Circle.degree ((u a).comp ⟨D.upper b, hU.continuous b⟩) =
      ∑ p ∈ C a b, (ν p : ℤ) := fun a b =>
    (hu a).degree_eq_sum (hU.continuous b) (hU.contMDiff b) (hU.injective b)
      (fun s t h => D.crosses a b s t h) (hC a b) (hν a b)
  refine ⟨u, v, hu, hv, fun a a' => ?_, fun b b' => ?_, hsum, fun a b => ?_⟩
  · rcases eq_or_ne a' a with rfl | h
    · exact (hu a').degree_self _
    · exact (hu a).degree_of_disjoint _ (D.lower_disjoint h)
  · rcases eq_or_ne b' b with rfl | h
    · exact (hv b').degree_self _
    · exact (hv b).degree_of_disjoint _ (D.upper_disjoint h)
  · have h := (hu a).degree_swap (hv b) (D.lower_isSmoothEmbedding a)
      (D.upper_isSmoothEmbedding b) fun s t h => D.crosses a b s t h
    rw [hsum] at h
    linarith

/-- An embedded circle in an open set has a homotopic parallel copy there that crosses finitely
many given curves transversally. -/
theorem exists_transverse_parallel {ι : Type*} [Finite ι] {c : C(Circle, S)}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {U : Set S} (hU : IsOpen U)
    (hcU : range c ⊆ U) {b : ι → Circle → S} (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ c' : C(Circle, S), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' ∧ range c' ⊆ U ∧
      c'.Homotopic c ∧
      ∀ j s t, c' s = b j t → (conj (velocity c' s) * velocity (b j) t).im ≠ 0 := by
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding (d := 1) (c := fun _ => c) (fun _ => hc)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  set γ : Fin 1 → ℝ → S := fun _ θ => c (Circle.exp θ) with hγ
  obtain ⟨G, hG, hG0, hGK, -⟩ := Isotopy.exists_isBand (γ := γ)
    (fun _ => hc.contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun k s => by
      rw [hγ, RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _)
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (K := Uᶜ) hU.isClosed_compl
    fun _ => disjoint_left.2 fun x ⟨θ, hθ⟩ hx => hx (hcU ⟨_, hθ⟩)
  obtain ⟨σ, hσ, hσt⟩ := MOV.exists_height_transverse hG hb
  have hσ1 : |σ| < 1 := hσ.trans (by norm_num)
  let δ : ℝ → S := fun θ => G 0 (θ, σ)
  have hper : Periodic δ (2 * π) := fun θ => (hG 0).periodic θ σ
  obtain ⟨h1, h2, h3, h4⟩ := graphCurve_spec (hG 0).contMDiff (hG 0).periodic
    (hG 0).isLocalDiffeomorphAt (hG 0).injective (contDiff_const (c := σ)) (fun _ => rfl)
    fun _ => hσ1
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent δ) :=
    Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
      (fun θ h0 => h3 θ (by rw [curveVelocity]; exact h0 ▸ rfl)) h4
  refine ⟨⟨Manifold.circleDescent δ, hemb.isEmbedding.continuous⟩, hemb, ?_, ?_, ?_⟩
  · rw [ContinuousMap.coe_mk, Manifold.range_circleDescent hper]
    rintro _ ⟨θ, rfl⟩
    exact notMem_compl_iff.1 (hGK 0 (θ, σ) hσ1)
  · let H : unitInterval × Circle → S := fun q =>
      Manifold.circleDescent (fun θ => G 0 (θ, σ * (1 - (q.1 : ℝ)))) q.2
    have hH : ∀ (t : unitInterval) θ, H (t, Circle.exp θ) = G 0 (θ, σ * (1 - (t : ℝ))) :=
      fun t θ => Manifold.circleDescent_exp (fun θ => (hG 0).periodic θ _) θ
    have hHc : Continuous H := by
      have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
        IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
      refine hq.isQuotientMap.continuous_iff.2 ?_
      rw [show H ∘ Prod.map id Circle.exp = fun q => G 0 (q.2, σ * (1 - (q.1 : ℝ))) from
        funext fun q => hH q.1 q.2]
      exact (hG 0).contMDiff.continuous.comp (continuous_snd.prodMk
        (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))
    refine ⟨⟨⟨H, hHc⟩, fun z => ?_, fun z => ?_⟩⟩ <;>
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z <;>
      simp only [hH, ContinuousMap.coe_mk]
    · simpa using (Manifold.circleDescent_exp hper θ).symm
    · simp [hG0, hγ]
  · intro j s t hst
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
    have h1 := hσt 0 j θ τ ((Manifold.circleDescent_exp hper θ).symm.trans hst)
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ =>
        Manifold.circleDescent δ (Circle.exp u) :=
      (hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp)
    have hbm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => b j (Circle.exp u) :=
      ((hb j).comp contMDiff_circleExp).of_le (by simp)
    have e0 : (fun u : ℝ => Manifold.circleDescent δ (Circle.exp u)) = fun u => G 0 (u, σ) :=
      funext fun u => Manifold.circleDescent_exp hper u
    rw [ContinuousMap.coe_mk, ← RegionIndex.curveVelocity_comp_exp hsm θ,
      ← RegionIndex.curveVelocity_comp_exp hbm τ, e0]
    simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm] using h1

/-- **Loops with dual maps.**  Paired circles in an open set have there homotopic copies
transverse to given circles, and maps one off a compact subset, whose degrees on these loops form
an antisymmetric matrix of non-zero determinant and are those of the dual maps of the given
circles with the opposite sign. -/
theorem exists_transverse_dualLoops {g : ℕ} {c : Fin g ⊕ Fin g → C(Circle, S)}
    (hc : _root_.Surface.IsPairedCurves 𝓘(ℝ, ℂ) c) {U : Set S} (hU : IsOpen U)
    (hcU : ∀ i, range (c i) ⊆ U) {ι : Type*} [Finite ι] {b : ι → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ (p : Fin g ⊕ Fin g → C(Circle, S)) (W : Fin g ⊕ Fin g → C(S, Circle)),
      (∀ i, range (p i) ⊆ U) ∧ (∀ i, ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, W i x = 1) ∧
      (∀ i j, Circle.degree ((W i).comp (p j)) = -Circle.degree ((W j).comp (p i))) ∧
      (Matrix.of fun i j => Circle.degree ((W i).comp (p j))).det ≠ 0 ∧
      ∀ i j (v : C(S, Circle)), IsDualMap (b j) v →
        Circle.degree ((W i).comp ⟨b j, (hb j).isEmbedding.continuous⟩) =
          -Circle.degree (v.comp (p i)) := by
  classical
  have hvel : ∀ i θ, _root_.Surface.circleVelocity 𝓘(ℝ, ℂ) (c i) θ =
      velocity (c i) (Circle.exp θ) := fun i θ => by
    rw [← RegionIndex.curveVelocity_comp_exp ((hc.contMDiff i).of_le (by simp))]
    rfl
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i) := fun i => by
    have h := Manifold.isSmoothEmbedding_circleDescent (N := S) (E := ℂ) (n := ∞) (by simp)
      (γ := fun θ => c i (Circle.exp θ)) (hc.contMDiff i)
      (fun θ => by simp only [Circle.periodic_exp θ])
      (fun θ h0 => hc.velocity_ne_zero i θ (by
        rw [_root_.Surface.circleVelocity, h0]; rfl))
      (fun s t h => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.injective i h)
        exact ⟨m, by linarith⟩)
    rwa [show Manifold.circleDescent (fun θ => c i (Circle.exp θ)) = c i from
      funext fun z => congrArg (c i) (Circle.exp_arg z)] at h
  choose u hu using fun i => exists_isDualMap (hemb i)
  choose p hpe hpU hph hpt using fun i => exists_transverse_parallel (hemb i) hU (hcU i)
    (b := Sum.elim b fun k => c k)
    fun j => j.rec (fun j => (hb j).contMDiff) fun k => (hemb k).contMDiff
  choose v hv using fun i => exists_isDualMap (hpe i)
  choose W K hK hKU hW hWd using fun i => (hv i).exists_eq_one_off hU (hpU i)
  have hhom : ∀ (f : C(S, Circle)) i,
      Circle.degree (f.comp (p i)) = Circle.degree (f.comp (c i)) := fun f i =>
    Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp (hph i))
  have hWp : ∀ i j, Circle.degree ((W i).comp (p j)) =
      -Circle.degree ((u j).comp (c i)) := fun i j => by
    rw [hWd, hhom, ← hhom (u j)]
    exact (hv i).degree_swap (hu j) (hpe i) (hemb j) fun s t h => hpt i (.inr j) s t h
  -- the crossings of the pairs
  have hsep : ∀ i j, j ≠ i → j ≠ i.swap → Disjoint (range (c i)) (range (c j)) := fun i j h h' => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    refine hc.disjoint i j ?_ z w hw.symm
    rcases i with i | i <;> rcases j with j | j <;> simp_all [eq_comm]
  have hlin : ∀ k, ∃ s t : ℝ, c (.inl k) (Circle.exp s) = c (.inr k) (Circle.exp t) ∧
      (∀ z w, c (.inl k) z = c (.inr k) w → z = Circle.exp s ∧ w = Circle.exp t) ∧
      (conj (velocity (c (.inl k)) (Circle.exp s)) *
        velocity (c (.inr k)) (Circle.exp t)).im ≠ 0 := fun k => by
    obtain ⟨s, t, h, honly, hli⟩ := hc.cross k
    refine ⟨s, t, h, honly, fun h0 => ?_⟩
    rw [hvel, hvel] at hli
    set x := velocity (c (.inl k)) (Circle.exp s) with hx
    set y := velocity (c (.inr k)) (Circle.exp t)
    have hx0 : x ≠ 0 := fun e => hli.ne_zero 0 (by simpa using e)
    have hn : (0 : ℝ) < Complex.normSq x := Complex.normSq_pos.2 hx0
    have hyx : ((Complex.normSq x : ℝ) : ℂ) * y = ((conj x * y).re : ℂ) * x := by
      rw [Complex.normSq_eq_conj_mul_self]
      conv_rhs => rw [show ((conj x * y).re : ℂ) = conj x * y from
        Complex.ext (by simp) (by simpa using h0.symm)]
      ring
    have h2 := Fintype.linearIndependent_iff.1 hli ![-(conj x * y).re, Complex.normSq x] (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul,
        Complex.ofReal_neg]
      rw [hyx]
      ring) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    exact hn.ne' h2
  have hswap : ∀ i, ∃ e : ℤˣ, Circle.degree ((u i).comp (c i.swap)) = (e : ℤ) := by
    rintro (k | k) <;> obtain ⟨s, t, h, honly, htr⟩ := hlin k
    · refine ⟨lineSign (velocity (c (.inl k)) (Circle.exp s))
        (velocity (c (.inr k)) (Circle.exp t)), ?_⟩
      rw [show (c (Sum.inl k : Fin g ⊕ Fin g).swap) =
          ⟨c (.inr k), (c (.inr k)).continuous⟩ from rfl,
        (hu (.inl k)).degree_eq_sum (c (.inr k)).continuous
          ((hc.contMDiff _).of_le (by simp)) (hc.injective _)
          (fun z w e => by obtain ⟨rfl, rfl⟩ := honly z w e; exact htr)
          (C := {c (.inl k) (Circle.exp s)})
          (ν := fun _ => lineSign (velocity (c (.inl k)) (Circle.exp s))
            (velocity (c (.inr k)) (Circle.exp t)))
          (fun x => ⟨fun hx => by
            rw [Finset.mem_singleton] at hx
            subst hx
            exact ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩,
            fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ => Finset.mem_singleton.2 (by
              rw [← hz, (honly z w (hz.trans hw.symm)).1])⟩)
          (fun z w e => by obtain ⟨rfl, rfl⟩ := honly z w e; rfl), Finset.sum_singleton]
    · refine ⟨lineSign (velocity (c (.inr k)) (Circle.exp t))
        (velocity (c (.inl k)) (Circle.exp s)), ?_⟩
      rw [show (c (Sum.inr k : Fin g ⊕ Fin g).swap) =
          ⟨c (.inl k), (c (.inl k)).continuous⟩ from rfl,
        (hu (.inr k)).degree_eq_sum (c (.inl k)).continuous
          ((hc.contMDiff _).of_le (by simp)) (hc.injective _)
          (fun z w e => by
            obtain ⟨rfl, rfl⟩ := honly w z e.symm
            intro h0
            simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 htr
            exact htr (by linarith))
          (C := {c (.inr k) (Circle.exp t)})
          (ν := fun _ => lineSign (velocity (c (.inr k)) (Circle.exp t))
            (velocity (c (.inl k)) (Circle.exp s)))
          (fun x => ⟨fun hx => by
            rw [Finset.mem_singleton] at hx
            subst hx
            exact ⟨⟨_, rfl⟩, ⟨_, h⟩⟩,
            fun ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ => Finset.mem_singleton.2 (by
              rw [← hz, (honly w z (hw.trans hz.symm)).2])⟩)
          (fun z w e => by obtain ⟨rfl, rfl⟩ := honly w z e.symm; rfl), Finset.sum_singleton]
  choose e he using hswap
  have hΩ : ∀ i j, Circle.degree ((u i).comp (c j)) = if j = i.swap then (e i : ℤ) else 0 := by
    intro i j
    split_ifs with h
    · rw [h, he]
    · rcases eq_or_ne j i with rfl | hji
      · exact (hu j).degree_self _
      · exact (hu i).degree_of_disjoint _ (hsep i j hji h).symm
  have hanti : ∀ i j, Circle.degree ((u i).comp (c j)) = -Circle.degree ((u j).comp (c i)) := by
    intro i j
    by_cases h : j = i.swap
    · subst h
      refine (hu i).degree_swap (hu i.swap) (hemb i) (hemb i.swap) ?_
      rcases i with k | k <;> obtain ⟨s, t, -, honly, htr⟩ := hlin k <;> intro z w e
      · obtain ⟨rfl, rfl⟩ := honly z w e
        exact htr
      · obtain ⟨rfl, rfl⟩ := honly w z e.symm
        intro h0
        simp only [Sum.swap_inr, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 htr
        exact htr (by linarith)
    · have h' : i ≠ j.swap := fun e' => h (by rw [e', Sum.swap_swap])
      rw [hΩ, hΩ, if_neg h, if_neg h', neg_zero]
  refine ⟨p, W, hpU, fun i => ⟨K i, hK i, hKU i, hW i⟩, fun i j => ?_, ?_, fun i j f hf => ?_⟩
  · rw [hWp, hWp, hanti j i]
  · have hM : (Matrix.of fun i j => Circle.degree ((W i).comp (p j))) =
        Matrix.of fun i j => if j = i.swap then (e i : ℤ) else 0 := by
      ext i j
      simp only [Matrix.of_apply]
      rw [hWp, ← hanti i j, hΩ]
    rw [hM]
    set M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
      Matrix.of fun i j => if j = i.swap then (e i : ℤ) else 0
    have h : M * M.transpose = 1 := by
      ext i k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_zero]
      by_cases hik : i = k
      · subst hik
        simp [← Units.val_mul, Int.units_mul_self]
      · have hne : k.swap ≠ i.swap := fun e' =>
          hik (by simpa using (congrArg Sum.swap e').symm)
        simp [hik, hne]
    intro h0
    have := congrArg Matrix.det h
    simp [h0] at this
  · rw [hWd]
    exact (hv i).degree_swap hf (hpe i) (hb j) fun s t h => hpt i (.inl j) s t h

end FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection

end
