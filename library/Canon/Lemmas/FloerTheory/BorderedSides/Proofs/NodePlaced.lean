/-
The node model places the middle level.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CoreLoop
import Canon.Lemmas.BorderedFloer.Gluing.CorePath
import Canon.Lemmas.FloerTheory.BorderedSides.CircleTurns
import Canon.Lemmas.FloerTheory.BorderedSides.Placed
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.ShadowMap
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFrames
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.Slides.SideRetraction

/-!
# The middle level of a top height is placed

The circles that run into the upper saddles shrink to them above the middle level and those that
come from the lower saddles below it.  Each arc is carried down the columns to the start, where it
is a parametrisation of the circle of the core, with the same first ray; so the two loops go round
in the same sense and the straight change of the turns joins them.

## Main results

* `FloerTheory.BorderedSides.isPlaced_middle`: the middle level with a parametrisation along the
  arcs is placed.
-/

open scoped Manifold ContDiff Topology ComplexConjugate unitInterval Real
open Set Function Filter Metric BorderedFloer BorderedFloer.PointedMatchedCircle Canon

noncomputable section

namespace FloerTheory.BorderedSides

/-- A circle of the level zero whose points come from finitely many saddles bounds a disc that is
not above the level. -/
private theorem exists_contraction {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
    (h : Sutured.IsHeightFlow v g Θ) {n : ℕ} {p : Fin n → M} {j : Fin 3}
    {Φ : Fin n → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hΦ : ∀ i, Sutured.IsSaddleChart v (p i) j (Φ i)) (hp : ∀ i, g (p i) < 0)
    (hslab : ∀ i q, g (p i) < g q → g q ≤ 0 → v q ≠ 0)
    (hfin : ∀ i, {q | v q = 0 ∧ g q = g (p i)}.Finite) (γ : C(Circle, M))
    (hγ : ∀ z, γ z ∈ (𝓡∂ 3).interior M ∧ g (γ z) = 0 ∧
      ∃ i, Tendsto (fun t => Θ t (γ z)) atBot (𝓝 (p i))) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), (∀ ζ, g (D ζ) ≤ 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → D ζ = γ u := by
  classical
  choose L hL _ _ hLr using fun i => (hΦ i).exists_ascendingCircle h (hp i) (hslab i)
  have hiff : ∀ i z, z ∈ γ ⁻¹' range (L i) ↔ Tendsto (fun t => Θ t (γ z)) atBot (𝓝 (p i)) :=
    fun i z => by
      rw [mem_preimage, hLr]
      exact ⟨fun hz => hz.2.2, fun hz => ⟨(hγ z).1, (hγ z).2.1, hz⟩⟩
  have hcl : ∀ i, IsClosed (γ ⁻¹' range (L i)) := fun i =>
    (isCompact_range (hL i).continuous).isClosed.preimage γ.continuous
  -- one saddle serves the whole circle
  obtain ⟨i₀, hi₀⟩ := (hγ 1).2.2
  have hco : (γ ⁻¹' range (L i₀))ᶜ = ⋃ i ∈ {i | p i ≠ p i₀}, γ ⁻¹' range (L i) := by
    ext z
    simp only [mem_compl_iff, hiff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hz => ?_, fun ⟨i, hne, hz⟩ hz' => hne (tendsto_nhds_unique hz hz')⟩
    obtain ⟨i, hi⟩ := (hγ z).2.2
    exact ⟨i, fun e => hz (e ▸ hi), hi⟩
  have huniv : γ ⁻¹' range (L i₀) = univ := IsClopen.eq_univ
    ⟨hcl i₀, isClosed_compl_iff.1 (hco ▸ (toFinite _).isClosed_biUnion fun i _ => hcl i)⟩
    ⟨1, (hiff i₀ 1).2 hi₀⟩
  obtain ⟨K, hK0, hK1, hK⟩ := h.exists_cone (c := γ)
    (fun z => (hiff i₀ z).1 (huniv.symm.subset (mem_univ z))) (hfin i₀)
  have hKle : ∀ q, g (K q) ≤ 0 := fun q => by
    rcases hK q with e | ⟨t, ht, e⟩ <;> rw [e]
    · exact (hp i₀).le
    · exact (h.monotone_height (γ q.2) ht).trans_eq (by
        show g (Θ 0 (γ q.2)) = 0
        rw [h.map_zero, (hγ q.2).2.1])
  -- polar coordinates
  let π' : I × Circle → closedBall (0 : ℂ) 1 := fun a => ⟨(a.1 : ℝ) * (a.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg a.1.2.1]
    exact a.1.2.2⟩
  have hπc : Continuous π' := ((Complex.continuous_ofReal.comp
    (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hπs : Surjective π' := fun ζ => by
    refine ⟨(⟨‖(ζ : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 ζ.2⟩,
      Circle.exp (ζ : ℂ).arg), Subtype.ext ?_⟩
    show (‖(ζ : ℂ)‖ : ℂ) * (Circle.exp (ζ : ℂ).arg : ℂ) = ζ
    rw [Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _
  let πc : C(I × Circle, closedBall (0 : ℂ) 1) := ⟨π', hπc⟩
  have hq : Topology.IsQuotientMap πc := hπc.isClosedMap.isQuotientMap hπc hπs
  have hfac : FactorsThrough K πc := fun a b hab => by
    have h1 : ((a.1 : ℝ) : ℂ) * (a.2 : ℂ) = ((b.1 : ℝ) : ℂ) * (b.2 : ℂ) := congrArg Subtype.val hab
    have h2 : a.1 = b.1 := Subtype.ext (by
      simpa [Circle.norm_coe, a.1.2.1, b.1.2.1, abs_of_nonneg] using congrArg norm h1)
    obtain ⟨r, u⟩ := a
    obtain ⟨r', u'⟩ := b
    obtain rfl : r = r' := h2
    by_cases hr : r = 0
    · rw [hr, hK0, hK0]
    · rw [show u = u' from Subtype.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 fun e => hr (Subtype.ext e)) h1)]
  refine ⟨hq.lift K hfac, fun ζ => ?_, fun ζ u hu => ?_⟩
  · obtain ⟨a, rfl⟩ := hπs ζ
    exact (congrArg g (DFunLike.congr_fun (hq.lift_comp K hfac) a)).trans_le (hKle a)
  · obtain rfl : ζ = π' (1, u) := Subtype.ext (hu.trans (by simp [π']))
    exact (DFunLike.congr_fun (hq.lift_comp K hfac) (1, u)).trans (hK1 u)

/-- An arc does not leave the puncture by one ray in both senses. -/
private theorem not_leavesBy_neg {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} {q : Fin (4 * k)} {s : ℝ} (hs : LeavesBy H q s) :
    ¬LeavesBy H q (-s) := by
  intro hs'
  have hone : ∀ a : ℝ, |a| = 1 → a = 1 ∨ a = -1 := fun a ha => (abs_eq zero_le_one).1 ha
  obtain ⟨η, hη, hray⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs.2.and hs'.2)
  have hη0 : (0 : ℝ) < η := hη
  set a := min η 1 / 4 with haa
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 / 4 := by linarith [min_le_right η 1]
  have haη : a < η := by linarith [min_le_left η 1]
  set θ : ℂ := Complex.exp ((H.angle q : ℂ) * Complex.I)
  have hθ : ‖θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hmem : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * θ ∈ H.endChart.target := fun r hr => by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul, Complex.norm_real, hθ, mul_one,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  have hpt : ∀ τ ∈ Icc (-a) a, ∃ r ∈ Ico (0 : ℝ) 1,
      arcTurn H q s τ = H.endChart.symm ((r : ℂ) * θ) := fun τ hτ => by
    rcases lt_trichotomy τ 0 with h | h | h
    · obtain ⟨r, hr, e⟩ := (hray (show -τ ∈ Ioo 0 η by constructor <;> linarith [hτ.1])).2
      refine ⟨r, Ioo_subset_Ico_self hr, Eq.trans ?_ e⟩
      simp only [arcTurn]
      ring_nf
    · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_⟩
      rw [h, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]
      simp [arcTurn, (H.arc_spec.1 _).2.1]
    · obtain ⟨r, hr, e⟩ := (hray (show τ ∈ Ioo 0 η from ⟨h, hτ.2.trans_lt haη⟩)).1
      exact ⟨r, Ioo_subset_Ico_self hr, e⟩
  set ρ : ℝ → ℝ := fun τ => ‖H.endChart (arcTurn H q s τ)‖
  have hρ : ∀ τ ∈ Icc (-a) a, arcTurn H q s τ = H.endChart.symm ((ρ τ : ℂ) * θ) ∧
      arcTurn H q s τ ∈ H.endChart.source := fun τ hτ => by
    obtain ⟨r, hr, e⟩ := hpt τ hτ
    have e2 : ρ τ = r := by
      simp only [ρ, e, H.endChart.right_inv (hmem r hr), norm_mul, Complex.norm_real, hθ, mul_one,
        Real.norm_of_nonneg hr.1]
    exact ⟨by rw [e2]; exact e, e ▸ H.endChart.map_target (hmem r hr)⟩
  have hinj : InjOn ρ (Icc (-a) a) := fun x hx y hy hxy => by
    have e : arcTurn H q s x = arcTurn H q s y := by rw [(hρ x hx).1, (hρ y hy).1, hxy]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((H.arc_spec.1 _).1.injective e)
    have hm' : s * (x - y) = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
    have hlt : |(m : ℝ)| < 1 := by
      rw [← hm', abs_mul, hs.1, one_mul, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hm0, Int.cast_zero] at hm'
    rcases hone s hs.1 with rfl | rfl <;> linarith
  have hc : ContinuousOn ρ (Icc (-a) a) := continuous_norm.comp_continuousOn
    (H.endChart.continuousOn.comp ((H.arc_spec.1 _).1.continuous.comp
      (Circle.exp.continuous.comp (by fun_prop))).continuousOn fun τ hτ => (hρ τ hτ).2)
  have h00 : ρ 0 = 0 := by
    simp [ρ, arcTurn, (H.arc_spec.1 _).2.1, H.endChart_spec.2.1]
  have hneg : -a ∈ Icc (-a) a := ⟨le_rfl, by linarith⟩
  have hpos : a ∈ Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha.le⟩
  have hp1 : 0 < ρ (-a) := (norm_nonneg _).lt_of_ne fun e =>
    ha.ne' (by linarith [hinj hneg hz (e.symm.trans h00.symm)])
  have hp2 : 0 < ρ a := (norm_nonneg _).lt_of_ne fun e =>
    ha.ne' (hinj hpos hz (e.symm.trans h00.symm))
  set w := min (ρ (-a)) (ρ a) / 2 with hwa
  have hw : 0 < w := half_pos (lt_min hp1 hp2)
  obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc' (show -a ≤ 0 by linarith)
    (hc.mono (Icc_subset_Icc le_rfl ha.le))
    (show w ∈ Icc (ρ 0) (ρ (-a)) from
      ⟨h00.trans_le hw.le, by linarith [hwa, min_le_left (ρ (-a)) (ρ a)]⟩)
  obtain ⟨y, hy, hyw⟩ := intermediate_value_Icc ha.le
    (hc.mono (Icc_subset_Icc (by linarith) le_rfl))
    (show w ∈ Icc (ρ 0) (ρ a) from
      ⟨h00.trans_le hw.le, by linarith [hwa, min_le_right (ρ (-a)) (ρ a)]⟩)
  have hxy := hinj ⟨hx.1, hx.2.trans ha.le⟩ ⟨by linarith [hy.1], hy.2⟩ (hxw.trans hyw.symm)
  rw [show x = 0 by linarith [hx.2, hy.1], h00] at hxw
  exact hw.ne hxw

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The conjugated scaled radius of the polygon is the ray of the chart. -/
private theorem scaled_conj_radius (hang : ∀ q, H.angle q = -midAngle q) (ε r : ℝ)
    (q : Fin (4 * k)) :
    (ε : ℂ) * conj ((r : ℂ) * Complex.exp ((midAngle q : ℂ) * Complex.I)) =
      ((ε * r : ℝ) : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, hang]
  simp [mul_assoc]

/-- Shortly after it starts the loop of a core is on its radius. -/
private theorem eventually_coreFrom (Z : PointedMatchedCircle k) (q : Fin (4 * k)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioc (0 : ℝ) (9 / 10), coreFrom Z q t =
      Z.planePoint ((r : ℂ) * Complex.exp ((midAngle q : ℂ) * Complex.I)) := by
  have h0 : Tendsto (fun t : ℝ => expNegInvGlue (Real.sin (2 * π * t) /
      (1 + Real.cos (2 * π * t)))) (𝓝 0) (𝓝 0) := by
    have hx : ContinuousAt (fun t : ℝ => Real.sin (2 * π * t) / (1 + Real.cos (2 * π * t))) 0 :=
      (by fun_prop : Continuous fun t : ℝ => Real.sin (2 * π * t)).continuousAt.div
        (by fun_prop) (by norm_num)
    have hglue := (expNegInvGlue.contDiff (n := 0)).continuous.continuousAt.comp (x := (0 : ℝ)) hx
    simpa [ContinuousAt, Function.comp_def, expNegInvGlue.zero] using hglue
  filter_upwards [(h0.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds
      (show (0 : ℝ) < 9 / 10 by norm_num)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t hle ht
  have hA : 2 * π * t ∈ Ioo 0 (π / 2) := by
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  have hsin : 0 < Real.sin (2 * π * t) :=
    Real.sin_pos_of_pos_of_lt_pi hA.1 (by linarith [hA.2, Real.pi_pos])
  have hcos : 0 < Real.cos (2 * π * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hA.1, Real.pi_pos], hA.2⟩
  set x := Real.sin (2 * π * t) / (1 + Real.cos (2 * π * t))
  have hx : 0 < x := div_pos hsin (by linarith)
  refine ⟨expNegInvGlue x, ⟨expNegInvGlue.pos_of_pos hx, hle⟩, ?_⟩
  have hre : ((Circle.exp (-(2 * π * t)) : Circle) : ℂ).re = Real.cos (2 * π * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : ((Circle.exp (-(2 * π * t)) : Circle) : ℂ).im = -Real.sin (2 * π * t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [coreFrom, Z.coreLoop_eq_coreFlat q (by rw [hre]; linarith), coreFlat, hre, him, neg_div,
    neg_neg, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hx.le), Complex.ofReal_zero, zero_mul,
    zero_add]

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

section Body

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  {ι : P → W.carrier} (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι)
  (F : IsMiddleFlow W f v δ low high top c v' Θ)

include hι F

/-- The points of the model at the middle height are adherent to the side below. -/
private theorem mem_closure_side {y : P} (hy : f (ι y) = c) :
    y ∈ closure {y | f (ι y) < c} := by
  rw [hι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage]
  refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun s => Θ s (ι y))
    (((F.flow.continuous_orbit (ι y)).tendsto' 0 _ (F.flow.map_zero _)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hlt := F.flow.strictMono_height (F.field_middle hy) (show s < 0 from hs)
  simp only [F.flow.map_zero, hy] at hlt
  obtain ⟨z, hz⟩ : Θ s (ι y) ∈ range ι := hι.range_eq ▸
    (F.flow.mem_interior_iff s _).2 (F.middle_mem_interior hy)
  exact ⟨z, show f (ι z) < c by rw [hz]; linarith, hz⟩

/-- The closed side. -/
private theorem closure_side : closure {y | f (ι y) < c} = {y | f (ι y) ≤ c} := by
  refine Subset.antisymm (closure_minimal (fun y hy => le_of_lt (show f (ι y) < c from hy))
    (isClosed_le (F.height.contMDiff.continuous.comp hι.isOpenEmbedding.continuous)
      continuous_const)) fun y hy => ?_
  rcases (show f (ι y) ≤ c from hy).lt_or_eq with h | h
  exacts [subset_closure h, mem_closure_side hι F h]

/-- What is below the side is what is not above the middle level. -/
private theorem lowerBody_side : lowerBody ι {y | f (ι y) < c} = {q | f q ≤ c} := by
  rw [lowerBody, closure_side hι F]
  ext q
  simp only [mem_compl_iff, mem_image, mem_ofPred_eq, not_exists, not_and]
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h y hy e => hy (by rw [e]; exact h)⟩
  obtain ⟨y, hy⟩ : q ∈ range ι :=
    hι.range_eq ▸ (F.height.isInteriorPoint_iff q).2 (F.middle_pos.trans hlt)
  exact h y (by rw [hy]; exact hlt.not_ge) hy

end Body

/-- **The middle level is placed.** -/
theorem isPlaced_middle {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}
    {e : H.Surface → W.carrier} {sh : H.Surface → M.carrier}
    (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (hsh : IsShadow H W f δ low c Θ e sh)
    (he : Topology.IsEmbedding e) (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e)
    (hei : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x))
    (hr : range e = {q | f q = c})
    (hframe : ∀ x, Sutured.IsPositiveFrame W.orientation (e x)
      ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I])
    (ha : (e '' ⋃ i, range (H.alpha i)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)})
    (hb : (e '' ⋃ j, range (H.beta j)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = high ∧
        Tendsto (fun t => Θ t q) atTop (𝓝 p)})
    (hang : ∀ q, H.angle q = -PointedMatchedCircle.midAngle q)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {ι : P → W.carrier}
    (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι) {e' : H.Surface → P}
    (he' : ∀ x, ι (e' x) = e x)
    (ψ : Z.Surface ≃ₜ M.carrier) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hψ : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 →
      ψ (Z.planePoint z) = sh (H.endChart.symm ((ε : ℂ) * conj z)))
    (hψcore : ∀ i, ψ '' PointedMatchedCircle.Surface.handleCore Z i =
      sh '' range (H.arc i) \ sh '' (H.endChart.symm '' ball 0 (ε / 2))) :
    IsPlaced H W.orientation (fun x => column W f δ c Θ 0 (ψ x)) ι {y | f (ι y) < c} e' := by
  have hfc := F.height.contMDiff.continuous
  obtain rfl : e = ι ∘ e' := funext fun x => (he' x).symm
  have hfe : ∀ x, f (ι (e' x)) = c := fun x => hr.subset (mem_range_self x)
  have hec : Continuous e' := hι.isOpenEmbedding.isEmbedding.continuous_iff.2 he.continuous
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e' := fun x => by
    obtain ⟨Φ, hΦ, hΦι⟩ := hι.isLocalDiffeomorph (e' x)
    have hm : ι (e' x) ∈ Φ.target := by rw [hΦι hΦ]; exact Φ.map_source hΦ
    refine ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hm)).comp x
      (hes x)).congr_of_eventuallyEq ?_
    filter_upwards [hec.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)] with y hy
    exact ((congrArg Φ.symm (hΦι hy)).trans (Φ.left_inv hy)).symm
  refine ⟨.of_comp hec hι.isOpenEmbedding.continuous he, hsm, fun x a b hab => hei x ?_,
    ?_, ?_, fun j => ?_, fun i => ?_, ?_⟩
  · rw [mfderiv_comp x (hι.contMDiff.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡 3) (𝓡∂ 3) ι (e' x)) hab
  · -- the frontier
    have hopen : IsOpen {y | f (ι y) < c} :=
      isOpen_lt (hfc.comp hι.isOpenEmbedding.continuous) continuous_const
    rw [frontier, hopen.interior_eq, closure_side hι F]
    ext y
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, ← le_antisymm_iff]
    refine ⟨fun ⟨x, hx⟩ => hx ▸ hfe x, fun hy => ?_⟩
    obtain ⟨x, hx⟩ := hr.symm.subset hy
    exact ⟨x, hι.isOpenEmbedding.injective hx⟩
  · -- the orientation
    have hd : ∀ x, δ / 4 ≤ f (ι (e' x)) := fun x => by
      linarith [hfe x, F.lt_middle, F.height.pos]
    refine isCooriented_of_isPositiveFrame (f := fun q => f q - c) (w := v') hι
      (fun y hy (h : f (ι y) < c) => by linarith) F.flow.contMDiff_height
      (fun x => sub_eq_zero.2 (hfe x))
      (fun x => F.flow.mfderiv_pos _ (F.field_middle (hfe x))) fun x => ?_
    rw [show v' ((ι ∘ e') x) = v ((ι ∘ e') x) from F.eq_field _ (hd x)]
    exact hframe x
  · -- above
    obtain ⟨n, p, Φ, -, hΦ, hp⟩ := F.exists_saddles_upper
    have hpc : ∀ i, Canon.IsCriticalPoint (𝓡∂ 3) f (p i) ∧ f (p i) = high := fun i =>
      hp.subset (mem_range_self i)
    obtain ⟨D, hD, hDb⟩ := exists_contraction F.flow.neg hΦ
      (fun i => by linarith [(hpc i).2, F.mem.2])
      (fun i q h1 h2 => neg_ne_zero.2 fun hv => by
        obtain ⟨-, hl⟩ := F.eq_low_of_zero
          ⟨by linarith [F.middle_pos], by linarith [(hpc i).2]⟩ hv
        linarith [F.mem.1])
      (fun i => (F.finite_zeros F.middle_pos).subset fun q hq =>
        ⟨neg_eq_zero.1 hq.1, by linarith [hq.2, (hpc i).2, F.mem.2]⟩)
      ⟨fun u => (ι ∘ e') (H.beta j u),
        hes.continuous.comp (H.circle_spec.1 j).1.contMDiff.continuous⟩
      fun u => by
        obtain ⟨-, q, hq, hqh, hlim⟩ :=
          hb.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨j, mem_range_self u⟩))
        obtain ⟨i, hi⟩ := hp.symm.subset ⟨hq, hqh⟩
        exact ⟨F.middle_mem_interior (hfe _), by simp [hfe], i,
          hi ▸ hlim.comp tendsto_neg_atBot_atTop⟩
    have hge : ∀ ζ, c ≤ f (D ζ) := fun ζ => by linarith [hD ζ]
    have hin : ∀ ζ, ∃ y, ι y = D ζ := fun ζ => by
      exact hι.range_eq.symm.subset
        ((F.height.isInteriorPoint_iff _).2 (F.middle_pos.trans_le (hge ζ)))
    choose G hG using hin
    refine ⟨⟨G, hι.isOpenEmbedding.isEmbedding.continuous_iff.2
      ((show ι ∘ G = D from funext hG) ▸ D.continuous)⟩, ?_, fun ζ u hu =>
        hι.isOpenEmbedding.injective ((hG ζ).trans (hDb ζ u hu))⟩
    rintro _ ⟨ζ, rfl⟩ (h : f (ι (G ζ)) < c)
    rw [hG] at h
    exact (hge ζ).not_gt h
  · -- below
    obtain ⟨n, p, Φ, -, hΦ, hp⟩ := F.exists_saddles
    have hpc : ∀ i, Canon.IsCriticalPoint (𝓡∂ 3) f (p i) ∧ f (p i) = low := fun i =>
      hp.subset (mem_range_self i)
    have hlow : 0 < low := F.height.pos.trans F.height.lt_low
    obtain ⟨D, hD, hDb⟩ := exists_contraction F.flow hΦ
      (fun i => by linarith [(hpc i).2, F.mem.1])
      (fun i q h1 h2 hv => by
        obtain ⟨-, hl⟩ := F.eq_low_of_zero
          ⟨by linarith [(hpc i).2], by linarith [F.mem.2]⟩ hv
        linarith [(hpc i).2])
      (fun i => (F.finite_zeros hlow).subset fun q hq =>
        ⟨hq.1, by linarith [hq.2, (hpc i).2]⟩)
      ⟨fun u => (ι ∘ e') (H.alpha i u),
        hes.continuous.comp (H.circle_spec.2.1 i).1.contMDiff.continuous⟩
      fun u => by
        obtain ⟨-, q, hq, hql, hlim⟩ :=
          ha.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_range_self u⟩))
        obtain ⟨l, hl⟩ := hp.symm.subset ⟨hq, hql⟩
        exact ⟨F.middle_mem_interior (hfe _), by simp [hfe], l, hl ▸ hlim⟩
    refine ⟨D, ?_, hDb⟩
    rw [lowerBody_side hι F]
    rintro _ ⟨ζ, rfl⟩
    exact show f (D ζ) ≤ c by linarith [hD ζ]
  -- the arcs go down the columns
  rw [lowerBody_side hι F]
  set S := (⋃ i, range (H.alpha i))ᶜ
  have hchart : ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm z ∈ S := fun z hz h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H.circle_spec.2.1 l).2 hl
      (H.endChart.map_target (H.endChart_spec.2.2.1.symm ▸ hz))
  have harc : ∀ i u, H.arc i u ∈ S := fun i u h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 l) (mem_range_self u) hl
  have hsc : ∀ x ∈ S, ContinuousAt sh x := fun x hx =>
    (hsh.isLocalDiffeomorphAt F hes hei hx).contMDiffAt.continuousAt
  have hpunct : H.endChart.symm 0 = H.puncture := by
    rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  have hψ0 : ψ (Z.planePoint 0) = sh H.puncture := by
    rw [hψ 0 (by norm_num), map_zero, mul_zero, hpunct]
  have hcol : ContinuousOn (fun b : ℝ × M.carrier => column W f δ c Θ b.1 b.2)
      (Icc 0 c ×ˢ (columnFeet W f δ low Θ)ᶜ) := fun b hb => by
    rcases hb.1.1.eq_or_lt with h | h
    · rw [show b = (0, b.2) from Prod.ext h.symm rfl]
      exact (F.continuousWithinAt_column b.2).mono
        (prod_mono Icc_subset_Ici_self (subset_univ _))
    · exact (F.contMDiffAt_column (F.middle_mem_domain hb.2 hb.1) h).continuousAt.continuousWithinAt
  have hc0 := F.middle_pos.le
  have hht : ∀ r : I, c * (1 - (r : ℝ)) ∈ Icc 0 c := fun r =>
    ⟨mul_nonneg hc0 (by linarith [r.2.2]), mul_le_of_le_one_right hc0 (by linarith [r.2.1])⟩
  have hP0 : H.puncture ∈ S := hpunct ▸ hchart 0 (mem_ball_self one_pos)
  have hfeet : ∀ {x}, x ∈ S → sh x ∉ columnFeet W f δ low Θ := fun hx => (hsh _ hx).1
  let τ : C(I, W.carrier) := ⟨fun r => column W f δ c Θ (c * (1 - r)) (sh H.puncture),
    hcol.comp_continuous ((continuous_const.mul (continuous_const.sub
      continuous_subtype_val)).prodMk continuous_const) fun r => ⟨hht r, hfeet hP0⟩⟩
  refine ⟨τ, ?_, ?_, ?_, fun q s hs => ?_⟩
  · show column W f δ c Θ (c * (1 - 0)) (sh H.puncture) = _
    rw [sub_zero, mul_one]
    exact (hsh _ hP0).2
  · show column W f δ c Θ (c * (1 - 1)) (sh H.puncture) = _
    rw [sub_self, mul_zero, hψ0]
  · rintro _ ⟨r, rfl⟩
    exact (F.f_column (F.middle_mem_domain (hfeet hP0) (hht r))).trans_le (hht r).2
  -- two parametrisations of one circle of the start
  set i := Z.matching q
  have hLi : Injective (sh ∘ H.arc i) := fun a b hab => (H.arc_spec.1 i).1.injective
    (hsh.injOn he.injective (harc i a) (harc i b) hab)
  have hLc : Continuous (sh ∘ H.arc i) := continuous_iff_continuousAt.2 fun u =>
    (hsc _ (harc i u)).comp (H.arc_spec.1 i).1.continuous.continuousAt
  have hrad : ∀ (p : Fin (4 * 1)) (r : ℝ), Z.matching p = i → r ∈ Ioc (0 : ℝ) 1 →
      ψ (Z.planePoint ((r : ℂ) * Complex.exp ((midAngle p : ℂ) * Complex.I))) ∈
        range (sh ∘ H.arc i) := fun p r hp hr' => by
    have hn : ‖(r : ℂ) * Complex.exp ((midAngle p : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr'.1.le]
    rcases le_total r (1 / 2) with h | h
    · have hlt : ε * r < 1 := by nlinarith [hε.1, hε.2]
      have hpos : 0 ≤ ε * r := mul_nonneg hε.1.le hr'.1.le
      have hn' : ‖((ε * r : ℝ) : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I)‖ = ε * r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hpos]
      obtain ⟨u, hu⟩ := (H.arc_rays i _ (mem_ball_zero_iff.2 (hn'.trans_lt hlt))).2
        (.inr ⟨p, hp, by rw [hn']⟩)
      exact ⟨u, by rw [comp_apply, hu, hψ _ (hn.trans_le (by linarith)),
        scaled_conj_radius hang]⟩
    · have hside : sidePoint p (1 / 2) = Complex.exp ((midAngle p : ℂ) * Complex.I) := by
        rw [sidePoint, midAngle]
        push_cast
        ring_nf
      have hmem : Z.planePoint ((r : ℂ) * Complex.exp ((midAngle p : ℂ) * Complex.I)) ∈
          Surface.handleCore Z i := ⟨p, r, hp, ⟨h, hr'.2⟩, by
            rw [Z.polar_eq_side ⟨hr'.1.le, hr'.2⟩, hside]⟩
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ((hψcore i).subset (mem_image_of_mem ψ hmem)).1
      exact ⟨u, hu⟩
  obtain ⟨g, n, hn, hgc, hg0, hg1, hg, hgpos⟩ := exists_turn hLc hLi
    (C := ψ ∘ Z.coreLoop q) (ψ.continuous.comp (Z.continuous_coreLoop q))
    (ψ.injective.comp (Z.coreLoop_injective q))
    (by
      rintro _ ⟨u, rfl⟩
      rcases (Z.mem_range_coreLoop q _).1 (mem_range_self u) with e | ⟨p, r, hp, hr', e⟩
      · exact ⟨1, by rw [comp_apply, comp_apply, e, hψ0, (H.arc_spec.1 i).2.1]⟩
      · rw [comp_apply, e]
        exact hrad p r hp hr')
    (by
      show ψ (Z.coreLoop q 1) = sh (H.arc i 1)
      rw [show Z.coreLoop q 1 = Z.planePoint 0 from if_pos rfl, hψ0, (H.arc_spec.1 i).2.1])
  have hns : n = s := by
    have hs1 := hs.1
    rw [abs_eq zero_le_one] at hn hs1
    by_contra hne
    have hneg : n = -s := by
      rcases hn with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    have hnn : n * n = 1 := by rcases hn with rfl | rfl <;> norm_num
    refine not_leavesBy_neg hs (hneg ▸ ⟨by rcases hn with rfl | rfl <;> norm_num, ?_⟩)
    obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_coreFrom Z q)
    have hη0 : (0 : ℝ) < η := hη
    set t₀ := min η 1 / 2 with htt
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> [positivity; linarith [min_le_right η 1]]
    filter_upwards [Ioo_mem_nhdsGT (hgpos t₀ ht₀)] with x hx
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc ht₀.1.le
      (continuous_const.mul hgc).continuousOn
      (show x ∈ Icc (n * g 0) (n * g t₀) from ⟨by rw [hg0, mul_zero]; exact hx.1.le, hx.2.le⟩)
    have ht0 : t ≠ 0 := fun e => by simp [e, hg0] at htx; linarith [hx.1]
    have ht' : t ∈ Ioo 0 η := ⟨ht.1.lt_of_ne' ht0,
      by linarith [ht.2, min_le_left η 1]⟩
    obtain ⟨r, hr', hrt⟩ := hsmall ht'
    have hrn : ‖(r : ℂ) * Complex.exp ((midAngle q : ℂ) * Complex.I)‖ ≤ 9 / 10 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr'.1.le]
      exact hr'.2
    have h1 : ε * r ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hε.1 hr'.1, by nlinarith [hε.1, hε.2, hr'.2]⟩
    refine ⟨ε * r, h1, ?_⟩
    have hgt := hg t ⟨ht.1, by linarith [ht.2, ht₀.2]⟩
    simp only [comp_apply] at hgt
    rw [show Z.coreLoop q (Circle.exp (-(2 * π * t))) = coreFrom Z q t from rfl, hrt,
      hψ _ hrn, scaled_conj_radius hang] at hgt
    show H.arc i (Circle.exp (2 * π * (n * x))) = _
    have htx' : n * g t = x := htx
    rw [show n * x = g t by linear_combination (g t) * hnn - n * htx']
    refine hsh.injOn he.injective (harc _ _) (hchart _ (mem_ball_zero_iff.2 ?_)) hgt.symm
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h1.1.le]
    exact h1.2
  subst hns
  -- the straight change of the turns
  let turnAt : I × I → ℝ := fun a => (1 - (a.2 : ℝ)) * (n * a.1) + a.2 * g a.1
  have hturnAt : Continuous turnAt := by fun_prop
  let G : C(I × I, W.carrier) :=
    ⟨fun a => column W f δ c Θ (c * (1 - a.2)) (sh (H.arc i (Circle.exp (2 * π * turnAt a)))),
      hcol.comp_continuous ((continuous_const.mul (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).prodMk (hLc.comp
          (Circle.exp.continuous.comp (continuous_const.mul hturnAt))))
        fun a => ⟨hht a.2, hfeet (harc _ _)⟩⟩
  refine ⟨G, ?_, fun t => ?_, fun t => ?_, fun r => ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact (F.f_column (F.middle_mem_domain (hfeet (harc _ _)) (hht a.2))).trans_le (hht a.2).2
  · show column W f δ c Θ (c * (1 - 0)) (sh (H.arc i (Circle.exp (2 * π * turnAt (t, 0))))) = _
    rw [sub_zero, mul_one, (hsh _ (harc _ _)).2]
    simp [turnAt, arcTurn, i]
  · show column W f δ c Θ (c * (1 - 1)) (sh (H.arc i (Circle.exp (2 * π * turnAt (t, 1))))) = _
    rw [sub_self, mul_zero]
    refine congrArg (column W f δ c Θ 0) (Eq.trans ?_ (hg t t.2).symm)
    simp [turnAt]
  · show column W f δ c Θ (c * (1 - r)) (sh (H.arc i (Circle.exp (2 * π * turnAt (0, r))))) = _
    simp [turnAt, hg0, τ, (H.arc_spec.1 _).2.1]
  · show column W f δ c Θ (c * (1 - r)) (sh (H.arc i (Circle.exp (2 * π * turnAt (1, r))))) = _
    have h1 : turnAt (1, r) = n := by simp [turnAt, hg1]; ring
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl <;>
      simp [h1, τ, (H.arc_spec.1 _).2.1]

end FloerTheory.BorderedSides

end
