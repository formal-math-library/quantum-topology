/-
Maps of the closed disc: Möbius maps, the half turn, and the reflection.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.StatementNotions.BareHolomorphicCurve.Disc

/-!
# Maps of the closed disc

The Möbius maps `w ↦ (w + a) / (1 + a w)` and the half turn `z ↦ -z` of the closed disc are
holomorphic, the reflection `z ↦ conj z` is not.  For `a` near one the identity and the Möbius map
embed most of two discs into one disc.  The disc lies in `ℂ³` along the first axis, with boundary
on a Lagrangian cylinder.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.DiscMaps

open Canon.Models.CayleyDisc EuclideanHalfSpace BorderedRiemannSurface
open SkeinsOnBranes.Disc (contMDiff_val index mfderiv_val middle planeEquiv planeEquiv_apply scale
  val_middle val_ne_centre)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-! ### Holomorphy on open sets -/

/-- A map to the disc is holomorphic on an open set if its values are so in every chart. -/
theorem isHolomorphic_restrict {O : Opens S} {f : S → Surface} (hf : ContinuousOn f O)
    (h : ∀ x, ∀ z : ℂ, 0 < z.im →
      DifferentiableAt ℂ (fun w => val (f ((chartAt (EuclideanHalfSpace 2) x).symm
        (ofComplex w)))) z) :
    IsHolomorphic fun p : O => f p := by
  refine ⟨continuousOn_iff_continuous_domRestrict.1 hf, ?_⟩
  rintro e he _ ⟨c, rfl⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain rfl := mem_singleton_iff.1 hx
  refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
  have hv : val (f ((chartAt (EuclideanHalfSpace 2) (x : S)).symm (ofComplex z))) ≠ centre c :=
    subtypeRestr_symm_coe x hs.1 ▸ hs.2
  have hd := h x z hz
  refine ⟨fun w => cayley c (val (f ((chartAt (EuclideanHalfSpace 2) (x : S)).symm
    (ofComplex w)))), ((hd.const_add _).const_mul _).div (hd.const_sub _)
      (sub_ne_zero.2 hv.symm), ?_⟩
  filter_upwards [continuous_ofComplex.continuousAt.eventually
    (((chartAt (EuclideanHalfSpace 2) (x : S)).subtypeRestr ⟨x⟩).open_target.mem_nhds hs.1)]
    with w hw
  rw [← subtypeRestr_symm_coe x hw]
  exact toComplex_chart c _

/-! ### Möbius maps -/

/-- The denominator of the Möbius map has no zero in the closed disc. -/
theorem one_add_mul_ne_zero {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) : 1 + a * w ≠ 0 := by
  intro h
  have h1 : (a : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : |a| * ‖w‖ = 1 := by simpa using congrArg norm h1
  nlinarith [abs_nonneg a, norm_nonneg w]

/-- The Möbius map `w ↦ (w + a) / (1 + a w)`. -/
def moebius (a : ℝ) (w : ℂ) : ℂ := (w + a) / (1 + a * w)

/-- The difference of the squares of denominator and numerator of the Möbius map. -/
theorem sq_norm_moebius (a : ℝ) (w : ℂ) :
    ‖1 + a * w‖ ^ 2 - ‖w + a‖ ^ 2 = (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

/-- The Möbius map preserves the closed disc. -/
theorem norm_moebius_le {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖moebius a w‖ ≤ 1 := by
  rw [moebius, norm_div, div_le_one (norm_pos_iff.2 (one_add_mul_ne_zero ha hw)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg, sq_norm_moebius]
  have := (sq_lt_one_iff_abs_lt_one a).2 ha
  exact mul_nonneg (by linarith) (by nlinarith [norm_nonneg w])

/-- The Möbius map preserves the unit circle. -/
theorem norm_moebius_eq {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ = 1) : ‖moebius a w‖ = 1 := by
  rw [moebius, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (one_add_mul_ne_zero ha hw.le)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm, ← sub_eq_zero, sq_norm_moebius, hw]
  simp

/-- The Möbius maps of `a` and `-a` are inverse to each other. -/
theorem moebius_neg_moebius {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    moebius (-a) (moebius a w) = w := by
  have h := one_add_mul_ne_zero ha hw
  have h1 : (1 : ℂ) - a ^ 2 ≠ 0 := by
    have := (sq_lt_one_iff_abs_lt_one a).2 ha
    exact_mod_cast (sub_pos.2 this).ne'
  have h2 : moebius a w + ((-a : ℝ) : ℂ) = (1 - a ^ 2) * w / (1 + a * w) := by
    rw [moebius, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; push_cast; ring
  have h3 : 1 + ((-a : ℝ) : ℂ) * moebius a w = (1 - a ^ 2) / (1 + a * w) := by
    rw [moebius, eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]; push_cast; ring
  rw [moebius, h2, h3, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ h1]

/-- The Möbius map is continuous on the closed disc. -/
theorem continuousOn_moebius {a : ℝ} (ha : |a| < 1) :
    ContinuousOn (moebius a) (Metric.closedBall 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw =>
    one_add_mul_ne_zero ha (mem_closedBall_zero_iff.1 hw)

/-- For `a` near one the Möbius map is nearly constant away from `-1`. -/
theorem norm_moebius_sub_le {s ρ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hρ : s < ρ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (h : ρ ≤ ‖w + 1‖) : ‖moebius (1 - s) w - 1‖ ≤ 2 * s / (ρ - s) := by
  have ha : |1 - s| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h0 := one_add_mul_ne_zero ha hw
  have e : moebius (1 - s) w - 1 = s * (w - 1) / (1 + ((1 - s : ℝ) : ℂ) * w) := by
    rw [moebius, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]; push_cast; ring
  have h1 : ρ - s ≤ ‖1 + ((1 - s : ℝ) : ℂ) * w‖ := by
    have e1 : w + 1 = (1 + ((1 - s : ℝ) : ℂ) * w) + s * w := by push_cast; ring
    have h2 := norm_add_le (1 + ((1 - s : ℝ) : ℂ) * w) (s * w)
    rw [← e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le] at h2
    nlinarith
  have h2 : ‖w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact div_le_div₀ (by positivity) (by nlinarith) (by linarith) h1

/-- The inverse of the Möbius map is nearly constant away from `1`. -/
theorem norm_moebius_add_le {s ρ : ℝ} (hs : 0 < s) (hs1 : s < 1) (hρ : s < ρ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (h : ρ ≤ ‖z - 1‖) : ‖moebius (-(1 - s)) z + 1‖ ≤ 2 * s / (ρ - s) := by
  have h1 := norm_moebius_sub_le hs hs1 hρ (w := -z) (by rwa [norm_neg])
    (by rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg])
  have e : moebius (-(1 - s)) z + 1 = -(moebius (1 - s) (-z) - 1) := by
    rw [moebius, moebius]
    push_cast
    rw [show (-z + (1 - (s : ℂ))) / (1 + (1 - (s : ℂ)) * -z) =
      -((z + -(1 - (s : ℂ))) / (1 + -(1 - (s : ℂ)) * z)) by rw [← neg_div]; congr 1 <;> ring]
    ring
  rwa [e, norm_neg]

/-- A Möbius map as a map of the disc. -/
def turn {a : ℝ} (ha : |a| < 1) (p : Surface) : Surface :=
  ⟨moebius a (val p), mem_closedBall_zero_iff.2 (norm_moebius_le ha (norm_val_le p))⟩

/-- The Möbius map is a continuous map of the disc. -/
theorem continuous_turn {a : ℝ} (ha : |a| < 1) : Continuous (turn ha) :=
  ((continuousOn_moebius ha).comp_continuous continuous_val fun p =>
    mem_closedBall_zero_iff.2 (norm_val_le p)).subtype_mk _

/-- A Möbius map as a homeomorphism of the disc. -/
def turnHomeomorph {a : ℝ} (ha : |a| < 1) : Surface ≃ₜ Surface where
  toFun := turn ha
  invFun := turn (a := -a) (by rwa [abs_neg])
  left_inv p := val_injective (moebius_neg_moebius ha (norm_val_le p))
  right_inv p := val_injective <| by
    have h := moebius_neg_moebius (a := -a) (by rwa [abs_neg]) (norm_val_le p)
    rwa [neg_neg] at h
  continuous_toFun := continuous_turn ha
  continuous_invFun := continuous_turn _

/-- Two discs over one: the identity and the Möbius map. -/
abbrev parts {a : ℝ} (ha : |a| < 1) : Surface ⊕ Surface → Surface := Sum.elim id (turn ha)

/-- The map of two discs to one is open. -/
theorem isOpenMap_parts {a : ℝ} (ha : |a| < 1) : IsOpenMap (parts ha) :=
  isOpenMap_sum.2 ⟨IsOpenMap.id, (turnHomeomorph ha).isOpenMap⟩

/-- The map of two discs to one is continuous. -/
theorem continuous_parts {a : ℝ} (ha : |a| < 1) : Continuous (parts ha) :=
  continuous_id.sumElim (continuous_turn ha)

/-- The map of two discs to one is holomorphic. -/
theorem isHolomorphic_parts {a : ℝ} (ha : |a| < 1) (O : Opens (Surface ⊕ Surface)) :
    IsHolomorphic fun p : O => parts ha p := by
  refine isHolomorphic_restrict (continuous_parts ha).continuousOn fun x z hz => ?_
  have hd : ∀ b, DifferentiableAt ℂ (invCayley b) z := fun b =>
    ((differentiableAt_id.sub_const _).const_mul _).div (differentiableAt_id.add_const _)
      (add_I_ne_zero hz.le)
  have he : ∀ b, (fun w => val ((chart b).symm (ofComplex w))) =ᶠ[𝓝 z] invCayley b := fun b => by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    rw [val_chart_symm, toComplex_ofComplex hw.le]
  rcases x with x | x
  · rw [ChartedSpace.sum_chartAt_inl]
    exact (hd _).congr_of_eventuallyEq (he _)
  · rw [ChartedSpace.sum_chartAt_inr]
    have h1 := one_add_mul_ne_zero ha (norm_invCayley_le (decide (val x ≠ 1)) hz.le)
    exact (((hd _).add_const _).div (((hd _).const_mul _).const_add _) h1).congr_of_eventuallyEq
      ((he _).fun_comp (moebius a))

/-! ### The half turn -/

/-- The half turn `z ↦ -z` of the disc. -/
def negPoint (p : Surface) : Surface :=
  ⟨-val p, mem_closedBall_zero_iff.2 ((norm_neg _).trans_le (norm_val_le p))⟩

/-- The half turn in the plane. -/
theorem val_negPoint (p : Surface) : val (negPoint p) = -val p := rfl

/-- Two half turns give the identity. -/
theorem negPoint_negPoint (p : Surface) : negPoint (negPoint p) = p :=
  val_injective (neg_neg (val p))

/-- The half turn is continuous. -/
theorem continuous_negPoint : Continuous negPoint := continuous_val.neg.subtype_mk _

/-- The centres of the two charts are opposite points. -/
theorem centre_not (b : Bool) : centre (!b) = -centre b := by cases b <;> simp [centre]

/-- The half turn exchanges the two charts. -/
theorem chart_negPoint (b : Bool) (p : Surface) : chart (!b) (negPoint p) = chart b p := by
  show ofComplex (cayley (!b) (-val p)) = ofComplex (cayley b (val p))
  rw [cayley, cayley, centre_not, ← neg_div_neg_eq]
  congr 2 <;> ring

/-- The half turn is smooth. -/
theorem contMDiff_negPoint : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ negPoint := by
  intro p
  obtain ⟨b, hb⟩ : chartAt (EuclideanHalfSpace 2) p ∈ range chart := chart_mem_atlas _ p
  have hp : p ∈ (chart b).source := hb ▸ mem_chart_source _ p
  have hm : ∀ c, chart c ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Surface := fun c =>
    IsManifold.subset_maximalAtlas ⟨c, rfl⟩
  have hs : MapsTo negPoint (chart b).source (chart (!b)).source := fun q hq h =>
    hq (neg_injective (h.trans (centre_not b)))
  refine ((contMDiffOn_iff_of_mem_maximalAtlas (hm b) (hm !b) Subset.rfl hs).2
    ⟨continuous_negPoint.continuousOn, ?_⟩).contMDiffAt ((chart b).open_source.mem_nhds hp)
  refine contDiffOn_id.congr ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq]
  exact congrArg (𝓡∂ 2) (chart_negPoint b q)

/-- The half turn as a diffeomorphism. -/
def halfTurn : Surface ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Surface where
  toFun := negPoint
  invFun := negPoint
  left_inv := negPoint_negPoint
  right_inv := negPoint_negPoint
  contMDiff_toFun := contMDiff_negPoint
  contMDiff_invFun := contMDiff_negPoint

/-- The half turn exchanges the two charts of the disc. -/
theorem negPoint_chart_symm (b : Bool) (v : EuclideanHalfSpace 2) :
    negPoint ((chart b).symm v) = (chart !b).symm v := by
  have h := chart_negPoint b ((chart b).symm v)
  rw [(chart b).right_inv (mem_univ v)] at h
  have hs : negPoint ((chart b).symm v) ∈ (chart !b).source := fun h' : -val _ = centre (!b) =>
    (chart b).map_target (mem_univ v) (neg_injective (h'.trans (centre_not b)))
  rw [← h, (chart !b).left_inv hs, h]

/-- The half turn is holomorphic. -/
theorem isHolomorphic_negPoint : IsHolomorphic negPoint := by
  refine ⟨continuous_negPoint, ?_⟩
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  have h := BorderedRiemannSurface.isHolomorphicInside (X := Surface) (chart !b)
    (mem_range_self _) (chart c) (mem_range_self _)
  have e : negPoint ∘ (chart b).symm = (chart !b).symm := funext (negPoint_chart_symm b)
  show IsHolomorphicInside (chart c ∘ (negPoint ∘ (chart b).symm)) _
  rw [e]
  refine h.mono fun z hz => ⟨hz.1, trivial, ?_⟩
  have := hz.2.2
  rwa [mem_preimage, mem_preimage, negPoint_chart_symm] at this

/-- The half turn is a biholomorphism. -/
theorem isBiholomorphism_halfTurn : IsBiholomorphism halfTurn :=
  ⟨isHolomorphic_negPoint, isHolomorphic_negPoint⟩

/-! ### The reflection -/

/-- The reflection `z ↦ conj z` of the disc. -/
def conjPoint (p : Surface) : Surface :=
  ⟨conj (val p), mem_closedBall_zero_iff.2 ((RCLike.norm_conj _).trans_le (norm_val_le p))⟩

/-- The reflection in the plane. -/
theorem val_conjPoint (p : Surface) : val (conjPoint p) = conj (val p) := rfl

/-- Two reflections give the identity. -/
theorem conjPoint_conjPoint (p : Surface) : conjPoint (conjPoint p) = p :=
  val_injective (Complex.conj_conj (val p))

/-- The reflection is continuous. -/
theorem continuous_conjPoint : Continuous conjPoint :=
  (Complex.continuous_conj.comp continuous_val).subtype_mk _

/-- The centres of the charts are real. -/
theorem conj_centre (b : Bool) : conj (centre b) = centre b := by cases b <;> simp [centre]

/-- The reflection in the charts of the disc. -/
theorem toComplex_chart_conjPoint (b : Bool) (p : Surface) :
    toComplex (chart b (conjPoint p)) = -conj (toComplex (chart b p)) := by
  rw [toComplex_chart, toComplex_chart, val_conjPoint, cayley, cayley]
  simp only [map_div₀, map_mul, map_add, map_sub, Complex.conj_I, conj_centre]
  ring

/-- The reflection is smooth. -/
theorem contMDiff_conjPoint : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ conjPoint := by
  intro p
  obtain ⟨b, hb⟩ : chartAt (EuclideanHalfSpace 2) p ∈ range chart := chart_mem_atlas _ p
  have hp : p ∈ (chart b).source := hb ▸ mem_chart_source _ p
  have hm : chart b ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Surface :=
    IsManifold.subset_maximalAtlas ⟨b, rfl⟩
  have hs : MapsTo conjPoint (chart b).source (chart b).source := fun q hq h =>
    hq ((Complex.conj_conj (val q)).symm.trans ((congrArg conj h).trans (conj_centre b)))
  refine ((contMDiffOn_iff_of_mem_maximalAtlas hm hm Subset.rfl hs).2
    ⟨continuous_conjPoint.continuousOn, ?_⟩).contMDiffAt ((chart b).open_source.mem_nhds hp)
  refine ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((-(Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
      (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))).contDiff.contDiffOn.congr ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hq]
  have h : ∀ v : EuclideanHalfSpace 2, planeEquiv ((𝓡∂ 2) v) = toComplex v := fun v => by
    rw [planeEquiv_apply, planeCoord_apply]
    rfl
  refine planeEquiv.injective ((h _).trans ((toComplex_chart_conjPoint b q).trans ?_))
  rw [← h]
  exact (planeEquiv.apply_symm_apply _).symm

/-- The reflection as a diffeomorphism. -/
def reflection : Surface ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Surface where
  toFun := conjPoint
  invFun := conjPoint
  left_inv := conjPoint_conjPoint
  right_inv := conjPoint_conjPoint
  contMDiff_toFun := contMDiff_conjPoint
  contMDiff_invFun := contMDiff_conjPoint

/-- In the charts the reflection of the disc is `z ↦ -conj z`. -/
theorem cayley_conj_invCayley {z : ℂ} (hz : 0 < z.im) :
    cayley true (conj (invCayley true z)) = -conj z := by
  have h := (cayley_invCayley (b := true) (add_I_ne_zero hz.le)).2
  rw [cayley] at h ⊢
  conv_rhs => rw [← h]
  simp only [centre, if_true, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I]
  ring

/-- The map `w ↦ -conj w` is nowhere holomorphic. -/
theorem not_differentiableAt_neg_conj (z : ℂ) : ¬ DifferentiableAt ℂ (fun w => -conj w) z := by
  intro h
  have h1 := (h.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.neg
  have h2 : ∀ v, fderiv ℂ (fun w => -conj w) z v = -conj v := fun v => DFunLike.congr_fun h1 v
  have h3 := (fderiv ℂ (fun w => -conj w) z).map_smul Complex.I 1
  rw [h2, h2] at h3
  simp [Complex.ext_iff] at h3
  norm_num at h3

/-- The chart at the middle of the disc. -/
theorem val_chartAt_middle {z : ℂ} (hz : 0 ≤ z.im) :
    val ((chartAt (EuclideanHalfSpace 2) middle).symm (ofComplex z)) = invCayley true z := by
  show val ((chart _).symm (ofComplex z)) = _
  rw [val_chart_symm, toComplex_ofComplex hz]
  simp [val_middle]

/-- The reflection of the disc is not holomorphic near the middle. -/
theorem not_isHolomorphic_reflection {O : Opens Surface} (hO : middle ∈ O) {f : Surface → Surface}
    (hf : ∀ p, val (f p) = conj (val p)) : ¬ IsHolomorphic fun p : O => f p := by
  intro h
  let x : O := ⟨middle, hO⟩
  set d := (chartAt (EuclideanHalfSpace 2) middle).subtypeRestr ⟨x⟩ with hd
  have hdx : d x = ofComplex Complex.I := by
    show chart _ middle = _
    rw [← ofComplex_toComplex (chart _ middle), toComplex_chart]
    simp [val_middle, cayley, centre]
  have ht : ofComplex Complex.I ∈ d.target := hdx ▸ d.map_source (mem_chart_source _ x)
  have he : ∀ v ∈ d.target, ((d.symm v : O) : Surface) =
      (chartAt (EuclideanHalfSpace 2) middle).symm v := fun v hv => subtypeRestr_symm_coe x hv
  have hs : ∀ᶠ w in 𝓝 Complex.I, 0 < w.im ∧ ofComplex w ∈ d.target ∧ f (d.symm (ofComplex w)) ∈
      (chart true).source := by
    have h1 := Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (by simp : 0 < Complex.I.im))
    have h2 := continuous_ofComplex.continuousAt.eventually (d.open_target.mem_nhds ht)
    have h3 : ContinuousAt (invCayley true) Complex.I :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (add_I_ne_zero (by simp))
    have h4 : ∀ᶠ w in 𝓝 Complex.I, invCayley true w ≠ 1 :=
      h3.eventually (isOpen_ne.mem_nhds (by simp [invCayley]))
    filter_upwards [h1, h2, h4] with w hw hw' hw''
    refine ⟨hw, hw', fun h' : val (f _) = centre true => hw'' ?_⟩
    rw [hf, he _ hw', val_chartAt_middle hw.le] at h'
    simpa [centre] using congrArg conj h'
  have := (h.2 d (chart_mem_atlas _ x) (chart true) (mem_range_self _) Complex.I
    hs.self_of_nhds).differentiableAt hs
  refine not_differentiableAt_neg_conj Complex.I (this.congr_of_eventuallyEq ?_)
  filter_upwards [hs] with w hw
  show _ = toComplex (chart true (f (d.symm (ofComplex w))))
  rw [toComplex_chart, hf, he _ hw.2.1, val_chartAt_middle hw.1.le, cayley_conj_invCayley hw.1]

/-! ### The Lagrangian cylinder -/

/-- The Lagrangian cylinder `{|z₁| = 1} × ℝ × ℝ` in `ℂ³`. -/
def cylinder : Set (Fin 3 → ℂ) := {z | ‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0}

/-- The first axis of `ℂ³`. -/
def axis : ℂ →L[ℂ] Fin 3 → ℂ := ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) 0

/-- The first axis is embedded isometrically. -/
theorem norm_axis (z : ℂ) : ‖axis z‖ = ‖z‖ := Pi.norm_single _

/-- Different numbers give different points of the first axis. -/
theorem axis_injective : Function.Injective axis := fun z w h => by
  simpa [axis] using congrFun h 0

/-- The first axis meets the cylinder in the unit circle. -/
theorem axis_mem_cylinder {z : ℂ} : axis z ∈ cylinder ↔ ‖z‖ = 1 := by
  simp [cylinder, axis]

/-- The derivative of a real linear function of the disc. -/
theorem mfderiv_comp_val (A : ℂ →L[ℝ] Fin 3 → ℂ) (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q : Surface => A (val q)) p v =
      A (scale (index p) (val p) * planeEquiv v) := by
  have h := A.hasFDerivAt.hasMFDerivAt.comp p
    ((contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  rw [← mfderiv_val]
  exact DFunLike.congr_fun h.mfderiv v

/-- The disc has more than one point. -/
theorem exists_val_ne (c : ℂ) : ∃ p, val p ≠ c := by
  by_cases h : c = 1
  · exact ⟨pole false, by simp [h, val_pole, centre]; norm_num⟩
  · exact ⟨pole true, by simpa [val_pole, centre] using Ne.symm h⟩

end SkeinCount.DiscMaps
