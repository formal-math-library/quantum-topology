/-
Annuli over odd tori as bordisms with two incoming ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimeShift
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Join.HalfNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Windows
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Bend
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.SliceForm

/-!
# Annuli over odd tori

The product of a torus and an annulus of the plane is a bordism with two incoming ends, which are
both the product of the torus and the circle.  The bundle comes from an odd one over the torus.  As
a metric the one of the cylinder is taken.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.annulus`: the bordism.
* `FurtherProofs.Orbifold.TorusRing.annulusModel`: its metric and its connection.

## Main results

* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.isRing`: the slices.
* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.exists_isPart_annulus`: **the annulus is a part**
  of the product of the torus and the plane.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open Join

/-- A diffeomorphism from the line onto an interval, with a formula which is singular at zero. -/
private theorem exists_symmInterval : ∃ ρ : OpenPartialHomeomorph ℝ ℝ, ρ.source = univ ∧
    ρ.target = Ioo (-2⁻¹) 2⁻¹ ∧ ContDiff ℝ ∞ ρ ∧ ContDiffOn ℝ ∞ ρ.symm ρ.target ∧
      (∀ t, 0 < deriv ρ t) ∧ ∀ t, 1 ≤ |t| → ρ t = t / (2 * (1 + |t|)) := by
  let r (t : ℝ) : ℝ := t ^ 2 + smoothTransition (1 - t ^ 2)
  let f (t : ℝ) : ℝ := t / (2 * (1 + √(r t)))
  have h0 (t : ℝ) : t ^ 2 ≤ r t := le_add_of_nonneg_right (smoothTransition.nonneg _)
  have hr (t : ℝ) : 0 < r t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [r, smoothTransition.one]
    · exact (by positivity : 0 < t ^ 2).trans_le (h0 t)
  have hrc : ContDiff ℝ ∞ r := (contDiff_id.pow 2).add
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  have hf : ContDiff ℝ ∞ f := contDiff_id.div (contDiff_const.mul (contDiff_const.add
    (hrc.sqrt fun t => (hr t).ne'))) fun t => by positivity
  have h1 (t : ℝ) : |t| ≤ √(r t) := abs_le_sqrt (h0 t)
  have hd (t : ℝ) : 0 < deriv f t := by
    have h2 := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (1 - t ^ 2)).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h4 : HasDerivAt (fun t : ℝ => smoothTransition (1 - t ^ 2)) _ t :=
      HasDerivAt.comp (h₂ := smoothTransition) t h2 (h3.const_sub 1)
    have h5 := (hasDerivAt_id t).div ((((h3.fun_add h4).sqrt (hr t).ne').const_add 1).const_mul 2)
      (by positivity)
    refine lt_of_lt_of_eq (div_pos ?_ (by positivity)) h5.deriv.symm
    have h6 : 0 ≤ deriv smoothTransition (1 - t ^ 2) := smoothTransition.monotone.deriv_nonneg
    have h7 : √(r t) * √(r t) = r t := mul_self_sqrt (hr t).le
    have h8 : 0 < √(r t) := sqrt_pos.2 (hr t)
    have h9 := h0 t
    show 0 < 1 * (2 * (1 + √(r t))) - id t * (2 * ((2 * t + _ * -(2 * t)) / (2 * √(r t))))
    have h10 : id t * (2 * ((2 * t + deriv smoothTransition (1 - t ^ 2) * -(2 * t)) /
        (2 * √(r t)))) ≤ 2 * √(r t) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), id_eq]
      nlinarith [mul_nonneg h6 (sq_nonneg t)]
    linarith
  have hT (t : ℝ) (ht : 1 ≤ |t|) : f t = t / (2 * (1 + |t|)) := by
    have h2 : r t = t ^ 2 := add_eq_left.2 (smoothTransition.zero_of_nonpos
      (sub_nonpos.2 (by nlinarith [sq_abs t])))
    simp only [f, h2, sqrt_sq_eq_abs]
  obtain ⟨ρ, hs, ht, hρ, hρ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hf.contDiffOn fun t _ => hd t
  refine ⟨ρ, hs, ?_, hρ ▸ hf, hρ', hρ ▸ hd, hρ ▸ hT⟩
  rw [ht, image_univ]
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨t, rfl⟩
    have h2 : 0 < 1 + √(r t) := by positivity
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      linarith [h1 t, neg_abs_le t]
    · rw [div_lt_iff₀ (by positivity)]
      linarith [h1 t, le_abs_self t]
  · have h2 (v : ℝ) (hv : v < 2⁻¹) : ∃ t, v ≤ f t := by
      have h3 : 0 < 2⁻¹ - v := sub_pos.2 hv
      have h4 : 0 < 1 + (2⁻¹ - v)⁻¹ := by positivity
      refine ⟨1 + (2⁻¹ - v)⁻¹, ?_⟩
      rw [hT _ ((le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)), abs_of_pos h4,
        le_div_iff₀ (by positivity)]
      have h5 := mul_inv_cancel₀ h3.ne'
      nlinarith
    have h3 (t : ℝ) : f (-t) = -f t := by simp [f, r, neg_div]
    obtain ⟨a, ha⟩ := h2 u hu.2
    obtain ⟨b, hb⟩ := h2 (-u) (neg_lt.1 hu.1)
    exact mem_range_of_exists_le_of_exists_ge hf.continuous ⟨-b, by linarith [h3 b]⟩ ⟨a, ha⟩

/-- A diffeomorphism from the line onto the interval between `-1/2` and `1/2`. -/
private theorem exists_interval : ∃ ρ : OpenPartialHomeomorph ℝ ℝ, ρ.source = univ ∧
    ρ.target = Ioo (-2⁻¹) 2⁻¹ ∧ ContDiff ℝ ∞ ρ ∧ ContDiffOn ℝ ∞ ρ.symm ρ.target ∧
      (∀ t, 0 < deriv ρ t) ∧ ∀ t, 2 ≤ t → ρ t = (1 - t⁻¹) / 2 ∧ ρ (-t) = (t⁻¹ - 1) / 2 := by
  obtain ⟨ρ, hs, ht, hρ, hρ', hd, h0⟩ := exists_symmInterval
  obtain ⟨τ, hτs, hτt, hτm, hτ, hτ', h1, h2⟩ := InstantonKnot.exists_timeChange
  have hs' : (τ.trans ρ).source = univ := eq_univ_of_forall fun t =>
    ⟨hτs.ge trivial, hs.ge trivial⟩
  have ht' : (τ.trans ρ).target = ρ.target := inter_eq_left.2 fun t _ => hτt.ge trivial
  have h3 : ContDiffOn ℝ ∞ (τ.trans ρ).symm (τ.trans ρ).target :=
    hτ'.comp_contDiffOn (ht' ▸ hρ')
  have h5 : StrictMono (τ.trans ρ) := (strictMono_of_deriv_pos hd).comp hτm
  refine ⟨τ.trans ρ, hs', ht'.trans ht, hρ.comp hτ, h3, fun t =>
    InstantonKnot.deriv_pos_of_strictMonoOn (h5.strictMonoOn _) (hρ.comp hτ).contDiffOn h3
      (hs'.ge trivial), fun t ht => ⟨?_, ?_⟩⟩
  · show ρ (τ t) = _
    have h4 : |t - 1| = t - 1 := abs_of_nonneg (by linarith)
    have h6 : t ≠ 0 := by positivity
    rw [h2 t ht, h0 _ (by rw [h4]; linarith), h4, add_sub_cancel]
    field_simp
  · show ρ (τ (-t)) = _
    have h4 : |-t + 1| = t - 1 := by
      rw [← abs_neg, abs_of_nonneg (by linarith)]
      ring
    have h6 : t ≠ 0 := by positivity
    rw [h1 _ (by linarith), h0 _ (by rw [h4]; linarith), h4, add_sub_cancel]
    field_simp
    ring

/-- The bundle with the turned frames is the cylinder, where the time is changed. -/
private theorem agreesAlong_bentBundle {ρ : OpenPartialHomeomorph ℝ ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ ρ.source) (hρ' : ContDiffOn ℝ ∞ ρ.symm ρ.target)
    (h0 : ∀ t ∈ ρ.source, 0 < deriv ρ t) : bentBundle.AgreesAlong
      isHolonomy_holonomy.bundle.cylinder.toMetricBundle (ρ.prod (.refl (FlatTorus 3))) := by
  have h1 : isHolonomy_holonomy.bundle.cylinder.AgreesAlong bentBundle.toMetricBundle
      (.refl (ℝ × FlatTorus 3)) :=
    ⟨InstantonKnot.MetricFrame.isPositive_regauge (T := (InstantonKnot.cubeTorus 3).cylinder)
      bend_mem measurable_bend, (InstantonKnot.MetricBundle.AgreesAlong.refl
        isHolonomy_holonomy.bundle.cylinder.toMetricBundle).isCovered.regauge bend_mem
          measurable_bend isHolonomy_holonomy.bundle.cylinder.measurable_turn⟩
  exact (h1.symm.trans ((InstantonKnot.MetricBundle.AgreesAlong.refl
    isHolonomy_holonomy.bundle.toMetricBundle).prod hρ hρ' h0)).of_eqOnSource (by
      rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans])

/-- The derivative keeps the area form. -/
private theorem derivMatrix_mul_areaForm {ρ : ℝ → ℝ} {p : ℝ × FlatTorus 3}
    (hρ : DifferentiableAt ℝ ρ p.1) :
    bentFrame.derivMatrix (InstantonKnot.cubeTorus 3).cylinder (Prod.map ρ id) p * areaForm *
      (bentFrame.derivMatrix (InstantonKnot.cubeTorus 3).cylinder (Prod.map ρ id) p).transpose =
        areaForm := by
  obtain ⟨ε, -, h1⟩ := exists_bend_eq p
  have h2 : bentFrame.derivMatrix (InstantonKnot.cubeTorus 3).cylinder (Prod.map ρ id) p =
      Matrix.diagonal ![ε * deriv ρ p.1, ε, 1, 1] := by
    refine (InstantonKnot.MetricFrame.derivMatrix_regauge bend_mem measurable_bend
      (InstantonKnot.cubeTorus 3).cylinder _ p).trans ?_
    rw [h1, (InstantonKnot.cubeTorus 3).derivMatrix_prodMap_id hρ, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp <;> rfl
  rw [h2, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [areaForm]

/-- The product as a manifold. -/
local instance : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × FlatTorus 3) := plainSpace _ _

local instance : MeasurableSpace (ℝ × FlatTorus 3) := borel _

local instance : BorelSpace (ℝ × FlatTorus 3) := ⟨rfl⟩

/-- The slices at the two ends of an annulus. -/
abbrev ringSlices : Empty ⊕ (Unit ⊕ Unit) → FloerSlice :=
  Sum.elim noSlice (Sum.elim (fun _ => floer) fun _ => floer)

/-- The annulus has no outgoing ends. -/
abbrev noSlices : Empty ⊕ Empty → FloerSlice := Sum.elim noSlice noSlice

/-- The numbering of the two ends. -/
def side : Empty ⊕ (Unit ⊕ Unit) ≃ Bool where
  toFun := Sum.elim (fun i => i.elim) (Sum.elim (fun _ => true) fun _ => false)
  invFun o := bif o then .inr (.inl ()) else .inr (.inr ())
  left_inv := by rintro (⟨⟨⟩⟩ | _ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- The ends of the bent cylinder over orbifolds. -/
private def annulusEnds : (plainQuaternions bentBundle).Ends (Bordism.slice ringSlices noSlices)
    (Bordism.endSign (Empty ⊕ (Unit ⊕ Unit)) (Empty ⊕ Empty)) :=
  (isPlain_plainBundle bentBundle.toMetricBundle).ends (bentEnds side) (by
    rintro ((⟨⟨⟩⟩ | _ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> rfl)

private theorem hasIndexStep_tube :
    HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × FlatTorus 3) :=
  IsLocallyDouble.hasIndexStep fun y => ⟨univ, Filter.univ_mem, fun u _ => by
    refine (encard_le_encard (t := {u}) fun z hz => hz.2).trans ?_
    rw [encard_singleton]
    exact one_le_two⟩

/-- The space is connected, and it has ends. -/
private theorem exists_time_pos (U : Set (ℝ × FlatTorus 3))
    (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) (hne : U.Nonempty) :
    ∃ y ∈ U, 0 < annulusEnds.time y := by
  have h1 (x : ℝ × FlatTorus 3) : ∀ᶠ y in 𝓝 x, (y ∈ U ↔ x ∈ U) := by
    obtain ⟨W, s, h1, h2, -, h4⟩ := hU x
    filter_upwards [h2.isOpen.mem_nhds h1] with y hy using h4 y hy fun _ _ => rfl
  have h2 : IsClopen U := ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
    (h1 x).mono fun y hy => mt hy.1 hx), isOpen_iff_mem_nhds.2 fun x hx =>
      (h1 x).mono fun y hy => hy.2 hx⟩
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace datum.Slice)
  let i : (Empty ⊕ (Unit ⊕ Unit)) ⊕ (Empty ⊕ Empty) := .inl (.inr (.inl ()))
  let p : ℝ × (Bordism.slice ringSlices noSlices i).Slice := (-1, (0 : FlatTorus 3))
  have h3 : p ∈ (annulusEnds.endAt i).map.source :=
    ((annulusEnds.endAt i).mem_source_map _).2 (by norm_num [Bordism.endSign, i, p])
  have h4 : (0 : ℝ) < -1 * -1 := by norm_num
  exact ⟨_, (h2.eq_univ hne).ge trivial,
    h4.trans_eq (annulusEnds.isEndSystem.apply_map i p h3).symm⟩

/-- **The annulus**: a bordism with two incoming ends. -/
def annulus : Bordism ringSlices noSlices :=
  annulusEnds.toBordism hasIndexStep_tube exists_time_pos

/-- Its metric and its connection. -/
def annulusModel : annulus.Model := annulusEnds.toModel hasIndexStep_tube exists_time_pos

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {N : Type*} [TopologicalSpace N] [ChartedSpace H₀ N]
  [IsManifold I₀ ∞ N] {T₀ : InstantonKnot.MetricFrame I₀ N 2} {φ : ℝ × ℝ → N}
  {G₀ : InstantonKnot.QuaternionBundle T₀} {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [OrbifoldSpace J S]
  {T : MetricFrame J S 2} {G : QuaternionBundle T} {e : N → S}

namespace IsOddFrame

variable (h : IsOddFrame G₀ φ V) (hW : G.toMetricBundle.IsWindow G₀.toMetricBundle e)
  (he : Function.Surjective e) (hS : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J S)) = univ)
include h hW he hS

/-- **The three-torus is a ring.** -/
theorem isRing :
    IsRing (fun _ : Unit => floer) G (fun _ => ringMap (e ∘ φ)) fun _ => fibreMap V where
  isCoveredAt _ x := h.exists_isCoveredAt hW hS x
  map_mul _ x := h.fibreMap_mul x
  bijective := (h.bijective_ringMap hW he).comp
    (Equiv.uniqueSigma fun _ : Unit => floer.Space).bijective

omit he hS in
private theorem ringMap_mirror (x : FlatTorus 3) : ringMap (e ∘ φ) (mirror x) =
    ((ringMap (e ∘ φ) x).1, (ringMap (e ∘ φ) x).2⁻¹ * Circle.exp π) := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [mirror_proj, ringMap_proj (h.comp_eq_iff hW), ringMap_proj (h.comp_eq_iff hW), angle_proj,
    angle_proj, ← Circle.exp_neg, ← Circle.exp_add, neg_neg]
  refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
  show -(2 * π * (2⁻¹ - y 0)) = _
  push_cast
  ring

omit hW he hS in
private theorem fibreMap_mirror (x : FlatTorus 3) : fibreMap V (mirror x) = fibreMap V x := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  rw [mirror_proj, h.fibreMap_proj, h.fibreMap_proj]
  rfl

omit he hS in
/-- The reflection in polar coordinates. -/
private theorem ring_mirror (t : ℝ) (x : FlatTorus 3) :
    ring (ringMap (e ∘ φ)) (-t, mirror x) = polar false (ringMap (e ∘ φ)) (t, x) := by
  have h1 : toPlane (ring (ringMap (e ∘ φ)) (-t, mirror x)) =
      -(toPlane (ring (ringMap (e ∘ φ)) (t, x)))⁻¹ := by
    rw [toPlane_ring, toPlane_ring, h.ringMap_mirror hW, mul_neg, exp_neg, Circle.coe_mul,
      Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I]
    push_cast
    rw [mul_inv]
    ring
  have h2 : (ringMap (e ∘ φ) (mirror x)).1 = (ringMap (e ∘ φ) x).1 := by
    rw [h.ringMap_mirror hW]
  exact Prod.ext (congrArg Complex.im h1) (Prod.ext (congrArg Complex.re h1) h2)

attribute [local instance] plainSpace in
omit h hW he hS in
/-- A change of the time keeps the area form. -/
private theorem isPulledBackAt_time {ρ : OpenPartialHomeomorph ℝ ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ ρ.source) (hρ' : ContDiffOn ℝ ∞ ρ.symm ρ.target)
    (h0 : ∀ t ∈ ρ.source, 0 < deriv ρ t) {p : ℝ × FlatTorus 3} (hp : p.1 ∈ ρ.source) :
    IsPulledBackAt (plainFrame bentFrame) slice.frame.cylinder (ρ.prod (.refl (FlatTorus 3)))
      (fun _ => areaForm) p areaForm := by
  have h1 := agreesAlong_bentBundle hρ hρ' h0
  have h0 := (isPlain_plainSlice (N := datum)).cylinder
  have h2 := h0.isWindow slice.bundle.cylinder.toMetricBundle.isIdentification_refl rfl
  have h3 := h2.isPulledBackAt (i := ρ.prod (.refl (FlatTorus 3)))
    (fun y _ => h0.regular_eq.ge (mem_univ y))
      (isPlain_plainBundle bentBundle.toMetricBundle) h1.isPositive h1.isCovered (x := p)
        ⟨hp, trivial⟩ ⟨hp, trivial⟩ (.of_forall fun _ => rfl) fun _ => areaForm
  have h4 := derivMatrix_mul_areaForm ((hρ.contDiffAt
    (ρ.open_source.mem_nhds hp)).differentiableAt (by simp))
  exact (congrArg (IsPulledBackAt (plainFrame bentFrame) slice.frame.cylinder
    (ρ.prod (.refl (FlatTorus 3))) (fun _ => areaForm) p) h4).mp h3

attribute [local instance] plainSpace in
/-- **The annulus is a part** of the product of the torus and the plane.  The area form of the torus
is constant in its frames. -/
theorem exists_isPart_annulus : ∃ a R, annulus.IsPart G.cylinder.cylinder
    {p | exp (-π) < ‖toPlane p‖ ∧ ‖toPlane p‖ < exp π}
    (Sum.rec (fun i => i.elim)
      (Sum.rec (fun _ p => halfPolar true (ringMap (e ∘ φ)) ((1 - p.1)⁻¹, p.2))
        fun _ p => halfPolar false (ringMap (e ∘ φ)) ((1 - p.1)⁻¹, p.2)))
    (Sum.rec (fun i => i.elim) fun i => i.elim)
    (Sum.rec (fun i => i.elim) (Sum.rec (fun _ p => fibreMap V p.2) fun _ p => fibreMap V p.2))
    (Sum.rec (fun i => i.elim) fun i => i.elim) a R ∧
      ∀ p, IsPulledBackAt annulus.frame T.cylinder.cylinder a (fun _ => areaForm) p areaForm := by
  obtain ⟨ρ, hs, ht, hρ, hρ', hd, h1⟩ := exists_interval
  have hk := h.isRing hW he hS
  have : Nonempty (SliceType.datum floer).Slice := inferInstanceAs (Nonempty (FlatTorus 3))
  obtain ⟨c, hcs, hc, hcT, hcF⟩ := MetricBundle.exists_isCovered_of_isCoveredAt
    (F' := (SliceType.datum floer).bundle.cylinder.toMetricBundle)
    (F := G.toMetricBundle.cylinder.cylinder) (f := ring (ringMap (e ∘ φ)))
    (U := fun p => fibreMap V p.2) isOpen_univ
    (fun p _ q _ hpq => Prod.ext (eq_of_ring_eq hpq).1
      ((h.bijective_ringMap hW he).1 (eq_of_ring_eq hpq).2))
    fun p _ => hk.isCoveredAt_ring () p
  have h2 : annulus.bundle.AgreesAlong (SliceType.datum floer).bundle.cylinder.toMetricBundle
      (ρ.prod (.refl (FlatTorus 3))) :=
    (isPlain_plainSlice (N := datum)).cylinder.agreesAlong
      (isPlain_plainBundle bentBundle.toMetricBundle)
      (agreesAlong_bentBundle hρ.contDiffOn hρ' fun t _ => hd t)
  let a : OpenPartialHomeomorph annulus.Space (ℝ × ℝ × S) := (ρ.prod (.refl (FlatTorus 3))).trans c
  have ha (p : ℝ × FlatTorus 3) : a p = ring (ringMap (e ∘ φ)) (ρ p.1, p.2) := hc _
  have has : a.source = univ := eq_univ_of_forall fun p =>
    ⟨⟨hs.ge trivial, trivial⟩, hcs.ge trivial⟩
  refine ⟨a, fun p : ℝ × FlatTorus 3 => fibreMap V p.2, ⟨has, ?_, h2.isPositive.trans hcT,
    fun p => h.fibreMap_mul p.2, ?_, ?_, by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩), ?_,
      by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩, fun p => (isPulledBackAt_time hρ.contDiffOn hρ' (fun t _ => hd t)
        (hs.ge trivial)).trans (h.isPulledBackAt hW hS (hcs.ge trivial) (.of_forall hc) hcT)⟩
  · have hn (p : ℝ × FlatTorus 3) :
        exp (-π) < ‖toPlane (ring (ringMap (e ∘ φ)) p)‖ ∧
          ‖toPlane (ring (ringMap (e ∘ φ)) p)‖ < exp π ↔ p.1 ∈ ρ.target := by
      rw [norm_toPlane_ring, exp_lt_exp, exp_lt_exp, ht]
      refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> nlinarith [pi_pos]
    rw [← a.image_source_eq_target, has, image_univ]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, rfl⟩
      exact (congrArg (fun q => exp (-π) < ‖toPlane q‖ ∧ ‖toPlane q‖ < exp π) (ha p)).mpr
        ((hn _).2 (ρ.map_source (hs.ge trivial)))
    · obtain ⟨⟨⟩, p, rfl⟩ := hk.exists_ring_eq (norm_pos_iff.1 ((exp_pos _).trans hq.1))
      exact ⟨(ρ.symm p.1, p.2), (ha _).trans (congrArg (fun t => ring (ringMap (e ∘ φ)) (t, p.2))
        (ρ.right_inv ((hn p).1 hq)))⟩
  · have h3 := h2.isCovered.trans hcF
    simp only [LinearIsometryEquiv.refl_trans] at h3
    exact h3
  · rintro (⟨⟨⟩⟩ | _ | _) p hp
    all_goals obtain ⟨h4, h5⟩ := h1 (1 - p.1) (by linarith)
    · refine (ha _).trans (congrArg (fun t => ring (ringMap (e ∘ φ)) (t, p.2)) ?_)
      show ρ (p.1 + -1) = ((1 - p.1)⁻¹ - 1) / 2
      rw [← h5]
      congr 1
      ring
    · refine (ha _).trans (Eq.trans ?_ (h.ring_mirror hW (((1 - p.1)⁻¹ - 1) / 2) p.2))
      refine congrArg (fun t => ring (ringMap (e ∘ φ)) (t, mirror p.2)) ?_
      show ρ (-(p.1 + -1)) = _
      rw [show -(p.1 + -1) = 1 - p.1 by ring, h4]
      ring
  · rintro (⟨⟨⟩⟩ | _ | _) p - -
    exacts [rfl, h.fibreMap_mirror _]

end IsOddFrame

end FurtherProofs.Orbifold.TorusRing
