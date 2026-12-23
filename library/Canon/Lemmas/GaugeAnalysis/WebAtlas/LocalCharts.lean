/-
Orbifold charts of space at the points of a web, and their positivity.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.EdgeLift
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Lifts

/-!
# Local orbifold charts at a web

Off the web a chart is a ball.  At a point of an edge it is the squaring map followed by the
inverse of the coordinates along the edge, and at a vertex the corner map followed by the inverse
of the chart onto the model rays.  All of them are local diffeomorphisms at free points and fold
along the edges in the coordinates of every frame, and after a change of sign they preserve the
orientation.

## Main results

* `GaugeAnalysis.WebAtlas.exists_localChart`: a positive chart with convex domain at every point,
  inside a given neighbourhood.
-/

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- A local diffeomorphism has non-zero Jacobian. -/
theorem IsDiffeoAt.det_ne_zero {f : E3 → E3} {x : E3} (h : IsDiffeoAt f x) :
    (jacobian f x).det ≠ 0 := by
  obtain ⟨e, he, hx, -, hes⟩ := h.exists_chart
  have e1 : (fun r => e.symm (f r)) =ᶠ[𝓝 x] fun r => r := by
    filter_upwards [e.open_source.mem_nhds hx] with r hr
    rw [← he r, e.left_inv hr]
  have h1 := congrArg Matrix.det (jacobian_congr e1)
  rw [jacobian_comp (φ := e.symm) (he x ▸ hes _ (e.map_source hx)).differentiableAt
    h.differentiableAt, jacobian_fun_id, Matrix.det_one, Matrix.det_mul] at h1
  exact fun h0 => by simp [h0] at h1

/-- Local diffeomorphisms of space in the sense of manifolds. -/
theorem IsDiffeoAt.isLocalDiffeomorphAt {f : E3 → E3} {x : E3} (h : IsDiffeoAt f x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ f x := by
  obtain ⟨e, he, hx, hd, hs⟩ := h.exists_chart
  exact ⟨{ e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := fun y hy => ((hd y hy).smooth.contDiffAt.congr_of_eventuallyEq
      (.of_forall he)).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => (hs y hy).smooth.contDiffAt.contMDiffAt.contMDiffWithinAt },
    hx, fun r _ => (he r).symm⟩

/-- Squaring the transverse plane is a square across its axes. -/
theorem isSquareAcross_sq : IsSquareAcross ({1, 2} : Finset (Fin 3)) sq := by
  have hs (x : E3) : sq x = pt (x 0) (x 1 * x 1 - x 2 * x 2) (x 1 * x 2 + x 2 * x 1) :=
    coord_ext fun k => by
      rw [sq, split_apply, pow_two]
      rfl
  refine ⟨fun v => coord_ext fun k => ?_, fun r _ v => coord_ext fun k => ?_, fun v => ?_,
    fun _ => contDiff_sq, fun h => absurd h (by decide)⟩
  · fin_cases k <;> simp [stretch, hs]
  · fin_cases k <;> simp [stretch, hs] <;> ring
  · have h (x : E3) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [h, h, Real.sq_sqrt (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    simp [stretch, hs]
    ring

theorem signAct_zero (s : Fin 3 → ℤˣ) : (signAct s 0 : E3) = 0 := coord_ext fun k => by simp

/-- A sign change that fixes the centre preserves a ball. -/
theorem mapsTo_ball {s : Fin 3 → ℤˣ} {c : E3} (h : signAct s c = c) (δ : ℝ) :
    MapsTo (signAct s) (ball c δ) (ball c δ) := fun x hx => by
  have e : signAct s x - c = signAct s (x - c) := by
    conv_lhs => rw [← h]
    exact ((signEquiv s).map_sub x c).symm
  rw [mem_ball, dist_eq_norm, e, norm_signAct, ← dist_eq_norm]
  exact hx

theorem flip_axisPoint {k : Fin 3} (hk : k ≠ 0) (t : ℝ) :
    signAct (flip k) (axisPoint t) = axisPoint t :=
  coord_ext fun l => by
    by_cases hl : l = k
    · subst hl
      rw [signAct_flip_self]
      fin_cases l <;> simp [axisPoint] at hk ⊢
    · rw [signAct_flip_ne hl]

/-- The points of a line near a point of an open set are in the set. -/
theorem eventually_line {U : Set E3} (hU : IsOpen U) {x : E3} (hx : x ∈ U) (v : E3) :
    ∀ᶠ s : ℝ in 𝓝 0, x + s • v ∈ U := by
  have hc : Continuous fun s : ℝ => x + s • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx))

/-- The chart `f` with domain `U` and with local group on the axes `J` is in normal coordinates of
space at the singular point `p`. -/
def IsConicalChart (J : Finset (Fin 3)) (U : Set E3) (f : E3 → E3) (p : E3) : Prop :=
  ∃ φ ψ q : E3 → E3, φ 0 ∈ U ∧ f (φ 0) = p ∧ IsDiffeoAt φ 0 ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ ψ 0 ∧ IsSquareAcross {k ∈ J | φ 0 k = 0} q ∧
    ∀ᶠ v in 𝓝 0, f (φ v) = ψ (q v)

/-- A chart of space as an orbifold along the web. -/
structure LocalChart {K : Web} (S : Scaffold K) where
  /-- The axes of the local group. -/
  axes : Finset (Fin 3)
  /-- The domain. -/
  domain : Set E3
  /-- It is open. -/
  isOpen_domain : IsOpen domain
  /-- It is stable under the group. -/
  stable : ∀ s ∈ signGroup axes, MapsTo (signAct s) domain domain
  /-- The chart. -/
  map : E3 → E3
  /-- It is continuous. -/
  continuousOn : ContinuousOn map domain
  /-- It is open. -/
  isOpen_image : ∀ U, IsOpen U → U ⊆ domain → IsOpen (map '' U)
  /-- The fibres are the orbits. -/
  eq_iff : ∀ x ∈ domain, ∀ y ∈ domain, map x = map y ↔ ∃ s ∈ signGroup axes, y = signAct s x
  /-- The singular points go to the web. -/
  mem_iff : ∀ x ∈ domain, map x ∈ K.carrier ↔ ¬ IsFree axes x
  /-- At free points it is a local diffeomorphism. -/
  diffeo : ∀ x ∈ domain, IsFree axes x → IsDiffeoAt map x
  /-- Over the edges it is smooth and folds. -/
  singular : ∀ x ∈ domain, map x ∈ K.carrier → map x ∉ K.vertices →
    SmoothNear map x ∧ Adapted S map x

namespace LocalChart

variable {K : Web} {S : Scaffold K} (C : LocalChart S)

/-- The chart preserves orientation at free points. -/
def Positive : Prop := ∀ x ∈ C.domain, IsFree C.axes x → 0 < (jacobian C.map x).det

theorem isFree_of_notMem {x : E3} (hx : x ∈ C.domain) (h : C.map x ∉ K.carrier) :
    IsFree C.axes x := by
  by_contra hf
  exact h ((C.mem_iff x hx).2 hf)

theorem smooth {x : E3} (hx : x ∈ C.domain) (hv : C.map x ∉ K.vertices) : SmoothNear C.map x := by
  by_cases h : C.map x ∈ K.carrier
  · exact (C.singular x hx h hv).1
  · exact (C.diffeo x hx (C.isFree_of_notMem hx h)).smooth

/-- The chart after the sign change of the coordinate `1`. -/
def reflect (h : MapsTo (signAct (flip 1)) C.domain C.domain) : LocalChart S where
  axes := C.axes
  domain := C.domain
  isOpen_domain := C.isOpen_domain
  stable := C.stable
  map r := C.map (signAct (flip 1) r)
  continuousOn := C.continuousOn.comp (continuous_signAct _).continuousOn h
  isOpen_image U hU hUD := by
    rw [← image_image C.map (signAct (flip 1))]
    exact C.isOpen_image _ ((signEquiv (flip 1)).toHomeomorph.isOpenMap U hU)
      (image_subset_iff.2 fun r hr => h (hUD hr))
  eq_iff x hx y hy := by
    rw [C.eq_iff _ (h hx) _ (h hy)]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [signAct_signAct, mul_comm, ← signAct_signAct]
    exact (signEquiv (flip 1)).injective.eq_iff
  mem_iff x hx := by rw [C.mem_iff _ (h hx), isFree_signAct]
  diffeo x hx hf :=
    (C.diffeo _ (h hx) ((isFree_signAct _).2 hf)).comp (isDiffeoAt_signAct _ x)
  singular x hx hK hV := by
    obtain ⟨hs, ha⟩ := C.singular _ (h hx) hK hV
    refine ⟨SmoothNear.comp hs (isDiffeoAt_signAct (flip 1) x).smooth, fun G hG => ?_⟩
    obtain ⟨ψ, hψ, hψx, hev⟩ := ha G hG
    exact ⟨fun r => ψ (signAct (flip 1) r), hψ.comp (isDiffeoAt_signAct _ x), hψx,
      (continuous_signAct (flip 1)).continuousAt.eventually hev⟩

theorem isConicalChart_reflect (h : MapsTo (signAct (flip 1)) C.domain C.domain) {p : E3}
    (hp : IsConicalChart C.axes C.domain C.map p) :
    IsConicalChart (C.reflect h).axes (C.reflect h).domain (C.reflect h).map p := by
  obtain ⟨φ, ψ, q, h0, hφp, hφ, hψ, hq, he⟩ := hp
  refine ⟨fun v => signAct (flip 1) (φ v), ψ, q, h h0, ?_, (isDiffeoAt_signAct _ _).comp hφ, hψ, ?_,
    he.mono fun v hv => ?_⟩
  · exact (congrArg C.map (signAct_self _ _)).trans hφp
  · have e : ({k ∈ (C.reflect h).axes | signAct (flip 1) (φ 0) k = 0} : Finset (Fin 3)) =
        {k ∈ C.axes | φ 0 k = 0} := Finset.filter_congr fun k _ => by simp [signAct]
    rwa [e]
  · exact (congrArg C.map (signAct_self _ _)).trans hv

/-- A chart on a symmetric convex domain can be made positive. -/
theorem exists_positive (hconv : Convex ℝ C.domain)
    (hflip : ∀ k, k ∈ C.axes ∨ k = 1 → MapsTo (signAct (flip k)) C.domain C.domain) :
    ∃ C' : LocalChart S, C'.Positive ∧ C'.domain = C.domain ∧
      C'.map '' C'.domain = C.map '' C.domain ∧
      ∀ p, IsConicalChart C.axes C.domain C.map p → IsConicalChart C'.axes C'.domain C'.map p := by
  by_cases hpos : C.Positive
  · exact ⟨C, hpos, rfl, rfl, fun _ => id⟩
  simp only [Positive, not_forall, not_lt] at hpos
  obtain ⟨x₀, hx₀, hf₀, hle⟩ := hpos
  have hneg : (jacobian C.map x₀).det < 0 :=
    lt_of_le_of_ne hle (C.diffeo x₀ hx₀ hf₀).det_ne_zero
  set U := C.domain ∩ {x | IsFree C.axes x}
  have hU : IsOpen U := C.isOpen_domain.inter (isOpen_setOf_isFree _)
  have hsm : ContDiffOn ℝ ∞ C.map U := fun x hx =>
    (C.diffeo x hx.1 hx.2).smooth.contDiffAt.contDiffWithinAt
  have hcont : ContinuousOn (fun x => -(jacobian C.map x).det) U := by
    have := continuousOn_jacobian hU hsm
    simp only [Matrix.det_fin_three]
    fun_prop
  have hall : ∀ x ∈ C.domain, IsFree C.axes x → (jacobian C.map x).det < 0 := fun x hx hf => by
    have := pos_of_pos C.isOpen_domain hconv (fun k hk => hflip k (Or.inl hk)) hcont
      (fun y hy hyf => neg_ne_zero.2 (C.diffeo y hy hyf).det_ne_zero) hx₀ hf₀ hx hf
      (neg_pos.2 hneg)
    exact neg_pos.1 this
  have hf1 := hflip 1 (Or.inr rfl)
  refine ⟨C.reflect hf1, fun x hx hf => ?_, rfl, ?_, fun _ => C.isConicalChart_reflect hf1⟩
  · have hd := (C.diffeo _ (hf1 hx) ((isFree_signAct _).2 hf)).differentiableAt
    change 0 < (jacobian (fun r => C.map (signAct (flip 1) r)) x).det
    rw [jacobian_comp hd ((contDiff_signAct _).differentiable (by simp) x), Matrix.det_mul,
      jacobian_signAct, Matrix.det_diagonal]
    refine mul_pos_of_neg_of_neg (hall _ (hf1 hx) ((isFree_signAct _).2 hf)) ?_
    simp [Fin.prod_univ_three, flip]
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hf1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hf1 hx, congrArg C.map (signAct_self _ _)⟩

end LocalChart

variable {K : Web} (S : Scaffold K) {O : Set E3}

/-- The chart at a point off the web. -/
theorem exists_freeChart {p : E3} (hp : p ∉ K.carrier) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ C : LocalChart S, C.Positive ∧ Convex ℝ C.domain ∧ p ∈ C.map '' C.domain ∧
      MapsTo C.map C.domain O ∧ (∀ x ∈ C.domain, C.map x ∈ K.vertices → C.map x = p) ∧
      (p ∈ K.carrier → IsConicalChart C.axes C.domain C.map p) := by
  obtain ⟨ε, hε, hb'⟩ :=
    Metric.isOpen_iff.1 (K.isCompact_carrier.isClosed.isOpen_compl.inter hO) p ⟨hp, hpO⟩
  have hb : ball p ε ⊆ (K.carrier)ᶜ := hb'.trans inter_subset_left
  exact ⟨{ axes := ∅
           domain := ball p ε
           isOpen_domain := isOpen_ball
           stable := fun s hs x hx => by rwa [mem_signGroup_empty.1 hs, signAct_one]
           map := fun r => r
           continuousOn := continuousOn_id
           isOpen_image := fun U hU _ => by rwa [image_id']
           eq_iff := fun x _ y _ => ⟨fun h => ⟨1, one_mem_signGroup _, by rw [signAct_one, h]⟩,
             fun ⟨s, hs, h⟩ => by rw [h, mem_signGroup_empty.1 hs, signAct_one]⟩
           mem_iff := fun x hx => iff_of_false (hb hx) (not_not.2 (isFree_empty x))
           diffeo := fun x _ _ => IsDiffeoAt.id
           singular := fun x hx hK => absurd hK (hb hx) },
    fun x _ _ => by simp [jacobian_fun_id], convex_ball _ _, ⟨p, mem_ball_self hε, rfl⟩,
    fun x hx => (hb' hx).2, fun x hx hv => absurd (K.vertices_subset hv) (hb hx),
    fun h => absurd h hp⟩

/-- The chart at a point of an edge. -/
theorem exists_edgeChart {p : E3} (hp : p ∈ K.carrier \ K.vertices) (hO : IsOpen O)
    (hpO : p ∈ O) :
    ∃ C : LocalChart S, C.Positive ∧ Convex ℝ C.domain ∧ p ∈ C.map '' C.domain ∧
      MapsTo C.map C.domain O ∧ (∀ x ∈ C.domain, C.map x ∈ K.vertices → C.map x = p) ∧
      (p ∈ K.carrier → IsConicalChart C.axes C.domain C.map p) := by
  obtain ⟨F, hpF⟩ := exists_edgeFrame K hp
  obtain ⟨hd, hval, hmem⟩ := Scaffold.isDiffeoAt_flatCoord (S := S) hpF hp.1
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 hmem
  obtain ⟨e₀, he, hpe, -, hes⟩ := hd.exists_chart
  set e := e₀.restrOpen (W ∩ F.chart.source ∩ O) ((hWo.inter F.chart.open_source).inter hO) with he'
  have hpe' : p ∈ e.source := ⟨hpe, ⟨hpW, hpF⟩, hpO⟩
  have hev : ∀ y, e y = S.flatCoord F y := he
  have hsymm : ∀ y ∈ e.target, IsDiffeoAt e.symm y := fun y hy => hes y hy.1
  set t₀ := F.chart p 0 with ht₀
  have hc0 : sq (axisPoint t₀) ∈ e.target := by
    rw [sq_axisPoint, ← hval, ← hev]
    exact e.map_source hpe'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (contDiff_sq.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hc0))
  have hsrc : ∀ x ∈ ball (axisPoint t₀) δ, e.symm (sq x) ∈ e.source := fun x hx =>
    e.map_target (hball hx)
  have hcoord : ∀ x ∈ ball (axisPoint t₀) δ,
      normalCoord F S.field (e.symm (sq x)) = (split x).2 ^ 2 := by
    intro x hx
    have h := (hev _).symm.trans (e.right_inv (hball hx))
    have := congrArg (fun y => (split y).2) h
    exact this.trans (by simp [sq])
  have hstab : ∀ k : Fin 3, k ∈ ({1, 2} : Finset (Fin 3)) ∨ k = 1 →
      MapsTo (signAct (flip k)) (ball (axisPoint t₀) δ) (ball (axisPoint t₀) δ) := fun k hk => by
    refine mapsTo_ball (flip_axisPoint ?_ t₀) δ
    rintro rfl
    simp at hk
  let C : LocalChart S :=
  { axes := {1, 2}
    domain := ball (axisPoint t₀) δ
    isOpen_domain := isOpen_ball
    stable := fun s hs => mapsTo_ball (coord_ext fun k => by
      fin_cases k <;> simp [axisPoint, hs.1 0 (by decide)]) δ
    map := fun x => e.symm (sq x)
    continuousOn := e.continuousOn_symm.comp contDiff_sq.continuous.continuousOn hball
    isOpen_image := fun U hU hUD => by
      rw [← image_image e.symm sq]
      exact e.symm.isOpen_image_of_subset_source (isOpenMap_sq U hU)
        (by rw [e.symm_source]; exact image_subset_iff.2 fun x hx => hball (hUD hx))
    eq_iff := fun x hx y hy => by
      rw [e.symm.injOn.eq_iff (hball hx) (hball hy), sq_eq_iff]
    mem_iff := fun x hx => by
      rw [hW _ (hsrc x hx).2.1.1, hcoord x hx, isFree_pair, not_not]
      simp
    diffeo := fun x hx hf => (hsymm _ (hball hx)).comp (isDiffeoAt_sq hf)
    singular := fun x hx hK hV => by
      have hax : (split x).2 = 0 := by
        have := (hW _ (hsrc x hx).2.1.1).1 hK
        rw [hcoord x hx] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have hxe : x = axisPoint (x 0) := split.injective (Prod.ext rfl hax)
      have hs : SmoothNear (fun r => e.symm (sq r)) x :=
        SmoothNear.comp (hsymm _ (hball hx)).smooth (SmoothNear.of_contDiff contDiff_sq)
      refine ⟨hs, ?_⟩
      have hline : ∀ s : ℝ, x + s • EuclideanSpace.single 0 1 = axisPoint (x 0 + s) := fun s => by
        conv_lhs => rw [hxe]
        rw [axisPoint_eq, axisPoint_eq, add_smul]
      have hd0 : HasDerivAt (fun s : ℝ => sq (x + s • EuclideanSpace.single 0 1))
          (EuclideanSpace.single 0 1) 0 := by
        simp only [hline, sq_axisPoint]
        exact HasDerivAt.comp_const_add (x 0) 0 (by simpa using hasDerivAt_axisPoint (x 0 + 0))
      have hx0 : sq (x + (0 : ℝ) • EuclideanSpace.single 0 1) = sq x := by simp
      have hdd := hsymm _ (hball hx)
      refine adapted_of_square hs hK (v := EuclideanSpace.single 0 1)
        (w := fderiv ℝ e.symm (sq x) (EuclideanSpace.single 0 1))
        (fun h => by
          simpa using congrArg (fun y : E3 => y 0) (hdd.bij.1 (h.trans (map_zero _).symm)))
        ((show HasFDerivAt e.symm _ (sq (x + (0 : ℝ) • EuclideanSpace.single 0 1)) from
          hx0.symm ▸ hdd.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd0)
        ?_ (η := fun r => (split r).2) (k := fun _ => 1) ?_ (SmoothNear.of_contDiff contDiff_const)
        hax ?_ one_ne_zero (u := normalCoord F S.field) ?_
        (fun G hG => Scaffold.sameCoord_frames hG (hsrc x hx).2.1.2 hK)
      · filter_upwards [eventually_line isOpen_ball hx (EuclideanSpace.single 0 1)] with s hs'
        rw [hW _ (hsrc _ hs').2.1.1, hcoord _ hs', hline, split_axisPoint]
        simp
      · exact SmoothNear.of_contDiff (contDiff_snd.comp split.contDiff)
      · have hd2 : HasFDerivAt (fun r => (split r).2)
            ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (split : E3 →L[ℝ] ℝ × ℂ)) x :=
          (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp x
            (split : E3 →L[ℝ] ℝ × ℂ).hasFDerivAt
        rw [hd2.fderiv]
        exact Prod.snd_surjective.comp split.surjective
      · filter_upwards [isOpen_ball.mem_nhds hx] with r hr
        rw [hcoord r hr, one_mul] }
  obtain ⟨C', hC', hdom, himage, hcone⟩ := C.exists_positive (convex_ball _ _) hstab
  have hmid : e.symm (sq (axisPoint t₀)) = p := by rw [sq_axisPoint, ← hval, ← hev, e.left_inv hpe']
  have hshift (x : E3) : IsDiffeoAt (fun v => axisPoint t₀ + v) x :=
    .of_leftInverse (g := fun v => v - axisPoint t₀) (.of_contDiff (contDiff_const.add contDiff_id))
      (by fun_prop) (.of_forall fun _ => add_sub_cancel_left _ _)
  have hcon : IsConicalChart C.axes C.domain C.map p := by
    refine ⟨fun v => axisPoint t₀ + v, fun v => e.symm (axisPoint t₀ + v), sq, ?_, ?_, hshift 0,
      (IsDiffeoAt.comp (g := e.symm) ?_ (hshift 0)).isLocalDiffeomorphAt, ?_,
      .of_forall fun v => ?_⟩
    · change axisPoint t₀ + 0 ∈ ball (axisPoint t₀) δ
      rw [add_zero]
      exact mem_ball_self hδ
    · change e.symm (sq (axisPoint t₀ + 0)) = p
      rw [add_zero, hmid]
    · simpa [sq_axisPoint] using hsymm _ hc0
    · convert isSquareAcross_sq
      ext k
      fin_cases k <;> simp [C, axisPoint]
    · change e.symm (sq _) = _
      congr 1
      refine split.injective ?_
      simp [sq, split_axisPoint]
  refine ⟨C', hC', hdom ▸ convex_ball _ _, himage ▸ ⟨axisPoint t₀, mem_ball_self hδ, hmid⟩,
    fun x hx => ?_, fun x hx hv => ?_, fun _ => hcone p hcon⟩
  · obtain ⟨y, hy, hyx⟩ : C'.map x ∈ C.map '' C.domain := himage ▸ mem_image_of_mem _ hx
    rw [← hyx]
    exact (hsrc y hy).2.2
  · obtain ⟨y, hy, hyx⟩ : C'.map x ∈ C.map '' C.domain := himage ▸ mem_image_of_mem _ hx
    exact absurd (show C.map y ∈ K.vertices by rw [hyx]; exact hv)
      (F.not_vertex _ (hsrc y hy).2.1.2)

/-- The chart at a vertex. -/
theorem exists_cornerChart {p : E3} (hp : p ∈ K.vertices) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ C : LocalChart S, C.Positive ∧ Convex ℝ C.domain ∧ p ∈ C.map '' C.domain ∧
      MapsTo C.map C.domain O ∧ (∀ x ∈ C.domain, C.map x ∈ K.vertices → C.map x = p) ∧
      (p ∈ K.carrier → IsConicalChart C.axes C.domain C.map p) := by
  let v : K.vertices := ⟨p, hp⟩
  set φ := S.model v with hφ
  have hpφ : p ∈ φ.source := S.closedBall_subset v (mem_closedBall_self (S.radius_pos v).le)
  have hp0 : φ p = 0 := S.model_vertex v
  have h0 : (0 : E3) ∈ φ.target := hp0 ▸ φ.map_source hpφ
  have hsymm0 : φ.symm 0 = p := by rw [← hp0, φ.left_inv hpφ]
  set T := φ.target ∩ φ.symm ⁻¹' (ball p (S.radius v / 2) ∩ O) with hT
  have hTo : IsOpen T := φ.isOpen_inter_preimage_symm (isOpen_ball.inter hO)
  have h0T : (0 : E3) ∈ T :=
    ⟨h0, by rw [mem_preimage, hsymm0]; exact ⟨mem_ball_self (half_pos (S.radius_pos v)), hpO⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (continuous_corner.continuousAt.preimage_mem_nhds
      (hTo.mem_nhds (corner_zero.symm ▸ h0T : corner 0 ∈ T)))
  have htgt : ∀ x ∈ ball (0 : E3) δ, corner x ∈ φ.target := fun x hx => (hball hx).1
  have hne : ∀ x : E3, x ≠ 0 → corner x ≠ 0 := fun x hx h =>
    (sq3_pos hx).ne' (by rw [← norm_corner, h, norm_zero])
  have hvert : ∀ x ∈ ball (0 : E3) δ, φ.symm (corner x) ∈ K.vertices →
      φ.symm (corner x) = p := fun x hx h => S.model_unique v _ (φ.map_target (htgt x hx)) h
  have hmem : ∀ x ∈ ball (0 : E3) δ, φ.symm (corner x) ∈ K.carrier ↔
      ¬ IsFree (Finset.univ : Finset (Fin 3)) x := fun x hx => by
    rw [S.model_mem_iff v _ (φ.map_target (htgt x hx)), φ.right_inv (htgt x hx),
      corner_mem_rays_iff]
  let C : LocalChart S :=
  { axes := Finset.univ
    domain := ball 0 δ
    isOpen_domain := isOpen_ball
    stable := fun s _ => mapsTo_ball (signAct_zero s) δ
    map := fun x => φ.symm (corner x)
    continuousOn := φ.continuousOn_symm.comp continuous_corner.continuousOn htgt
    isOpen_image := fun U hU hUD => by
      rw [← image_image φ.symm corner]
      exact φ.symm.isOpen_image_of_subset_source (isOpenMap_corner U hU)
        (by rw [φ.symm_source]; exact image_subset_iff.2 fun x hx => htgt x (hUD hx))
    eq_iff := fun x hx y hy => by
      rw [φ.symm.injOn.eq_iff (htgt x hx) (htgt y hy), corner_eq_iff]
    mem_iff := hmem
    diffeo := fun x hx hf => by
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact not_isFree_axis 0 0 (by rwa [zero_smul])
      exact (S.model_symm_diffeo v _ (htgt x hx) (hne x hx0)).comp (isDiffeoAt_corner hf)
    singular := fun x hx hK hV => by
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hV (by rw [corner_zero, hsymm0]; exact hp)
      have hsd := S.model_symm_diffeo v _ (htgt x hx) (hne x hx0)
      have hs : SmoothNear (fun r => φ.symm (corner r)) x :=
        SmoothNear.comp hsd.smooth (smoothNear_corner hx0)
      refine ⟨hs, ?_⟩
      have hnf := (hmem x hx).1 hK
      obtain ⟨j, hj⟩ := exists_axis_of_not_isFree hnf
      obtain ⟨η, k, hη, hk, hη0, hsurj, hk0, hev⟩ := exists_square_rayCoord hx0 hnf
      have hline : ∀ s : ℝ, x + s • EuclideanSpace.single j 1 =
          (x j + s) • EuclideanSpace.single j 1 := fun s => by
        conv_lhs => rw [hj]
        rw [← add_smul]
      have hj0 : x j ≠ 0 := fun h => hx0 (by rw [hj, h, zero_smul])
      have hd0 : HasDerivAt (fun s : ℝ => corner (x + s • EuclideanSpace.single j 1))
          ((2 * x j) • modelDirections j) 0 := by
        simp only [hline, corner_axis]
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x j)).pow 2).smul_const (modelDirections j)
      have hw : (2 * x j) • modelDirections j ≠ 0 :=
        smul_ne_zero (mul_ne_zero two_ne_zero hj0) fun h => by
          simpa [h] using norm_modelDirections j
      have hx0' : corner (x + (0 : ℝ) • EuclideanSpace.single j 1) = corner x := by simp
      have hsrcx : φ.symm (corner x) ∈ ball p (S.radius v / 2) := (hball hx).2.1
      refine adapted_of_square hs hK (v := EuclideanSpace.single j 1)
        (w := fderiv ℝ φ.symm (corner x) ((2 * x j) • modelDirections j))
        (fun h => hw (hsd.bij.1 (h.trans (map_zero _).symm)))
        ((show HasFDerivAt φ.symm _ (corner (x + (0 : ℝ) • EuclideanSpace.single j 1)) from
          hx0'.symm ▸ hsd.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd0)
        ?_ hη hk hη0 hsurj hk0 (u := S.cornerCoord v) ?_
        (fun G hG => Scaffold.sameCoord_corner (v := v) hG hK hsrcx)
      · filter_upwards [eventually_line isOpen_ball hx (EuclideanSpace.single j 1)] with s hs'
        rw [hmem _ hs', hline]
        exact not_isFree_axis j _
      · filter_upwards [hev, isOpen_ball.mem_nhds hx] with r hr hrb
        rw [← hr, Scaffold.cornerCoord, ← hφ, φ.right_inv (htgt r hrb)] }
  obtain ⟨C', hC', hdom, himage, hcone⟩ := C.exists_positive (convex_ball _ _)
    fun k _ => mapsTo_ball (signAct_zero _) δ
  have hmid : φ.symm (corner 0) = p := by rw [corner_zero, hsymm0]
  have hcon : IsConicalChart C.axes C.domain C.map p := by
    obtain ⟨L, ψ, hL, hf, hψ, he⟩ := S.model_conical v
    refine ⟨fun v => v, ψ, fun x => radial L (corner x), mem_ball_self (α := E3) hδ, hmid,
      IsDiffeoAt.id, hψ, ?_,
      (continuous_corner.tendsto' 0 0 corner_zero).eventually he⟩
    simpa [C] using isSquareAcross_radial_corner hL hf
  refine ⟨C', hC', hdom ▸ convex_ball _ _, himage ▸ ⟨0, mem_ball_self hδ, hmid⟩,
    fun x hx => ?_, fun x hx hv => ?_, fun _ => hcone p hcon⟩
  · obtain ⟨y, hy, hyx⟩ : C'.map x ∈ C.map '' C.domain := himage ▸ mem_image_of_mem _ hx
    rw [← hyx]
    exact (hball hy).2.2
  · obtain ⟨y, hy, hyx⟩ : C'.map x ∈ C.map '' C.domain := himage ▸ mem_image_of_mem _ hx
    rw [← hyx] at hv ⊢
    exact hvert y hy hv

/-- There is a positive chart with convex domain at every point, in a given neighbourhood and
over no vertex but possibly that point. -/
theorem exists_localChart {p : E3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ C : LocalChart S, C.Positive ∧ Convex ℝ C.domain ∧ p ∈ C.map '' C.domain ∧
      MapsTo C.map C.domain O ∧ (∀ x ∈ C.domain, C.map x ∈ K.vertices → C.map x = p) ∧
      (p ∈ K.carrier → IsConicalChart C.axes C.domain C.map p) := by
  by_cases hK : p ∈ K.carrier
  · by_cases hv : p ∈ K.vertices
    · exact exists_cornerChart S hv hO hpO
    · exact exists_edgeChart S ⟨hK, hv⟩ hO hpO
  · exact exists_freeChart S hK hO hpO

end GaugeAnalysis.WebAtlas

end
