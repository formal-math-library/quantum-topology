/-
The obstruction to extend a stable map to a deformation of its domain.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DefRepresentation
import Canon.Lemmas.GromovWitten.FixedMaps.ExactBundles
import Canon.Lemmas.GromovWitten.FixedMaps.LineResidues
import Canon.Lemmas.GromovWitten.FixedMaps.MapDifferential
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PullLimit

/-!
# The obstructions to extend a stable map to the deformations of its domain

Let `f` be a stable map from a curve `C` to the sphere with the tangent bundle `T`.  The
differential of `f` induces a map from the infinitesimal deformations of `C` to `H¹(C, f^*T)`: the
obstruction to extend `f` to a deformation of `C`.  We define it at the maps that a torus fixes, on
the deformations that the torus moves.  These deformations smooth nodes.

## Main definition

* `GromovWitten.FixedMaps.domainObstruction`: the obstruction.

## Main result

* `GromovWitten.FixedMaps.domainObstruction_apply`: it is given by the ends of the covers of degree
  one.
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
  StableMappingClass.Recon GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The **value of a differential** at a point near which it is holomorphic, on the tangent vector
`1`.  The coefficients of the differentials are set to `0` at the nodes, so it is a limit. -/
def formValue (θ : atlas ℂ Y → ℂ → ℂ) (y : Y) : ℂ :=
  limUnder (𝓝[≠] (chartAt ℂ y y)) (θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩)

/-- The **pairing at a node** with the branches `p` and `q` of a differential `θ` with values in the
dual of the pulled back tangent bundle and the differential of the map `φ`, on the tangent vectors
`1`: the number `θ_p (dφ_q) + θ_q (dφ_p)`, in a frame that is defined at the node. -/
def branchPairing (φ : Y → OnePoint ℂ) (θ : Bool → atlas ℂ Y → ℂ → ℂ) (p q : Y) : ℂ :=
  formValue (θ (frameAt φ p)) p * curveDeriv (tangentCoordinate (frameAt φ p) ∘ φ) q 1 +
    formValue (θ (frameAt φ p)) q * curveDeriv (tangentCoordinate (frameAt φ p) ∘ φ) p 1

end

section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The value of a differential at a point of a part of the surface, from its pull-back. -/
theorem formValue_mul_curveDeriv {i : X → Y} (hi : IsOpenEmbedding i)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) {U : Set Y} {θ : atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ formsOn U)
    {x : X} {u : ℂ → ℂ} (hu : ContinuousAt u (chartAt ℂ x x))
    (h : ∀ᶠ z in 𝓝[≠] (chartAt ℂ x x), pullForm i θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z = u z) :
    formValue θ (i x) * curveDeriv i x 1 = u (chartAt ℂ x x) := by
  have : Nonempty X := ⟨x⟩
  set e := chartAt ℂ x
  set e' := chartAt ℂ (i x)
  set E := (hi.toOpenPartialHomeomorph i)
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hx' : i x ∈ e'.source := mem_chart_source ℂ (i x)
  have hJ : ∀ w ∈ e.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (i ∘ e.symm) w := fun w hw =>
    (hd _).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hw)
  have hxe : (i ∘ e.symm) (e x) = i x := congrArg i (e.left_inv hx)
  set D : ℂ → ℂ := deriv (e' ∘ i ∘ e.symm)
  have hD : ContinuousAt D (e x) :=
    (RiemannSurface.analyticAt_chart_comp (e := ⟨e', chart_mem_atlas ℂ _⟩)
      (eventually_of_mem (e.open_target.mem_nhds (e.map_source hx)) hJ)
        (hxe.symm ▸ hx')).deriv.continuousAt
  have hD0 {y : X} (hy : y ∈ e.source) (hy' : i y ∈ e'.source) : D (e y) ≠ 0 :=
    RiemannSurface.deriv_chart_comp_ne_zero (e := ⟨e', chart_mem_atlas ℂ _⟩) e.open_target
      (e.map_source hy) hJ (fun w hw w' hw' h => e.symm.injOn hw hw' (hi.injective h))
        (by rwa [comp_apply, e.left_inv hy])
  have hD1 : curveDeriv i x 1 = D (e x) := by
    rw [curveDeriv, (hd x).mfderiv]
    simp [writtenInExtChartAt, extChartAt, fderivWithin_univ, fderiv_eq_smul_deriv, D, e, e',
      comp_def]
  have key : Tendsto (θ ⟨e', chart_mem_atlas ℂ (i x)⟩) (𝓝[≠] (e' (i x)))
      (𝓝 (u (e x) / D (e x))) := by
    set φ := (e'.symm.trans E.symm).trans e
    have hE (y : X) : E.symm (i y) = y := hi.toOpenPartialHomeomorph_left_inv
    have hφ : e' (i x) ∈ φ.source := by
      refine ⟨⟨e'.map_source hx', ?_⟩, ?_⟩
      · simp [E, e'.left_inv hx']
      · change E.symm (e'.symm (e' (i x))) ∈ e.source
        rwa [e'.left_inv hx', hE]
    have hφ0 : φ (e' (i x)) = e x := by
      change e (E.symm (e'.symm (e' (i x)))) = e x
      rw [e'.left_inv hx', hE]
    have h1 : Tendsto φ (𝓝[≠] (e' (i x))) (𝓝[≠] (e x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hφ0 ▸ (φ.continuousAt hφ).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ), self_mem_nhdsWithin]
        with w hw hw' h2
      exact hw' (φ.injOn hw hφ (h2.trans hφ0.symm))
    refine ((hu.tendsto.div hD.tendsto (hD0 hx hx')).comp
      (h1.mono_right nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [h1.eventually h, mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ)]
      with w hw hw'
    obtain ⟨y, hy⟩ : e'.symm w ∈ range i := by simpa [E] using hw'.1.2
    have hφw : φ w = e y := by
      change e (E.symm (e'.symm w)) = e y
      rw [← hy, hE]
    have hy' : y ∈ e.source := by
      have h2 : E.symm (e'.symm w) ∈ e.source := hw'.2
      rwa [← hy, hE] at h2
    have hye : (i ∘ e.symm) (e y) = e'.symm w := (congrArg i (e.left_inv hy')).trans hy
    have h2 := tensorAlong_eq (k := 1) (e := ⟨e', chart_mem_atlas ℂ (i x)⟩)
      (isTensorAt_of_mem_formsOn hθ _) (hJ _ (e.map_source hy')) (hye ▸ e'.map_target hw'.1.1)
    rw [hφw, pullForm_apply, indicator_of_mem (e.map_source hy'), h2, hye, zpow_one,
      e'.right_inv hw'.1.1] at hw
    change u (φ w) / D (φ w) = _
    rw [hφw, ← hw, mul_div_cancel_right₀ _ (hD0 hy' (hy ▸ e'.map_target hw'.1.1))]
  rw [formValue, key.limUnder_eq, hD1, div_mul_cancel₀ _ (hD0 hx hx')]

end

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

variable (Γ) in
/-- The derivative of a cover at one of its ends, in the frame that is defined there: `1` over `0`
and `-1` over `∞` if the cover has degree one, and `0` otherwise. -/
def endDerivative (s : Fin e × Bool) : ℂ :=
  if (Γ.degree s.1 : ℕ) = 1 then if s.2 then -1 else 1 else 0

variable {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier} {l : ℤ}

namespace IsAssembly

/-- The value of a differential at a marked point of the curve of a vertex. -/
theorem formValue_curve (hA : IsAssembly Γ m C f i j) (hl : e = 0 ∨ l < 0)
    (θ : lineForms f.curve.node f.toFun l) (v : CurveVertex Γ m) (x : Fin (numPoints Γ m v)) :
    formValue (θ.1 v.1.isRight) (i v ((C v).mark x)) * curveDeriv (i v) ((C v).mark x) 1 =
      coefficient (chartAt ℂ ((C v).mark x)) ((C v).mark x) (hA.regularCoordinates hl θ v).1 := by
  set p := (C v).mark x
  set e : atlas ℂ (C v).carrier := ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
  set ω := hA.regularCoordinates hl θ v
  have hp : p ∉ branches (C v).node := fun h =>
    (disjoint_branches_mark (C v) univ).le_bot ⟨h, x, trivial, rfl⟩
  have hB : (branches (C v).node).Finite := (finite_range _).union (finite_range _)
  refine (formValue_mul_curveDeriv (hA.curve v v.2).2.1 (hA.curve v v.2).1 (θ.2.1 v.1.isRight)
    (u := ω.1 e) ?_ ?_).trans (coefficient_chartAt _ _).symm
  · have hU := e.1.isOpen_inter_preimage_symm hB.isClosed.isOpen_compl
    refine ((ω.2.1 e e).1.differentiableAt
      (hU.mem_nhds ⟨mem_chart_target ℂ p, ?_⟩)).continuousAt
    rwa [mem_preimage, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  · have hS := (toFinite (endMarks Γ m v.1 (numPoints Γ m v.1) : Set _)).image (C v).mark
    filter_upwards [eventually_symm_notMem (hB.union hS) p] with z hz
    rw [← toPoleForms_apply hS ω (e := e) hz.2, hA.toPoleForms_regularCoordinates hl θ v]
    rfl

/-- A differential with values in a line bundle of negative degree is zero at the ends of the
covers. -/
theorem formValue_cover (hA : IsAssembly Γ m C f i j) (hl : l < 0)
    (θ : lineForms f.curve.node f.toFun l) (s : Fin e × Bool) :
    formValue (θ.1 s.2) (j s.1 (endPoint s.2)) = 0 := by
  have h0 : hA.formPolynomial l s.1 θ = 0 := Polynomial.ext fun r =>
    hA.coeff_formPolynomial_eq_zero θ s.1 ((mul_neg_of_neg_of_pos hl
      (Int.natCast_pos.2 (Γ.degree_pos s.1))).trans_le (Int.natCast_nonneg r))
  have h1 (w : ℂ) (hw : w ≠ 0) (b : Bool) (e' : atlas ℂ f.curve.carrier)
      (he' : j s.1 w ∈ e'.1.source) : θ.1 b e' (e'.1 (j s.1 w)) = 0 := by
    have hz : (w : OnePoint ℂ) ∈ chartZero.source := by simp [chartZero_source]
    obtain ⟨D, hD, h2⟩ := exists_pullForm_apply (hA.cover s.1).2.1 (hA.cover s.1).1
      (e := ⟨chartZero, chartZero_mem_atlas⟩) hz he'
    have h3 := (hA.formPolynomial_eq_iff θ s.1).1 rfl w hw
    rw [h0, Polynomial.eval_zero, zero_div] at h3
    have h4 : θ.1 false e' (e'.1 (j s.1 w)) = 0 := (mul_eq_zero.1
      ((h2 (θ.2.1 false)).symm.trans (by rw [chartZero_coe]; exact h3))).resolve_right hD
    cases b with
    | false => exact h4
    | true =>
      have hc : (w ^ (Γ.degree s.1 : ℕ) : ℂ) ≠ 0 := pow_ne_zero _ hw
      have h5 := θ.2.2.1 e' _ (e'.1.map_source he') _ hc
        ((congrArg f.toFun (e'.1.left_inv he')).trans ((hA.cover s.1).2.2 w))
      rw [h4, eq_comm, mul_eq_zero] at h5
      exact h5.resolve_left (zpow_ne_zero _ hc)
  refine (mul_eq_zero.1 (formValue_mul_curveDeriv (hA.cover s.1).2.1 (hA.cover s.1).1
    (θ.2.1 s.2) (u := 0) continuousAt_const ?_)).resolve_right
      (curveDeriv_ne_zero (hA.cover s.1).1 (hA.cover s.1).2.1.injective _)
  filter_upwards [eventually_symm_notMem (S := {((0 : ℂ) : OnePoint ℂ), ∞}) (toFinite _)
    (endPoint s.2)] with z hz
  obtain ⟨hz0, hz1⟩ := not_or.1 hz.2
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hz1
  refine (pullForm_congr (θ' := 0) fun e' he' => ?_).trans
    (congrFun (congrFun (map_zero (pullForm (j s.1))) _) z)
  change j s.1 ((chartAt ℂ (endPoint s.2)).symm z) ∈ e'.1.source at he'
  change θ.1 s.2 e' (e'.1 (j s.1 ((chartAt ℂ (endPoint s.2)).symm z))) = 0
  rw [← hw] at he' ⊢
  exact h1 w (fun h => hz0 (by rw [← hw, h])) s.2 e' he'

/-- The differential of the stable map at the ends of the covers. -/
theorem curveDeriv_tangentCoordinate (hA : IsAssembly Γ m C f i j) (s : Fin e × Bool) :
    curveDeriv (tangentCoordinate s.2 ∘ f.toFun) (j s.1 (endPoint s.2)) 1 *
      curveDeriv (j s.1) (endPoint s.2) 1 = endDerivative Γ s := by
  have h1 := mdifferentiableAt_tangentCoordinate f.mdifferentiable (hA.toFun_endPoint_ne s)
  have h2 := (hA.cover s.1).1 (endPoint s.2)
  rw [← curveDeriv_comp_one h1 h2, curveDeriv_eq_deriv (h1.comp _ h2)]
  obtain ⟨k, b⟩ := s
  have hd := Γ.degree_pos k
  have h3 (c : ℂ) : deriv (fun w : ℂ => c * w ^ (Γ.degree k : ℕ)) 0 =
      if (Γ.degree k : ℕ) = 1 then c else 0 := by
    rw [deriv_const_mul_field, deriv_pow_field]
    split_ifs with h
    · simp [h]
    · rw [zero_pow (by omega), mul_zero, mul_zero]
  cases b with
  | false =>
    have h4 : ((tangentCoordinate false ∘ f.toFun) ∘ j k) ∘ chartZero.symm =
        fun w : ℂ => 1 * w ^ (Γ.degree k : ℕ) := funext fun w => by
      simp only [comp_apply, chartZero_symm_apply, (hA.cover k).2.2]
      simp [tangentCoordinate]
    exact (congrArg₂ deriv h4 (chartZero_coe 0)).trans (h3 1)
  | true =>
    have h4 : ((tangentCoordinate true ∘ f.toFun) ∘ j k) ∘ chartInfty.symm =
        fun w : ℂ => -1 * w ^ (Γ.degree k : ℕ) := funext fun w => by
      simp only [comp_apply, chartInfty_symm_apply, (hA.cover k).2.2]
      obtain rfl | hw := eq_or_ne w 0
      · simp [tangentCoordinate, chartInfty_apply, hd.ne']
      · rw [sphereInv_coe_of_ne hw]
        simp [tangentCoordinate, chartInfty_apply, sphereInv_coe_of_ne, hw]
    exact (congrArg₂ deriv h4 (show chartInfty ∞ = 0 from chartZero_coe 0)).trans (h3 (-1))

end IsAssembly

/-- The frame at a point over `0` or `∞`. -/
theorem frameAt_eq {Y : Type*} {φ : Y → OnePoint ℂ} {y : Y} {b : Bool} (h : φ y = endPoint b) :
    frameAt φ y = b := by
  cases b <;> simp [frameAt, h, endPoint]

/-- The branches of a node may be exchanged. -/
theorem branchPairing_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : Y → OnePoint ℂ}
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} {p q p' q' : Y} {b : Bool} (h : s(p, q) = s(p', q'))
    (hp : φ p' = endPoint b) (hq : φ q' = endPoint b) : branchPairing φ θ p q =
      formValue (θ b) p' * curveDeriv (tangentCoordinate b ∘ φ) q' 1 +
        formValue (θ b) q' * curveDeriv (tangentCoordinate b ∘ φ) p' 1 := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [branchPairing, frameAt_eq hp]
  · rw [branchPairing, frameAt_eq hq, add_comm]

/-- **The pairings at the nodes** of a deformation that the torus moves: only the ends of covers of
degree one contribute. -/
theorem IsAssembly.sum_branchPairing (hA : IsAssembly Γ m C f i j) {t : ℂ}
    {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}
    (hr : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)
    {x : Deformations f.curve} (hx : x ∈ LinearMap.range (deformationAction ⟨ζ, hr.mem⟩))
    (θ : lineForms f.curve.node f.toFun (-2)) :
    ∑ k, smoothingCoordinate k x * branchPairing f.toFun θ.1 (f.curve.node k).1 (f.curve.node k).2 =
      ∑ s : CurveEnd Γ m, endDerivative Γ s.1 * (hA.endVector s x *
        coefficient (chartAt ℂ ((C _).mark (endMark s))) ((C _).mark (endMark s))
          (hA.regularEquiv θ ⟨_, s.2⟩).1) := by
  have hneg : (-2 : ℤ) < 0 := by norm_num
  have h1 := Fintype.sum_of_injective hA.coverNode hA.injective_coverNode
    (Sum.elim (fun s : CurveEnd Γ m => endDerivative Γ s.1 * (hA.endVector s x *
        coefficient (chartAt ℂ ((C _).mark (endMark s))) ((C _).mark (endMark s))
          (hA.regularEquiv θ ⟨_, s.2⟩).1)) 0)
    (fun k => smoothingCoordinate k x *
      branchPairing f.toFun θ.1 (f.curve.node k).1 (f.curve.node k).2) (fun k hk => ?_) ?_
  · rw [← h1, Fintype.sum_sum_type]
    simp
  · rw [smoothingCoordinate_eq_zero.2 ((hr.mem_range_deformationAction.1 hx).2 k
      (hA.zeroWeight_of_ne_coverNode hr fun y hy => hk ⟨y, hy⟩)), zero_mul]
  · rintro (s | v)
    · have hb : (slotVertex Γ m (.inl s.1)).isRight = s.1.2 := isRight_slotVertex s.1
      have h2 := hA.formValue_curve (.inr hneg) θ ⟨_, s.2⟩ (endMark s)
      have h3 := hA.curveDeriv_tangentCoordinate s.1
      have hi := curveDeriv_ne_zero (hA.curve _ s.2).1 (hA.curve _ s.2).2.1.injective
        ((C _).mark (endMark s))
      have hj := curveDeriv_ne_zero (hA.cover s.1.1).1 (hA.cover s.1.1).2.1.injective
        (endPoint s.1.2)
      rw [branchPairing_eq (hA.coverNode_inl s) (((hA.curve _ s.2).2.2 _).trans (by rw [hb]))
        (hA.toFun_endPoint s.1), hA.formValue_cover hneg θ s.1, zero_mul, add_zero]
      change endDerivative Γ s.1 * ((_ * _)⁻¹ * smoothingCoordinate _ x * _) = _
      rw [← h3]
      refine (congrArg (fun c => _ * (_ * c)) h2.symm).trans ?_
      rw [show (⟨_, s.2⟩ : CurveVertex Γ m).1.isRight = s.1.2 from hb]
      field_simp
    · obtain ⟨s, s', -, hv, hn⟩ := hA.coverNode_inr v
      have h (r) (hr : r ∈ coverEnds Γ m v) : r.2 = v.1.isRight := by
        rw [← (Finset.mem_filter.1 hr).2, isRight_slotVertex]
      have hs : s'.2 = s.2 := (h s' (by simp [hv])).trans (h s (by simp [hv])).symm
      rw [branchPairing_eq hn (hA.toFun_endPoint s) ((hA.toFun_endPoint s').trans (by rw [hs])),
        hA.formValue_cover hneg θ s, ← hs, hA.formValue_cover hneg θ s', zero_mul, zero_mul,
        add_zero, mul_zero]
      rfl

/-- **The obstruction to extend a stable map to a deformation of its domain**: the map from `Def C`
to `H¹(C, f^*T)` that the differential of the stable map `f` induces.  A deformation that the torus
moves smooths nodes.  Let it smooth a node with the branches `p` and `q` by the tensor `u ⊗ w` of
tangent vectors.  The value of its obstruction at a differential `θ` with values in the dual of
`f^*T` is `θ_p(u) (df_q(w)) + θ_q(w) (df_p(u))`. -/
def domainObstruction (t : ℂ) (A : AssembledMap Γ m) :
    LinearMap.range (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩) →ₗ[ℂ]
      Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-2)) :=
  LinearMap.mk₂ ℂ (fun x θ => ∑ k, smoothingCoordinate k x.1 *
      branchPairing A.map.toFun θ.1 (A.map.curve.node k).1 (A.map.curve.node k).2)
    (fun x y θ => by simp only [Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib])
    (fun c x θ => by
      simp only [Submodule.coe_smul, map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x θ η => by
      have h1 := A.isAssembly.sum_branchPairing (A.isRotation t) x.2
      refine (h1 (θ + η)).trans (Eq.trans ?_ (congrArg₂ (· + ·) (h1 θ) (h1 η)).symm)
      simp only [map_add, Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib])
    fun c x θ => by
      have h1 := A.isAssembly.sum_branchPairing (A.isRotation t) x.2
      refine (h1 (c • θ)).trans (Eq.trans ?_ (congrArg (c • ·) (h1 θ)).symm)
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_left_comm _ c,
        Finset.mul_sum]

/-- **The obstruction on the curves at the vertices**: the values of differentials on the tangent
vectors at the ends of the covers of degree one. -/
theorem domainObstruction_apply (t : ℂ) (A : AssembledMap Γ m)
    (x : LinearMap.range (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩))
    (θ : lineForms A.map.curve.node A.map.toFun (-2)) : domainObstruction t A x θ =
    ∑ s : CurveEnd Γ m, endDerivative Γ s.1 *
      (A.isAssembly.endVector s x.1 * coefficient (chartAt ℂ ((A.part _).mark (endMark s)))
        ((A.part _).mark (endMark s)) (A.isAssembly.regularEquiv θ ⟨_, s.2⟩).1) :=
  A.isAssembly.sum_branchPairing (A.isRotation t) x.2 θ

end GromovWitten.FixedMaps
