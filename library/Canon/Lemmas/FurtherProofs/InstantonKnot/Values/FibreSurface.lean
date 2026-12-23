/-
The fibres of the product of a surface and a torus, as surfaces in the slices of a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CarriedBivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.NeckTrivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereBivector

/-!
# Fibres over a torus in the slices of a neck

The product of a closed surface `B` and a torus is cut along slices `B × S¹ × {t}`, and its metric
is changed to that of a long cylinder over a slice.  The surfaces `B × {q}` are homologous to the
fibres of the projection to the circle in the slices of this cylinder.

## Main result

* `FurtherProofs.InstantonKnot.exists_isTrivector_torus`: the homology.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold MeasureTheory
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Saw

/-- A step in the first half of the unit interval. -/
private def riser (u : ℝ) : ℝ := Real.smoothTransition (3 * u - 1 / 4)

private theorem riser_eq_zero {u : ℝ} (hu : u ≤ 1 / 12) : riser u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem riser_eq_one {u : ℝ} (hu : 5 / 12 ≤ u) : riser u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_riser : ContDiff ℝ ∞ riser :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem deriv_riser_eq_zero {u : ℝ} (hu : u ∉ Icc (1 / 12) (5 / 12)) :
    deriv riser u = 0 := by
  rcases lt_or_ge u (1 / 12) with h | h
  · refine Filter.EventuallyEq.deriv_eq (f := fun _ => 0) ?_ |>.trans (deriv_const _ _)
    filter_upwards [Iio_mem_nhds h] with v hv using riser_eq_zero hv.le
  · refine Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ?_ |>.trans (deriv_const _ _)
    filter_upwards [Ioi_mem_nhds (not_le.1 fun h' => hu ⟨h, h'⟩)] with v hv using riser_eq_one hv.le

/-- A periodic function whose slope is one off the step. -/
private def saw (u : ℝ) : ℝ := Int.fract u - riser (Int.fract u)

private theorem saw_eventuallyEq (u : ℝ) :
    saw =ᶠ[𝓝 u] fun v => v - ⌊u⌋ - riser (v - ⌊u⌋) := by
  have h : u ∈ Ioo ((⌊u⌋ : ℝ) - 1 / 2) (⌊u⌋ + 1) :=
    ⟨by linarith [Int.floor_le u], Int.lt_floor_add_one u⟩
  filter_upwards [isOpen_Ioo.mem_nhds h] with v hv
  rcases le_or_gt (⌊u⌋ : ℝ) v with h1 | h1
  · rw [saw, Int.fract, Int.floor_eq_iff.2 ⟨h1, hv.2⟩]
  · have h2 : ⌊v⌋ = ⌊u⌋ - 1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [hv.1], by push_cast; linarith⟩
    rw [saw, Int.fract, h2, riser_eq_one (by push_cast; linarith [hv.1]),
      riser_eq_zero (by linarith)]
    push_cast
    ring

private theorem contDiff_saw : ContDiff ℝ ∞ saw := contDiff_iff_contDiffAt.2 fun u =>
  (((contDiff_id.sub contDiff_const).sub (contDiff_riser.comp
    (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq (saw_eventuallyEq u)

private theorem deriv_saw (u : ℝ) : deriv saw u = 1 - deriv riser (Int.fract u) := by
  have h := ((contDiff_riser.differentiable (by simp)) (u - ⌊u⌋)).hasDerivAt.comp_sub_const u ⌊u⌋
  exact (saw_eventuallyEq u).deriv_eq.trans (((hasDerivAt_id u).sub_const _).sub h).deriv

end Saw

section Turn

/-- A map to the circle. -/
private def turn (b : Circle) (u : ℝ) : ℂ := b * CircleLattice.turn u

private theorem turn_add_int (b : Circle) (u : ℝ) (n : ℤ) : turn b (u + n) = turn b u :=
  congrArg (b * · : ℂ → ℂ) (CircleLattice.turn_eq_turn_iff.2 ⟨n, add_sub_cancel_left _ _⟩)

private theorem contDiff_turn (b : Circle) : ContDiff ℝ ∞ (turn b) :=
  contDiff_const.mul CircleLattice.contDiff_turn

private theorem norm_turn (b : Circle) (u : ℝ) : ‖turn b u‖ = 1 := by
  rw [turn, norm_mul, CircleLattice.norm_turn, Circle.norm_coe, one_mul]

private theorem hasDerivAt_turn (b : Circle) (u : ℝ) :
    HasDerivAt (turn b) (turn b u * (2 * π * Complex.I)) u := by
  refine (((((hasDerivAt_id u).ofReal_comp).const_mul (2 * π : ℂ)).mul_const
    Complex.I).cexp.const_mul (b : ℂ)).congr_deriv ?_
  simp only [turn, CircleLattice.turn, id_eq, Complex.ofReal_one, mul_one]
  ring

private theorem angularForm_turn (b : Circle) {u d : ℝ} :
    (2 * π)⁻¹ * (starRingEnd ℂ (turn b u) * (d • (turn b u * (2 * π * Complex.I)))).im = d := by
  have h1 : starRingEnd ℂ (turn b u) * turn b u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_turn]
    simp
  have h2 : starRingEnd ℂ (turn b u) * (d • (turn b u * (2 * π * Complex.I))) =
      ((d * (2 * π) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.real_smul]
    push_cast
    linear_combination (d * (2 * π * Complex.I)) * h1
  rw [h2, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  field_simp

end Turn

section Algebra

private theorem sum_mul_tripleForm (a : PiLp 2 fun _ : Fin 4 => ℝ) (u : Fin 4 → ℝ) (i k : Fin 4) :
    ∑ l, u l * tripleForm a l i k =
      Matrix.det (Matrix.of ![u, Pi.single i 1, Pi.single k 1, a]) := by
  have h (l : Fin 4) : tripleForm a l i k =
      Matrix.det (Matrix.of ![Pi.single l 1, Pi.single i 1, Pi.single k 1, a]) := rfl
  have h' (v b c d : Fin 4 → ℝ) (f : Fin 3 → Fin 4) :
      (Matrix.of ![v, b, c, d]).submatrix Fin.succ f = (Matrix.of ![b, c, d]).submatrix id f := rfl
  simp only [h, Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, h']
  simp
  ring

/-- The product of two forms which are dual to the last vectors of another frame. -/
private theorem det_mul_sum_tripleForm (D : Matrix (Fin 4) (Fin 4) ℝ)
    (a : PiLp 2 fun _ : Fin 4 => ℝ) (u : Fin 4 → ℝ) {c : ℝ} (hu : D.mulVec u = Pi.single 3 c)
    (ha : D.mulVec a = Pi.single 2 c) (i k : Fin 4) :
    D.det * ∑ l, u l * tripleForm a l i k = -(c ^ 2 * (D 0 i * D 1 k - D 1 i * D 0 k)) := by
  have h : Matrix.of ![u, Pi.single i 1, Pi.single k 1, a] * D.transpose =
      Matrix.of ![Pi.single 3 c, D.col i, D.col k, Pi.single 2 c] := by
    refine funext fun p => ?_
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose]
    fin_cases p
    · exact hu
    · exact Matrix.mulVec_single_one _ _
    · exact Matrix.mulVec_single_one _ _
    · exact ha
  rw [sum_mul_tripleForm, mul_comm, ← D.det_transpose, ← Matrix.det_mul, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

section Lift

variable {V : Type*} {F : ℝ → V} (hF : ∀ (u : ℝ) (n : ℤ), F (u + n) = F u)
include hF

/-- Periodic functions of a coordinate of the torus. -/
private theorem apply_lift_eq {q : FlatTorus 2} {k : Fin 2} {u : ℝ}
    (h : q k = (u : AddCircle (1 : ℝ))) : F (q.lift k) = F u := by
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).1
    ((congrFun q.proj_lift k).trans h)
  have h1 : (n : ℝ) = -q.lift k + u := by simpa using hn
  rw [show u = q.lift k + n by linarith, hF]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (hF' : ContDiff ℝ ∞ F)
include hF'

private theorem contMDiff_torus (k : Fin 2) :
    ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ fun q : FlatTorus 2 => F (q.lift k) := by
  refine (FlatTorus.contMDiff_iff_contDiff_comp_proj _).2 ?_
  rw [show (fun q : FlatTorus 2 => F (q.lift k)) ∘ FlatTorus.proj = fun y => F (y k) from
    funext fun _ => apply_lift_eq hF rfl]
  exact hF'.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

private theorem contMDiff_lift (k : Fin 2) :
    ContMDiff (I.prod (𝓡 2)) 𝓘(ℝ, V) ∞ fun x : B × FlatTorus 2 => F (x.2.lift k) :=
  (contMDiff_torus hF hF' k).comp contMDiff_snd

end Lift

variable [IsManifold I ∞ B] {T₂ : MetricFrame I B 2}
  {T₀ T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}

/-- The coordinates of the vectors of a frame in the direction of the torus. -/
private def angle (T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4) (k : Fin 2)
    (x : B × FlatTorus 2) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 fun l => (T.frame l x : E × EuclideanSpace ℝ (Fin 2)).2 k

private theorem frameDeriv_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ → V}
    (hF : ∀ (u : ℝ) (n : ℤ), F (u + n) = F u) (hF' : ContDiff ℝ ∞ F) (k : Fin 2) (l : Fin 4)
    (x : B × FlatTorus 2) : frameDeriv T.frame l (fun x : B × FlatTorus 2 => F (x.2.lift k)) x =
      angle T k x l • deriv F (x.2.lift k) := by
  refine (mfderiv_comp_apply (I := I.prod (𝓡 2)) x ((contMDiff_torus hF hF' k).mdifferentiableAt
    (by simp)) (mdifferentiableAt_snd (I := I) (I' := 𝓡 2)) (T.frame l x)).trans ?_
  have h1 := FlatTorus.mfderiv_proj_eq_fderiv (fun q : FlatTorus 2 => F (q.lift k)) x.2.lift
  rw [FlatTorus.proj_lift, show (fun q : FlatTorus 2 => F (q.lift k)) ∘ FlatTorus.proj =
    fun y => F (y k) from funext fun _ => apply_lift_eq hF rfl] at h1
  rw [mfderiv_snd]
  refine (DFunLike.congr_fun h1 (T.frame l x : E × EuclideanSpace ℝ (Fin 2)).2).trans ?_
  exact DFunLike.congr_fun (((hF'.differentiable (by simp)) (x.2.lift k)).hasDerivAt.hasFDerivAt
    |>.comp x.2.lift (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).fderiv _

private theorem components_turn (b : Circle) :
    T.components (angularForm (I.prod (𝓡 2)) fun x => turn b (x.2.lift 0)) = angle T 0 := by
  funext x
  ext l
  show (2 * π)⁻¹ * (starRingEnd ℂ (turn b (x.2.lift 0)) * frameDeriv T.frame l
    (fun x : B × FlatTorus 2 => turn b (x.2.lift 0)) x).im = _
  rw [frameDeriv_lift (turn_add_int b) (contDiff_turn b), (hasDerivAt_turn b _).deriv,
    angularForm_turn]

section Surface

private theorem mulVec_angle (hT₀ : T₀.frame = (T₂.prod squareTorus).frame) (k : Fin 2)
    (x : B × FlatTorus 2) :
    (T₀.derivMatrix T id x).mulVec (angle T k x) = Pi.single (Fin.natAdd 2 k) (√π)⁻¹ := by
  funext i
  let L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ (Fin 2)))
  have h : L (T₀.frame i x) = L (∑ l, T₀.derivMatrix T id x i l • T.frame l x) := by
    refine congrArg L (Eq.trans ?_ (T₀.mfderiv_frame_eq_sum T id x i))
    rw [mfderiv_id]
    rfl
  have h1 : (T₀.derivMatrix T id x).mulVec (angle T k x) i = L (T₀.frame i x) := by
    refine Eq.trans ?_ (h.trans (map_sum L _ _)).symm
    show ∑ l, T₀.derivMatrix T id x i l * angle T k x l = _
    exact Finset.sum_congr rfl fun l _ => (map_smul L _ _).symm
  rw [h1, hT₀]
  refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i
  · refine (congrArg L (productFrame_castAdd T₂.frame squareTorus.frame i x)).trans ?_
    show (0 : EuclideanSpace ℝ (Fin 2)) k = _
    fin_cases i <;> fin_cases k <;> simp
  · refine (congrArg L (productFrame_natAdd T₂.frame squareTorus.frame i x)).trans ?_
    show ((√π)⁻¹ • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) k = _
    fin_cases i <;> fin_cases k <;> simp

/-- The surfaces `B × {q}` are dual to the product of the forms of the two coordinates. -/
private theorem carryBivector_surfaceBivector (hT₀ : T₀.frame = (T₂.prod squareTorus).frame)
    (hT : T₀.IsPositive T (.refl _)) (x : B × FlatTorus 2) (i k : Fin 4) :
    T₀.carryBivector T (fun _ => surfaceBivector (1 / π)) x i k =
      ∑ l, -angle T 1 x l * tripleForm (angle T 0 x) l i k := by
  have h : (T₀.derivMatrix T id x).det ≠ 0 := by
    obtain ⟨A, hA, h1⟩ := hT.exists_matrix x trivial
    rw [T.eq_of_sum_smul_frame_eq (x := x) fun i =>
      (T₀.mfderiv_frame_eq_sum T id x i).symm.trans (h1 i)]
    exact hA.ne'
  have h1 := det_mul_sum_tripleForm _ (angle T 0 x) (angle T 1 x) (mulVec_angle hT₀ 1 x)
    (mulVec_angle hT₀ 0 x) i k
  rw [MetricFrame.carryBivector_apply, inv_mul_eq_iff_eq_mul₀ h]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, h1, neg_neg]
  simp [Fin.sum_univ_four, planeForm, Matrix.single_apply, Real.sq_sqrt Real.pi_pos.le]
  ring

end Surface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {K : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × K.Slice) (B × FlatTorus 2)}

/-- The derivatives of a function which depends on the time of a neck only. -/
private theorem frameDeriv_neck (hj : K.frame.cylinder.IsIdentification T j) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : B × FlatTorus 2 → V}
    (hF : ContMDiff (I.prod (𝓡 2)) 𝓘(ℝ, V) ∞ F) {f : ℝ → V} (hf : Differentiable ℝ f)
    (h : ∀ p ∈ j.source, F (j p) = f p.1) {p : ℝ × K.Slice} (hp : p ∈ j.source) (l : Fin 4) :
    frameDeriv T.frame l F (j p) = (Pi.single 0 1 : Fin 4 → ℝ) l • deriv f p.1 := by
  have h0 : F ∘ j =ᶠ[𝓝 p] fun q => f q.1 :=
    Filter.eventually_of_mem (j.open_source.mem_nhds hp) h
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (fun q : ℝ × K.Slice => f q.1) p :=
    hf.mdifferentiable.mdifferentiableAt.comp p mdifferentiableAt_fst
  have h2 : frameDeriv K.frame.cylinder.frame l (F ∘ j) p =
      frameDeriv (cylinderFrame K.frame.frame) l (fun q => f q.1) p := by
    rw [frameDeriv, h0.mfderiv_eq]
    rfl
  rw [← hj.frameDeriv_comp hp l (hF.mdifferentiableAt (by simp)), h2]
  refine Fin.cases ?_ (fun i => ?_) l
  · rw [frameDeriv_cylinderFrame_zero h1, Pi.single_eq_same, one_smul]
  · rw [frameDeriv_cylinderFrame_succ h1, Pi.single_eq_of_ne (Fin.succ_ne_zero i), zero_smul]
    exact frameDeriv_fun_const _ _ (f p.1) p.2

/-- The second coordinate of the torus on a neck. -/
private theorem angle_neck (hj : K.frame.cylinder.IsIdentification T j) {ℓ s₀ : ℝ}
    (h : ∀ p ∈ j.source, (j p).2 1 = ((s₀ - p.1 / ℓ : ℝ) : AddCircle (1 : ℝ)))
    {p : ℝ × K.Slice} (hp : p ∈ j.source) (l : Fin 4) :
    angle T 1 (j p) l = -(Pi.single 0 1 : Fin 4 → ℝ) l / ℓ := by
  have h1 (t : ℝ) : HasDerivAt (fun t => turn 1 (s₀ - t / ℓ))
      ((-(1 / ℓ)) • (turn 1 (s₀ - t / ℓ) * (2 * π * Complex.I))) t :=
    (hasDerivAt_turn 1 _).scomp t (((hasDerivAt_id t).div_const ℓ).const_sub s₀)
  have h2 := frameDeriv_neck hj (contMDiff_lift (turn_add_int 1) (contDiff_turn 1) 1)
    (fun t => (h1 t).differentiableAt) (fun p hp => apply_lift_eq (turn_add_int 1) (h p hp)) hp l
  rw [frameDeriv_lift (turn_add_int 1) (contDiff_turn 1), (hasDerivAt_turn 1 _).deriv,
    (h1 _).deriv, apply_lift_eq (turn_add_int 1) (h p hp), smul_smul] at h2
  have h3 : turn 1 (s₀ - p.1 / ℓ) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_turn])
  refine (smul_left_injective ℝ (mul_ne_zero h3 (by simp)) h2).trans ?_
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [CompactSpace B] [T2Space B] [MeasurableSpace (B × FlatTorus 2)] [BorelSpace (B × FlatTorus 2)]
  [J.Boundaryless]

/-- **The surfaces `B × {q}`** are homologous to the fibres of the map `θ` to the circle in the
slices of a neck `j` which goes round the second circle of the torus. -/
theorem exists_isTrivector_torus (hT₀ : T₀.frame = (T₂.prod squareTorus).frame)
    {κ : B × FlatTorus 2 → ℝ} (hκ : T₀.HasPlaneFactor κ) (hT : T₀.IsPositive T (.refl _))
    (hj : K.frame.cylinder.IsIdentification T j) {ℓ c d : ℝ} (hs : j.source = Ioo c d ×ˢ univ)
    (hc : 0 ≤ c) (hc' : c < ℓ / 12) (hd : 5 * ℓ / 12 < d) (hd' : d ≤ ℓ)
    {Φ : B × FlatTorus 1 → K.Slice} (hΦ : Function.Surjective Φ) {s₀ : ℝ}
    (h : ∀ t ∈ Ioo c d, ∀ p,
      j (t, Φ p) = (p.1, (![p.2 0, ((s₀ - t / ℓ : ℝ) : AddCircle (1 : ℝ))] : FlatTorus 2)))
    {θ : K.Slice → ℂ} {b : Circle} (hθ : ∀ p, θ (Φ p) = b * AddCircle.toCircle (p.2 0)) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo c d ∧ ∫ t, ρ t = 1 ∧
      ∃ ζ, IsTrivector T ζ ∧ ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
        ∫ t, ρ t * ∫ y, ∑ i, ∑ m, dualForm (K.frame.formComponents (angularForm J θ) y) i m *
            c (j (t, y)) i.succ m.succ ∂K.frame.volume =
          ∫ x, ∑ i, ∑ m, T₀.carryBivector T (fun _ => surfaceBivector (1 / π)) x i m * c x i m
            ∂T.volume + ∫ x, ∑ i, ∑ m,
              (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i m * c x i m ∂T.volume := by
  have hℓ : 0 < ℓ := by linarith
  let ρ (t : ℝ) : ℝ := deriv riser (t / ℓ) / ℓ
  have hρ0 (t : ℝ) : HasDerivAt (fun t => riser (t / ℓ)) (ρ t) t := by
    have h1 := ((contDiff_riser.differentiable (by simp)) (t / ℓ)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const ℓ)
    exact h1.congr_deriv (mul_one_div _ _)
  have hρ : ContDiff ℝ ∞ ρ := by
    rw [← funext fun t => (hρ0 t).deriv]
    exact (contDiff_infty_iff_deriv.1 (contDiff_riser.comp (by fun_prop))).2
  have hρ' : tsupport ρ ⊆ Icc (ℓ / 12) (5 * ℓ / 12) := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    have h1 : t / ℓ ∈ Icc (1 / 12 : ℝ) (5 / 12) :=
      not_not.1 fun h1 => ht (by simp only [ρ, deriv_riser_eq_zero h1, zero_div])
    rw [mem_Icc, le_div_iff₀ hℓ, div_le_iff₀ hℓ] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hρc : HasCompactSupport ρ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ρ) hρ'
  have hρs : tsupport ρ ⊆ Ioo c d := hρ'.trans (Icc_subset_Ioo hc' hd)
  refine ⟨ρ, hρ, hρc, hρs, ?_, ?_⟩
  · have h1 := integral_of_hasDerivAt_of_tendsto hρ0 (hρ.continuous.integrable_of_hasCompactSupport
      hρc) (m := 0) (n := 1) (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
    · rw [h1, sub_zero]
    · filter_upwards [Filter.eventually_le_atBot (ℓ / 12)] with t ht
      exact (riser_eq_zero (by rw [div_le_iff₀ hℓ]; linarith)).symm
    · filter_upwards [Filter.eventually_ge_atTop (5 * ℓ / 12)] with t ht
      exact (riser_eq_one (by rw [le_div_iff₀ hℓ]; linarith)).symm
  -- the homology between the form of the second coordinate and `ρ dt`
  let w (u : ℝ) : ℝ := -saw (s₀ - u)
  have hw (u : ℝ) (n : ℤ) : w (u + n) = w u := by
    simp only [w, saw, ← sub_sub, Int.fract_sub_intCast]
  have hw' : ContDiff ℝ ∞ w := (contDiff_saw.comp (contDiff_const.sub contDiff_id)).neg
  have h1 (x : B × FlatTorus 2) (l : Fin 4) : -angle T 1 x l + frameDeriv T.frame l
      (fun x : B × FlatTorus 2 => w (x.2.lift 1)) x =
        -angle T 1 x l * deriv riser (Int.fract (s₀ - x.2.lift 1)) := by
    have h2 := (((contDiff_saw.differentiable (by simp)) (s₀ - x.2.lift 1)).hasDerivAt.comp
      (x.2.lift 1) ((hasDerivAt_id _).const_sub s₀)).neg
    rw [frameDeriv_lift hw hw', show deriv w _ = _ from h2.deriv, deriv_saw, smul_eq_mul]
    ring
  have hj1 (p) (hp : p ∈ j.source) :
      (j p).2 1 = ((s₀ - p.1 / ℓ : ℝ) : AddCircle (1 : ℝ)) := by
    obtain ⟨t, y⟩ := p
    obtain ⟨q, rfl⟩ := hΦ y
    rw [h t (hs ▸ hp).1]
    rfl
  have h2 (p) (hp : p ∈ j.source) (l : Fin 4) : -angle T 1 (j p) l + frameDeriv T.frame l
      (fun x : B × FlatTorus 2 => w (x.2.lift 1)) (j p) =
        ρ p.1 * (Pi.single 0 1 : Fin 4 → ℝ) l := by
    have h2 := apply_lift_eq (F := fun u => Int.fract (s₀ - u))
      (fun u n => by simp only [← sub_sub, Int.fract_sub_intCast]) (hj1 p hp)
    have h3 := (hs ▸ hp).1
    have h4 : Int.fract (p.1 / ℓ) = p.1 / ℓ := Int.fract_eq_self.2
      ⟨div_nonneg (by linarith [h3.1]) hℓ.le, (div_lt_one hℓ).2 (by linarith [h3.2])⟩
    rw [sub_sub_cancel, h4] at h2
    rw [h1, angle_neck hj hj1 hp, h2]
    ring
  have h3 (x) (hx : x ∉ j.target) (l : Fin 4) : -angle T 1 x l + frameDeriv T.frame l
      (fun x : B × FlatTorus 2 => w (x.2.lift 1)) x = 0 := by
    rw [h1]
    refine mul_eq_zero_of_right _ (deriv_riser_eq_zero fun h2 => hx ?_)
    set v := Int.fract (s₀ - x.2.lift 1) with hv
    have h3 : ℓ * v ∈ Ioo c d := ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
    have h4 : ((s₀ - ℓ * v / ℓ : ℝ) : AddCircle (1 : ℝ)) = x.2 1 := by
      have h4 : s₀ - v = x.2.lift 1 + ⌊s₀ - x.2.lift 1⌋ := by
        rw [hv, Int.fract]
        ring
      have h5 : ((⌊s₀ - x.2.lift 1⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).2 ⟨_, zsmul_one _⟩
      rw [mul_div_cancel_left₀ _ hℓ.ne', h4, AddCircle.coe_add, h5, add_zero]
      exact congrFun x.2.proj_lift 1
    have h5 : j (ℓ * v, Φ (x.1, fun _ => x.2 0)) = x := by
      rw [h _ h3, h4]
      refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i <;> rfl
    rw [← h5]
    exact j.map_source (hs ▸ ⟨h3, mem_univ _⟩)
  -- the form of the first coordinate
  have hjθ (p) (hp : p ∈ j.source) : turn b ((j p).2.lift 0) = θ p.2 := by
    obtain ⟨t, y⟩ := p
    obtain ⟨q, rfl⟩ := hΦ y
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (q.2 0)
    have h4 : (j (t, Φ q)).2 0 = (u : AddCircle (1 : ℝ)) := by
      rw [h t (hs ▸ hp).1]
      exact hu.symm
    rw [hθ, ← hu]
    refine (apply_lift_eq (turn_add_int b) h4).trans (congrArg (b * · : ℂ → ℂ) ?_)
    refine Eq.trans ?_ (congrArg (fun z : Circle => (z : ℂ)) (AddCircle.toCircle_apply_mk u)).symm
    rw [Circle.coe_exp, CircleLattice.turn]
    congr 1
    push_cast
    ring
  obtain ⟨ζ, h4, h5⟩ := exists_isTrivector_neck hj (hs ▸ prod_mono_left hρs)
    (contMDiff_lift (turn_add_int b) (contDiff_turn b) 0) (fun x => norm_turn b _) hjθ
      ((hκ.isClosedBivector (1 / π)).carryBivector hT).isBivector (α := fun x l => -angle T 1 x l)
        (fun x i k => by rw [components_turn, carryBivector_surfaceBivector hT₀ hT])
          (χ := fun x => w (x.2.lift 1)) (contMDiff_lift hw hw' 1) h3 h2
  exact ⟨ζ, h4, fun c hc => (h5 c hc).trans (congrArg (fun D : B × FlatTorus 2 →
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => _ + ∫ x, ∑ i, ∑ m, D x i m * c x i m
      ∂T.volume) rfl)⟩

end FurtherProofs.InstantonKnot
