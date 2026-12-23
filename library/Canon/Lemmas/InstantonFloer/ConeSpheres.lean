/-
The product of two Riemann spheres with an orbifold bundle of cone angle `π`.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Order.Star.Real
import Canon.InstantonFloer.ConeBundle

/-!
# The orbifold bundle on the product of two spheres

The surface is `(sphere) × {0, ∞}`, the branched double cover squares the second factor, the
metric is the product of two round metrics on the cover, and the bundle is the flat one in which
the covering involution turns the fibre by a half turn about an axis.
-/

namespace ConeBundleSanity

open Matrix InstantonFloer Filter
open OnePoint (isOpenEmbedding_coe continuous_coe continuousAt_coe continuousAt_infty' nhds_infty_eq)
open scoped ContDiff Topology

noncomputable section

/-- The inversion of the Riemann sphere. -/
def flip : OnePoint ℂ → OnePoint ℂ
  | .infty => ((0 : ℂ) : OnePoint ℂ)
  | .some a => if a = 0 then OnePoint.infty else ((a⁻¹ : ℂ) : OnePoint ℂ)

theorem flip_coe {a : ℂ} (ha : a ≠ 0) : flip a = ((a⁻¹ : ℂ) : OnePoint ℂ) := by
  change (if a = 0 then OnePoint.infty else ((a⁻¹ : ℂ) : OnePoint ℂ)) = _
  rw [if_neg ha]

theorem flip_zero : flip ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = _
  rw [if_pos rfl]

theorem flip_infty : flip OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

theorem flip_flip : Function.Involutive flip := by
  intro z
  induction z using OnePoint.rec with
  | infty => rw [flip_infty, flip_zero]
  | coe a =>
    by_cases ha : a = 0
    · rw [ha, flip_zero, flip_infty]
    · rw [flip_coe ha, flip_coe (inv_ne_zero ha), inv_inv]

theorem continuous_flip : Continuous flip := by
  rw [continuous_iff_continuousAt]
  intro z
  induction z using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', flip_infty]
    refine ((continuous_coe.tendsto (0 : ℂ)).comp ?_).congr' ?_ (f₁ := fun a : ℂ => ((a⁻¹ : ℂ) : OnePoint ℂ))
    · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    · rw [coclosedCompact_eq_cocompact]
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with a ha
      exact (flip_coe ha).symm
  | coe a =>
    rw [continuousAt_coe]
    by_cases ha : a = 0
    · subst ha
      rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, by simpa [Function.comp] using tendsto_pure_nhds (flip ∘ OnePoint.some) (0 : ℂ)⟩
      change Tendsto _ _ (𝓝 (flip ((0 : ℂ) : OnePoint ℂ)))
      rw [flip_zero, nhds_infty_eq]
      refine Tendsto.mono_right ?_ le_sup_left
      refine ((tendsto_map (f := ((↑) : ℂ → OnePoint ℂ))).comp ?_).congr'
        (eventually_nhdsWithin_of_forall fun b hb => (flip_coe hb).symm)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    · refine ((continuous_coe.continuousAt).comp (continuousAt_inv₀ ha)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds ha] with b hb
      exact (flip_coe hb).symm

/-- The two affine coordinates of the Riemann sphere. -/
def affine (b : Bool) (a : ℂ) : OnePoint ℂ := if b then flip a else a

theorem isOpenEmbedding_affine (b : Bool) : Topology.IsOpenEmbedding (affine b) := by
  cases b
  · exact isOpenEmbedding_coe
  · exact (Homeomorph.mk ⟨flip, flip, flip_flip, flip_flip⟩ continuous_flip
      continuous_flip).isOpenEmbedding.comp isOpenEmbedding_coe

theorem exists_affine (z : OnePoint ℂ) : ∃ b a, affine b a = z := by
  induction z using OnePoint.rec with
  | infty => exact ⟨true, 0, flip_zero⟩
  | coe a => exact ⟨false, a, rfl⟩

/-- The change between two affine coordinates. -/
def change' (b b' : Bool) (a : ℂ) : ℂ := if b = b' then a else a⁻¹

theorem eq_change {b b' : Bool} {a a' : ℂ} (h : affine b a = affine b' a') :
    a' = change' b b' a ∧ (b = b' ∨ a ≠ 0) := by
  rcases Bool.eq_or_eq_not b b' with hb | hb
  · subst hb
    exact ⟨((isOpenEmbedding_affine b).injective h).symm.trans (if_pos rfl).symm, .inl rfl⟩
  · cases b' <;> simp only [hb, Bool.not_false, Bool.not_true, affine, if_true, if_false,
      Bool.false_eq_true, change'] at h ⊢ <;>
    · by_cases ha : a = 0
      · subst ha
        first
        | exact absurd (flip_zero.symm.trans h) (OnePoint.infty_ne_coe _)
        | (by_cases ha' : a' = 0
           · subst ha'; exact absurd (h.trans flip_zero).symm (OnePoint.infty_ne_coe _)
           · rw [flip_coe ha', OnePoint.coe_eq_coe] at h
             exact absurd h.symm (inv_ne_zero ha'))
      · refine ⟨?_, .inr ha⟩
        first
        | exact (OnePoint.coe_injective ((flip_coe ha).symm.trans h)).symm
        | (by_cases ha' : a' = 0
           · subst ha'; exact absurd (h.trans flip_zero).symm (OnePoint.infty_ne_coe _)
           · rw [flip_coe ha', OnePoint.coe_eq_coe] at h
             rw [h, inv_inv])

theorem affine_change {b b' : Bool} {a : ℂ} (h : b = b' ∨ a ≠ 0) :
    affine b' (change' b b' a) = affine b a := by
  by_cases hb : b = b'
  · subst hb; simp [change']
  · have ha := h.resolve_left hb
    cases b <;> cases b' <;> simp_all [change', affine, flip_coe, flip_coe (inv_ne_zero ha)]

/-- The two complex coordinates of a point of `ℝ⁴`. -/
def complexA (x : Coord) : ℂ := ⟨x 0, x 1⟩

/-- The second complex coordinate of a point of `ℝ⁴`. -/
def complexW (x : Coord) : ℂ := ⟨x 2, x 3⟩

/-- The point of `ℝ⁴` with given complex coordinates. -/
def point (a w : ℂ) : Coord := ![a.re, a.im, w.re, w.im]

theorem point_complex (x : Coord) : point (complexA x) (complexW x) = x := by
  funext s; fin_cases s <;> rfl

theorem complexA_cover (x : Coord) : complexA (branchedCover x) = complexA x := by
  simp [complexA, branchedCover]

theorem complexW_cover (x : Coord) : complexW (branchedCover x) = complexW x ^ 2 := by
  apply Complex.ext <;> simp [complexW, branchedCover, pow_two]; ring

theorem complexA_involution (x : Coord) : complexA (coverInvolution x) = complexA x := by
  simp [complexA, coverInvolution]

theorem complexW_involution (x : Coord) : complexW (coverInvolution x) = -complexW x := by
  apply Complex.ext <;> simp [complexW, coverInvolution]

theorem complexW_eq_zero {x : Coord} : complexW x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  simp [complexW, Complex.ext_iff]

/-- The product of two spheres and the surface in it. -/
def surface : Set (OnePoint ℂ × OnePoint ℂ) :=
  {z | z.2 = ((0 : ℂ) : OnePoint ℂ) ∨ z.2 = OnePoint.infty}

theorem affine_mem {b : Bool} {a : ℂ} :
    (affine b a = ((0 : ℂ) : OnePoint ℂ) ∨ affine b a = OnePoint.infty) ↔ a = 0 := by
  cases b
  · simp [affine]
  · by_cases ha : a = 0
    · simp [affine, ha, flip_zero]
    · simp [affine, ha, flip_coe ha]

/-- The chart with the coordinates `i`. -/
def chart (i : Bool × Bool) (y : Coord) : OnePoint ℂ × OnePoint ℂ :=
  (affine i.1 (complexA y), affine i.2 (complexW y))

/-- The change of coordinates of the chart `i` into those of the chart `j`, with a sign in the
second coordinate. -/
def move (i j : Bool × Bool) (ε : ℂ) (x : Coord) : Coord :=
  point (change' i.1 j.1 (complexA x)) (ε * change' i.2 j.2 (complexW x))

/-- The real Jacobian of two complex derivatives. -/
def blockJacobian (p r : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.re, -p.im, 0, 0; p.im, p.re, 0, 0; 0, 0, r.re, -r.im; 0, 0, r.im, r.re]

theorem det_blockJacobian (p r : ℂ) :
    (blockJacobian p r).det = Complex.normSq p * Complex.normSq r := by
  simp [blockJacobian, det_succ_row_zero, Fin.sum_univ_succ, Complex.normSq_apply,
    Fin.succAbove]
  ring

/-- The first complex coordinate as a linear map. -/
def clmA : Coord →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight Complex.I

/-- The second complex coordinate as a linear map. -/
def clmW : Coord →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight Complex.I

theorem coe_clmA : ⇑clmA = complexA := by
  funext x; apply Complex.ext <;> simp [clmA, complexA]

theorem coe_clmW : ⇑clmW = complexW := by
  funext x; apply Complex.ext <;> simp [clmW, complexW]

theorem contDiffAt_move {i j : Bool × Bool} {ε : ℂ} {x : Coord}
    (h₁ : i.1 = j.1 ∨ complexA x ≠ 0) (h₂ : i.2 = j.2 ∨ complexW x ≠ 0) :
    ContDiffAt ℝ ∞ (move i j ε) x := by
  have key : ∀ (b b' : Bool) (L : Coord →L[ℝ] ℂ), (b = b' ∨ L x ≠ 0) →
      ContDiffAt ℝ ∞ (fun y => change' b b' (L y)) x := by
    intro b b' L h
    by_cases hb : b = b'
    · simpa [change', hb] using L.contDiff.contDiffAt
    · simp only [change', hb, if_false]
      exact (contDiffAt_inv ℝ (h.resolve_left hb)).comp x L.contDiff.contDiffAt
  have hA := key i.1 j.1 clmA (by rwa [coe_clmA])
  have hW := key i.2 j.2 clmW (by rwa [coe_clmW])
  rw [coe_clmA] at hA
  rw [coe_clmW] at hW
  have hW' := (contDiffAt_const (c := ε)).mul hW
  refine contDiffAt_pi.2 fun s => ?_
  fin_cases s
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hA
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hA
  · exact Complex.reCLM.contDiff.contDiffAt.comp x hW'
  · exact Complex.imCLM.contDiff.contDiffAt.comp x hW'

/-- The complex derivative of a change of coordinates. -/
def changeDeriv (b b' : Bool) (a : ℂ) : ℂ := if b = b' then 1 else -(a ^ 2)⁻¹

theorem hasDerivAt_change {b b' : Bool} {a : ℂ} (h : b = b' ∨ a ≠ 0) :
    HasDerivAt (change' b b') (changeDeriv b b' a) a := by
  by_cases hb : b = b'
  · simp only [changeDeriv, hb, if_true]
    exact (hasDerivAt_id a).congr_of_eventuallyEq (.of_forall fun c => if_pos rfl)
  · simp only [changeDeriv, hb, if_false]
    exact (hasDerivAt_inv (h.resolve_left hb)).congr_of_eventuallyEq
      (.of_forall fun c => if_neg hb)

theorem jacobian_move {i j : Bool × Bool} {ε : ℂ} {x : Coord}
    (h₁ : i.1 = j.1 ∨ complexA x ≠ 0) (h₂ : i.2 = j.2 ∨ complexW x ≠ 0) :
    jacobian (move i j ε) x = blockJacobian (changeDeriv i.1 j.1 (complexA x))
      (ε * changeDeriv i.2 j.2 (complexW x)) := by
  have hA : HasFDerivAt (fun y => change' i.1 j.1 (clmA y))
      ((changeDeriv i.1 j.1 (complexA x)) • clmA) x := by
    have h := (hasDerivAt_change h₁).complexToReal_fderiv
    have h' : HasFDerivAt (change' i.1 j.1) _ (clmA x) := (congrFun coe_clmA x).symm ▸ h
    refine (h'.comp x clmA.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coe_clmA]
  have hW : HasFDerivAt (fun y => ε * change' i.2 j.2 (clmW y))
      ((ε * changeDeriv i.2 j.2 (complexW x)) • clmW) x := by
    have h := ((hasDerivAt_change h₂).const_mul ε).complexToReal_fderiv
    have h' : HasFDerivAt (fun w => ε * change' i.2 j.2 w) _ (clmW x) :=
      (congrFun coe_clmW x).symm ▸ h
    refine (h'.comp x clmW.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [coe_clmW]
  rw [coe_clmA] at hA
  rw [coe_clmW] at hW
  have hmove : HasFDerivAt (move i j ε) (ContinuousLinearMap.pi
      ![Complex.reCLM.comp ((changeDeriv i.1 j.1 (complexA x)) • clmA),
        Complex.imCLM.comp ((changeDeriv i.1 j.1 (complexA x)) • clmA),
        Complex.reCLM.comp ((ε * changeDeriv i.2 j.2 (complexW x)) • clmW),
        Complex.imCLM.comp ((ε * changeDeriv i.2 j.2 (complexW x)) • clmW)]) x := by
    refine hasFDerivAt_pi'.2 fun s => ?_
    rw [ContinuousLinearMap.proj_pi]
    fin_cases s
    · exact Complex.reCLM.hasFDerivAt.comp x hA
    · exact Complex.imCLM.hasFDerivAt.comp x hA
    · exact Complex.reCLM.hasFDerivAt.comp x hW
    · exact Complex.imCLM.hasFDerivAt.comp x hW
  ext ν μ
  simp only [jacobian, of_apply, hmove.fderiv]
  fin_cases ν <;> fin_cases μ <;>
    simp [blockJacobian, coe_clmA, coe_clmW, complexA, complexW]

/-- The conformal factor of the round metric. -/
def factor (a : ℂ) : ℝ := 4 / (1 + Complex.normSq a) ^ 2

theorem factor_pos (a : ℂ) : 0 < factor a :=
  div_pos (by norm_num) (pow_pos (by linarith [Complex.normSq_nonneg a]) 2)

theorem factor_change {b b' : Bool} {a : ℂ} (h : b = b' ∨ a ≠ 0) :
    Complex.normSq (changeDeriv b b' a) * factor (change' b b' a) = factor a := by
  by_cases hb : b = b'
  · simp [changeDeriv, change', hb]
  · have ha : 0 < Complex.normSq a := Complex.normSq_pos.2 (h.resolve_left hb)
    simp only [changeDeriv, change', hb, if_false, factor, Complex.normSq_neg, map_inv₀, map_pow]
    field_simp
    ring

/-- The Gram matrix of the product of two round metrics on the branched double cover. -/
def gram (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![factor (complexA x), factor (complexA x), factor (complexW x),
    factor (complexW x)]

/-- The half turn about the third axis. -/
def halfTurn : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]

theorem halfTurn_sq : halfTurn * halfTurn = 1 := by
  rw [halfTurn, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s; fin_cases s <;> simp

theorem halfTurn_mem : halfTurn ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, by simp [halfTurn, Fin.prod_univ_three]⟩
  rw [halfTurn, diagonal_transpose, ← halfTurn, halfTurn_sq]

/-- The change of frames between two points of the cover over one point. -/
def frames (i j : Bool × Bool) (x y : Coord) : Matrix (Fin 3) (Fin 3) ℝ :=
  open Classical in
  if affine i.2 (complexW x) = affine j.2 (complexW y) then 1 else halfTurn

theorem eq_or_neg_of_chart_eq {i j : Bool × Bool} {x y : Coord}
    (h : chart i (branchedCover x) = chart j (branchedCover y)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (i.1 = j.1 ∨ complexA x ≠ 0) ∧
      (i.2 = j.2 ∨ complexW x ≠ 0) ∧ move i j ε x = y := by
  obtain ⟨hA, hW⟩ := Prod.ext_iff.1 h
  simp only [chart, complexA_cover, complexW_cover] at hA hW
  obtain ⟨ha, ha'⟩ := eq_change hA
  obtain ⟨hw, hw'⟩ := eq_change hW
  have hw'' : i.2 = j.2 ∨ complexW x ≠ 0 :=
    hw'.imp id fun h0 e => h0 (by rw [e]; ring)
  have hsq : complexW y ^ 2 = change' i.2 j.2 (complexW x) ^ 2 := by
    rw [hw, change', change']
    split_ifs <;> simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
  · refine ⟨1, .inl rfl, ha', hw'', ?_⟩
    rw [move, ← ha, one_mul, ← e, point_complex]
  · refine ⟨-1, .inr rfl, ha', hw'', ?_⟩
    rw [move, ← ha, neg_one_mul, ← e, point_complex]

theorem frames_move {i j : Bool × Bool} {ε : ℂ} {x : Coord} (hε : ε = 1 ∨ ε = -1)
    (h₂ : i.2 = j.2 ∨ complexW x ≠ 0) (hx : complexW x ≠ 0) :
    frames i j x (move i j ε x) = if ε = 1 then 1 else halfTurn := by
  have hmv : complexW (move i j ε x) = ε * change' i.2 j.2 (complexW x) := by
    apply Complex.ext <;> rfl
  have hc : change' i.2 j.2 (complexW x) ≠ 0 := by
    rw [change']; split_ifs <;> simp [hx]
  rw [frames, hmv]
  rcases hε with rfl | rfl
  · rw [one_mul, affine_change h₂, if_pos rfl, if_pos rfl]
  · rw [if_neg, if_neg (by norm_num)]
    intro e
    rw [← affine_change h₂] at e
    have h' := (isOpenEmbedding_affine j.2).injective e
    rw [neg_one_mul] at h'
    exact hc (self_eq_neg.1 h')

/-- Two points of orbifold charts over one point are matched by an orientation preserving isometry
over `X`, along which the change of frames is the constant `1` or the half turn. -/
theorem exists_lift_frames {i j : Bool × Bool} {x y : Coord}
    (h : chart i (branchedCover x) = chart j (branchedCover y)) :
    ∃ (U : Set Coord) (φ : Coord → Coord) (E : Matrix (Fin 3) (Fin 3) ℝ),
      (E = 1 ∨ E = halfTurn) ∧ IsOpen U ∧ x ∈ U ∧ φ x = y ∧ ContDiffOn ℝ ∞ φ U ∧
      ∀ r ∈ U, chart j (branchedCover (φ r)) = chart i (branchedCover r) ∧
        0 < (jacobian φ r).det ∧
        (chart i (branchedCover r) ∉ surface → E = frames i j r (φ r)) ∧
        (jacobian φ r)ᵀ * gram (φ r) * jacobian φ r = gram r := by
  obtain ⟨ε, hε, h1, h2, rfl⟩ := eq_or_neg_of_chart_eq h
  have hopen : IsOpen {r : Coord | (i.1 = j.1 ∨ complexA r ≠ 0) ∧
      (i.2 = j.2 ∨ complexW r ≠ 0)} := by
    rw [← coe_clmA, ← coe_clmW]
    exact (isOpen_const.union (isOpen_ne.preimage clmA.continuous)).inter
      (isOpen_const.union (isOpen_ne.preimage clmW.continuous))
  refine ⟨_, move i j ε, if ε = 1 then 1 else halfTurn, ?_, hopen, ⟨h1, h2⟩, rfl,
    fun r hr => (contDiffAt_move hr.1 hr.2).contDiffWithinAt, fun r hr => ⟨?_, ?_, ?_, ?_⟩⟩
  · split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · refine Prod.ext ?_ ?_
    · simp only [chart, complexA_cover]
      exact affine_change hr.1
    · simp only [chart, complexW_cover]
      rw [show complexW (move i j ε r) = ε * change' i.2 j.2 (complexW r) from
        Complex.ext rfl rfl, mul_pow,
        show ε ^ 2 = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
      have e : change' i.2 j.2 (complexW r) ^ 2 = change' i.2 j.2 (complexW r ^ 2) := by
        rw [change', change']; split_ifs <;> simp
      rw [e]
      exact affine_change (hr.2.imp id fun h0 => pow_ne_zero 2 h0)
  · rw [jacobian_move hr.1 hr.2, det_blockJacobian, map_mul]
    refine mul_pos (Complex.normSq_pos.2 ?_) (mul_pos (Complex.normSq_pos.2
      (by rcases hε with rfl | rfl <;> norm_num)) (Complex.normSq_pos.2 ?_)) <;>
      (rw [changeDeriv]; split_ifs with hb)
    · exact one_ne_zero
    · exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (hr.1.resolve_left hb)))
    · exact one_ne_zero
    · exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (hr.2.resolve_left hb)))
  · intro hS
    exact (frames_move hε hr.2 fun e =>
      hS (affine_mem.2 (by rw [complexW_cover, e, zero_pow two_ne_zero]))).symm
  · have hA := factor_change hr.1
    have hW := factor_change hr.2
    have hεn : Complex.normSq ε = 1 := by rcases hε with rfl | rfl <;> simp
    have eA : complexA (move i j ε r) = change' i.1 j.1 (complexA r) := Complex.ext rfl rfl
    have eW : factor (complexW (move i j ε r)) = factor (change' i.2 j.2 (complexW r)) := by
      rw [show complexW (move i j ε r) = ε * change' i.2 j.2 (complexW r) from
        Complex.ext rfl rfl, factor, factor, map_mul, hεn, one_mul]
    rw [jacobian_move hr.1 hr.2]
    have hA' := hA
    have hW' : Complex.normSq (ε * changeDeriv i.2 j.2 (complexW r)) *
        factor (change' i.2 j.2 (complexW r)) = factor (complexW r) := by
      rw [map_mul, hεn, one_mul, hW]
    rw [Complex.normSq_apply] at hA' hW'
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [gram, blockJacobian, mul_apply, Fin.sum_univ_four, eA, eW, -Complex.mul_re,
        -Complex.mul_im] <;>
      linarith [hA', hW']

/-- The orbifold bundle on the product of two spheres. -/
def spheres : ConeBundle (OnePoint ℂ × OnePoint ℂ) surface where
  Index := Bool × Bool
  domain _ := Set.univ
  chart := chart
  continuousOn_chart i := by
    refine (Continuous.prodMk ?_ ?_).continuousOn
    · exact (isOpenEmbedding_affine i.1).continuous.comp (coe_clmA ▸ clmA.continuous)
    · exact (isOpenEmbedding_affine i.2).continuous.comp (coe_clmW ▸ clmW.continuous)
  injOn_chart i y _ y' _ h := by
    obtain ⟨hA, hW⟩ := Prod.ext_iff.1 h
    rw [← point_complex y, ← point_complex y',
      (isOpenEmbedding_affine i.1).injective hA, (isOpenEmbedding_affine i.2).injective hW]
  isOpen_image i U hU _ := by
    have e : chart i '' U =
        Prod.map (affine i.1) (affine i.2) '' ((fun p : ℂ × ℂ => point p.1 p.2) ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(complexA y, complexW y), by simpa [point_complex] using hy, rfl⟩
      · rintro ⟨⟨a, w⟩, hp, rfl⟩
        exact ⟨point a w, hp, rfl⟩
    rw [e]
    refine ((isOpenEmbedding_affine i.1).prodMap (isOpenEmbedding_affine i.2)).isOpenMap _
      (hU.preimage (continuous_pi fun s => ?_))
    fin_cases s
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
  exists_chart z := by
    obtain ⟨b, a, ha⟩ := exists_affine z.1
    obtain ⟨b', w, hw⟩ := exists_affine z.2
    exact ⟨(b, b'), point a w, trivial, Prod.ext (by simpa [chart, complexA, point] using ha)
      (by simpa [chart, complexW, point] using hw)⟩
  chart_mem_iff i y _ := affine_mem.trans complexW_eq_zero
  exists_change i j y _ z _ h := by
    obtain ⟨hA, hW⟩ := Prod.ext_iff.1 h
    obtain ⟨ha, ha'⟩ := eq_change hA
    obtain ⟨hw, hw'⟩ := eq_change hW
    have hopen : IsOpen {r : Coord | (i.1 = j.1 ∨ complexA r ≠ 0) ∧
        (i.2 = j.2 ∨ complexW r ≠ 0)} := by
      rw [← coe_clmA, ← coe_clmW]
      exact (isOpen_const.union (isOpen_ne.preimage clmA.continuous)).inter
        (isOpen_const.union (isOpen_ne.preimage clmW.continuous))
    refine ⟨_, move i j 1, hopen, ⟨ha', hw'⟩, Set.subset_univ _, ?_, Set.mapsTo_univ _ _,
      fun r hr => (contDiffAt_move hr.1 hr.2).contDiffWithinAt, fun r hr => ⟨?_, ?_⟩⟩
    · rw [move, one_mul, ← ha, ← hw, point_complex]
    · refine Prod.ext ?_ ?_
      · change affine j.1 (change' i.1 j.1 (complexA r)) = _
        exact affine_change hr.1
      · change affine j.2 (complexW (move i j 1 r)) = _
        rw [show complexW (move i j 1 r) = 1 * change' i.2 j.2 (complexW r) from
          Complex.ext rfl rfl, one_mul]
        exact affine_change hr.2
    · rw [jacobian_move hr.1 hr.2, det_blockJacobian, one_mul]
      refine mul_pos (Complex.normSq_pos.2 ?_) (Complex.normSq_pos.2 ?_) <;>
        (rw [changeDeriv]; split_ifs with hb)
      · exact one_ne_zero
      · exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (hr.1.resolve_left hb)))
      · exact one_ne_zero
      · exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ (hr.2.resolve_left hb)))
  metric _ := gram
  contDiffOn_metric _ μ ν := by
    have hf : ∀ L : Coord →L[ℝ] ℂ, ContDiff ℝ ∞ fun x => factor (L x) := by
      intro L
      have h1 : ContDiff ℝ ∞ fun x => 1 + Complex.normSq (L x) := by
        simp only [Complex.normSq_apply]
        exact contDiff_const.add (((Complex.reCLM.contDiff.comp L.contDiff).mul
          (Complex.reCLM.contDiff.comp L.contDiff)).add
            ((Complex.imCLM.contDiff.comp L.contDiff).mul
              (Complex.imCLM.contDiff.comp L.contDiff)))
      exact contDiff_const.div (h1.pow 2) fun x =>
        pow_ne_zero _ (by linarith [Complex.normSq_nonneg (L x)])
    refine ContDiff.contDiffOn ?_
    have hA := hf clmA
    have hW := hf clmW
    rw [coe_clmA] at hA
    rw [coe_clmW] at hW
    fin_cases μ <;> fin_cases ν <;> simp [gram] <;>
      first | exact contDiff_const | exact hA | exact hW
  posDef_metric _ x _ := Matrix.PosDef.diagonal fun s => by
    fin_cases s <;> exact factor_pos _
  connection _ _ := 0
  contDiffOn_connection _ _ _ := contDiffOn_const
  reflection _ := halfTurn
  reflection_ne_one _ _ e := by
    have := congrFun (congrFun e 0) 0
    simp [halfTurn] at this
    linarith
  transition := frames
  transition_mem i j x _ y _ _ _ := by
    rw [frames]; split_ifs
    · exact one_mem _
    · exact halfTurn_mem
  transition_self i x _ hS := by
    refine ⟨if_pos rfl, if_neg fun e => hS ?_⟩
    have h' := (isOpenEmbedding_affine i.2).injective e
    rw [complexW_involution] at h'
    refine affine_mem.2 ?_
    rw [complexW_cover, self_eq_neg.1 h', zero_pow two_ne_zero]
  transition_comp i j l x _ y _ z _ hxy hyz hS := by
    have hx : complexW x ≠ 0 := fun e => hS (affine_mem.2 (by rw [complexW_cover, e, zero_pow two_ne_zero]))
    obtain ⟨ε, hε, -, h2, rfl⟩ := eq_or_neg_of_chart_eq hxy
    obtain ⟨δ, hδ, -, h2', rfl⟩ := eq_or_neg_of_chart_eq hyz
    have hy : complexW (move i j ε x) ≠ 0 := by
      rw [show complexW (move i j ε x) = ε * change' i.2 j.2 (complexW x) from Complex.ext rfl rfl,
        change']
      rcases hε with rfl | rfl <;> split_ifs <;> simp [hx]
    rw [frames_move hε h2 hx, frames_move hδ h2' hy]
    have e3 : move j l δ (move i j ε x) = move i l (δ * ε) x := by
      have hA : complexA (move i j ε x) = change' i.1 j.1 (complexA x) := Complex.ext rfl rfl
      have hW : complexW (move i j ε x) = ε * change' i.2 j.2 (complexW x) := Complex.ext rfl rfl
      rw [move, hA, hW, move]
      congr 1
      · cases i.1 <;> cases j.1 <;> cases l.1 <;> simp [change']
      · rcases hε with rfl | rfl <;> cases i.2 <;> cases j.2 <;> cases l.2 <;>
          simp [change', inv_neg]
    rw [e3, frames_move (by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num)
      (.inr hx) hx]
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      norm_num [halfTurn_sq]
  exists_lift i j x _ y _ h := by
    obtain ⟨U, φ, E, -, hU, hxU, hφx, hφ, hall⟩ := exists_lift_frames h
    exact ⟨U, φ, fun _ => E, hU, hxU, Set.subset_univ _, hφx, Set.mapsTo_univ _ _, hφ,
      fun _ _ => contDiffOn_const, fun r hr => ⟨(hall r hr).1, (hall r hr).2.1,
        (hall r hr).2.2.1, (hall r hr).2.2.2, fun μ v => by simp [partialDeriv]⟩⟩

/-- The constant function along the axis of the half turn is an orbifold 0-form. -/
theorem axis_mem_forms :
    (fun (_ : spheres.Index) (_ : Coord) (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 0, 1]) ∈
      spheres.forms 0 := by
  refine ⟨fun _ _ _ => contDiffOn_const, fun i x hx => absurd trivial hx,
    fun _ _ _ σ => ?_, fun i j U φ _ _ _ _ _ r _ _ idx => ?_⟩
  · rw [Subsingleton.elim σ 1]; simp
  · simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      one_smul]
    change _ = frames i j r (φ r) *ᵥ _
    unfold frames
    split_ifs
    · rw [one_mulVec]
    · funext s; fin_cases s <;> simp [halfTurn, mulVec_diagonal]

end

end ConeBundleSanity
