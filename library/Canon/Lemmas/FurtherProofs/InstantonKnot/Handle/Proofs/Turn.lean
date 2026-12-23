/-
The map to the circle that goes round the handle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Loop
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Surface
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# The map round the handle

The slice with a handle has a map to the circle that is `-1` away from the handle.  Its fibre over
`1` is a sphere across the handle.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open FurtherProofs.PropertyP (IsCircleMap IsClosedCurve HasDegree)

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem turn_eq (h : p.1 ^ 2 + 4 * p.2 0 ^ 2 ≠ 0) :
    turn p = (p.1 + 2 * p.2 0 * Complex.I) ^ 2 / (p.1 ^ 2 + 4 * p.2 0 ^ 2) := by
  rw [turn]
  split_ifs with h0
  · have h1 : (p.2 0 : ℂ) ≠ 0 := fun h1 => h (by simp [h0, Complex.ofReal_eq_zero.1 h1])
    rw [h0, eq_div_iff (by simpa using h1)]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  · rfl

theorem norm_turn (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ‖turn p‖ = 1 := by
  rcases eq_or_ne (p.1 ^ 2 + 4 * p.2 0 ^ 2) 0 with h | h
  · rw [turn, if_pos (by nlinarith [sq_nonneg p.1, sq_nonneg (p.2 0)]), norm_neg, norm_one]
  · have h1 : ‖(p.1 + 2 * p.2 0 * Complex.I : ℂ)‖ ^ 2 = p.1 ^ 2 + 4 * p.2 0 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have h2 : ‖(p.1 ^ 2 + 4 * p.2 0 ^ 2 : ℂ)‖ = p.1 ^ 2 + 4 * p.2 0 ^ 2 := by
      exact_mod_cast Complex.norm_of_nonneg (by positivity : 0 ≤ p.1 ^ 2 + 4 * p.2 0 ^ 2)
    rw [turn_eq h, norm_div, norm_pow, h1, h2, div_self h]

theorem contDiffAt_turn (h : p.1 ^ 2 + 4 * p.2 0 ^ 2 ≠ 0) : ContDiffAt ℝ ∞ turn p := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.2 0 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_coord 0)
  have h3 := (h1.pow 2).add ((contDiff_const (c := (4 : ℂ))).mul (h2.pow 2))
  have h4 := (h1.add (((contDiff_const (c := (2 : ℂ))).mul h2).mul
    (contDiff_const (c := Complex.I)))).pow 2
  refine (h4.contDiffAt.mul (h3.contDiffAt.fun_inv ?_)).congr_of_eventuallyEq ?_
  · exact_mod_cast h
  · filter_upwards [((contDiff_fst.pow 2).add (contDiff_const.mul
      ((contDiff_coord 0).pow 2))).continuous.continuousAt.eventually_ne h] with q hq
    exact (turn_eq hq).trans (div_eq_mul_inv _ _)

namespace Ball

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Ball Y}

/-- The coordinates of a point of the slice. -/
def coord (y : e.slice) : ℝ × EuclideanSpace ℝ (Fin 3) := (y.1.1, e.toFun y.1.2)

variable (e) in
/-- The map to the circle that goes round the handle. -/
def turn (y : e.slice) : ℂ := Handle.turn (coord y)

theorem turn_eq_neg_one {y : e.slice} (hy : y.1.1 = 0) : e.turn y = -1 := if_pos hy

theorem level_coord {y : e.slice} (hy : y.1.2 ∈ e.source) : level (coord y) = 0 :=
  (height_of_mem hy).symm.trans (mem_slice_iff.1 y.2)

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

theorem contMDiffAt_coord {y : e.slice} (hy : y.1.2 ∈ e.source) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ coord y :=
  (contMDiffAt_prodMk hy).comp y e.contMDiff_val.contMDiffAt

theorem isCircleMap_turn : IsCircleMap e.turn := by
  refine ⟨fun y => ?_, fun y => norm_turn _⟩
  have hc : Continuous fun y : e.slice => y.1.2 := continuous_snd.comp continuous_subtype_val
  by_cases hy : y.1.2 ∈ e.core
  · by_cases h0 : (coord y).1 ^ 2 + 4 * (coord y).2 0 ^ 2 = 0
    · have h1 : 1 / 4 < spread (coord y) := by
        have h1 : (coord y).1 = 0 := by nlinarith [sq_nonneg (coord y).1, sq_nonneg ((coord y).2 0)]
        have h2 : (coord y).2 0 = 0 := by
          nlinarith [sq_nonneg (coord y).1, sq_nonneg ((coord y).2 0)]
        rw [spread, h1, h2]
        nlinarith [sq_nonneg ((coord y).2 1), sq_nonneg ((coord y).2 2)]
      refine (contMDiffAt_const (c := -1)).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (e.core_subset hy)), (contDiff_spread.continuous.continuousAt.comp
          (contMDiffAt_coord (e.core_subset hy)).continuousAt).eventually_const_lt h1] with y' h2 h3
      have h4 := level_coord h2
      rw [level, bump_eq_zero_iff.2 h3.le, sub_zero, ramp_eq_zero_iff] at h4
      exact turn_eq_neg_one h4
    · exact (contDiffAt_turn h0).contMDiffAt.comp y (contMDiffAt_coord (e.core_subset hy))
  · refine (contMDiffAt_const (c := -1)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (e.isCompact_core.isClosed.isOpen_compl.mem_nhds hy)] with y' hy'
    exact turn_eq_neg_one ((mem_slice_iff_of_notMem_core hy').1 y'.2)

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points of the fibre over `1` lie on the handle. -/
theorem mem_core {y : e.slice} (hy : e.turn y = 1) : y.1.2 ∈ e.core := by
  by_contra h
  rw [turn_eq_neg_one ((mem_slice_iff_of_notMem_core h).1 y.2)] at hy
  norm_num at hy

/-- **The map round the handle is regular at its fibre over `1`.** -/
theorem mfderiv_turn_ne_zero {y : e.slice} (hy : e.turn y = 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) e.turn y ≠ 0 := by
  have hs := e.core_subset (mem_core hy)
  obtain ⟨h0, ht, hsp⟩ := level_eq_zero_and_turn_eq_one_iff.1 ⟨level_coord hs, hy⟩
  have ht' := half_lt_of_spread_lt h0 ht (hsp.trans_lt (by norm_num))
  have hb : bump (coord y) = 1 := by
    rw [← ramp_of_half_le ht'.le]
    exact (sub_eq_zero.1 (level_coord hs)).symm
  set p := coord y
  let γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3) := fun s =>
    (p.1 * Real.cos s, p.2 + (p.1 / 2 * Real.sin s) • EuclideanSpace.single 0 1)
  have hγ : ContDiff ℝ ∞ γ := (contDiff_const.mul Real.contDiff_cos).prodMk
    (contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const))
  have h1 (s : ℝ) : (γ s).2 0 = p.1 / 2 * Real.sin s := by
    simp [γ, h0]
  have h2 (s : ℝ) : (γ s).1 ^ 2 + 4 * (γ s).2 0 ^ 2 = p.1 ^ 2 := by
    rw [h1]
    simp only [γ]
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq s
  have h3 (s : ℝ) : bump (γ s) = 1 := by
    have h3 : spread (γ s) = spread p := by
      rw [spread, h2, spread, h0]
      simp [γ]
    rw [← hb, bump, h3, bump]
  have hγ0 : γ 0 = p := by simp [γ]
  let g : ℝ → ℝ × Y := fun s => ((γ s).1, e.toPartialEquiv.symm (γ s).2)
  have hg0 : g 0 = y := by
    simp only [g, hγ0]
    exact Prod.ext rfl (e.left_inv hs)
  classical
  let c : ℝ → e.slice := fun s => if h : g s ∈ e.slice then ⟨g s, h⟩ else y
  let U : Set ℝ := {s | 1 / 2 < (γ s).1} ∩ (fun s => (γ s).2) ⁻¹' e.target
  have hU : IsOpen U := (isOpen_lt continuous_const hγ.continuous.fst).inter
    (e.open_target.preimage hγ.continuous.snd)
  have h0U : 0 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ofPred, hγ0]
      exact ht'
    · rw [mem_preimage, hγ0]
      exact e.map_source hs
  have hc {s : ℝ} (hs : s ∈ U) : (c s : ℝ × Y) = g s := by
    have h4 : g s ∈ e.slice := by
      refine mem_slice_iff.2 ((height_of_mem (e.map_target hs.2)).trans ?_)
      have h5 : e.toFun (g s).2 = (γ s).2 := e.right_inv hs.2
      rw [h5]
      exact sub_eq_zero.2 ((ramp_of_half_le hs.1.le).trans (h3 s).symm)
    simp only [c, dif_pos h4]
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ c U := by
    refine contMDiffOn_of_comp_val (ContMDiffOn.congr ?_ fun s hs => hc hs)
    exact hγ.fst.contMDiff.contMDiffOn.prodMk
      (e.contMDiffOn_invFun.comp hγ.snd.contMDiff.contMDiffOn fun s hs => hs.2)
  have hc0 : c 0 = y := Subtype.ext ((hc h0U).trans hg0)
  have h4 : e.turn ∘ c =ᶠ[𝓝 0] fun s : ℝ => Complex.exp (2 * s * Complex.I) := by
    filter_upwards [hU.mem_nhds h0U] with s hs
    have h5 : coord (c s) = γ s := by
      rw [coord, hc hs]
      exact Prod.ext rfl (e.right_inv hs.2)
    have h6 : (γ s).1 ^ 2 + 4 * (γ s).2 0 ^ 2 ≠ 0 := by
      rw [h2]
      exact pow_ne_zero 2 ht.ne'
    have h7 : (p.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ht.ne')
    have h8 : ((γ s).1 ^ 2 + 4 * (γ s).2 0 ^ 2 : ℂ) = p.1 ^ 2 := by exact_mod_cast h2 s
    have h9 : (γ s).1 + 2 * (γ s).2 0 * Complex.I = p.1 * Complex.exp (s * Complex.I) := by
      rw [h1, Complex.exp_mul_I, show (γ s).1 = p.1 * Real.cos s from rfl]
      push_cast
      ring
    rw [comp_apply, turn, h5, turn_eq h6, h8, h9, mul_pow, mul_div_cancel_left₀ _ h7,
      ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  intro h5
  have h6 := mfderiv_comp_apply_of_eq (I' := 𝓡 3) (0 : ℝ)
    (isCircleMap_turn.contMDiff.mdifferentiable (by simp) y)
    ((hcs.contMDiffAt (hU.mem_nhds h0U)).mdifferentiableAt (by simp)) hc0 (1 : ℝ)
  have h7 : HasDerivAt (fun s : ℝ => Complex.exp (2 * s * Complex.I)) (2 * Complex.I) 0 := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul 2).mul_const
      Complex.I).cexp
  have h8 : fderiv ℝ (fun s : ℝ => Complex.exp (2 * s * Complex.I)) 0 1 = 0 := by
    refine (DFunLike.congr_fun (h4.mfderiv_eq.trans mfderiv_eq_fderiv) (1 : ℝ)).symm.trans
      (h6.trans ?_)
    rw [h5]
    rfl
  rw [h7.hasFDerivAt.fderiv] at h8
  simp at h8

section Lift

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

theorem mem_target {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < 1) : v ∈ e.target := by
  rw [e.target_eq]
  exact mem_ball_zero_iff.2 hv

theorem height_symm (hp : ‖p.2‖ < 1) : e.height (p.1, e.toPartialEquiv.symm p.2) = level p := by
  rw [height_of_mem (e.map_target (mem_target hp)), e.right_inv (mem_target hp)]

variable (e) in
/-- The point of the slice with given coordinates. -/
def lift (p : {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ ‖p.2‖ < 1}) : e.slice :=
  ⟨(p.1.1, e.toPartialEquiv.symm p.1.2), mem_slice_iff.2 ((height_symm p.2.2).trans p.2.1)⟩

theorem coord_lift (p) : coord (e.lift p) = p.1 :=
  Prod.ext rfl (e.right_inv (mem_target p.2.2))

theorem lift_mem_source (p) : (e.lift p).1.2 ∈ e.source := e.map_target (mem_target p.2.2)

theorem continuous_lift : Continuous e.lift := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp continuous_subtype_val).prodMk
    (e.contMDiffOn_invFun.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
      fun p => mem_target p.2.2)

/-- **The sphere across the handle.** -/
theorem isOfType_fibre : Surface.IsOfType {y | e.turn y = 1} 0 0 0 := by
  have h1 (p : {p : ℝ × EuclideanSpace ℝ (Fin 3) | level p = 0 ∧ Handle.turn p = 1}) :
      ‖p.1.2‖ < 1 :=
    (norm_lt_of_spread_lt ((level_eq_zero_and_turn_eq_one_iff.1 p.2).2.2.trans_lt
      (by norm_num))).trans (by norm_num)
  have h2 (y : {y | e.turn y = 1}) : y.1.1.2 ∈ e.source := e.core_subset (mem_core y.2)
  refine isOfType_setOf_turn.of_homeomorph
    { toFun p := ⟨e.lift ⟨p, p.2.1, h1 p⟩, (congrArg Handle.turn (coord_lift _)).trans p.2.2⟩
      invFun y := ⟨coord y.1, level_coord (h2 y), y.2⟩
      left_inv p := Subtype.ext (coord_lift _)
      right_inv y := Subtype.ext (Subtype.ext (Prod.ext rfl (e.left_inv (h2 y))))
      continuous_toFun := (continuous_lift.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := ?_ }
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (e.contMDiffOn_toFun.continuousOn.comp_continuous (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)) h2)

/-- **A closed curve through the handle.** -/
theorem exists_loop (e : Ball Y) : ∃ c : ℝ → e.slice,
    IsClosedCurve {y | y.1.2 ∈ e.source} c ∧ HasDegree e.turn c (-1) := by
  obtain ⟨c, hc, θ, hθ, hθ', h⟩ := Handle.exists_loop
  exact ⟨fun s => e.lift ⟨c s, hc.mem s⟩, ⟨continuous_lift.comp (hc.continuous.subtype_mk _),
    fun s => congrArg e.lift (Subtype.ext (hc.periodic s)), fun s => lift_mem_source _⟩, θ, hθ, hθ',
      fun t => (congrArg Handle.turn (coord_lift _)).trans (h t)⟩

end Lift

end Ball

end FurtherProofs.InstantonKnot.Handle

end
