/-
The three regions of the projective plane and a tube about their common torus.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.Kirby.ProjectivePlaneCycles
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Trisection.TorusCurves

/-!
# The moment coordinates of the projective plane

The weights `|zₗ|² / |z|²` of a point of the projective plane sum to one.  The region `piece c`
is where the weight of the coordinate `-c` is the largest.  About the torus of equal weights the
weights are affine functions of the normal coordinate, which gives a sector tube.

* `HandleCalculus.ProjectiveTrisection.weight`, `HandleCalculus.ProjectiveTrisection.piece`.
* `HandleCalculus.ProjectiveTrisection.tube`, with `isSectorTube_tube`.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold ComplexConjugate
open Manifold (FlatTorus)
open Trisection.TorusCurves (coord coord_proj coord_bijective)
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (mk pairing chartInv vec)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight of a homogeneous coordinate. -/
def weight (l : Fin 3) (p : ProjectivePlane) : ℝ := (pairing p (l, l)).re

theorem weight_mk (l : Fin 3) (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    weight l (mk v) = Complex.normSq (v.1 l) / ∑ m, Complex.normSq (v.1 m) := by
  rw [weight, Kirby.ProjectivePlane.pairing_mk, Complex.mul_conj, ← Complex.ofReal_div,
    Complex.ofReal_re]

theorem continuous_weight (l : Fin 3) : Continuous (weight l) :=
  Complex.continuous_re.comp ((continuous_apply (l, l)).comp
    Kirby.ProjectivePlane.continuous_pairing)

theorem sum_normSq_pos (v : { v : Fin 3 → ℂ // v ≠ 0 }) : 0 < ∑ m, Complex.normSq (v.1 m) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v.2
  exact Finset.sum_pos' (fun m _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ j, Complex.normSq_pos.2 hj⟩

theorem sum_weight (p : ProjectivePlane) : ∑ l, weight l p = 1 := by
  obtain ⟨v, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
  simp only [weight_mk]
  rw [← Finset.sum_div, div_self (sum_normSq_pos v).ne']

theorem mem_affine_iff (l : Fin 3) (p : ProjectivePlane) :
    p ∈ Kirby.ProjectivePlane.affine l ↔ 0 < weight l p := by
  obtain ⟨v, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
  rw [Kirby.ProjectivePlane.mk_mem_affine, weight_mk,
    div_pos_iff_of_pos_right (sum_normSq_pos v), Complex.normSq_pos]

/-- The region where the weight of the coordinate `-c` is the largest. -/
def piece (c : Fin 3) : Set ProjectivePlane := {p | ∀ l, weight l p ≤ weight (-c) p}

/-- The other two coordinates decide the region. -/
theorem mem_piece_iff (c : Fin 3) (p : ProjectivePlane) :
    p ∈ piece c ↔ weight (-c + 1) p - weight (-c) p ≤ 0 ∧
      weight (-c + 2) p - weight (-c) p ≤ 0 := by
  simp only [piece, mem_ofPred_eq, sub_nonpos]
  refine ⟨fun h => ⟨h _, h _⟩, fun h l => ?_⟩
  obtain rfl | rfl | rfl :=
    (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (-c) l
  exacts [le_rfl, h.1, h.2]

theorem iUnion_piece : (⋃ c, piece c) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => weight l p)
    Finset.univ_nonempty
  exact mem_iUnion.2 ⟨-m, fun l => by rw [neg_neg]; exact hm l (Finset.mem_univ l)⟩

theorem isClosed_piece (c : Fin 3) : IsClosed (piece c) := by
  simp only [piece, ofPred_forall]
  exact isClosed_iInter fun l => isClosed_le (continuous_weight l) (continuous_weight _)

/-- The weights as functions of the two differences to the first. -/
def moment (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1 - x 0 - x 1) / 3, (1 + 2 * x 0 - x 1) / 3, (1 - x 0 + 2 * x 1) / 3]

theorem sum_moment (x : Fin 2 → ℝ) : ∑ l, moment x l = 1 := by
  simp [Fin.sum_univ_three, moment]
  ring

/-- The weights at the normal coordinate `w`. -/
def normalWeight (w : E2) : Fin 3 → ℝ := moment (pairEquiv (softShrink (1 / 10) w))

theorem moment_pos {x : Fin 2 → ℝ} (h0 : |x 0| < 1 / 4) (h1 : |x 1| < 1 / 4) (l : Fin 3) :
    0 < moment x l := by
  obtain ⟨a, a'⟩ := abs_lt.1 h0
  obtain ⟨b, b'⟩ := abs_lt.1 h1
  fin_cases l <;> simp [moment] <;> linarith

theorem abs_pairEquiv_softShrink_lt (w : E2) (i : Fin 2) :
    |pairEquiv (softShrink (1 / 10) w) i| < 1 / 4 := by
  set u := softShrink (1 / 10) w
  have hn : ‖u‖ < 1 / 10 := norm_softShrink_lt (by norm_num) w
  obtain ⟨a, a'⟩ := abs_lt.1 ((PiLp.norm_apply_le u 0).trans_lt hn)
  have hb : |u 1 / √3| < 1 / 10 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √3)]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (by norm_num))).trans_lt
      ((PiLp.norm_apply_le u 1).trans_lt hn)
  obtain ⟨b, b'⟩ := abs_lt.1 hb
  rw [pairEquiv_apply, abs_lt, mul_div_assoc]
  fin_cases i <;> simp <;> constructor <;> linarith

theorem normalWeight_pos (w : E2) (l : Fin 3) : 0 < normalWeight w l :=
  moment_pos (abs_pairEquiv_softShrink_lt w 0) (abs_pairEquiv_softShrink_lt w 1) l

/-- The differences of the weights are the forms of the sectors. -/
theorem normalWeight_sub (c : Fin 3) (w : E2) :
    normalWeight w (-c + 1) - normalWeight w (-c) = softFactor (1 / 10) w * (sectorForm c w).1 ∧
      normalWeight w (-c + 2) - normalWeight w (-c) =
        softFactor (1 / 10) w * (sectorForm c w).2 := by
  obtain ⟨s0, s1, s2⟩ := sectorForm_eq w
  have e : ∀ i, pairEquiv (softShrink (1 / 10) w) i = softFactor (1 / 10) w * pairEquiv w i :=
    fun i => by rw [softShrink, map_smul]; rfl
  simp only [normalWeight, moment, e]
  fin_cases c
  · simp [s0]; constructor <;> ring
  · simp [s1, show (-1 : Fin 3) = 2 from rfl]
    constructor <;> ring
  · simp [s2, show (-2 : Fin 3) = 1 from rfl]
    constructor <;> ring

/-- The homogeneous coordinates of a point of the tube. -/
def tubeVec (q : FlatTorus 2 × E2) : Fin 3 → ℂ :=
  ![(√(normalWeight q.2 0) : ℂ), (√(normalWeight q.2 1) : ℂ) * ((coord q.1).2 : ℂ),
    (√(normalWeight q.2 2) : ℂ) * ((coord q.1).1 : ℂ)]

theorem normSq_tubeVec (q : FlatTorus 2 × E2) (l : Fin 3) :
    Complex.normSq (tubeVec q l) = normalWeight q.2 l := by
  fin_cases l <;>
    simp [tubeVec, Complex.normSq_mul, Circle.normSq_coe, Real.mul_self_sqrt,
      (normalWeight_pos q.2 _).le]

theorem tubeVec_ne_zero (q : FlatTorus 2 × E2) : tubeVec q ≠ 0 := fun h => by
  have := normSq_tubeVec q 0
  rw [h, Pi.zero_apply, map_zero] at this
  exact (normalWeight_pos q.2 0).ne this

/-- The tube about the torus of equal weights. -/
def tube (q : FlatTorus 2 × E2) : ProjectivePlane := mk ⟨tubeVec q, tubeVec_ne_zero q⟩

theorem weight_tube (q : FlatTorus 2 × E2) (l : Fin 3) :
    weight l (tube q) = normalWeight q.2 l := by
  rw [tube, weight_mk]
  simp only [normSq_tubeVec]
  rw [normalWeight, sum_moment, div_one]

theorem tube_sub (c : Fin 3) (q : FlatTorus 2 × E2) :
    (weight (-c + 1) (tube q) - weight (-c) (tube q),
      weight (-c + 2) (tube q) - weight (-c) (tube q)) =
      softFactor (1 / 10) q.2 • sectorForm c q.2 := by
  simp only [weight_tube]
  exact Prod.ext (normalWeight_sub c q.2).1 (normalWeight_sub c q.2).2

theorem preimage_piece_tube (c : Fin 3) : tube ⁻¹' piece c = univ ×ˢ Trisection.sector c := by
  ext q
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (tube_sub c q)
  have hk := softFactor_pos (by norm_num : (0 : ℝ) < 1 / 10) q.2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  rw [mem_preimage, mem_piece_iff, h1, h2]
  simp only [mem_prod, mem_univ, true_and, mem_sector_iff]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

theorem normalWeight_injective : Injective normalWeight := fun w w' h => by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h0 := congrFun h 0
  simp [normalWeight, moment] at h0 h1 h2
  refine softShrink_injective (by norm_num : (0 : ℝ) < 1 / 10) (pairEquiv.injective ?_)
  funext i
  fin_cases i <;> simp <;> linarith

theorem injective_tube : Injective tube := fun q q' h => by
  have hw : q.2 = q'.2 := normalWeight_injective (funext fun l => by
    rw [← weight_tube q l, h, weight_tube])
  obtain ⟨t, ht⟩ := Kirby.ProjectivePlane.mk_eq_mk_iff.1 h
  have e0 := congrFun ht 0
  have e1 := congrFun ht 1
  have e2 := congrFun ht 2
  have hne : ∀ l, (√(normalWeight q.2 l) : ℂ) ≠ 0 := fun l =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (normalWeight_pos q.2 l)).ne'
  simp [tubeVec, ← hw, hne] at e0
  subst e0
  simp [tubeVec, ← hw, hne] at e1 e2
  exact Prod.ext (coord_bijective.1 (Prod.ext (Circle.ext e2.symm) (Circle.ext e1.symm))) hw

theorem image_tube_zero : tube '' (univ ×ˢ {0}) = {p | ∀ l, weight l p = 1 / 3} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨⟨q, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ l
    rw [weight_tube, normalWeight, softShrink, smul_zero, map_zero]
    fin_cases l <;> simp [moment]
  obtain ⟨v, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
  have hs := sum_normSq_pos v
  have hn : ∀ l, Complex.normSq (v.1 l) = 1 / 3 * ∑ m, Complex.normSq (v.1 m) := fun l => by
    have := hp l
    rw [weight_mk, div_eq_iff hs.ne'] at this
    exact this
  have hv : ∀ l, v.1 l ≠ 0 := fun l => Complex.normSq_pos.1 (by rw [hn]; positivity)
  have hc : ∀ l, ‖v.1 l / v.1 0‖ = 1 := fun l => by
    rw [norm_div, Complex.norm_def, Complex.norm_def, hn l, ← hn 0,
      div_self (Real.sqrt_pos.2 (Complex.normSq_pos.2 (hv 0))).ne']
  obtain ⟨q, hq⟩ := coord_bijective.2
    (⟨v.1 2 / v.1 0, mem_sphere_zero_iff_norm.2 (hc 2)⟩,
      ⟨v.1 1 / v.1 0, mem_sphere_zero_iff_norm.2 (hc 1)⟩)
  refine ⟨(q, 0), ⟨mem_univ _, rfl⟩, Kirby.ProjectivePlane.mk_eq_mk_iff.2
    ⟨(√(1 / 3 : ℝ) : ℂ) / v.1 0, funext fun l => ?_⟩⟩
  have h0 := hv 0
  fin_cases l <;>
    simp [tubeVec, hq, normalWeight, softShrink, moment, h0] <;> field_simp

theorem iInter_piece : ⋂ c, piece c = tube '' (univ ×ˢ {0}) := by
  rw [image_tube_zero]
  ext p
  refine ⟨fun h l => ?_, fun h => mem_iInter.2 fun c l => by rw [h l, h (-c)]⟩
  have h3 := sum_weight p
  rw [Fin.sum_univ_three] at h3
  have hle : ∀ m m' : Fin 3, weight m p ≤ weight m' p := fun m m' => by
    simpa using mem_iInter.1 h (-m') m
  linarith [hle l 0, hle 0 l, hle l 1, hle 1 l, hle l 2, hle 2 l]

/-- The squared moduli of the affine coordinates at the normal coordinate `u` of the square. -/
def logWeight : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun u := !₂[Real.log (moment (pairEquiv u) 1 / moment (pairEquiv u) 0) / 2,
    Real.log (moment (pairEquiv u) 2 / moment (pairEquiv u) 0) / 2]
  invFun a :=
    let S := Real.exp (2 * a 0)
    let T := Real.exp (2 * a 1)
    pairEquiv.symm ![(S - 1) / (1 + S + T), (T - 1) / (1 + S + T)]
  source := {u | ∀ l, 0 < moment (pairEquiv u) l}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' a _ l := by
    have h0 := Real.exp_pos (2 * a 0)
    have h1 := Real.exp_pos (2 * a 1)
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    fin_cases l <;> simp [moment] <;> field_simp <;> nlinarith
  left_inv' u hu := by
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    have hs := sum_moment (pairEquiv u)
    rw [Fin.sum_univ_three] at hs
    apply pairEquiv.injective
    have e : ∀ l, 2 * (Real.log (moment (pairEquiv u) l / moment (pairEquiv u) 0) / 2) =
        Real.log (moment (pairEquiv u) l / moment (pairEquiv u) 0) := fun l => by ring
    simp only [ContinuousLinearEquiv.apply_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, e, Real.exp_log (div_pos h1 h0),
      Real.exp_log (div_pos h2 h0)]
    have hd : 1 + moment (pairEquiv u) 1 / moment (pairEquiv u) 0 +
        moment (pairEquiv u) 2 / moment (pairEquiv u) 0 = 1 / moment (pairEquiv u) 0 := by
      field_simp
      linarith
    rw [hd]
    funext i
    fin_cases i <;> simp <;> field_simp <;> simp [moment] <;> ring
  right_inv' a _ := by
    have h0 := Real.exp_pos (2 * a 0)
    have h1 := Real.exp_pos (2 * a 1)
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    set S := Real.exp (2 * a 0) with hS
    set T := Real.exp (2 * a 1) with hT
    have e1 : moment ![(S - 1) / (1 + S + T), (T - 1) / (1 + S + T)] 1 /
        moment ![(S - 1) / (1 + S + T), (T - 1) / (1 + S + T)] 0 = S := by
      simp [moment]; field_simp; ring
    have e2 : moment ![(S - 1) / (1 + S + T), (T - 1) / (1 + S + T)] 2 /
        moment ![(S - 1) / (1 + S + T), (T - 1) / (1 + S + T)] 0 = T := by
      simp [moment]; field_simp; ring
    rw [e1, e2, hS, hT, Real.log_exp, Real.log_exp]
    ext i
    fin_cases i <;> simp
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (by
      fin_cases l <;> simp [moment] <;> fun_prop)
  open_target := isOpen_univ
  contMDiffOn_toFun u hu := by
    have hm : ∀ l, ContDiff ℝ ∞ fun u : E2 => moment (pairEquiv u) l := fun l => by
      have hc : ∀ i, ContDiff ℝ ∞ fun u : E2 => pairEquiv u i := fun i =>
        (contDiff_apply ℝ ℝ i).comp pairEquiv.contDiff
      fin_cases l <;> simp [moment] <;> fun_prop
    refine ((contDiffAt_piLp' 2 fun i => ?_).contMDiffAt).contMDiffWithinAt
    fin_cases i <;> exact (((hm _).contDiffAt.div (hm 0).contDiffAt (hu 0).ne').log
      (div_pos (hu _) (hu 0)).ne').div_const 2
  contMDiffOn_invFun := by
    refine (pairEquiv.symm.contDiff.comp (contDiff_pi.2 fun i => ?_)).contMDiff.contMDiffOn
    have hS : ∀ j, ContDiff ℝ ∞ fun a : E2 => Real.exp (2 * a j) := fun j =>
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).exp
    have hd : ∀ a : E2, 1 + Real.exp (2 * a 0) + Real.exp (2 * a 1) ≠ 0 := fun a => by positivity
    fin_cases i <;>
      exact ((hS _).sub contDiff_const).div ((contDiff_const.add (hS 0)).add (hS 1)) hd

/-- The exponential of complex numbers is a local diffeomorphism of the real plane. -/
theorem isLocalDiffeomorphAt_exp (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp z := by
  have hd := (Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => Complex.contDiff_exp.contDiffAt.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hd.fderiv]
  show Bijective fun v : ℂ => v * Complex.exp z
  exact (Equiv.mulRight₀ _ (Complex.exp_ne_zero z)).bijective

/-- The angles and the logarithms of the moduli, as two complex numbers. -/
def polarSplit : (E2 × E2) ≃L[ℝ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p.2 0, 2 * π * p.1 1⟩, ⟨p.2 1, 2 * π * p.1 0⟩)
      invFun := fun z => (!₂[(2 * π)⁻¹ * z.2.im, (2 * π)⁻¹ * z.1.im], !₂[z.1.re, z.2.re])
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> ring
      left_inv := fun p => by
        have := Real.pi_ne_zero
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp <;> field_simp
      right_inv := fun z => by
        have := Real.pi_ne_zero
        ext <;> simp <;> field_simp }

theorem tube_proj (x w : E2) :
    tube (FlatTorus.proj x, w) = chartInv 0 (toR4 (Prod.map Complex.exp Complex.exp
      (polarSplit (x, logWeight (softShrink (1 / 10) w))))) := by
  refine Kirby.ProjectivePlane.mk_eq_mk_iff.2 ⟨(√(normalWeight w 0) : ℂ), funext fun l => ?_⟩
  have hp : ∀ m, 0 < moment (pairEquiv (softShrink (1 / 10) w)) m := normalWeight_pos w
  have key : ∀ (m : Fin 3) (t : ℝ),
      (√(normalWeight w 0) : ℂ) * Complex.exp
          ⟨Real.log (normalWeight w m / normalWeight w 0) / 2, 2 * π * t⟩ =
        (√(normalWeight w m) : ℂ) * (Circle.exp (2 * π * t) : ℂ) := fun m t => by
    have h0 := normalWeight_pos w 0
    have hm := normalWeight_pos w m
    have e : Real.exp (Real.log (normalWeight w m / normalWeight w 0) / 2) =
        √(normalWeight w m) / √(normalWeight w 0) := by
      rw [← Real.log_sqrt (div_pos hm h0).le, Real.exp_log (Real.sqrt_pos.2 (div_pos hm h0)),
        Real.sqrt_div hm.le]
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_exp, e, Complex.ofReal_div]
    have h0' : (√(normalWeight w 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
    field_simp
  simp only [ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  have hv : ∀ z : ℂ × ℂ, vec 0 z = ![1, z.1, z.2] := fun z => by
    funext k
    fin_cases k <;> rfl
  rw [hv]
  fin_cases l
  · simp [tubeVec]
  · simp only [tubeVec, coord_proj]
    exact key 1 (x 1)
  · simp only [tubeVec, coord_proj]
    exact key 2 (x 0)

/-- The affine parametrisations are local diffeomorphisms. -/
theorem isLocalDiffeomorph_chartInv (i : Fin 3) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (chartInv i) := fun x =>
  ⟨{ toPartialEquiv := (Kirby.ProjectivePlane.chart i).toPartialEquiv.symm
     open_source := isOpen_univ
     open_target := Kirby.ProjectivePlane.isOpen_affine i
     contMDiffOn_toFun := (Kirby.ProjectivePlane.contMDiff_chartInv i).contMDiffOn
     contMDiffOn_invFun := fun _ hp =>
       (Kirby.ProjectivePlane.contMDiffAt_chartFun hp).contMDiffWithinAt },
    mem_univ x, fun _ _ => rfl⟩

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ tube := by
  rintro ⟨q, w⟩
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (j := Prod.map FlatTorus.proj id) (w := (x, w)) (I := (𝓡 2).prod (𝓡 2))
    ((FlatTorus.isLocalDiffeomorph_proj ∞ x).prodMap
      ((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _)) ?_
  rw [show tube ∘ Prod.map FlatTorus.proj id = chartInv 0 ∘ toR4 ∘
      Prod.map Complex.exp Complex.exp ∘ polarSplit ∘
        Prod.map id (logWeight ∘ softShrink (1 / 10)) from funext fun p => tube_proj p.1 p.2]
  have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (Prod.map (id : E2 → E2) (logWeight ∘ softShrink (1 / 10))) (x, w) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _)
      (IsLocalDiffeomorphAt.comp (𝓡 2) E2 (isLocalDiffeomorph_softShrink (by norm_num) _)
        ⟨logWeight, normalWeight_pos w, fun _ _ => rfl⟩)
  have h2 : ∀ p : E2 × E2, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞ polarSplit p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact polarSplit.toDiffeomorph.isLocalDiffeomorph
  have h3 : ∀ z : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Prod.map Complex.exp Complex.exp) z := fun z => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_exp z.1).prodMap (isLocalDiffeomorphAt_exp z.2)
  exact IsLocalDiffeomorphAt.comp (𝓡 4) ProjectivePlane
    (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ h1 (h2 _)) (h3 _))
      (toR4.toDiffeomorph.isLocalDiffeomorph _)) (isLocalDiffeomorph_chartInv 0 _)

theorem isOpenEmbedding_tube : IsOpenEmbedding tube :=
  isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenEmbedding_of_injective injective_tube

/-- The tube is a sector tube of the three regions. -/
theorem isSectorTube_tube : IsSectorTube piece tube :=
  ⟨isOpenEmbedding_tube, isLocalDiffeomorph_tube, preimage_piece_tube, iInter_piece⟩

end HandleCalculus.ProjectiveTrisection

end
