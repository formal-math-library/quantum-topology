/-
The `SU(2)`-bundles of constant flux over the four-torus and their connections of constant
curvature.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.EnergyQuantization.WedgeTrace
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Manifold.Dolbeault
import Canon.Manifold.Integral

/-!
# Bundles of constant flux over the four-torus

For an integer `s` the connection `2π i diag (1, -1) (x₀ dx₁ + s x₂ dx₃)` on `ℝ⁴` is periodic up
to gauge: it lives on an `SU(2)`-bundle over `ℝ⁴ / ℤ⁴`, the sum of two dual line bundles of
degree one on the first and degree `s` on the second pair of coordinates.  Its curvature is
constant and `tr (F ∧ F) = -16π² s dx₀ ∧ dx₁ ∧ dx₂ ∧ dx₃`.

## Main definitions

* `Gauge.MatrixBundle.TorusFlux.bundle s`: the bundle.
* `Gauge.MatrixBundle.TorusFlux.connection s`: the connection.

## Main results

* `Gauge.MatrixBundle.TorusFlux.curvature_apply`: the curvature.
* `Gauge.MatrixBundle.TorusFlux.integral_trace_curvature_sq`: the integral of `tr (F ∧ F)` is
  `-16π² s`.
-/

open Set Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.EnergyQuantization (alt3 alt4)
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj torusPhase)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle.TorusFlux

/-- The representative in `[a, a + 1)` of a point of the circle `ℝ / ℤ`. -/
def rep (a : ℝ) (t : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco 1 a t : ℝ)

/-- The representative is a lift. -/
theorem coe_rep (a : ℝ) (t : AddCircle (1 : ℝ)) : (rep a t : AddCircle (1 : ℝ)) = t :=
  AddCircle.coe_equivIco

/-- The integer by which two representatives differ. -/
def winding (a b : ℝ) (t : AddCircle (1 : ℝ)) : ℤ := ⌊rep b t - rep a t⌋

/-- Two representatives differ by their winding. -/
theorem winding_eq (a b : ℝ) (t : AddCircle (1 : ℝ)) :
    (winding a b t : ℝ) = rep b t - rep a t := by
  have h : ((rep b t - rep a t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, coe_rep, coe_rep, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
  rw [winding, ← hm]
  simp

/-- Windings add. -/
theorem winding_add (a b c : ℝ) (t : AddCircle (1 : ℝ)) :
    winding a b t + winding b c t = winding a c t := by
  have h : (winding a b t : ℝ) + winding b c t = winding a c t := by
    rw [winding_eq, winding_eq, winding_eq]; ring
  exact_mod_cast h

/-- Away from the cut the representative is continuous. -/
theorem continuousAt_rep {a : ℝ} {t : AddCircle (1 : ℝ)} (h : t ≠ (a : AddCircle (1 : ℝ))) :
    ContinuousAt (rep a) t :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 a h)

/-- Away from both cuts the winding is locally constant. -/
theorem eventually_winding {a b : ℝ} {t : AddCircle (1 : ℝ)} (ha : t ≠ (a : AddCircle (1 : ℝ)))
    (hb : t ≠ (b : AddCircle (1 : ℝ))) : ∀ᶠ u in 𝓝 t, winding a b u = winding a b t := by
  have h := (continuousAt_rep hb).sub (continuousAt_rep ha)
  filter_upwards [Metric.continuousAt_iff'.1 h 1 one_pos] with u hu
  rw [Pi.sub_apply, Pi.sub_apply, Real.dist_eq, ← winding_eq, ← winding_eq] at hu
  have h1 : |winding a b u - winding a b t| < 1 := by exact_mod_cast hu
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)

/-- Away from the cut the representative of the class of a real number differs from it by a
constant. -/
theorem eventually_rep_coe {a x : ℝ} (h : (x : AddCircle (1 : ℝ)) ≠ (a : AddCircle (1 : ℝ))) :
    ∀ᶠ y : ℝ in 𝓝 x, rep a (y : AddCircle (1 : ℝ)) = y + (rep a (x : AddCircle (1 : ℝ)) - x) := by
  have hc : ContinuousAt (fun y : ℝ => rep a (y : AddCircle (1 : ℝ))) x :=
    (continuousAt_rep h).comp (AddCircle.continuous_mk' (1 : ℝ)).continuousAt
  filter_upwards [Metric.continuousAt_iff'.1 (hc.sub continuousAt_id) 1 one_pos] with y hy
  have hint : ∀ z : ℝ, ∃ m : ℤ, rep a (z : AddCircle (1 : ℝ)) - z = m := fun z => by
    have h0 : ((rep a (z : AddCircle (1 : ℝ)) - z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, coe_rep, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
    exact ⟨m, by rw [← hm]; simp⟩
  obtain ⟨m, hm⟩ := hint x
  obtain ⟨m', hm'⟩ := hint y
  simp only [Pi.sub_apply, id_eq, Real.dist_eq, hm, hm'] at hy
  have h1 : |m' - m| < 1 := by exact_mod_cast hy
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)] at hm'
  linarith

/-- The diagonal matrix with entries `u` and its conjugate, as a real linear map. -/
def diagU : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !![u, 0; 0, star u]
      map_add' := fun u v => by ext p q; fin_cases p <;> fin_cases q <;> simp
      map_smul' := fun r u => by ext p q; fin_cases p <;> fin_cases q <;> simp }

/-- The value of `diagU`. -/
theorem diagU_apply (u : ℂ) : diagU u = !![u, 0; 0, star u] := rfl

/-- The map `diagU` is multiplicative. -/
theorem diagU_mul (u v : ℂ) : diagU u * diagU v = diagU (u * v) := by
  simp only [diagU_apply]
  ext p q
  fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, mul_comm]

/-- The map `diagU` sends one to one. -/
theorem diagU_one : diagU 1 = 1 := by
  rw [diagU_apply, Matrix.one_fin_two, star_one]

/-- A number of modulus one gives a special unitary matrix. -/
theorem diagU_mem {u : ℂ} (h : ‖u‖ = 1) : diagU u ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj', h]; simp
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagU_apply]
    ext p q
    fin_cases p <;> fin_cases q <;> simp_all [Matrix.mul_apply, mul_comm]
  · simp [diagU_apply, Matrix.det_fin_two, ← hu]

/-- The imaginary multiples of `diagU i` lie in the Lie algebra. -/
theorem diagU_mem_lieAlgebra (r : ℝ) :
    diagU (r * Complex.I) ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext p q
    fin_cases p <;> fin_cases q <;> simp [diagU_apply]
  · simp [diagU_apply, Matrix.trace_fin_two]

/-- The character of frequency zero is one. -/
theorem torusPhase_zero (q : FlatTorus 4) : torusPhase (0 : Fin 4 → ℤ) q = 1 := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  simp [Manifold.FlatTorus.torusPhase_proj]

/-- Characters multiply by adding their frequencies. -/
theorem torusPhase_add (n m : Fin 4 → ℤ) (q : FlatTorus 4) :
    torusPhase (n + m) q = torusPhase n q * torusPhase m q := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  simp only [Manifold.FlatTorus.torusPhase_proj, ← Complex.exp_add, Pi.add_apply, Int.cast_add,
    add_mul, Finset.sum_add_distrib, mul_add]

variable (s : ℤ)

/-- The frequency of the change between the members of the cover with cuts `c` and `d`. -/
def freq (c d : ℝ × ℝ) (q : FlatTorus 4) : Fin 4 → ℤ :=
  ![0, winding c.1 d.1 (q 0), 0, s * winding c.2 d.2 (q 2)]

/-- Frequencies add. -/
theorem freq_add (c d e : ℝ × ℝ) (q : FlatTorus 4) :
    freq s c d q + freq s d e q = freq s c e q := by
  funext k
  fin_cases k <;> simp [freq, ← mul_add, winding_add]

/-- The frequency of the change of a member with itself is zero. -/
theorem freq_self (c : ℝ × ℝ) (q : FlatTorus 4) : freq s c c q = 0 := by
  have h : ∀ a t, winding a a t = 0 := fun a t => by simp [winding]
  funext k
  fin_cases k <;> simp [freq, h]

/-- The member of the cover with cuts `c`: the first and third coordinate avoid `c`. -/
def member (c : ℝ × ℝ) : Set (FlatTorus 4) :=
  {q | q 0 ≠ (c.1 : AddCircle (1 : ℝ)) ∧ q 2 ≠ (c.2 : AddCircle (1 : ℝ))}

/-- The coordinates of a point of the torus are continuous. -/
theorem continuous_coord (k : Fin 4) : Continuous fun q : FlatTorus 4 => q k :=
  continuous_apply (A := fun _ : Fin 4 => AddCircle (1 : ℝ)) k

/-- The members are open. -/
theorem isOpen_member (c : ℝ × ℝ) : IsOpen (member c) :=
  (isOpen_ne.preimage (continuous_coord 0)).inter (isOpen_ne.preimage (continuous_coord 2))

/-- The members cover the torus. -/
theorem exists_mem_member (q : FlatTorus 4) : ∃ c, q ∈ member c := by
  have key : ∀ t : AddCircle (1 : ℝ), t ≠ ((rep 0 t + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro t h
    rw [AddCircle.coe_add, coe_rep, left_eq_add, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [zsmul_eq_mul, mul_one] at hm
    have h2 : (2 * m : ℤ) = 1 := by
      have : (2 * m : ℝ) = 1 := by rw [hm]; norm_num
      exact_mod_cast this
    omega
  exact ⟨(rep 0 (q 0) + 1 / 2, rep 0 (q 2) + 1 / 2), key _, key _⟩

/-- The frequency is locally constant. -/
theorem eventually_freq {c d : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c ∩ member d) :
    ∀ᶠ q' in 𝓝 q, freq s c d q' = freq s c d q := by
  filter_upwards [(continuous_coord 0).continuousAt.eventually (eventually_winding hq.1.1 hq.2.1),
    (continuous_coord 2).continuousAt.eventually (eventually_winding hq.1.2 hq.2.2)] with q' h0 h2
  simp [freq, h0, h2]

/-- A change of trivialisation of a fixed frequency is smooth. -/
theorem contMDiff_diagU_torusPhase (n : Fin 4 → ℤ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun q => diagU (torusPhase n q) :=
  (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj (fun q => diagU (torusPhase n q))).2
    (diagU.contDiff.comp (Manifold.FlatTorus.contDiff_torusPhase n))

/-- The `SU(2)`-bundle over the four-torus of flux `1` and `s` in the two pairs of
coordinates. -/
def bundle : MatrixBundle.{0} (𝓡 4) (FlatTorus 4) (specialUnitaryGroup (Fin 2) ℂ) where
  ι := ℝ × ℝ
  baseSet := member
  isOpen_baseSet := isOpen_member
  exists_mem := exists_mem_member
  transition c d q := diagU (torusPhase (freq s c d q) q)
  contMDiffOn_transition c d q hq := by
    refine ((contMDiff_diagU_torusPhase (freq s c d q)).contMDiffAt.congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [eventually_freq s hq] with q' h
    rw [h]
  transition_mem _ _ _ _ := diagU_mem (Manifold.FlatTorus.norm_torusPhase _ _)
  transition_self c q _ := by rw [freq_self, torusPhase_zero, diagU_one]
  transition_mul c d e q _ := by rw [diagU_mul, ← torusPhase_add, freq_add]

/-- The linear map `v ↦ 2π (a v₁ + s b v₃) i diag (1, -1)`. -/
def formMap (a b : ℝ) : Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * Real.pi) • (a • (EuclideanSpace.proj (1 : Fin 4)).smulRight (diagU Complex.I) +
    ((s : ℝ) * b) • (EuclideanSpace.proj (3 : Fin 4)).smulRight (diagU Complex.I))

/-- The value of `formMap`. -/
theorem formMap_apply (a b : ℝ) (v : Space 4) :
    formMap s a b v = diagU ((2 * Real.pi * (a * v 1 + s * b * v 3) : ℝ) * Complex.I) := by
  have h : ∀ r : ℝ, ((r : ℂ) * Complex.I) = r • Complex.I := fun r => (Complex.real_smul).symm
  rw [h, map_smul]
  simp [formMap, smul_smul, ← add_smul, mul_add, mul_assoc]

/-- Its one-form. -/
def formValue (a b : ℝ) : Space 4 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Space 4) (Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
    (formMap s a b)

open Classical in
/-- The local form of the connection. -/
def localForm (c : ℝ × ℝ) (q : FlatTorus 4) :
    TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  if q ∈ member c then formValue s (rep c.1 (q 0)) (rep c.2 (q 2)) else 0

/-- The local form on its member. -/
theorem localForm_of_mem {c : ℝ × ℝ} {q : FlatTorus 4} (h : q ∈ member c) :
    localForm s c q = formValue s (rep c.1 (q 0)) (rep c.2 (q 2)) :=
  if_pos h

/-- Near a lift of a point of a member the local form is affine in the coordinates. -/
theorem eventually_localForm {c : ℝ × ℝ} {z : Space 4} (hz : proj z ∈ member c) :
    ∀ᶠ y in 𝓝 z, Manifold.FlatTorus.pullback (localForm s c) y =
      formValue s (y 0 + (rep c.1 (z 0 : AddCircle (1 : ℝ)) - z 0))
        (y 2 + (rep c.2 (z 2 : AddCircle (1 : ℝ)) - z 2)) := by
  have hp : ∀ k : Fin 4, ContinuousAt (fun y : Space 4 => y k) z := fun k =>
    (EuclideanSpace.proj k : Space 4 →L[ℝ] ℝ).continuous.continuousAt
  filter_upwards [(hp 0).eventually (eventually_rep_coe hz.1),
    (hp 2).eventually (eventually_rep_coe hz.2),
    (Manifold.FlatTorus.continuous_proj.continuousAt (x := z)).eventually
      ((isOpen_member c).mem_nhds hz)] with y h0 h2 hy
  rw [Manifold.FlatTorus.pullback_apply, localForm_of_mem s hy]
  exact congrArg₂ (formValue s) h0 h2

/-- The derivative of a change of trivialisation on `ℝ⁴`. -/
theorem fderiv_diagU_exp (n : Fin 4 → ℤ) (x w : Space 4) :
    fderiv ℝ (fun y : Space 4 =>
        diagU (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (y j : ℂ)))) x w =
      diagU (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (x j : ℂ)) *
        (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (w j : ℂ))) := by
  have hlin : HasFDerivAt (fun y : Space 4 => 2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (y j : ℂ))
      ((2 * Real.pi * Complex.I : ℂ) • ∑ j : Fin 4, (n j : ℂ) •
        Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun j _ => ?_) _
    exact ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)).hasFDerivAt
      (x := x)).const_mul _
  have hg : HasFDerivAt (fun y : Space 4 =>
      diagU (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (y j : ℂ)))) _ x :=
    diagU.hasFDerivAt.comp x hlin.cexp
  rw [hg.fderiv]
  simp

/-- The change of trivialisation read on `ℝ⁴` near a point of both members. -/
theorem mfderiv_transition {c d : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c ∩ member d)
    (v : TangentSpace (𝓡 4) q) :
    NormedSpace.fromTangentSpace ((bundle s).transition c d q)
        (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ((bundle s).transition c d) q v) =
      diagU (torusPhase (freq s c d q) q *
        (2 * Real.pi * Complex.I *
          ∑ j, (freq s c d q j : ℂ) * ((show Space 4 from v) j : ℂ))) := by
  have hev : (bundle s).transition c d =ᶠ[𝓝 q] fun q' => diagU (torusPhase (freq s c d q) q') := by
    filter_upwards [eventually_freq s hq] with q' h
    show diagU (torusPhase (freq s c d q') q') = _
    rw [h]
  rw [hev.mfderiv_eq]
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  set n := freq s c d (proj x)
  show mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun q' => diagU (torusPhase n q'))
    (proj x) v = _
  rw [Manifold.FlatTorus.mfderiv_proj_eq_fderiv]
  have hcomp : ((fun q' => diagU (torusPhase n q')) ∘ proj) =
      fun y : Space 4 =>
        diagU (Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (y j : ℂ))) :=
    funext fun y => congrArg diagU (Manifold.FlatTorus.torusPhase_proj n y)
  rw [hcomp, Manifold.FlatTorus.torusPhase_proj]
  exact fderiv_diagU_exp n x (show Space 4 from v)

/-- The local forms take their values in the Lie algebra. -/
theorem localForm_mem {c : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c)
    (v : Fin 1 → TangentSpace (𝓡 4) q) :
    localForm s c q v ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [localForm_of_mem s hq]
  exact (formMap_apply s (rep c.1 (q 0)) (rep c.2 (q 2)) (show Space 4 from v 0)).symm ▸
    diagU_mem_lieAlgebra _

/-- The local forms change by the rule of connections. -/
theorem localForm_compatible {c d : ℝ × ℝ} {q : FlatTorus 4} (hq : q ∈ member c ∩ member d)
    (v : TangentSpace (𝓡 4) q) :
    localForm s d q ![v] = diagU (torusPhase (freq s d c q) q) * localForm s c q ![v] *
        diagU (torusPhase (freq s c d q) q) +
      diagU (torusPhase (freq s d c q) q) * NormedSpace.fromTangentSpace ((bundle s).transition c d q)
        (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ((bundle s).transition c d) q v) := by
  rw [mfderiv_transition s hq, localForm_of_mem s hq.1, localForm_of_mem s hq.2]
  show formMap s _ _ (show Space 4 from v) = diagU _ * formMap s _ _ (show Space 4 from v) * diagU _
    + diagU _ * diagU _
  rw [formMap_apply, formMap_apply, diagU_mul, diagU_mul, diagU_mul, ← map_add]
  refine congrArg diagU ?_
  have h1 : torusPhase (freq s d c q) q * torusPhase (freq s c d q) q = 1 := by
    rw [← torusPhase_add, freq_add, freq_self, torusPhase_zero]
  have e0 : (winding c.1 d.1 (q 0) : ℂ) = rep d.1 (q 0) - rep c.1 (q 0) := by
    rw [← Complex.ofReal_intCast, winding_eq, Complex.ofReal_sub]
  have e2 : (winding c.2 d.2 (q 2) : ℂ) = rep d.2 (q 2) - rep c.2 (q 2) := by
    rw [← Complex.ofReal_intCast, winding_eq, Complex.ofReal_sub]
  have f : freq s c d q 0 = 0 ∧ freq s c d q 1 = winding c.1 d.1 (q 0) ∧ freq s c d q 2 = 0 ∧
      freq s c d q 3 = s * winding c.2 d.2 (q 2) := ⟨rfl, rfl, rfl, rfl⟩
  simp [Fin.sum_univ_four, f, e0, e2]
  linear_combination (norm := ring_nf) (-(2 * Real.pi * Complex.I *
    (((show Space 4 from v) 1 : ℂ) * rep d.1 (q 0) +
      s * ((show Space 4 from v) 3 : ℂ) * rep d.2 (q 2)))) * h1

/-- The connection of constant curvature on the bundle of flux `1`, `s`. -/
def connection : (bundle s).Connection where
  form := localForm s
  smoothOn c q₀ := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hzm : proj z ∈ member c := by
      have := hz.2
      rwa [mem_preimage, Manifold.FlatTorus.extChartAt_symm_apply] at this
    have h1 : ContDiffAt ℝ ∞ (fun y : Space 4 =>
        formValue s (y 0 + (rep c.1 (z 0 : AddCircle (1 : ℝ)) - z 0))
          (y 2 + (rep c.2 (z 2 : AddCircle (1 : ℝ)) - z 2))) z := by
      refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space 4)
        (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff).contDiffAt.comp z ?_
      unfold formMap
      fun_prop
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_localForm s hzm,
      (isOpen_extChartAt_target q₀).mem_nhds hz.1] with y hy hyt
    rw [Manifold.FlatTorus.formInChart_eq_pullback q₀ _ hyt, hy]
  mem_lieAlgebra c q hq v := localForm_mem s hq v
  form_eq_zero c q hq := if_neg hq
  compatible c d q hq v := localForm_compatible s hq v

/-- The curvature is constant: `F = 2π i diag (1, -1) (dx₀ ∧ dx₁ + s dx₂ ∧ dx₃)`. -/
theorem curvature_apply {c : ℝ × ℝ} {z : Space 4} (hz : proj z ∈ member c) (u w : Space 4) :
    (connection s).curvature c (proj z) ![u, w] =
      formMap s (u 0) (u 2) w - formMap s (w 0) (w 2) u := by
  set K : ℝ := rep c.1 (z 0 : AddCircle (1 : ℝ)) - z 0
  set L : ℝ := rep c.2 (z 2 : AddCircle (1 : ℝ)) - z 2
  let g : Space 4 → Space 4 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    formValue s (y 0 + K) (y 2 + L)
  let D : Space 4 →L[ℝ] Space 4 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (EuclideanSpace.proj (0 : Fin 4) : Space 4 →L[ℝ] ℝ).smulRight (formValue s 1 0) +
      (EuclideanSpace.proj (2 : Fin 4) : Space 4 →L[ℝ] ℝ).smulRight (formValue s 0 1)
  have hlin : ∀ y, g y = D y + formValue s K L := fun y => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [g, D, formValue, formMap, smul_add, smul_smul]
    module
  have hg : HasFDerivAt g D z := by
    rw [funext hlin]
    exact D.hasFDerivAt.add_const _
  have hev : Manifold.FlatTorus.pullback (localForm s c) =ᶠ[𝓝 z] g := eventually_localForm s hz
  have hd : Manifold.extDeriv (𝓡 4) (localForm s c) (proj z) ![u, w] =
      formMap s (u 0) (u 2) w - formMap s (w 0) (w 2) u := by
    show Manifold.FlatTorus.pullback (Manifold.extDeriv (𝓡 4) (localForm s c)) z ![u, w] = _
    rw [Manifold.FlatTorus.pullback_extDeriv, hev.extDeriv_eq,
      _root_.extDeriv_apply hg.differentiableAt, Fin.sum_univ_two]
    have hf : ∀ a b : Space 4, fderiv ℝ (fun y => g y ![a]) z b = formMap s (b 0) (b 2) a := by
      intro a b
      have h := ((ContinuousAlternatingMap.apply ℝ (Space 4) (Matrix (Fin 2) (Fin 2) ℂ)
        ![a]).hasFDerivAt.comp z hg).fderiv
      refine (DFunLike.congr_fun h b).trans ?_
      simp [D, formValue, formMap, smul_add, smul_smul]
      module
    have h0 : Fin.removeNth (0 : Fin 2) ![u, w] = ![w] := by funext k; fin_cases k; rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, w] = ![u] := by funext k; fin_cases k; rfl
    rw [h0, h1, hf, hf]
    simp [sub_eq_add_neg]
  show Manifold.extDeriv (𝓡 4) (localForm s c) (proj z) ![u, w] + Manifold.wedgeOne (𝓡 4)
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (localForm s c) (localForm s c)
      (proj z) ![u, w] = _
  rw [hd]
  refine (congrArg (_ + ·) (Manifold.wedgeOne_apply_one (I := 𝓡 4) _ (localForm s c) (localForm s c)
    (proj z) u w)).trans ?_
  rw [localForm_of_mem s hz]
  show _ + (formMap s _ _ u * formMap s _ _ w - formMap s _ _ w * formMap s _ _ u) = _
  have hc : ∀ a b (x y : Space 4),
      formMap s a b x * formMap s a b y = formMap s a b y * formMap s a b x := fun a b x y => by
    simp only [formMap_apply, diagU_mul, mul_comm]
  rw [sub_eq_zero.2 (hc _ _ u w), add_zero]

/-- The value of the real trace of `F ∧ F` on the standard frame. -/
theorem traceRe_wedgeAt_curvature {c : ℝ × ℝ} {z : Space 4} (hz : proj z ∈ member c) :
    (Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)))
        (Manifold.wedgeAt (E := Space 4) ((connection s).curvature c (proj z))
          ((connection s).curvature c (proj z)) fun k => basisVec k) =
      -(16 * Real.pi ^ 2 * s) := by
  let F : Space 4 [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := (connection s).curvature c (proj z)
  have hF : ∀ p r : Fin 4, F ![basisVec p, basisVec r] =
      formMap s ((basisVec p : Space 4) 0) ((basisVec p : Space 4) 2) (basisVec r) -
        formMap s ((basisVec r : Space 4) 0) ((basisVec r : Space 4) 2) (basisVec p) :=
    fun p r => curvature_apply s hz _ _
  refine (Gauge.map_wedgeAt_two_two _ F _).trans ?_
  simp only [alt4, alt3, hF]
  simp [formMap_apply, diagU_apply, Matrix.trace_fin_two]
  ring

/-- The integral of the real trace of `F ∧ F`, with any choice of a member around each point, is
`-16π² s`. -/
theorem integral_trace_curvature_sq (i : FlatTorus 4 → ℝ × ℝ) (hi : ∀ q, q ∈ member (i q)) :
    Manifold.integral (𝓡 4) (Manifold.FlatTorus.orientation 4) (fun q =>
        (Complex.reCLM.comp (LinearMap.toContinuousLinearMap
          (Matrix.traceLinearMap (Fin 2) ℝ ℂ))).compContinuousAlternatingMap
          (Manifold.wedgeForms (J := 𝓡 4) ((connection s).curvature (i q))
            ((connection s).curvature (i q)) q)) = -(16 * Real.pi ^ 2 * s) := by
  let α : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ := fun q =>
    (Complex.reCLM.comp (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ))).compContinuousAlternatingMap
      (Manifold.wedgeForms (J := 𝓡 4) ((connection s).curvature (i q))
        ((connection s).curvature (i q)) q)
  have hval : ∀ y : Space 4,
      Manifold.FlatTorus.pullback α y (fun k => basisVec k) = -(16 * Real.pi ^ 2 * s) :=
    fun y => traceRe_wedgeAt_curvature s (hi (proj y))
  have hconst : ∀ y, Manifold.FlatTorus.pullback α y = Manifold.FlatTorus.pullback α 0 := fun y =>
    ContinuousAlternatingMap.toAlternatingMap_injective
      (Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis fun l hl => by
        obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), ⇑σ = l :=
          ⟨Equiv.ofBijective l (Finite.injective_iff_bijective.1 hl), rfl⟩
        have e : (fun k => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (σ k)) =
            (fun k => (basisVec k : Space 4)) ∘ σ := by funext k; simp
        rw [e, AlternatingMap.map_perm, AlternatingMap.map_perm]
        exact congrArg _ ((hval y).trans (hval 0).symm))
  have hcont : Continuous (Manifold.FlatTorus.pullback α) := by
    rw [funext hconst]; exact continuous_const
  show Manifold.integral (𝓡 4) (Manifold.FlatTorus.orientation 4) α = _
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  refine (Manifold.chartSum_flatTorus 4 hcont (Module.finBasis ℝ (Space 4))
    (Manifold.chartPartition (𝓡 4) (FlatTorus 4)).1.toPartitionOfUnity id
    (Manifold.chartPartition_isSubordinate (𝓡 4))).trans ?_
  simp only [hval]
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Manifold.volume_unitCube,
    ENNReal.toReal_one, one_smul]

end Gauge.MatrixBundle.TorusFlux

end
