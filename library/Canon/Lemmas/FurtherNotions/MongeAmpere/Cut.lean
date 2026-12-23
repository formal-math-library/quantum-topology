/-
Functions of an exhaustion as test functions.
-/
import Canon.Lemmas.FurtherNotions.MongeAmpere.Parts

/-!
# Functions of an exhaustion

A function `v` on an open set `U` whose upper level sets are compact gives test functions: the
functions `G ∘ v` for smooth `G` that vanish at large negative numbers.

## Main definitions

* `FurtherNotions.MongeAmpere.IsExhaustion`
* `FurtherNotions.MongeAmpere.cut`: the test functions.

## Main results

* `FurtherNotions.MongeAmpere.levi_comp`: the Levi form of a function of `v`.
* `FurtherNotions.MongeAmpere.IsExhaustion.contDiff_cut`
-/

open FurtherTheory.Faithful Filter Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

variable {U : Set (Fin 3 → ℂ)} {v : (Fin 3 → ℂ) → ℝ} {G : ℝ → ℝ} {z : Fin 3 → ℂ}

/-- A smooth negative function on `U` with compact upper level sets. -/
structure IsExhaustion (U : Set (Fin 3 → ℂ)) (v : (Fin 3 → ℂ) → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffAt : ∀ z ∈ U, ContDiffAt ℝ ∞ v z
  le_neg_one : ∀ z ∈ U, v z ≤ -1
  isCompact : ∀ R : ℝ, IsCompact {z | z ∈ U ∧ -R ≤ v z}

/-- The function `G ∘ v` on `U`. -/
def cut (U : Set (Fin 3 → ℂ)) (v : (Fin 3 → ℂ) → ℝ) (G : ℝ → ℝ) : (Fin 3 → ℂ) → ℝ :=
  U.indicator fun z => G (v z)

/-- The derivatives of a function of `v`. -/
theorem wirtinger_ofReal_comp (hG : DifferentiableAt ℝ G (v z)) (hv : DifferentiableAt ℝ v z)
    (c : ℂ) (e : Fin 3 → ℂ) : wirtinger c e (fun y => (G (v y) : ℂ)) z =
      ((deriv G (v z) : ℝ) : ℂ) * wirtinger c e (fun y => (v y : ℂ)) z := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt (x := v z)).comp z hv.hasFDerivAt
  have h2 := (Complex.ofRealCLM.hasFDerivAt (x := G (v z))).comp z
    (hG.hasDerivAt.comp_hasFDerivAt z hv.hasFDerivAt)
  have e1 : ∀ w, fderiv ℝ (fun y => (v y : ℂ)) z w = (fderiv ℝ v z w : ℂ) := fun w =>
    congrArg (fun L : (Fin 3 → ℂ) →L[ℝ] ℂ => L w) h1.fderiv
  have e2 : ∀ w, fderiv ℝ (fun y => (G (v y) : ℂ)) z w =
      ((deriv G (v z) : ℝ) : ℂ) * fderiv ℝ v z w := fun w =>
    (congrArg (fun L : (Fin 3 → ℂ) →L[ℝ] ℂ => L w) h2.fderiv).trans (by simp)
  simp only [wirtinger, e1, e2, smul_eq_mul]
  ring

/-- **The Levi form of a function of `v`.** -/
theorem levi_comp (hG : ContDiffAt ℝ 2 G (v z)) (hv : ContDiffAt ℝ ∞ v z) :
    levi (fun y => G (v y)) z = ((deriv G (v z) : ℝ) : ℂ) • levi v z +
      ((deriv (deriv G) (v z) : ℝ) : ℂ) •
        Matrix.vecMulVec (fun j => dHol (Pi.single j 1) (fun y => (v y : ℂ)) z)
          (star fun j => dHol (Pi.single j 1) (fun y => (v y : ℂ)) z) := by
  have hG' : DifferentiableAt ℝ (deriv G) (v z) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hvc : ContDiffAt ℝ ∞ (fun y => (v y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hv
  have hvd : DifferentiableAt ℝ v z := hv.differentiableAt (by simp)
  ext a c
  have h1 : dHol (Pi.single a 1) (fun y => (G (v y) : ℂ)) =ᶠ[𝓝 z] fun y =>
      ((deriv G (v y) : ℝ) : ℂ) * dHol (Pi.single a 1) (fun y => (v y : ℂ)) y := by
    filter_upwards [(hv.of_le (m := 1) (by simp)).eventually (by simp),
      hv.continuousAt.eventually (hG.eventually (by simp))] with y hy hGy
    exact wirtinger_ofReal_comp (hGy.differentiableAt (by simp)) (hy.differentiableAt (by simp)) _ _
  have h2 : dBar (Pi.single c 1) (fun y => (v y : ℂ)) z =
      conj (dHol (Pi.single c 1) (fun y => (v y : ℂ)) z) := by
    have h := wirtinger_conj Complex.I (Pi.single c 1) (fun y => (v y : ℂ)) z
    rw [Complex.conj_I] at h
    simpa only [Complex.conj_ofReal] using h
  have h3 : DifferentiableAt ℝ (fun y => ((deriv G (v y) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hG'.comp z hvd)
  refine (wirtinger_congr h1).trans ((wirtinger_mul h3
    ((contDiffAt_wirtinger hvc _ _).differentiableAt (by simp))).trans ?_)
  rw [wirtinger_ofReal_comp hG' hvd]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, smul_eq_mul, ← h2]
  rw [show levi v z a c = dBar (Pi.single c 1) (dHol (Pi.single a 1) fun y => (v y : ℂ)) z from rfl]
  ring

variable {R : ℝ}

/-- The test functions have compact support in `U`. -/
theorem IsExhaustion.tsupport_cut_subset (h : IsExhaustion U v) (hG : ∀ s ≤ -R, G s = 0) :
    tsupport (cut U v G) ⊆ {z | z ∈ U ∧ -R ≤ v z} := by
  refine closure_minimal (fun z hz => ?_) (h.isCompact R).isClosed
  have hzU : z ∈ U := by_contra fun h0 => hz (indicator_of_notMem h0 _)
  refine ⟨hzU, by_contra fun h0 => hz ?_⟩
  rw [cut, indicator_of_mem hzU]
  exact hG _ (not_le.1 h0).le

/-- If `G` vanishes on `(-∞, -R]`, the test function of `G` has compact support. -/
theorem IsExhaustion.hasCompactSupport_cut (h : IsExhaustion U v) (hG : ∀ s ≤ -R, G s = 0) :
    HasCompactSupport (cut U v G) :=
  (h.isCompact R).of_isClosed_subset (isClosed_tsupport _) (h.tsupport_cut_subset hG)

/-- Near a point of `U` the test function of `G` is `G ∘ v`. -/
theorem cut_eventuallyEq (hU : IsOpen U) (hz : z ∈ U) : cut U v G =ᶠ[𝓝 z] fun y => G (v y) :=
  eventually_of_mem (hU.mem_nhds hz) fun _ hy => indicator_of_mem hy _

/-- The test functions are smooth. -/
theorem IsExhaustion.contDiff_cut (h : IsExhaustion U v) (hGs : ContDiff ℝ ∞ G)
    (hG : ∀ s ≤ -R, G s = 0) : ContDiff ℝ ∞ (cut U v G) :=
  (contMDiff_of_tsupport fun z hz => by
    have hzU := (h.tsupport_cut_subset hG hz).1
    exact ((hGs.contDiffAt.comp z (h.contDiffAt z hzU)).congr_of_eventuallyEq
      (cut_eventuallyEq h.isOpen hzU)).contMDiffAt).contDiff

end FurtherNotions.MongeAmpere

end
