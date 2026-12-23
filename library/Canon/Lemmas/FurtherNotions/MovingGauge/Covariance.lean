/-
The linearised operators over a cobordism along gauge transformations.
-/
import Canon.Lemmas.InstantonFloer.ConstantPerturbation
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.FurtherNotions.MovingGauge.GaugePath
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic

/-!
# Covariance of the linearised operators over a cobordism

A gauge transformation over a cobordism which carries a connection to another one carries the
linearised operators of the two, and their deformations by an almost complex structure, to each
other.  In particular it may depend on the time and carry a constant path of connections to a
connection over the cylinder with a component along the line.

## Main definitions

* `FurtherNotions.MovingGauge.IsCovariantTerm`: perturbation terms which are carried along.
* `FurtherNotions.MovingGauge.IsTransform`: transforms of a constant path.

## Main results

* `FurtherNotions.MovingGauge.deformedOperator_pathConj`: **covariance** of the deformed operators.
* `FurtherNotions.MovingGauge.intertwines_deformedOperator`: those of a constant path.
-/

open scoped Quaternion ContDiff
open Metric SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component)

noncomputable section

namespace FurtherNotions.MovingGauge

/-- The covariant derivative of a conjugate along a curve. -/
private theorem deriv_conj_add_lie {k f : ℝ → ℍ[ℝ]} {t : ℝ} (c : ℍ[ℝ]) (hk0 : k t ≠ 0)
    (hk : DifferentiableAt ℝ k t) (hf : DifferentiableAt ℝ f t) :
    deriv (fun s => (k s)⁻¹ * f s * k s) t +
        ⁅(k t)⁻¹ * c * k t + (k t)⁻¹ * deriv k t, (k t)⁻¹ * f t * k t⁆ =
      (k t)⁻¹ * (deriv f t + ⁅c, f t⁆) * k t := by
  have h1 : HasDerivAt (fun s => (k s)⁻¹) (-((k t)⁻¹ * deriv k t * (k t)⁻¹)) t := by
    simpa using! (hasFDerivAt_inv' (𝕜 := ℝ) hk0).comp_hasDerivAt t hk.hasDerivAt
  have h2 (y : ℍ[ℝ]) : k t * ((k t)⁻¹ * y) = y := mul_inv_cancel_left₀ hk0 y
  have h3 := ((h1.fun_mul hf.hasDerivAt).fun_mul hk.hasDerivAt).deriv
  rw [h3, Ring.lie_def, Ring.lie_def]
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc, h2, neg_mul]
  abel

/-- The perturbation term `P` over the slices `W t` is carried along by gauge transformations. -/
def IsCovariantTerm (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form) : Prop :=
  ∀ t, ∀ k ∈ gaugeGroup (W t), ∀ B B' : Form, (∀ a, ∀ x ∈ W t, B' a x = gaugeTransform k B a x) →
    ∀ a, ∀ x ∈ W t, P t B' a x = star (k x) * P t B a x * k x

/-- Matrices act on the components of sections, so that they commute with conjugation. -/
theorem applyMatrix_conjPair (K : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (g : ℍ[ℝ] → ℍ[ℝ]) (u : Pair) :
    applyMatrix K (GaugeAnalysis.InstantonChain.conjPair g u) =
      GaugeAnalysis.InstantonChain.conjPair g (applyMatrix K u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [applyMatrix, GaugeAnalysis.InstantonChain.conjPair, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul]

section Cobordism

variable {W : ℝ → Set ℍ[ℝ]} {G J : Gram4} {P : ℝ → Form → Form} {A A' φ : PairPath}
  {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
  (hW1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1) (hG : ∀ μ ν, IsSmoothOver W fun t x => G t x μ ν)
  (hGd : ∀ t, ∀ x ∈ W t, 0 < (G t x).det) (hP : IsCovariantTerm W P) (hg : IsSmoothOver W g)
  (hg1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1)
  (hA : ∀ t, ∀ x ∈ W t, (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x +
    (g t x)⁻¹ * deriv (fun s => g s x) t ∧ ∀ a, (A' t).2 a x = gaugeTransform (g t) (A t).2 a x)

include hW hW1 hG hGd hP hg hg1 hA

/-- **Covariance of the linearised operators** over a cobordism. -/
theorem cobordismOperator_pathConj (hφ : ∀ μ, IsSmoothOver W (component φ μ)) :
    cobordismOperator W G P A' (pathConj g φ) = pathConj g (cobordismOperator W G P A φ) := by
  have h0 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) : g t x ≠ 0 :=
    norm_ne_zero_iff.1 ((hg1 t x hx).trans_ne one_ne_zero)
  have dg {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) := differentiableAt_time_frame (f := g) hW hW1 hg hx
  have dφ (μ : Fin 4) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :=
    differentiableAt_time_frame (f := component φ μ) hW hW1 (hφ μ) hx
  have dG (μ ν : Fin 4) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :=
    differentiableAt_time_frame (f := fun t x => G t x μ ν) hW hW1 (hG μ ν) hx
  -- the covariant derivatives of conjugates
  have c0 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) {f : ℝ → ℍ[ℝ]} (hf : DifferentiableAt ℝ f t) :
      deriv (fun s => (g s x)⁻¹ * f s * g s x) t + ⁅(A' t).1 x, (g t x)⁻¹ * f t * g t x⁆ =
        (g t x)⁻¹ * (deriv f t + ⁅(A t).1 x, f t⁆) * g t x := by
    rw [(hA t x hx).1]
    exact deriv_conj_add_lie _ (h0 hx) (dg hx).1 hf
  have c1 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) (k : Fin 3) {f : ℍ[ℝ] → ℍ[ℝ]} (hf : DifferentiableAt ℝ
      (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) 0) :
      covDeriv (A' t).2 (fun y => (g t y)⁻¹ * f y * g t y) k x =
        (g t x)⁻¹ * covDeriv (A t).2 f k x * g t x := by
    have h1 := deriv_conj_add_lie ((A t).2 k x) (by rw [frameCurve_zero]; exact h0 hx)
      ((dg hx).2 k) hf
    simp only [frameCurve_zero] at h1
    rw [covDeriv, (hA t x hx).2]
    exact h1
  have hr (μ : Fin 4) : raise G (pathConj g φ) μ =
      fun s y => (g s y)⁻¹ * raise G φ μ s y * g s y := by
    funext s y
    simp only [raise, pathConj, gaugeConj, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul]
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t
  · have r0 : DifferentiableAt ℝ (fun s => raise G φ 0 s x) t :=
      differentiableAt_raise (fun μ ν => (dG μ ν hx).1) (hGd t x hx) (dφ 0 hx).1
        (fun a => (dφ a.succ hx).1) 0
    have r1 (k : Fin 3) : DifferentiableAt ℝ (fun s : ℝ => raise G φ k.succ t
        (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k))) 0 :=
      differentiableAt_raise (fun μ ν => (dG μ ν hx).2 k)
        (by rw [frameCurve_zero]; exact hGd t x hx) ((dφ 0 hx).2 k)
          (fun a => (dφ a.succ hx).2 k) k.succ
    have e0 := c0 hx r0
    have e1 (k : Fin 3) := c1 hx k (r1 k)
    simp only [covDeriv] at e1
    simp only [cobordismOperator, restrict, Set.indicator_of_mem hx, divergence, hr, e0, e1,
      pathConj, gaugeConj]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  · simp [cobordismOperator, restrict, pathConj, gaugeConj, hx]
  · have e2 (l : Fin 3) : electric A' (pathConj g φ) t l x =
        (g t x)⁻¹ * electric A φ t l x * g t x := by
      have h1 := c0 hx (dφ l.succ hx).1
      have h2 := c1 hx l ((dφ 0 hx).2 l)
      rw [electric, electric, mul_sub, sub_mul]
      exact congrArg₂ (· - ·) h1 h2
    have e3 (l : Fin 3) : covCurl (A' t).2 (pathConj g φ t).2 l x =
        (g t x)⁻¹ * covCurl (A t).2 (φ t).2 l x * g t x := by
      have h1 := c1 hx (l + 1) ((dφ (l + 2).succ hx).2 (l + 1))
      have h2 := c1 hx (l + 2) ((dφ (l + 1).succ hx).2 (l + 2))
      rw [GaugeAnalysis.InstantonChain.covCurl_eq, GaugeAnalysis.InstantonChain.covCurl_eq]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) rfl
    have e4 : deriv (fun s : ℝ => P t ((A' t).2 + s • (pathConj g φ t).2) k x) 0 =
        (g t x)⁻¹ * deriv (fun s : ℝ => P t ((A t).2 + s • (φ t).2) k x) 0 * g t x := by
      have h1 : g t ∈ gaugeGroup (W t) :=
        ⟨hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx, hg1 t⟩
      have h2 (s : ℝ) := hP t _ h1 ((A t).2 + s • (φ t).2) ((A' t).2 + s • (pathConj g φ t).2)
        (fun a y hy => by
          simp only [Pi.add_apply, Pi.smul_apply, (hA t y hy).2 a, gaugeTransform, pathConj,
            gaugeConj, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
          abel) k x hx
      simp only [h2, GaugeAnalysis.InstantonChain.deriv_conj (hg1 t x hx),
        GaugeAnalysis.InstantonChain.inv_eq_star (hg1 t x hx)]
    change _ = (g t x)⁻¹ * (cobordismOperator W G P A φ t).2 k x * g t x
    simp only [cobordismOperator, restrict, Set.indicator_of_mem hx, selfDualPart, starElectric, e2,
      e3, e4]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  · simp [cobordismOperator, restrict, pathConj, gaugeConj, hx]

/-- **Covariance of the deformed operators** over a cobordism. -/
theorem deformedOperator_pathConj (hφ : ∀ μ, IsSmoothOver W (component φ μ))
    (hJ : ∀ μ, IsSmoothOver W (component (oneFormStructure J φ) μ)) (s : ℝ → ℝ) :
    deformedOperator W G P J A' s (pathConj g φ) =
      pathConj g (deformedOperator W G P J A s φ) := by
  have h1 : oneFormStructure J (pathConj g φ) = pathConj g (oneFormStructure J φ) :=
    funext fun t => applyMatrix_conjPair _ (g t) (φ t)
  have h2 (u : PairPath) : valueStructure G J (pathConj g u) = pathConj g (valueStructure G J u) :=
    funext fun t => applyMatrix_conjPair _ (g t) (u t)
  funext t
  simp only [deformedOperator, h1, h2,
    cobordismOperator_pathConj hW hW1 hG hGd hP hg hg1 hA hφ,
    cobordismOperator_pathConj hW hW1 hG hGd hP hg hg1 hA hJ]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [pathConj, gaugeConj, deformedOperator, mul_sub, sub_mul]

end Cobordism

section Cylinder

variable {U V : Set ℍ[ℝ]} {G : Gram} {h : ℝ → ℍ[ℝ] → ℍ[ℝ]} {P : ℝ → Form → Form} {A : PairPath}
  {β : Form} {w : Fin 3 → ℍ[ℝ] → ℝ} {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}

/-- The complex structures of a vector field and of an almost complex structure on sections. -/
private theorem oneFormStructure_eq (hJ : ∀ u : Pair,
      restrict V (applyMatrix (fun x => -(J x).transpose) u) = restrict V (complexStructure G w u))
    {φ : PairPath} (hφ : GaugeAnalysis.InstantonChain.IsSupportedOn V φ) :
    oneFormStructure (fun _ => J) φ = fun t => complexStructure G w (φ t) := by
  funext t
  have h0 : restrict V (φ t) = φ t := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ V <;> simp [restrict, hx, hφ t x]
  change applyMatrix (fun x => -(J x).transpose) (φ t) = _
  rw [← h0, EndFraming.applyMatrix_restrict, hJ]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;> simp [complexStructure, starTwo, restrict, hx]

/-- The transforms at one time. -/
theorem IsGaugePath.mem_gaugeGroup (hh : IsGaugePath (fun _ => V) h) (t : ℝ) : h t ∈ gaugeGroup V :=
  ⟨hh.contDiffOn.comp (by fun_prop : ContDiff ℝ ∞ fun y : ℍ[ℝ] => (t, y)).contDiffOn
    fun _ hy => hy, fun x _ => hh.norm_eq_one t x⟩

/-- The connection `A` over the cylinder is the transform of the constant path `β`. -/
def IsTransform (V : Set ℍ[ℝ]) (h : ℝ → ℍ[ℝ] → ℍ[ℝ]) (β : Form) (A : PairPath) : Prop :=
  ∀ t, ∀ x ∈ V, (A t).1 x = (h t x)⁻¹ * deriv (fun s => h s x) t ∧
    ∀ a, (A t).2 a x = gaugeTransform (h t) β a x

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)

/-- **The deformed operators** of a connection over the cylinder which is a transform of a constant
path correspond to those of the constant path. -/
theorem intertwines_deformedOperator (hh : IsGaugePath (fun _ => V) h)
    (hGs : ∀ a d, SmoothOn (fun y => G y a d) V) (hG : ∀ x ∈ V, (G x).PosDef)
    (hP : ∀ t B a, ∀ x ∈ V, P t B a x = 0) (hA : IsTransform V h β A)
    (hw : ∀ a, SmoothOn (w a) V)
    (hJ : ∀ u : Pair, restrict V (applyMatrix (fun x => -(J x).transpose) u) =
      restrict V (complexStructure G w u)) (hJ2 : ∀ x ∈ V, J x * J x = -1) (s : ℝ → ℝ) :
    (hh.move hU hV : Move (cylinderData V G)).Intertwines
      (transitionOperator V G (fun _ => 0) w (fun _ => β) s)
      (deformedOperator (fun _ => V) (fun _ x => productGram (G x)) P (fun _ => J) A s) := by
  intro φ hφ
  have hdet : ∀ x ∈ V, 0 < (G x).det := fun x hx => (hG x hx).det_pos
  have hV1 {x : ℍ[ℝ]} (hx : x ∈ V) : ‖x‖ = 1 := GaugeAnalysis.InstantonChain.norm_eq_one hV hx
  have hI : oneFormStructure (fun _ => J) φ ∈ (cylinderData V G).testSections := by
    rw [oneFormStructure_eq hJ (GaugeAnalysis.InstantonChain.isSupportedOn_of_mem_testPairs
      (testSections_cylinderData V G ▸ hφ))]
    rw [testSections_cylinderData] at hφ ⊢
    exact (hasPairAdjoint_complexStructure hU hV hGs hdet hw).mapsTo hφ
  have hs {u : PairPath} (hu : u ∈ (cylinderData V G).testSections) (μ : Fin 4) :
      IsSmoothOver (fun _ => V) (component u μ) := by
    have hne : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V} ⊆ {p | p.2 ≠ 0} := fun p hp h => by
      simpa [h] using hV1 hp
    exact μ.cases (hu.1.mono hne) fun a => (hu.2.1 a).mono hne
  have hv (B : Form) : variation V (fun _ => 0) B = 0 := variation_const hU hV 0 B
  have h1 := EndFraming.deformedOperator_eq (g := G) (isOpen_cone hU hV) (fun x hx => hV1 hx)
    (fun x hx => (hG x hx).1) (G := fun x => productGram (G x)) (fun _ _ => rfl) hG
    (f := fun _ => 0) (A := fun _ => β) hJ hJ2 (fun u _ r x hx a => by simp [hv]) s hφ
  have h2 : cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation V (fun _ => 0) B)) =
        cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) P := by
    funext B u t
    refine Prod.ext rfl (funext fun a => Set.indicator_congr fun x hx => ?_)
    simp [hv, hP _ _ _ x hx, starTwo]
  have h3 : deformedOperator (fun _ => V) (fun _ x => productGram (G x)) P (fun _ => J)
      (fun _ => (0, β)) s φ = transitionOperator V G (fun _ => 0) w (fun _ => β) s φ := by
    rw [← h1]
    funext t
    simp only [deformedOperator, h2]
  change deformedOperator _ _ _ _ _ _ (pathConj h φ) = pathConj h _
  rw [← h3]
  refine deformedOperator_pathConj (isOpen_cone hU hV) (fun _ _ => hV1) (fun μ ν => ?_)
    (fun _ x hx => ?_) (fun t k _ B B' _ a x hx => by simp [hP _ _ _ x hx]) hh.contDiffOn
      (fun t x _ => hh.norm_eq_one t x) (fun t x hx => ?_) (hs hφ) (hs hI) s
  · refine μ.cases (ν.cases contDiffOn_const fun _ => contDiffOn_const) fun k => ν.cases
      contDiffOn_const fun l => (hGs k l).comp contDiffOn_snd fun p hp => hp
  · rw [(EndFraming.inv_det_symbol_productGram (hdet x hx).ne'.isUnit).2.1]
    exact hdet x hx
  · simpa using hA t x hx

end Cylinder

end FurtherNotions.MovingGauge
