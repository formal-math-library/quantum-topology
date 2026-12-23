/-
The operators that orient the critical points of the unperturbed Chern-Simons functional are
closable on the weighted spaces over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Covariance
import Canon.Lemmas.InstantonFloer.PathOperator
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints

/-!
# The operators `d/dt + K^s_B` have adjoints

On an open part of the sphere with a smooth metric the extended Hessian of a smooth connection and
the complex structure of a smooth vector field have adjoints on the smooth sections with compact
support, and so have the operators `d/dt + K^s_B` of a path of connections that is constant.

## Main results

* `SingularInstanton.hasPairAdjoint_extendedHessian`: the adjoint of the extended Hessian.
* `SingularInstanton.hasPairAdjoint_transitionOperator`: the adjoint of the operators
  `d/dt + K^s_B`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton

/-- The operator `d/dt + K^{s(t)}_{B(t)}` carries the zero section to zero. -/
theorem transitionOperator_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (B : ℝ → Form) (s : ℝ → ℝ) : transitionOperator V G f v B s 0 = 0 := by
  funext t
  have h : timeDeriv (0 : PairPath) t = 0 :=
    Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => by
      simp [timeDeriv])
  rw [transitionOperator, Pi.zero_apply, h, complexStructure_zero, perturbedHessian_zero,
    complexStructure_zero, smul_zero, smul_zero, sub_zero, add_zero]
  exact Prod.ext (by simp [restrict]) (funext fun a => by simp [restrict])

variable {U V : Set ℍ[ℝ]} {G : Gram}

/-- A smooth function on an open part of the sphere, extended along rays to the cylinder. -/
theorem SmoothOn.contDiffAt_cylinder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F} (hf : SmoothOn f V) (p : ℝ × ℍ[ℝ])
    (hp : ‖p.2‖⁻¹ • p.2 ∈ V) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) p := by
  subst hV
  have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp
  have hn : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1} ∈ 𝓝 p.2 := by
    filter_upwards [(contDiffAt_inv_norm_smul hp0).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp.1), isOpen_ne.mem_nhds hp0] with y hy hy0
    exact ⟨hy, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0)⟩
  exact ((hf p.2 hp).contDiffAt hn).comp p contDiffAt_snd

variable (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (hG : ∀ a d, SmoothOn (fun y => G y a d) V)
  (hdet : ∀ x ∈ V, 0 < (G x).det)
include hG hdet

/-- The root of the determinant, its inverse and the inverse matrix of a smooth metric. -/
theorem smoothOn_sqrt_det : SmoothOn (fun x => Real.sqrt (G x).det) V ∧
    SmoothOn (fun x => (Real.sqrt (G x).det)⁻¹) V ∧ ∀ i j, SmoothOn (fun x => (G x)⁻¹ i j) V := by
  have hd : ∀ y, ‖y‖⁻¹ • y ∈ V → ContDiffWithinAt ℝ ∞ (fun z => (G (‖z‖⁻¹ • z)).det)
      {z | ‖z‖⁻¹ • z ∈ V} y := fun y hy =>
    GaugeAnalysis.InstantonChain.contDiffWithinAt_det fun i j => hG i j y hy
  refine ⟨fun y hy => (hd y hy).sqrt (hdet _ hy).ne', fun y hy =>
    ((hd y hy).sqrt (hdet _ hy).ne').inv (Real.sqrt_ne_zero'.2 (hdet _ hy)), fun i j y hy => ?_⟩
  show ContDiffWithinAt ℝ ∞ (fun z => (G (‖z‖⁻¹ • z))⁻¹ i j) _ y
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((hd y hy).inv (hdet _ hy).ne').mul
    (GaugeAnalysis.InstantonChain.contDiffWithinAt_det fun k l => ?_)
  by_cases hk : k = j
  · simp only [hk, Matrix.updateRow_self]
    exact contDiffWithinAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hG k l y hy

include hU hV

/-- The extended Hessian of a smooth connection has an adjoint. -/
theorem hasPairAdjoint_extendedHessian {B : Form} (hB : ∀ a, SmoothOn (B a) V) :
    HasPairAdjoint V fun φ t => extendedHessian G B (φ t) := by
  obtain ⟨h1, h2, h3⟩ := smoothOn_sqrt_det hG hdet
  have hs : ∀ {f : ℍ[ℝ] → ℝ}, SmoothOn f V → ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ V →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) p := fun hf =>
    hf.contDiffAt_cylinder hU hV
  have hb := fun a => (hB a).contDiffAt_cylinder hU hV
  have hstar : ∀ a, HasAdjoint V fun φ t => starOne G (φ t).2 a := fun a =>
    (HasAdjoint.sum fun d => (HasAdjoint.snd d).smul (c := fun _ x => (G x)⁻¹ a d)
      (hs (h3 a d))).smul (c := fun _ x => Real.sqrt (G x).det) (hs h1)
  have hcurl : ∀ d, HasAdjoint V fun φ t => covCurl B (φ t).2 d := fun d =>
    (((((HasAdjoint.snd (d + 2)).frameDeriv (d + 1)).sub
      ((HasAdjoint.snd (d + 1)).frameDeriv (d + 2))).sub
        ((HasAdjoint.snd d).smul (c := fun _ _ => 2) fun _ _ => contDiffAt_const)).add
          ((HasAdjoint.snd (d + 2)).lie (hb (d + 1)))).sub
            ((HasAdjoint.snd (d + 1)).lie (hb (d + 2)))
  refine ⟨?_, fun a => ?_⟩
  · exact (HasAdjoint.sum fun a => ((hstar a).frameDeriv a).add ((hstar a).lie (hb a))).smul
      (c := fun _ x => (Real.sqrt (G x).det)⁻¹) (hs h2)
  · exact ((HasAdjoint.sum fun d => (hcurl d).smul (c := fun _ x => G x a d) (hs (hG a d))).smul
      (c := fun _ x => (Real.sqrt (G x).det)⁻¹) (hs h2)).sub
        ((HasAdjoint.fst.frameDeriv a).add (HasAdjoint.fst.lie (hb a)))

/-- The complex structure of a smooth vector field has an adjoint. -/
theorem hasPairAdjoint_complexStructure {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V) :
    HasPairAdjoint V fun φ t => complexStructure G v (φ t) := by
  obtain ⟨-, h2, -⟩ := smoothOn_sqrt_det hG hdet
  have hs : ∀ {f : ℍ[ℝ] → ℝ}, SmoothOn f V → ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ V →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) p := fun hf =>
    hf.contDiffAt_cylinder hU hV
  have hflat : ∀ c, SmoothOn (fun x => ∑ d, G x c d * v d x) V := fun c =>
    ContDiffOn.sum fun d _ => ContDiffOn.mul (hG c d) (hv d)
  refine ⟨?_, fun a => ?_⟩
  · exact ((HasAdjoint.sum fun a => (HasAdjoint.snd a).smul (c := fun _ x => v a x)
      (hs (hv a))).smul (c := fun _ _ => -1) fun _ _ => contDiffAt_const).congr fun φ _ =>
        funext fun t => funext fun x => (neg_one_smul ℝ _).symm
  · exact (HasAdjoint.fst.smul (c := fun _ x => ∑ d, G x a d * v d x) (hs (hflat a))).add
      ((HasAdjoint.sum fun c => (((HasAdjoint.snd (c + 2)).smul
        (c := fun _ x => ∑ d, G x (c + 1) d * v d x) (hs (hflat (c + 1)))).sub
          ((HasAdjoint.snd (c + 1)).smul (c := fun _ x => ∑ d, G x (c + 2) d * v d x)
            (hs (hflat (c + 2))))).smul (c := fun _ x => G x a c) (hs (hG a c))).smul
              (c := fun _ x => (Real.sqrt (G x).det)⁻¹) (hs h2))

/-- Without perturbation the operator `d/dt + K^s_B` of a smooth connection has an adjoint. -/
theorem hasPairAdjoint_transitionOperator {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V)
    {B : Form} (hB : ∀ a, SmoothOn (B a) V) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    HasPairAdjoint V (transitionOperator V G (fun _ => 0) v (fun _ => B) s) := by
  have hK := hasPairAdjoint_extendedHessian hU hV hG hdet hB
  have hI := hasPairAdjoint_complexStructure hU hV hG hdet hv
  have hd : HasPairAdjoint V timeDeriv := ⟨HasAdjoint.fst.deriv, fun a => (HasAdjoint.snd a).deriv⟩
  have h := hd.add ((hK.smul (c := fun t => 1 - s t / 2) (contDiff_const.sub (hs.div_const 2))).add
    ((hI.comp (hK.comp hI)).smul (c := fun t => -(s t / 2)) (hs.div_const 2).neg))
  refine h.congr fun φ hφ => ?_
  obtain ⟨h1, h2⟩ := h.mapsTo hφ
  have e : ∀ t, timeDeriv φ t + ((1 - s t / 2) • perturbedHessian V G (fun _ => 0) B (φ t) -
      (s t / 2) • complexStructure G v (perturbedHessian V G (fun _ => 0) B
        (complexStructure G v (φ t)))) = timeDeriv φ t + ((1 - s t / 2) • extendedHessian G B (φ t) +
      -(s t / 2) • complexStructure G v (extendedHessian G B (complexStructure G v (φ t)))) := by
    intro t
    simp only [GaugeAnalysis.InstantonChain.perturbedHessian_zero_perturbation hU hV, neg_smul,
      sub_eq_add_neg]
  have hr : ∀ {ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]}, ψ ∈ testFunctions V → ∀ t, V.indicator (ψ t) = ψ t := by
    rintro ψ ⟨-, -, K, -, hKV, h0⟩ t
    exact Set.indicator_eq_self.2 fun x hx => by_contra fun hxV =>
      hx (h0 t x fun hK => hxV (hKV _ hK))
  funext t
  refine (congrArg (restrict V) (e t)).trans (Prod.ext (hr h1 t) (funext fun a => hr (h2 a) t))

end SingularInstanton
