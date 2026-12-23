/-
Critical points of a link as constant solutions over families of metrics of the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.CylinderFamily
import Canon.Lemmas.InstantonFloer.EndOperator

/-!
# Constant solutions

Over the cylinder over a link with auxiliary data, which translations of pieces do not change, a
model connection that is a critical point is a solution at every parameter.

## Main result

* `SingularInstanton.AuxData.isSolution_constant`
-/

open SingularInstanton TranslationFamily
open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

/-- The zero section is an admitted unknown of the linearised operator. -/
theorem zero_mem_cobordismSections (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A : PairPath) : (0 : PairPath) ∈ cobordismSections W G P A := by
  have hs : IsSmoothSection W 0 := ⟨contDiffOn_const, fun _ => contDiffOn_const,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
  have h0 : cobordismOperator W G P A 0 = 0 := by
    have hr : ∀ μ t x, raise G 0 μ t x = 0 := fun μ t x => by simp [raise]
    have hd : ∀ t x, divergence G A 0 t x = 0 := fun t x => by
      simp [divergence, hr, frameDeriv, Ring.lie_def]
    have he : electric A 0 = 0 := by
      funext t k x
      simp [electric, covDeriv, frameDeriv, Ring.lie_def]
    have hc : ∀ B : Form, covCurl B 0 = 0 := fun B => by
      funext k x
      simp [covCurl, frameDeriv, Ring.lie_def]
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ W t <;>
      simp [cobordismOperator, restrict, hx, hd, he, hc, selfDualPart, starElectric]
  refine ⟨hs, ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩, ?_⟩
  rw [h0]
  exact ⟨hs, ⟨1, one_pos, 0, fun t x _ => by simp [selfDualNorm]⟩⟩

/-- The zero form is a smooth form of the orbifold. -/
theorem IsOrbifoldMetricAlong.isOrbifoldForm_zero {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    (hG : IsOrbifoldMetricAlong S G) (W : ℝ → Set ℍ[ℝ]) (A₀ : PairPath) :
    IsOrbifoldForm S W G A₀ 0 := fun t₀ x₀ hx => by
  obtain ⟨U, ζ, Q, hU, hζ, hQ⟩ := hG.2 t₀ x₀ hx
  exact ⟨U, ζ, 0, Fin.elim0, Fin.elim0, Fin.elim0, hU, hζ, ⟨Q, hQ⟩, fun i => i.elim0,
    fun i => i.elim0, fun t x w _ _ => ⟨fun i => i.elim0, fun c =>
      ⟨by simp [formValue], fun i => i.elim0⟩⟩⟩

namespace AuxData

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  (a : AuxData Γ M) {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)
  (hM : M ∈ criticalSet Γ.complement a.metric M a.perturbation)
include hM

/-- **Critical points are solutions** over the cylinder, at every parameter. -/
theorem isSolution_constant (τ : Fin N → ℝ) :
    IsSolution I hI (fun _ _ => Γ.complement) (fun _ _ x => productGram (a.metric x))
      (fun _ _ B => starTwo a.metric (variation Γ.complement a.perturbation B)) (fun _ _ => (0, M))
      a a τ M M fun _ => (0, M) := by
  have hG := a.isAdmissible.2.2.1
  obtain ⟨ζ, hζ, -⟩ := id hG
  have hlt : lower I hI τ < upper I hI τ := by
    obtain ⟨i, hi⟩ := id hI
    exact ((Finset.inf'_le τ hi).trans (Finset.le_sup' τ hi)).trans_lt (lt_add_one _)
  refine ⟨⟨_, _, isSingularCobordism_cylinder a a hlt hG.cylinder (fun _ _ => rfl) fun _ _ => rfl,
    ?_⟩, ?_, ?_, fun t k x hx => ?_⟩
  · simpa using hG.cylinder.isOrbifoldForm_zero (fun _ => Γ.complement) fun _ => (0, M)
  · have h1 := (a.isAdmissible.2.2.2.2.2.1.cylinder hζ).1
    rwa [show sliceComplement Γ.linkCylinder Γ.arcCylinder = fun _ => Γ.complement from
      funext fun t => Γ.sliceComplement_cylinder t] at h1
  · have e : (fun t => restrict Γ.complement ((0, M) -
        TranslationFamily.reference I hI (fun _ _ => (0, M)) τ M M M M t)) = (0 : PairPath) := by
      funext t
      simp only [TranslationFamily.reference, sub_self, smul_zero, add_zero, Prod.mk_zero_zero]
      refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;> simp [restrict]
    exact e ▸ zero_mem_cobordismSections _ _ _ _
  · have hp := GaugeAnalysis.InstantonChain.posDef_metric a hx
    have h1 : starTwo a.metric (curvatureForm M) k x +
        starTwo a.metric (variation Γ.complement a.perturbation M) k x = 0 := by
      simp only [starTwo, ← smul_add, ← Finset.sum_add_distrib]
      simp [hM.2 _ x hx]
    rw [TranslationFamily.equation, selfDualPart,
      EndFraming.starElectric_productGram_apply hp.1 hp.det_pos]
    simpa [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def] using h1

end AuxData

end SingularInstanton
