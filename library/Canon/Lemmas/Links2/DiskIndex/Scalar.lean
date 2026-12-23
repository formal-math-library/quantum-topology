/-
The index of a holomorphic disk in the plane whose linearised equation has a scalar form.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ScalarOperator
import Canon.Lemmas.Links2.DiskIndex.Diagonal
import Canon.Published2.CauchyRiemannType

/-!
# Disks in surfaces

In a suitable frame the linearised equation of a disk in a surface is `∂ξ/∂s + i ∂ξ/∂t + i a(t) ξ`,
with real boundary values. When the function `a` has limits outside `π ℤ` at both ends the equation
is Fredholm, and its index counts the multiples of `π` that `a` crosses.

## Main results

* `Published2.DiskIndex.isRealCauchyRiemann_of_isScalarRep`: the operator.
* `Published2.DiskIndex.exists_operator_of_isScalarRep`: its index.
-/

open scoped ContDiff ENNReal Manifold Topology

open FloerAnalysis HeegaardFloer MeasureTheory Set Filter

namespace Published2.DiskIndex

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  {r : StripRep 1 X}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x} {a : ℝ → ℝ}

/-- In a frame in which the linearised equation is `∂ξ/∂s + i ∂ξ/∂t + i a(t) ξ` its operator is the
diagonal one. -/
theorem isRealCauchyRiemann_of_isScalarRep (h : Orientation.IsScalarRep r J a)
    {F₀ F₁ : ℝ → Submodule ℝ (Fin 1 → ℂ)} {D : stripBoundarySpace F₀ F₁ p →L[ℝ]
      Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))}
    (hD : IsCauchyRiemannOperator (CR.diagTerm fun _ => a) D) :
    CauchyRiemannType.IsRealCauchyRiemann
      (fun q => (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))) r.potential D := by
  have hJ : ∀ q ∈ strip, ∀ v : Fin 1 → ℂ,
      (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q)) v = Complex.I • v := h.structure_eq
  refine ⟨fun ξ hξ => hξ.1, fun q hq v => ?_, fun ξ => ?_⟩
  · rw [hJ q hq, hJ q hq, smul_smul, Complex.I_mul_I, neg_one_smul]
  · filter_upwards [hD ξ, CR.ae_mem_strip] with q h₁ hq
    rw [h₁, hJ q hq, h.potential_eq q hq]
    congr 1
    funext k
    simp [mul_comm]

/-- In a frame in which the linearised equation is `∂ξ/∂s + i ∂ξ/∂t + i a(t) ξ`, it is Fredholm with
the index that counts the multiples of `π` between the limits of `a`. -/
theorem exists_operator_of_isScalarRep (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : Orientation.IsScalarRep r J a) (ha : Continuous a) {α β : ℝ}
    (hα : Tendsto a atBot (𝓝 α)) (hβ : Tendsto a atTop (𝓝 β))
    (hα' : ∀ n : ℤ, α ≠ n * Real.pi) (hβ' : ∀ n : ℤ, β ≠ n * Real.pi) :
    ∃ D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors 1))
        (fun _ => Submodule.span ℝ (realVectors 1)) p →L[ℝ]
          Lp (Fin 1 → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      CauchyRiemannType.IsRealCauchyRiemann
          (fun q => (r.coframe q).comp ((J q.1 (r.map q)).comp (r.frame q))) r.potential D ∧
        D.IsFredholm ∧ D.toLinearMap.index = ⌊β / Real.pi⌋ - ⌊α / Real.pi⌋ := by
  obtain ⟨D, hD, hF, hi⟩ := isFredholm_index_diagTerm (d := 1) hp hp' (κ := fun _ => a)
    (a := fun _ => α) (b := fun _ => β) (fun _ => ha) (fun _ => hα) (fun _ => hβ) (fun _ => hα')
    (fun _ => hβ')
  exact ⟨D, isRealCauchyRiemann_of_isScalarRep h hD, hF, by simpa using hi⟩

end Published2.DiskIndex
