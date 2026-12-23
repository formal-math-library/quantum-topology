/-
The change between two chart families at two different points of the strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationTransition

/-!
# Changes of chart families between two points

For two chart families `Φ` and `Φ'` the change `((p, q), v) ↦ Ψ' (p, Φ (q, v))` reads a value over
`q` in the family over `p`.  It is smooth, and its derivative along the fibre is the quotient of
the fibre derivatives of the two families, so it is invertible.

## Main results

* `FloerTheory.RectangleSigns.contDiffOn_pairChange`: smoothness.
* `FloerTheory.RectangleSigns.fibreDeriv_pairChange`: the fibre derivative.
* `FloerTheory.RectangleSigns.isInvertible_pairChange`: invertibility.
-/

open Set Filter Metric ContinuousLinearMap FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}

/-- The derivative of a curve of values over one point. -/
theorem mfderiv_fibre_comp (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hV : IsOpen V) {p : ℝ × ℝ} {g : (Fin d → ℂ) → Fin d → ℂ}
    {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {w : Fin d → ℂ} (hm : (p, g w) ∈ V)
    (hg : HasFDerivAt g L w) (e : Fin d → ℂ) :
    GLUB.flatDeriv (fun w => Φ (p, g w)) w e = GLUB.fibreDeriv Φ (p, g w) (L e) := by
  have hg' := (hasFDerivAt_prodMk_right p (g w)).comp w hg
  have h := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) w ((hΦ.contMDiffAt (hV.mem_nhds hm)).mdifferentiableAt (by simp))
    hg'.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg'.fderiv] at h
  exact ContinuousLinearMap.ext_iff.1 h e

variable (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
include hf hf'

/-- **The change between two points is smooth**, with its derivative along the fibre. -/
theorem contDiffOn_pairChange :
    IsOpen (turnDomain Φ V W') ∧ ContDiffOn ℝ ∞ (turnTransition Φ Ψ') (turnDomain Φ V W') ∧
      ContDiffOn ℝ ∞ (turnField Φ Ψ') (turnDomain Φ V W') := by
  have hπ : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have hΦ : ContMDiffOn 𝓘(ℝ, ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => Φ (q.1.2, q.2))
      ((fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ) => (q.1.2, q.2)) ⁻¹' V) :=
    hf.contMDiffOn.comp hπ.contMDiff.contMDiffOn fun _ hq => hq
  have hO : IsOpen (turnDomain Φ V W') :=
    ((continuous_fst.fst).continuousOn.prodMk hΦ.continuousOn).isOpen_inter_preimage
      (hf.isOpen_source.preimage hπ.continuous) hf'.isOpen_target
  have hτ : ContDiffOn ℝ ∞ (turnTransition Φ Ψ') (turnDomain Φ V W') :=
    contMDiffOn_iff_contDiffOn.1 <| hf'.contMDiffOn_inverse.comp
      (contDiff_fst.fst.contMDiff.contMDiffOn.prodMk (hΦ.mono inter_subset_left)) fun _ hq => hq.2
  exact ⟨hO, hτ, (hτ.fderiv_of_isOpen hO le_rfl).clm_comp contDiffOn_const⟩

/-- The change at a fixed pair of points has the derivative along the fibre as derivative. -/
theorem hasFDerivAt_pairChange {q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)}
    (hq : q ∈ turnDomain Φ V W') :
    HasFDerivAt (fun w => turnTransition Φ Ψ' (q.1, w)) (turnField Φ Ψ' q) q.2 := by
  have h := (contDiffOn_pairChange hf hf').2.1.contDiffAt
    ((contDiffOn_pairChange hf hf').1.mem_nhds hq)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp (g := turnTransition Φ Ψ') q.2
    (hasFDerivAt_prodMk_right q.1 q.2)

/-- **The derivative along the fibre of the change is the quotient of those of the families.** -/
theorem fibreDeriv_pairChange {q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)}
    (hq : q ∈ turnDomain Φ V W') :
    GLUB.fibreDeriv Φ (q.1.2, q.2) =
      (GLUB.fibreDeriv Φ' (q.1.1, turnTransition Φ Ψ' q)).comp (turnField Φ Ψ' q) := by
  obtain ⟨⟨a, b⟩, w⟩ := q
  have hev : (fun z => Φ (b, z)) =ᶠ[𝓝 w]
      fun z => Φ' (a, turnTransition Φ Ψ' ((a, b), z)) := by
    filter_upwards [((contDiffOn_pairChange hf hf').1.preimage
      (Continuous.prodMk continuous_const continuous_id)).mem_nhds (x := w) hq]
      with z hz using (hf'.right_inv _ hz.2).2.symm
  refine ContinuousLinearMap.ext fun e => ?_
  have h₁ := mfderiv_fibre_comp hf.contMDiffOn hf.isOpen_source (p := b) (g := fun z => z) hq.1
    (hasFDerivAt_id w) e
  have h₂ := mfderiv_fibre_comp hf'.contMDiffOn hf'.isOpen_source (p := a)
    (g := fun z => turnTransition Φ Ψ' ((a, b), z)) (hf'.right_inv _ hq.2).1
    (hasFDerivAt_pairChange hf hf' hq) e
  exact h₁.symm.trans (((congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L e)
    (show GLUB.flatDeriv (fun z => Φ (b, z)) w = _ from hev.mfderiv_eq))).trans h₂)

/-- **The derivative along the fibre of the change is invertible.** -/
theorem isInvertible_pairChange {q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin d → ℂ)}
    (hq : q ∈ turnDomain Φ V W') : (turnField Φ Ψ' q).IsInvertible := by
  obtain ⟨A, hA⟩ := hf'.isInvertible (q.1.1, turnTransition Φ Ψ' q) (hf'.right_inv _ hq.2).1
  obtain ⟨B, hB⟩ := hf.isInvertible _ hq.1
  refine ⟨B.trans A.symm, ContinuousLinearMap.ext fun e => A.injective ?_⟩
  have h := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L e)
    (fibreDeriv_pairChange hf hf' hq)
  rw [← hA, ← hB] at h
  simpa using h

end FloerTheory.RectangleSigns

end
