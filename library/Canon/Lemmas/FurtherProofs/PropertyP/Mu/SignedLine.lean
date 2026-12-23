/-
Functions which are defined up to sign on the product of the line with a manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedTransform

/-!
# Signed fields on the line

A signed field on the slices of the product of the line with a manifold is one on the product, which
does not depend on the time.  It carries constant connections to constant connections.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isSignedField_slice`
* `FurtherProofs.PropertyP.IsProductPart.isConstantAt_signedTransform`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {w : N → ℍ[ℝ]} {X : Fin 4 → M → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]} {t : ℝ}

/-- The projection of the product to the slices is smooth. -/
theorem IsProductPart.contMDiff_slice (h : IsProductPart G f e univ τ R j) :
    ContMDiff I J ∞ fun z => (j.symm z).2 := by
  have h1 := h.contMDiffOn_symm
  rw [h.target_eq, show {x | τ x ∈ univ} = univ from eq_univ_of_forall fun _ => trivial,
    contMDiffOn_univ] at h1
  exact contMDiff_snd.comp h1

/-- **Signed fields of the slices** are signed fields of the product. -/
theorem IsProductPart.isSignedField_slice (h : IsProductPart G f e univ τ R j)
    (hw : IsSignedField J q univ w) : IsSignedField I q univ fun z => w (j.symm z).2 := by
  refine hw.comp h.contMDiff_slice (fun g z => ?_) (mapsTo_univ _ _)
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ z))
  have h1 : ∀ y, j.symm (j (τ z, y)) = (τ z, y) := fun y => j.left_inv (h.mem_source (mem_univ _))
  rw [← hy, ← h.smul g _ y (mem_univ _), h1, h1]

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N]

/-- **Constant connections** are carried to constant connections. -/
theorem IsProductPart.isConstantAt_signedTransform (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (hw : IsSignedField J q univ w)
    (hX : IsConstantAt R j X x t) :
    IsConstantAt R j (signedTransform e (fun z => w (j.symm z).2) X) (signedTransform f w x) t :=
  fun y => by
    obtain ⟨u, hu, hu1, hwu, hA⟩ := hw.exists_eventuallyEq (e := f) y
    have h0 : ∀ y, u y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hu1])
    have h1 : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h.mem_source (mem_univ _))
    have hU := hu.comp h.contMDiff_slice
    have h2 : Tendsto (fun z => (j.symm z).2) (𝓝 (j (t, y))) (𝓝 y) := by
      simpa only [ContinuousAt, h1] using h.contMDiff_slice.continuous.continuousAt (x := j (t, y))
    have h3 : ∀ k, productForm R j (signedTransform e (fun z => w (j.symm z).2) X) k (t, y) =
        gaugeTransform (cylinderFrame f) (fun p => u p.2) (productForm R j X) k (t, y) := by
      intro k
      have h3 := h.gaugeTransform_productForm (p := (t, y)) hf (mem_univ _)
        (hU.mdifferentiable (by simp) _) X k
      simp only [Function.comp_def, h1] at h3
      rw [h3, productForm, productForm]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (PropertyP.signedTransform_eq
        hU.continuous.continuousAt (h0 _) (h2.eventually hwu) X i)
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × N => u p.2) (t, y) :=
      (hu.comp contMDiff_snd).mdifferentiable (by simp) _
    refine ⟨?_, fun i => ?_⟩
    · rw [h3, gaugeTransform, (hX y).1, frameDeriv_cylinderFrame_zero hd]
      simp
    · rw [h3, gaugeTransform, (hX y).2, frameDeriv_cylinderFrame_succ hd, (hA x i).eq_of_nhds]
      rfl

end FurtherProofs.PropertyP
