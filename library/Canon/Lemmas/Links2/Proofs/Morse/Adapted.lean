/-
Adapted Morse functions on bordisms: the version of the proofs and the official one.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.Morse.HessianIndex
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# Adapted Morse functions on bordisms

An adapted Morse function on a bordism has its values in `[0, 1]`, is `0` exactly on the incoming
end and `1` exactly on the outgoing one, and has non-degenerate critical points in the interior,
with distinct values.  The proofs state this with the finiteness of the critical points, which
follows, and on charts over `ℝᵐ × [0, ∞)`; the official notion is the same.

## Main results

* `Published2.Links.Morse.isNondegenerateCriticalPoint_iff`: non-degenerate critical points.
* `Published2.Links.Morse.isAdaptedMorseFunction_iff`: adapted Morse functions, in every dimension.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.Morse

section Critical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {f : M → ℝ} {x : M}

/-- The non-degenerate critical points of a twice continuously differentiable function are the same
in the proofs and officially. -/
theorem isNondegenerateCriticalPoint_iff (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    Canon.IsNondegenerateCriticalPoint I f x ↔ Manifold.IsNondegenerateCriticalPointB I f x := by
  constructor
  · rintro ⟨hx, -, hc, hn⟩
    refine ⟨hx, hc, fun u hu => ?_⟩
    by_contra h
    refine hu (hn u fun v => ?_)
    rw [← chartHessianB_eq_chartHessian f hx]
    exact not_not.1 fun h' => h ⟨v, h'⟩
  · rintro ⟨hx, hc, hn⟩
    refine ⟨hx, hf, hc, fun u hu => by_contra fun h => ?_⟩
    obtain ⟨v, hv⟩ := hn u h
    rw [chartHessianB_eq_chartHessian f hx] at hv
    exact hv (hu v)

end Critical

open Bordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- The zero section of a collar. -/
private theorem image_zero {A B : Type*} (c : A × EuclideanHalfSpace 1 → B) :
    c '' {p | p.2 = 0} = range fun x => c (x, 0) := by
  ext w
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    exact ⟨x, by rw [show t = 0 from ht]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 0), rfl, rfl⟩

/-- The points of the incoming end of the official bordism. -/
private theorem image_inBoundary (W : Canon.Bordism X Y) :
    officialPoint W '' W.inBoundary = (official W).inCollar '' {p | p.1.1 0 = 0} := by
  rw [show (official W).inCollar = officialPoint W ∘ W.inCollar ∘ Prod.swap from rfl, image_comp,
    image_comp, ← Unoriented.BordismB.image_swap_zero X.carrier, ← image_comp Prod.swap,
    Prod.swap_swap_eq, image_id, image_zero]
  rfl

/-- The points of the outgoing end of the official bordism. -/
private theorem image_outBoundary (W : Canon.Bordism X Y) :
    officialPoint W '' W.outBoundary = (official W).outCollar '' {p | p.1.1 0 = 0} := by
  rw [show (official W).outCollar = officialPoint W ∘ W.outCollar ∘ Prod.swap from rfl, image_comp,
    image_comp, ← Unoriented.BordismB.image_swap_zero Y.carrier, ← image_comp Prod.swap,
    Prod.swap_swap_eq, image_id, image_zero]
  rfl

/-- **Adapted Morse functions.**  In every dimension, a function on a bordism is an adapted Morse
function in the sense of the proofs exactly when it is an official one. -/
theorem isAdaptedMorseFunction_iff (W : Canon.Bordism X Y) (f : W.carrier → ℝ) :
    Canon.IsAdaptedMorseFunction (Canon.collarModel m) f W.inBoundary W.outBoundary ↔
      ∃ g : BordismB.AdaptedMorseFunction (official W), g.toFun ∘ officialPoint W = f := by
  let φ := officialDiffeomorph W
  constructor
  · intro h
    have hs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (f ∘ φ.symm) := h.isMorse.1.comp φ.symm.contMDiff
    have hc : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ φ.symm) x ↔
        Canon.IsCriticalPoint (Canon.collarModel m) f (φ.symm x) := fun x =>
      Canon.isCriticalPoint_comp_diffeomorph_iff φ.symm
    have hn : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (f ∘ φ.symm) x →
        Canon.IsNondegenerateCriticalPoint (𝓡∂ (m + 1)) (f ∘ φ.symm) x := fun x hx =>
      (h.isMorse.2 _ ((hc x).1 hx)).comp_diffeomorph φ.symm
    refine ⟨{
      toFun := f ∘ φ.symm
      contMDiff_toFun := hs
      preimage_zero := ?_
      preimage_one := ?_
      mem_Icc := fun x => h.mem_Icc _
      nondegenerate := fun x hx => (isNondegenerateCriticalPoint_iff
        (hs.contMDiffAt.of_le (by norm_cast))).1 (hn x hx)
      isInteriorPoint := fun x hx => (hn x hx).1
      injOn := fun x hx y hy hxy => φ.symm.injective
        (h.injOn_criticalPoints ((hc x).1 hx) ((hc y).1 hy) hxy) }, ?_⟩
    · rw [← image_inBoundary, ← h.preimage_zero]
      exact ((officialPoint W).image_eq_preimage_symm (f ⁻¹' {0})).symm
    · rw [← image_outBoundary, ← h.preimage_one]
      exact ((officialPoint W).image_eq_preimage_symm (f ⁻¹' {1})).symm
    · exact funext fun w => congrArg f (φ.symm_apply_apply w)
  · rintro ⟨g, rfl⟩
    have hs : ContMDiff (Canon.collarModel m) 𝓘(ℝ, ℝ) ∞ (g.toFun ∘ φ) :=
      g.contMDiff_toFun.comp φ.contMDiff
    have hc : ∀ x, Canon.IsCriticalPoint (Canon.collarModel m) (g.toFun ∘ φ) x ↔
        Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g.toFun (φ x) := fun x =>
      Canon.isCriticalPoint_comp_diffeomorph_iff φ
    have hM : Canon.IsMorseFunction (Canon.collarModel m) (g.toFun ∘ φ) :=
      ⟨hs, fun x hx => ((isNondegenerateCriticalPoint_iff
        (g.contMDiff_toFun.contMDiffAt.of_le (by norm_cast))).2
          (g.nondegenerate _ ((hc x).1 hx))).comp_diffeomorph φ⟩
    have h0 : (g.toFun ∘ φ) ⁻¹' {0} = W.inBoundary := by
      rw [preimage_comp, g.preimage_zero, ← image_inBoundary]
      exact preimage_image_eq _ (officialPoint W).injective
    have h1 : (g.toFun ∘ φ) ⁻¹' {1} = W.outBoundary := by
      rw [preimage_comp, g.preimage_one, ← image_outBoundary]
      exact preimage_image_eq _ (officialPoint W).injective
    have hb : (Canon.collarModel m).boundary W.carrier = W.inBoundary ∪ W.outBoundary := by
      refine W.boundary_eq.trans (congrArg₂ (· ∪ ·) ?_ ?_)
      · exact image_zero _
      · exact image_zero _
    refine ⟨hM, fun x => g.mem_Icc _, h0, h1, hb, hM.finite_setOf_isCriticalPoint,
      fun x hx y hy hxy => φ.injective (g.injOn ((hc x).1 hx) ((hc y).1 hy) hxy), fun {x} hx => ?_⟩
    have hx' : x ∉ W.inBoundary ∪ W.outBoundary := by
      rw [← hb, ← ModelWithCorners.compl_interior]
      exact fun h => h (hM.2 x hx).1
    rw [← h0, ← h1] at hx'
    exact ⟨(g.mem_Icc _).1.lt_of_ne fun h => hx' (Or.inl h.symm),
      (g.mem_Icc _).2.lt_of_ne fun h => hx' (Or.inr h)⟩

end Published2.Links.Morse
