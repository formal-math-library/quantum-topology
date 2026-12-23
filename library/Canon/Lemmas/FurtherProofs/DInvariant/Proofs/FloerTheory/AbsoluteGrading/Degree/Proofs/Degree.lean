import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Value

/-!
# The degree of a generator

A frame of a pointed diagram is an orientation preserving diffeomorphism from the model that
carries the standard system to the lower circles and the basepoint to the basepoint, with a
diffeomorphism of the model in general position that gives the upper circles after it.  The degree
of a generator is the value of its preimage.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsFrame`: frames of a diagram.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasDegree`: the values of a generator in the
  frames.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.modelDegree`: one of them.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasDegree.map`: frames, and with them
  values, are carried by pointed diffeomorphisms. -/

open Set Function Bruschlinsky HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A model of every positive genus. -/
@[reducible] def GradingModels : Type 1 := ∀ n : ℕ, 0 < n → GradingModel n

/-- The diffeomorphism `e` with `s` is a frame of the diagram. -/
structure IsFrame (E : PointedDiagram) (M : GradingModel E.d)
    (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
    (s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) : Prop where
  /-- It preserves the orientation. -/
  preserves : IsOrientationPreservingOn e univ
  /-- The position of `s`. -/
  general : M.IsGeneral s
  /-- The basepoint. -/
  base_eq : range E.w = {e M.base}
  /-- The lower circles. -/
  lower_eq : range (fun i => range (e ∘ M.circle i)) = range (range ∘ E.lower)
  /-- The upper circles. -/
  upper_eq : range (fun i => range (e ∘ M.movedCircle s i)) = range (range ∘ E.upper)

/-- `q` is a value of the generator in some frame. -/
def HasDegree (Ms : GradingModels) (E : PointedDiagram) (x : E.Generator) (q : ℚ) : Prop :=
  ∃ (e : (Ms E.d E.d_pos).Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
    (s : (Ms E.d E.d_pos).Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (Ms E.d E.d_pos).Surface)
    (p : Fin E.d → (Ms E.d E.d_pos).Surface),
    IsFrame E (Ms E.d E.d_pos) e s ∧ SymmetricProductSpace.mk (e ∘ p) = x.1 ∧
      (Ms E.d E.d_pos).HasValue s (SymmetricProductSpace.mk p) q

open Classical in
/-- The degree of a generator: a value of it in a frame, zero if it has none. -/
def modelDegree (Ms : GradingModels) : PointedDegree := fun E x =>
  if h : ∃ q, HasDegree Ms E x q then h.choose else 0

/-- Where the values are unique the degree is that value. -/
theorem modelDegree_eq {Ms : GradingModels} {E : PointedDiagram} {x : E.Generator} {q : ℚ}
    (h : HasDegree Ms E x q) (hu : ∀ q', HasDegree Ms E x q' → q' = q) :
    modelDegree Ms E x = q := by
  have he : ∃ q, HasDegree Ms E x q := ⟨q, h⟩
  rw [modelDegree, dif_pos he]
  exact hu _ he.choose_spec

/-- **Values are carried by pointed diffeomorphisms.** -/
theorem HasDegree.map {Ms : GradingModels} {E E' : PointedDiagram}
    (e' : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface) (he : E.IsPointedDiffeomorphism E' e')
    (hd : E'.d = E.d) {x : E.Generator} {y : E'.Generator} {r : Fin E.d → E.Surface}
    (hx : x.1 = SymmetricProductSpace.mk r)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e' (r (Fin.cast hd i))) {q : ℚ}
    (h : HasDegree Ms E x q) : HasDegree Ms E' y q := by
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi', hwn',
    hlc', huc'⟩ := E'
  obtain rfl : d' = E.d := hd
  obtain ⟨e, s, p, hf, hp, hv⟩ := h
  refine ⟨e.trans e', s, p, ⟨fun a _ => ?_, hf.general, ?_, ?_, ?_⟩, ?_, hv⟩
  · have hm : ∀ L L' : ℂ →L[ℝ] ℂ, (L.comp L').det = L.det * L'.det := fun L L' =>
      LinearMap.det_comp _ _
    refine lt_of_lt_of_eq (mul_pos (he.1 (e a) (mem_univ _)) (hf.preserves a (mem_univ _))) ?_
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.trans e') a = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e' (e a)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e a) from mfderiv_comp a
        (e'.contMDiff.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) a)]
    exact (hm _ _).symm
  · have h := he.2.2.2
    rw [hf.base_eq, image_singleton] at h
    exact h.symm
  · exact (congrArg range (funext fun i => (range_comp e' (e ∘ _)))).trans
      ((range_comp (image e') _).trans ((congrArg (image (image e')) hf.lower_eq).trans
        ((range_comp (image e') _).symm.trans
          ((congrArg range (funext fun i => (range_comp e' _).symm)).trans he.2.1))))
  · exact (congrArg range (funext fun i => (range_comp e' (e ∘ _)))).trans
      ((range_comp (image e') _).trans ((congrArg (image (image e')) hf.upper_eq).trans
        ((range_comp (image e') _).symm.trans
          ((congrArg range (funext fun i => (range_comp e' _).symm)).trans he.2.2.1))))
  · refine Eq.trans ?_ hy.symm
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ?_
    obtain ⟨σ', hσ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff (e ∘ p) r).1 (hp.trans hx)
    exact ⟨σ', funext fun i => congrArg e' (congrFun hσ' i)⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
