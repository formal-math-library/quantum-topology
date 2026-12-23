/-
Open embeddings of space and of a thickened annulus into the 3-sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TrivalentGraph.AnnularChart
import Canon.Lemmas.Knot.TrivalentGraph.Immersion

/-!
# Charts of the 3-sphere

Space `(ℝ × ℝ) × ℝ` and the thickened annulus `(ℝ × AddCircle 3) × ℝ` have open embeddings into
the 3-sphere: the inverse stereographic projection on triples, and polar coordinates followed by
it.  The ribbon graphs of the library that live in these two spaces are carried into the
3-sphere along them.
-/

open Set Metric Topology
open scoped ContDiff

namespace Knot.KTG

/-- The triples as vectors of `ℝ³`, as a linear homeomorphism. -/
noncomputable def tripleCLE : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.1, p.1.2, p.2]
      invFun := fun x => ((x 0, x 1), x 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The inverse stereographic projection on triples is smooth as a map into `ℝ⁴`. -/
theorem contDiff_stereoInv_triple :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ =>
      (stereoInv !₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 4)) :=
  contDiff_coe_stereoInv.comp tripleCLE.contDiff

/-- The inverse stereographic projection on triples is an immersion. -/
theorem injective_fderiv_stereoInv_triple (p : (ℝ × ℝ) × ℝ) :
    Function.Injective (fderiv ℝ (fun p : (ℝ × ℝ) × ℝ =>
      (stereoInv !₂[p.1.1, p.1.2, p.2] : EuclideanSpace ℝ (Fin 4))) p) :=
  injective_fderiv_comp (h := tripleCLE) (contDiff_coe_stereoInv.differentiable (by simp) _)
    tripleCLE.differentiableAt (fderiv_coe_stereoInv_injective _)
    (by rw [tripleCLE.fderiv]; exact tripleCLE.injective)

/-- Space has an open embedding into the 3-sphere that is a smooth immersion into `ℝ⁴`: the
inverse stereographic projection, on triples. -/
theorem exists_isOpenEmbedding_space :
    ∃ f : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding f ∧
      ContDiff ℝ ∞ (fun p => (f p : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ p, Function.Injective (fderiv ℝ (fun p => (f p : EuclideanSpace ℝ (Fin 4))) p) :=
  ⟨stereoInv ∘ tripleCLE, isOpenEmbedding_stereoInv.comp tripleCLE.toHomeomorph.isOpenEmbedding,
    contDiff_stereoInv_triple, injective_fderiv_stereoInv_triple⟩

/-- The thickened annulus `(ℝ × AddCircle 3) × ℝ` has an open embedding into the 3-sphere, and
its lift to `(ℝ × ℝ) × ℝ` is a smooth immersion into `ℝ⁴`. -/
theorem exists_isOpenEmbedding_annulus_sphere :
    ∃ (f : (ℝ × AddCircle (3 : ℝ)) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (G : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 4)), IsOpenEmbedding f ∧ ContDiff ℝ ∞ G ∧
      (∀ p, Function.Injective (fderiv ℝ G p)) ∧
      ∀ x θ z : ℝ, (f ((x, (θ : AddCircle (3 : ℝ))), z) : EuclideanSpace ℝ (Fin 4)) =
        G ((x, θ), z) := by
  obtain ⟨g, hg, hgG⟩ := exists_isOpenEmbedding_annulus
  obtain ⟨f, hf, hfs, hfi⟩ := exists_isOpenEmbedding_space
  have hl := contDiff_annulusLift
  refine ⟨f ∘ g, fun p => (f (annulusLift p) : EuclideanSpace ℝ (Fin 4)), hf.comp hg,
    hfs.comp hl, fun p => ?_, fun x θ z => by rw [Function.comp_apply, hgG]⟩
  exact injective_fderiv_comp (g := fun q => (f q : EuclideanSpace ℝ (Fin 4))) (h := annulusLift)
    (hfs.differentiable (by simp) _) (hl.differentiable (by simp) _) (hfi _)
    (injective_fderiv_annulusLift p)

end Knot.KTG
