/-
Framings of proper regular curves.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.FurtherTheorems.NormalTangle

/-!
# Trivialisations along proper regular curves

The image of a properly embedded line is a submanifold, and vectors along the line that are
orthogonal to its velocity trivialise the normal bundle.
-/

open Set Topology HigherBord
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace FurtherTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {e : ℝ → E} (he : ContDiff ℝ ∞ e) (hemb : IsClosedEmbedding e)
  (hd : ∀ t, deriv e t ≠ 0)
include he hemb hd

/-- A proper regular curve is a submanifold. -/
theorem exists_isLocalEquation_curve (t : ℝ) : ∃ (c : ℕ) (F : E → Fin c → ℝ),
    c + 1 = Module.finrank ℝ E ∧ IsLocalEquation (range e) (e t) F := by
  have hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) e x) := fun x => by
    rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ e x)).2 fun (r : ℝ) hr => ?_
    have h1 : r • deriv e x = 0 := by
      rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
      exact hr
    exact (smul_eq_zero.1 h1).resolve_right (hd x)
  obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_range_of_isInteriorPoint he.contMDiff hemb
    hinj (x := t) BoundarylessManifold.isInteriorPoint
  exact ⟨c, F, by simpa using hc, hF⟩

/-- The tangent spaces of a proper regular curve. -/
theorem tangentSpace_range (t : ℝ) : tangentSpace (range e) (e t) = ℝ ∙ deriv e t := by
  obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_curve he hemb hd t
  have h1 : deriv e t ∈ tangentSpace (range e) (e t) := by
    refine mem_tangentSpace_of_hasDerivAt (γ := fun s => e (t + s)) ?_ (by simp)
      (.of_forall fun s => mem_range_self _)
    simpa using (he.differentiable (by simp) (t + 0)).hasDerivAt.comp_const_add t 0
  refine (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2 h1) ?_).symm
  have h2 := hF.finrank_ker_add
  rw [finrank_span_singleton (hd t), tangentSpace_eq_ker hF (mem_range_self t)]
  omega

variable {g : ℝ → Fin n → E} (hn : n + 1 = Module.finrank ℝ E) (hg : Continuous g)
  (hli : ∀ t, LinearIndependent ℝ (g t)) (ho : ∀ t j, ⟪deriv e t, g t j⟫ = 0)

/-- Normal vectors along a proper regular curve trivialise its normal bundle. -/
def NormalFraming.ofCurve : NormalFraming n (range e) where
  isSubmanifold := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_curve he hemb hd t
    obtain rfl : c = n := by omega
    exact ⟨F, hF⟩
  frame x := g (hemb.toHomeomorph.symm x)
  continuous_frame := hg.comp (Homeomorph.continuous _)
  linearIndependent_frame _ := hli _
  span_frame x := by
    obtain ⟨t, rfl⟩ := hemb.toHomeomorph.surjective x
    rw [Homeomorph.symm_apply_apply]
    change _ = (tangentSpace (range e) (e t))ᗮ
    rw [tangentSpace_range he hemb hd]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 (ho t j)
    · have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ deriv e t)
      rw [finrank_span_singleton (hd t)] at h1
      rw [finrank_span_eq_card (hli t), Fintype.card_fin]
      omega

theorem NormalFraming.ofCurve_frame (t : ℝ) :
    (NormalFraming.ofCurve he hemb hd hn hg hli ho).frame ⟨e t, mem_range_self t⟩ = g t :=
  congrArg g (hemb.toHomeomorph.symm_apply_apply t)

end FurtherTheorems
