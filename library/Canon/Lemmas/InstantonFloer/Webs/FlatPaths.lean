/-
Smooth sections over the cylinder on flat space.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Sections over the cylinder on flat space

Over flat space with its trivial bundle, a path of pairs of a 0-form and a 1-form is a function on
`ℝ × ℝ³` with skew values.
-/

noncomputable section

namespace InstantonWeb.FlatModel

open scoped Manifold ContDiff

/-- The path of pairs with the values `f`. -/
def path (f : ℝ × Coord 3 → End3 × (Fin 3 → End3)) (t : ℝ) : FramePair (smoothAtlas 3) :=
  (fun _ x => (f (t, x)).1, fun _ x => (f (t, x)).2)

/-- Smooth functions with skew values give sections of the trivial bundle. -/
theorem isForm_path {f : ℝ × Coord 3 → End3 × (Fin 3 → End3)} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ p, star (f p) = -f p) (t : ℝ) :
    trivialBundle.IsZeroForm (path f t).1 ∧ trivialBundle.IsOneForm (path f t).2 := by
  have h : ContDiff ℝ ∞ fun x : Coord 3 => f (t, x) := hf.comp (by fun_prop)
  refine ⟨⟨fun _ => (contDiff_fst.comp h).contDiffOn, fun _ x hx => (hx (Set.mem_univ x)).elim,
    fun _ x => congrArg Prod.fst (hs (t, x)), fun i j U ψ hl r hr _ => ?_⟩,
      fun _ μ => (contDiff_pi.1 (contDiff_snd.comp h) μ).contDiffOn,
        fun _ x hx => (hx (Set.mem_univ x)).elim,
          fun _ x μ => congrFun (congrArg Prod.snd (hs (t, x))) μ, fun i j U ψ hl r hr _ μ => ?_⟩
  · rw [(smoothAtlas_lift hl hr).2]
    exact (mul_one _).trans (one_mul _).symm
  · have e : jacobian ψ r = 1 := by
      rw [← jacobian_id r]
      ext a b
      simp [jacobian, (smoothAtlas_lift hl hr).1.fderiv_eq]
    simp only [(smoothAtlas_lift hl hr).2, e]
    refine (mul_one _).trans (Eq.trans ?_ (one_mul _).symm)
    simp [Matrix.one_apply, zero_smul_end]
    rfl

end InstantonWeb.FlatModel

end
