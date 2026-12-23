/-
The class of a filling with one ball as a function of its label.
-/
import Canon.Lasagna.SkeinModule

/-!
# Fillings with one ball

Labelling the ball of a filling with one ball is a linear map from the modules of all bidegrees
of its link to the skein lasagna module.

## Main results

* `Lasagna.SkeinModule.oneBallClass F`: the map; `oneBallClass_of` gives its values.
-/

open scoped Manifold ContDiff DirectSum
open Function

noncomputable section

namespace Lasagna.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {K : SphereLink}
  (F : Filling o bd fun _ : Fin 1 => K)

/-- The class of a filling with one ball respects linear combinations of the label. -/
theorem mk_oneBall_smul_add (p : ℤ × ℤ) (a b : R) (x y : A.space K p) :
    (mk ⟨1, fun _ => K, F, fun _ => p, fun _ => a • x + b • y⟩ : SkeinModule A o bd) =
      a • mk ⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ +
        b • mk ⟨1, fun _ => K, F, fun _ => p, fun _ => y⟩ := by
  have hu : ∀ z : A.space K p, update (fun _ : Fin 1 => (0 : A.space K p)) 0 z = fun _ => z :=
    fun z => funext fun i => by rw [Subsingleton.elim i 0, update_self]
  let π : (LabelledFilling A o bd →₀ R) →ₗ[R] SkeinModule A o bd := Submodule.mkQ _
  show π _ = a • π _ + b • π _
  rw [← map_smul, ← map_smul, ← map_add]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inl ?_)))
  exact ⟨1, fun _ => K, F, fun _ => p, fun _ => 0, 0, a, b, x, y, by rw [hu, hu, hu]⟩

/-- **The class of a filling with one ball**, linear in the label. -/
def oneBallClass : (⨁ p, A.space K p) →ₗ[R] SkeinModule A o bd :=
  DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    { toFun := fun x => mk ⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩
      map_add' := fun x y => by simpa using mk_oneBall_smul_add (A := A) F p 1 1 x y
      map_smul' := fun a x => by simpa using mk_oneBall_smul_add (A := A) F p a 0 x x }

/-- The value on a class of one bidegree. -/
theorem oneBallClass_of (p : ℤ × ℤ) (x : A.space K p) :
    oneBallClass F (DirectSum.of (fun q => A.space K q) p x) =
      mk ⟨1, fun _ => K, F, fun _ => p, fun _ => x⟩ :=
  DirectSum.toModule_lof (M := fun q => A.space K q) R p x

end Lasagna.SkeinModule

end
