/-
A skein module as the quotient of a space of states.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# A skein module as a quotient of a space of states

If graphs indexed by a basis of a space span the skein module, satisfy some relations there, and
an invariant of all graphs takes on them the classes of the basis modulo these relations, then the
skein module is the quotient of the space by the relations.

## Main results

* `LatticeConjectures.Skein.nonempty_quotient_equiv_skeinModule`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C}
  {κ W : Type*} [AddCommGroup W] [Module k W]

/-- **The skein module as a quotient.** If every graph is a combination of the graphs `state c` in
the skein module, the relations `R` hold there among them, and an invariant of all graphs takes
the value `b c` modulo `R` on `state c`, then the quotient by `R` is the skein module. -/
theorem nonempty_quotient_equiv_skeinModule (b : Module.Basis κ k W) (R : Submodule k W)
    (state : κ → skeinModule k θ o)
    (hspan : ∀ T, skeinModule.mk k θ T ∈ Submodule.span k (range state))
    (hR : R ≤ LinearMap.ker (b.constr k state)) {f : InManifold C o → W ⧸ R}
    (hf : IsRegionInvariant k θ univ f)
    (hfs : ∀ c, hf.lift (state c) = Submodule.Quotient.mk (b c)) :
    Nonempty ((W ⧸ R) ≃ₗ[k] skeinModule k θ o) := by
  let g : (W ⧸ R) →ₗ[k] skeinModule k θ o := R.liftQ (b.constr k state) hR
  have hg : ∀ c, g (Submodule.Quotient.mk (b c)) = state c := fun c => by
    simp [g]
  refine ⟨LinearEquiv.ofLinearMap g hf.lift ?_ ?_⟩
  · refine skeinModule.hom_ext fun T => ?_
    have h : ∀ x ∈ Submodule.span k (range state), g (hf.lift x) = x := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, rfl⟩ := hx
        rw [hfs, hg]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul a x _ hx => rw [map_smul, map_smul, hx]
    exact h _ (hspan T)
  · refine Submodule.linearMap_qext _ (b.ext fun c => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
    rw [hg, hfs]

end LatticeConjectures.Skein
