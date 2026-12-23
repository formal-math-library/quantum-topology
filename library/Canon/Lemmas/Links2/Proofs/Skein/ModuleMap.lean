/-
The homomorphisms of skein modules induced by embeddings, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.LinkClassMap

/-!
# Homomorphisms of skein modules induced by embeddings

The comparison `Skein.OtherBridge.skeinModuleEquiv` of the skein modules of curves with vector
fields and of bands is natural: an orientation-preserving embedding `f` of three-manifolds
induces `[L] ↦ [f(L)]` on both sides, and the comparison commutes with it.

## Main results

* `Published2.Links.SkeinModule.skeinModuleEquiv_map`
-/

open Function
open scoped Manifold ContDiff

namespace Published2.Links.SkeinModule

open Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [SecondCountableTopology M'] [BoundarylessManifold I' M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The comparison of the two skein modules commutes with the homomorphisms induced by an
orientation-preserving embedding. -/
theorem skeinModuleEquiv_map (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    {R : Type*} [CommRing R] {A : Rˣ} {f : M → M'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f)
    (x : Canon.SkeinModule o.toOther R A) :
    skeinModuleEquiv o' hE' R A (Canon.SkeinModule.map R A hf hinj ho x) =
      Skein.SkeinModule.map o o' R A f (skeinModuleEquiv o hE R A x) := by
  have ho' : o.Preserves o' f := (Manifold.Orientation.preserves_toOther_iff o o' f).1 ho
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := (skeinModuleEquiv o' hE' R A).toLinearMap ∘ₗ Canon.SkeinModule.map R A hf hinj ho)
    (h := Skein.SkeinModule.map o o' R A f ∘ₗ (skeinModuleEquiv o hE R A).toLinearMap)
    fun L => ?_) x
  obtain ⟨U, hU⟩ := Quotient.exists_rep (linkClass L)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Canon.SkeinModule.map_mk, skeinModuleEquiv_mk o hE R A L U hU.symm,
    Skein.SkeinModule.map_mk hf hinj ho']
  exact skeinModuleEquiv_mk o' hE' R A _ _ (linkClass_map hf hinj ho' ho.injective_mfderiv
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hU.symm)

end Published2.Links.SkeinModule
