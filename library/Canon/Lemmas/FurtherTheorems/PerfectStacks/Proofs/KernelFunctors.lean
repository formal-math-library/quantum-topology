import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.KernelEquivalence
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.FurtherTheorems.PerfectStacks.Kernels
import Canon.FurtherTheorems.PerfectStacks.Morphism

/-!
# The linear functors of kernels on a fibre product

Let `f : X ⟶ Y` be a perfect morphism, `g : X' ⟶ Y` any map, and let `Y` have affine diagonal.  The
integral transform of a kernel on the fibre product of `X` and `X'` over `Y` has values in the
sheaves on the path replacement of `g`.  Restricted to constant paths it is a linear functor from
sheaves on `X` to sheaves on `X'`.  Every such functor that preserves colimits comes from a unique
kernel.

## Main results

* `FurtherTheorems.PerfectStacks.exists_restricted_kernelTransform`: the functors of kernels exist.
* `FurtherTheorems.PerfectStacks.isEquivalence_of_restricted_kernelTransform`: they are an equivalence.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open FurtherTheorems.PerfectTransforms FurtherNotions.KernelTransform

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y}

/-- A map of perfect stacks is a perfect morphism. -/
theorem isPerfectMorphism_of_isPerfectQC (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (f : X ⟶ Y) :
    IsPerfectMorphism f := fun A u => isPerfectQC_fibreProduct
  (isPerfectQC_of_isStronglyInitial (AffineOpenPoints.isStronglyInitial_identityPoint A)) hY hX u f

/-- **Kernels on a fibre product give linear functors** between the sheaves on the factors, by
integral transforms that are restricted to constant paths. -/
theorem exists_restricted_kernelTransform (hf : IsPerfectMorphism f) (g : X' ⟶ Y) :
    ∃ (Φ₀ : integralKernels f g ⟶ _) (T : _)
      (Φ : integralKernels f g ⟶ (linearQC f g : SSet.{u + 1})), IsKernelTransform f g Φ₀ ∧
        IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) T ∧
        CommutesWithPostcomposition T (𝟙 _) Φ₀ Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isKernelTransform hf g
  obtain ⟨T, c, hT, -, ⟨-, _, -⟩, hc⟩ := exists_isEquivalence_linearQC f g
  exact ⟨Φ₀, T, Φ₀ ≫ c, hΦ₀, hT, Φ₀ ≫ c, by rw [Category.assoc, hc],
    areNaturallyEquivalent_of_iso (eqToIso (by rw [Category.id_comp]))⟩

/-- **The functors of kernels are an equivalence** to the linear functors that preserve
colimits. -/
theorem isEquivalence_of_restricted_kernelTransform (hf : IsPerfectMorphism f)
    (hY : HasAffineDiagonal Y.proj) {g : X' ⟶ Y} {Φ₀ T} {Φ : integralKernels f g ⟶ _}
    (hΦ₀ : IsKernelTransform f g Φ₀)
    (hT : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) T)
    (h : CommutesWithPostcomposition (L' := linearQC f g) T (𝟙 _) Φ₀ Φ) :
    InfinityCat.IsEquivalence Φ := by
  obtain ⟨S, c, hS, -, hce, hc⟩ := exists_isEquivalence_linearQC f g
  obtain rfl : S = T := FurtherTheory.moduleMap_ext (hS.1.trans hT.1.symm) (hS.2.trans hT.2.symm)
  obtain ⟨Ψ, hΨ, e⟩ := h
  rw [Category.id_comp] at e
  obtain rfl : Ψ = Φ₀ ≫ c := (cancel_mono (linearQC f g).ι).1 (by rw [hΨ, Category.assoc, hc])
  exact ((isEquivalence_of_isKernelTransform hf hY hΦ₀).comp
    hce).of_areNaturallyEquivalent e

end FurtherTheorems.PerfectStacks
