import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FamilyMembers
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullModule
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.SmoothProperSheaves
import Canon.Models.FurtherTheorems.PerfectStacks.PerfectModule

/-!
# Perfect complexes in modules of sheaves

Let sheaves on a prestack `Y` be a module over sheaves on the point through a monoidal functor.  The
perfect complexes form a full part of this module: its objects are those whose acting sheaves and
whose marked sheaf are perfect.  On a perfect stack these are the compact ones, and linear functors
that keep compact objects keep the perfect parts.

## Main results

* `FurtherTheorems.IntegralTransforms.isPushforwardClosed_range_module`
* `FurtherTheorems.IntegralTransforms.exists_module_app_iff`
* `FurtherTheorems.IntegralTransforms.app_mem_range_of_isCardinalCompact`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet Opposite InfinityCat DerivedGeometry
open DerivedGeometry.Prestack leftModuleOfFunctor FurtherTheorems.PerfectStacks
open FurtherTheory.SimplicialModules
open scoped Cardinal

namespace FurtherTheorems.IntegralTransforms

variable {k : Type u} [CommRing k] {Y : Prestack k}
  {f : associativeMonoidalTotal (qcProj (point k)) ⟶ associativeMonoidalTotal (qcProj Y)}
  {f' : associativeMonoidalTotal (perfProj (point k)) ⟶ associativeMonoidalTotal (perfProj Y)}
  {S : leftModuleOfFunctor (associativeMonoidal (perfProj Y)) f' ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj Y)) f}

/-- The perfect complexes are a full part of the sheaves. -/
theorem isFullInclusion_perfInclusion (Y : Prestack k) : IsFullInclusion (perfInclusion Y) :=
  ⟨inferInstance, fun g h => exists_lift_perfInclusion g h⟩

/-- Families of perfect complexes are closed under the ends of coCartesian edges. -/
theorem isPushforwardClosed_range_perfInclusion (Y : Prestack k) :
    IsPushforwardClosed (associativeMonoidal (qcProj Y))
      (Set.range ((perfInclusion Y).app (op ⦋0⦌))) := by
  have hY := (PerfectStacks.qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration
  intro e he ha
  refine exists_perfInclusion_iff.2 ((vertex_mem_fullSubcomplex_iff _).2 ?_)
  have h := isPushforwardClosed_dualisableFamilies (C := PerfectStacks.qcMonoidal Y) _
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hY
      (IsPullback.of_hasPullback (qcProj Y) (NDelta.cut 1)) e).2 he) ?_
  · exact (congrArg (· ∈ dualisableFamilies (PerfectStacks.qcMonoidal Y))
      (δ_naturality_apply (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)) 0 e)).mpr h
  · exact (congrArg (· ∈ dualisableFamilies (PerfectStacks.qcMonoidal Y))
      (δ_naturality_apply (pullback.fst (qcProj Y) (NDelta.cut.{u + 1} 1)) 1 e)).mp
        ((vertex_mem_fullSubcomplex_iff _).1 (exists_perfInclusion_iff.1 ha))

section Module

variable (hf : IsMonoidalFunctor (associativeMonoidal (qcProj (point k)))
    (associativeMonoidal (qcProj Y)) f)
  (w : f' ≫ perfInclusion Y = perfInclusion (point k) ≫ f)
  (h₁ : S ≫ toAlgebra _ f = toAlgebra _ f' ≫ perfInclusion (point k))
  (h₂ : S ≫ arrow _ f = arrow _ f' ≫ (ihom (Δ[1] : SSet.{u + 1})).map (perfInclusion Y))

include w h₁ h₂

/-- The perfect part of a module of sheaves is full, and consists of the objects with perfect acting
sheaves and perfect marked family. -/
theorem isFullInclusion_perfectPart : IsFullInclusion S ∧
    ∀ m : (leftModuleOfFunctor (associativeMonoidal (qcProj Y)) f) _⦋0⦌, (∃ m', S.app _ m' = m) ↔
      (∃ a, (perfInclusion (point k)).app _ a = (toAlgebra _ f).app _ m) ∧
        ∃ b, (perfInclusion Y).app _ b = (source _ f).app _ m :=
  isFullInclusion_module (isFullInclusion_perfInclusion _) (isFullInclusion_perfInclusion _)
    (isMonoidalFunctor_perfInclusion _) w h₁ h₂

include hf

/-- The perfect part of a module of sheaves is closed under the ends of coCartesian edges. -/
theorem isPushforwardClosed_range_module :
    IsPushforwardClosed (toAlgebra (associativeMonoidal (qcProj Y)) f ≫
      associativeMonoidal (qcProj (point k))) (Set.range (S.app (op ⦋0⦌))) := by
  have hS := (isFullInclusion_perfectPart w h₁ h₂).2
  intro e he ha
  obtain ⟨he₁, he₂⟩ := (hf.isCoCartesianEdge_module_iff
    (isDeltaMonoidal_qc (point k)).isCoCartesianFibration
    (isDeltaMonoidal_qc Y).isCoCartesianFibration e).1 he
  obtain ⟨ha₁, ha₂⟩ := (hS _).1 ha
  refine (hS _).2 ⟨?_, ?_⟩
  · have h := isPushforwardClosed_range_perfInclusion (point k) _ he₁
    rw [← δ_naturality_apply, ← δ_naturality_apply] at h
    exact h ha₁
  · have h := isPushforwardClosed_range_perfInclusion Y _ he₂
    rw [← δ_naturality_apply, ← δ_naturality_apply] at h
    exact h ha₂

/-- Without acting sheaves, an object lies in the perfect part exactly when its sheaf is
dualisable. -/
theorem exists_module_app_iff (m : (tensoredUnderlying (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj Y)) f) : SSet.{u + 1}) _⦋0⦌) :
    (∃ m', S.app _ m' = m.1) ↔ IsDualisable (qcProj Y) ((associativeUnderlying (qcProj Y)).app _
      ((fibreSource hf.1 0).app _ m)) := by
  refine ((isFullInclusion_perfectPart w h₁ h₂).2 _).trans ((and_iff_right ?_).trans (Iff.symm ?_))
  · exact exists_perfInclusion_of_members (n := 0) ((vertex_mem_fibre_iff _ _ _).1 m.2)
      fun i => i.elim0
  · exact mem_perfTensor_iff.symm.trans exists_perfInclusion_iff.symm

/-- On a perfect stack these are the compact objects. -/
theorem exists_module_app_iff_isCardinalCompact (hY : IsPerfectQC Y)
    (m : (tensoredUnderlying (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj Y)) f) : SSet.{u + 1}) _⦋0⦌) :
    (∃ m', S.app _ m' = m.1) ↔ SSet.IsCardinalCompact.{u} ℵ₀ m :=
  (exists_module_app_iff hf w h₁ h₂ m).trans (isCardinalCompact_iff_isDualisable
    (A := PerfectStacks.qcMonoidal (point k)) (C := PerfectStacks.qcMonoidal Y) hf
    hY.compact.2 m).symm

variable {Y' : Prestack k}
  {g : associativeMonoidalTotal (qcProj (point k)) ⟶ associativeMonoidalTotal (qcProj Y')}
  {g' : associativeMonoidalTotal (perfProj (point k)) ⟶ associativeMonoidalTotal (perfProj Y')}
  {R : leftModuleOfFunctor (associativeMonoidal (perfProj Y')) g' ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj Y')) g}

/-- **Linear functors that keep compact objects keep the perfect parts.** -/
theorem app_mem_range_of_isCardinalCompact (hY : IsPerfectQC Y) (hY' : IsPerfectQC Y')
    (hg : IsMonoidalFunctor (associativeMonoidal (qcProj (point k)))
      (associativeMonoidal (qcProj Y')) g)
    (hg' : IsMonoidalFunctor (associativeMonoidal (perfProj (point k)))
      (associativeMonoidal (perfProj Y')) g')
    (w' : g' ≫ perfInclusion Y' = perfInclusion (point k) ≫ g)
    (h₁' : R ≫ toAlgebra _ g = toAlgebra _ g' ≫ perfInclusion (point k))
    (h₂' : R ≫ arrow _ g = arrow _ g' ≫ (ihom (Δ[1] : SSet.{u + 1})).map (perfInclusion Y'))
    {H : leftModuleOfFunctor (associativeMonoidal (qcProj Y)) f ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj Y')) g}
    (hH : IsLinearFunctor (associativeMonoidal (qcProj (point k))) (toAlgebra _ f) (toAlgebra _ g)
      H)
    (hv : ∀ m, SSet.IsCardinalCompact.{u} ℵ₀ m → SSet.IsCardinalCompact.{u} ℵ₀
      (hH.underlying.app _ m)) {a : (leftModuleOfFunctor (associativeMonoidal (qcProj Y)) f) _⦋0⦌}
    (ha : a ∈ Set.range (S.app (op ⦋0⦌))) : H.app _ a ∈ Set.range (R.app (op ⦋0⦌)) := by
  have hp := isDeltaMonoidal_qc (point k)
  have hN := hg.isLeftTensored_module hp (isDeltaMonoidal_qc Y')
  have hQ := isPushforwardClosed_range_module hg w' h₁' h₂'
  have hRp : R ≫ toAlgebra _ g ≫ associativeMonoidal (qcProj (point k)) =
      toAlgebra _ g' ≫ associativeMonoidal (perfProj (point k)) := by
    rw [reassoc_of% h₁', perfInclusion_proj]
  have := quasicategory_nDelta_one.{u + 1}
  refine exists_app_eq_of_isLinearFunctor
    (hg'.isLeftTensored_module (isDeltaMonoidal_perf _) (isDeltaMonoidal_perf Y')) hN
    (perfInclusion_proj _) h₁' (fun e he => isCoCartesianEdge_app_of_isFullInclusion
      (isFullInclusion_perfectPart w' h₁' h₂').1 hN.isCoCartesianFibration hQ (hRp ▸ he)) hQ
    (hf.isLeftTensored_module hp (isDeltaMonoidal_qc Y)).isCoCartesianFibration
    (isPushforwardClosed_range_module hf w h₁ h₂) ?_ hH (fun m hm => ?_) ha
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (congrArg (fun φ => φ.app _ a) h₁).symm⟩
  · exact (exists_module_app_iff_isCardinalCompact hg w' h₁' h₂' hY' _).2
      (hv m ((exists_module_app_iff_isCardinalCompact hf w h₁ h₂ hY m).1 hm))

end Module

end FurtherTheorems.IntegralTransforms
