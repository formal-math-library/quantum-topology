/-
Structures on a product that are changed only in a given open set.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Stock

/-!
# Changing a sheared structure in an open set

The sheared structures on a product that agree with a given one off an open set form a Baire space,
and the shears in the open set make them a stock of paths.  So a generic one of them is as regular
as these shears allow, and it may be taken near the given one.

## Main definitions

* `SymplecticKhovanov.shearedOff J O U A₀`: the sheared structures that agree with `A₀` off `U`.

## Main results

* `SymplecticKhovanov.baireSpace_shearedOff`: they are a Baire space.
* `SymplecticKhovanov.isPathStock_shearedOff`: they are a stock of paths.
* `SeidelSmith.IsSheared.isAlmostComplexPath_shearedPath`: the structure without its shears.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.PathSpace (smoothPaths)
open FarFloer.Signs (blockMap)
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O U : Set (M × B)} {A A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}

/-- The sheared structures that agree with `A₀` off the set `U`. -/
def shearedOff (J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O U : Set (M × B))
    (A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) :
    Set (EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)) :=
  {A | IsSheared J O A ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, flatPath A s p = flatPath A₀ s p}

/-- They are the smooth paths with values in closed sets. -/
theorem shearedOff_eq : shearedOff J O U A₀ = smoothPaths (Fin (d + n) → ℂ) fun s p =>
    shearedValues J O s p ∩ {L | p ∉ U → L = flatPath A₀ s p} := by
  refine Set.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩
  · obtain ⟨h₁, h₂⟩ := isSheared_iff.1 hA.1
    exact ⟨h₁, fun s hs p => ⟨h₂ s hs p, hA.2 s hs p⟩⟩
  · exact ⟨isSheared_iff.2 ⟨hA.1, fun s hs p => (hA.2 s hs p).1⟩, fun s hs p => (hA.2 s hs p).2⟩

/-- **They are a Baire space.** -/
theorem baireSpace_shearedOff [LindelofSpace (M × B)] : BaireSpace (shearedOff J O U A₀) := by
  rw [shearedOff_eq]
  refine PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ p =>
    (isClosed_shearedValues s p).inter ?_
  by_cases hp : p ∈ U
  · simp [hp]
  · simp [hp]

/-- They are first countable. -/
theorem firstCountableTopology_shearedOff [LindelofSpace (M × B)] :
    FirstCountableTopology (shearedOff J O U A₀) := by
  rw [shearedOff_eq]
  exact firstCountableTopology_smoothPaths

/-- **They are a stock of paths**, which move with the shears in the set `U`. -/
theorem isPathStock_shearedOff (hU : U ⊆ O) {L₀ L₁ : Set (M × B)}
    (hA : ∀ A ∈ shearedOff J O U A₀, IsTamedPath L₀ L₁ A) :
    IsPathStock L₀ L₁ (shearedOff J O U A₀) fun Z : {Z // IsShear J U Z} => fun _ => Z.1 :=
  isPathStock_of_shearSum_mem hA (fun Z => Z.2.contDiffOn) fun A hA m Z a =>
    ⟨hA.1.add_shears (fun i => ⟨(Z i).2.contDiffOn, (Z i).2.exists_shear,
      fun s hs p hp => (Z i).2.eq_zero s hs p fun h => hp (hU h)⟩) a, fun s hs p hp => by
      refine Eq.trans ?_ (hA.2 s hs p hp)
      change flatPath A s p + ∑ i, a i • flatPath (Z i).1 s p = flatPath A s p
      rw [Finset.sum_eq_zero fun i _ => by rw [(Z i).2.eq_zero s hs p hp, smul_zero], add_zero]⟩

/-- The block diagonal part of a sheared map between block diagonal maps. -/
theorem blockMap_shearedMap_zero (T D D' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) (C C' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    (blockMap (joinSplitting d n) D C).comp ((shearedMap T 0).comp
        (blockMap (joinSplitting d n) D' C')) =
      (blockMap (joinSplitting d n) 1 0).comp (((blockMap (joinSplitting d n) D C).comp
        ((shearedMap T b).comp (blockMap (joinSplitting d n) D' C'))).comp
          (blockMap (joinSplitting d n) 1 0)) +
      (blockMap (joinSplitting d n) 0 1).comp (((blockMap (joinSplitting d n) D C).comp
        ((shearedMap T b).comp (blockMap (joinSplitting d n) D' C'))).comp
          (blockMap (joinSplitting d n) 0 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  simp only [ContinuousLinearMap.comp_apply, add_apply, blockMap_join, shearedMap_joinEquiv]
  rw [← map_add]
  congr 1
  simp

/-- **The product of the structures of the fibres is smooth** when a sheared structure is. -/
theorem _root_.SeidelSmith.IsSheared.isAlmostComplexPath_shearedPath (hA : IsSheared J O A) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) (shearedPath J) := by
  refine isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs p v => ?_) fun x => ?_
  · obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    set T := flatPath (J p.2) s p.1
    have hb : flatPath A s p = shearedMap T b := hb
    have hT (a : Fin d → ℂ) : T (T a) = -a := by
      have h : flatPath A s p (flatPath A s p (joinEquiv d n (a, 0))) = -joinEquiv d n (a, 0) :=
        hA.isAlmostComplexPath.1 s hs p _
      rw [hb, shearedMap_joinEquiv, shearedMap_joinEquiv, ← map_neg] at h
      simpa using congrArg Prod.fst ((joinEquiv d n).injective h)
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    have h : shearedMap T (0 : (Fin n → ℂ) →L[ℝ] _) (shearedMap T 0 (joinEquiv d n (a, t))) =
        -joinEquiv d n (a, t) := by
      rw [shearedMap_joinEquiv, shearedMap_joinEquiv, ← map_neg]
      exact congrArg (joinEquiv d n) (Prod.ext (by simp [hT]) (by simp [smul_smul]))
    exact h
  · have h := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA.isAlmostComplexPath).2 x
    refine ((contDiffOn_const (c := blockMap (joinSplitting d n) 1 0)).clm_comp
      (h.clm_comp (contDiffOn_const (c := blockMap (joinSplitting d n) 1 0))) |>.add
        ((contDiffOn_const (c := blockMap (joinSplitting d n) 0 1)).clm_comp
      (h.clm_comp (contDiffOn_const (c := blockMap (joinSplitting d n) 0 1))))).congr fun q hq => ?_
    obtain ⟨b, hb⟩ := hA.exists_shear q.1 hq.1 ((extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).symm q.2)
    have ht := mem_extChartAt_target_join hq.2
    have h₂ := (hasMFDerivAt_extChartAt_join_symm (x := x) (z := q.2)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.1) ht.1).hasMFDerivAt
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.2) ht.2).hasMFDerivAt).mfderiv
    have h₁ := (hasMFDerivAt_extChartAt_join (x := x)
      (q := (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).symm q.2)
      (mdifferentiableAt_extChartAt ((chartAt (Fin d → ℂ) x.1).map_target ht.1)).hasMFDerivAt
      (mdifferentiableAt_extChartAt
        ((chartAt (Fin n → ℂ) x.2).map_target ht.2)).hasMFDerivAt).mfderiv
    have e {a b c a' b' c' : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ} (ha : a = a') (hb : b = b')
        (hc : c = c') : a.comp (b.comp c) = a'.comp (b'.comp c') := by
      rw [ha, hb, hc]
    have h3 : coefficients A x q = _ := e h₁ hb h₂
    rw [h3]
    exact (e h₁ rfl h₂).trans (blockMap_shearedMap_zero _ _ _ b _ _)

end SymplecticKhovanov
