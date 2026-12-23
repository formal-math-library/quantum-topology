import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Manifold.Intersection

/-!
# Curves that cross once

Two smooth simple closed curves on a surface cross once (`Canon.SimpleClosedCurve.MeetsOnce`) when
they are transverse and have one common point.

## Main results

* `isTransverse_iff`: two curves are transverse exactly when their parametrisations are, in the
  official sense `Manifold.Transverse`.
* `meetsOnce_iff`: so crossing once means official transversality and one common point.
* `exists_meetsOnce_iff`: on a closed oriented surface, two isotopy classes of curves have members
  that cross once exactly when the curves do not separate the surface and the official intersection
  number `Surface.CurveClass.intersection` is one.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Surface

/-- Two curves are transverse exactly when their parametrisations are transverse maps in the
official sense. -/
theorem isTransverse_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] (γ δ : Canon.SimpleClosedCurve I F) :
    γ.IsTransverse δ ↔ Manifold.Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) I γ.toFun δ.toFun := by
  refine forall_congr' fun s => forall_congr' fun t => imp_congr_right fun _ => ?_
  have h (f : ℝ →ₗ[ℝ] E) : LinearMap.range f = Submodule.span ℝ {f 1} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, rfl⟩)
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨x, by rw [← map_smul, smul_eq_mul, mul_one]⟩
  rw [← LinearMap.range_eq_top, Manifold.sumDeriv, LinearMap.range_coprod, h, h,
    ← Submodule.span_union, singleton_union]
  rfl

/-- Two curves on a surface cross once exactly when their parametrisations are transverse in the
official sense and the curves have exactly one common point. -/
theorem meetsOnce_iff {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (γ δ : Canon.SimpleClosedCurve (𝓡 2) F) :
    γ.MeetsOnce δ ↔ Manifold.Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun δ.toFun ∧
      ∃ p, γ.range ∩ δ.range = {p} :=
  and_congr (isTransverse_iff γ δ) ncard_eq_one

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]

/-- On a closed oriented surface, the isotopy classes of two curves contain curves that cross once
exactly when the first curve does not separate the surface and the official geometric intersection
number of the classes is one. -/
theorem exists_meetsOnce_iff (o : Canon.ManifoldOrientation (𝓡 2) F)
    (γ δ : Canon.SimpleClosedCurve (𝓡 2) F) :
    (∃ γ' δ' : Canon.SimpleClosedCurve (𝓡 2) F, γ'.curveClass = γ.curveClass ∧
      δ'.curveClass = δ.curveClass ∧ γ'.MeetsOnce δ') ↔
      IsPreconnected γ.rangeᶜ ∧ γ.curveClass.intersection δ.curveClass = 1 := by
  constructor
  · rintro ⟨γ', δ', hγ, hδ, h⟩
    have h' : IsPreconnected γ'.rangeᶜ := by
      have := Canon.isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ
        (subset_univ γ'.range) (subset_univ δ'.range) h.1 (by rw [h.2]; exact odd_one)
      rwa [← compl_eq_univ_sdiff] at this
    obtain ⟨G, -, -, -, him⟩ := Surface.CurveClass.mk_eq_mk_iff.1 hγ
    refine ⟨?_, hγ ▸ hδ ▸ Canon.intersection_curveClass_eq_one o h.1 h.2 h'⟩
    rw [← him, ← image_compl_eq (G 1).bijective]
    exact h'.image (G 1) (G 1).continuous.continuousOn
  · rintro ⟨hγ, h⟩
    obtain ⟨φ, hφ, ht⟩ := Canon.exists_isIsotopicToIdIn_isTransverse o (fun _ : Unit => γ)
      (fun _ : Fin 1 => δ) (fun a b hab => absurd (Subsingleton.elim a b) hab) isOpen_univ
      fun _ => subset_univ _
    have hδ : (δ.mapDiffeomorph φ).curveClass = δ.curveClass :=
      (Canon.SimpleClosedCurve.curveClass_eq_of_image hφ.isCompactlyIsotopicToId
        (Canon.SimpleClosedCurve.range_mapDiffeomorph _ _).symm).symm
    obtain ⟨γ', -, hγ', -, ht', hle⟩ := Canon.exists_curveClass_eq_ncard_le o isOpen_univ
      (subset_univ (δ.mapDiffeomorph φ).range) γ (subset_univ _) (ht () 0) hγ
    refine ⟨γ', δ.mapDiffeomorph φ, hγ', hδ, ht', ?_⟩
    rw [hδ, h] at hle
    refine le_antisymm (by exact_mod_cast hle) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have := Canon.intersection_curveClass_eq_zero
      (disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (Canon.finite_inter_range o ht')).1 h0))
    rw [hγ', hδ, h] at this
    exact one_ne_zero this

end Published2.Links.Surface
