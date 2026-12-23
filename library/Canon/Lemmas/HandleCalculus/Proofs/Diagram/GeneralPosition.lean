/-
Three cut systems of a surface in general position.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Crossing

/-!
# Three cut systems in general position

Isotopies move three cut systems of an oriented surface to systems which meet one another
transversally and have no point on curves of all three.

* `HandleCalculus.exists_isIsotopyStep_avoiding`: transverse to given curves, off given points.
* `HandleCalculus.exists_generalPosition`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

/-- An isotopy moves a cut system to one transverse to finitely many given curves and avoiding
finitely many given points: each curve in turn goes to a parallel off them. -/
theorem exists_isIsotopyStep_avoiding (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (c : ι → SimpleClosedCurve (𝓡 2) F) {P : Set F} (hP : P.Finite) (y : CutVertex n F) :
    ∃ z : CutVertex n F, y.IsIsotopyStep z ∧
      ∀ k, (∀ l, (c l).IsTransverse (z.curve k)) ∧ Disjoint P (z.curve k).range := by
  suffices h : ∀ s : Finset (Fin n), ∃ z : CutVertex n F, y.IsIsotopyStep z ∧
      ∀ k ∈ s, (∀ l, (c l).IsTransverse (z.curve k)) ∧ Disjoint P (z.curve k).range by
    obtain ⟨z, hz, hk⟩ := h Finset.univ
    exact ⟨z, hz, fun k => hk k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨y, .refl y, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert j s _ ih =>
    obtain ⟨z, hz, hgood⟩ := ih
    obtain ⟨e, he, hcore, heU⟩ := exists_annularBand_subset o (z.isOpen_complExcept j)
      (z.range_subset_complExcept j)
    obtain ⟨r, -, hrP, hr⟩ :=
      he.exists_isTransverse_parallel c (zero_lt_one' ℝ) (hP.image (bandHeight e))
    obtain ⟨h, hh, hmove⟩ :=
      exists_isIsotopicToIdIn_parallel o (z.isOpen_complExcept j) he heU 0 r
    obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
    refine ⟨z.map φ, hz.trans (z.isIsotopyStep_map hh.isCompactlyIsotopicToId), fun k hk => ?_⟩
    rcases eq_or_ne k j with rfl | hne
    · have hrange : ((z.map φ).curve k).range = (he.parallel r).range := by
        rw [CutVertex.range_map_curve, ← hcore, SimpleClosedCurve.range, SimpleClosedCurve.range,
          ← range_comp]
        exact congrArg range (funext hmove)
      refine ⟨fun l => ((hr l).of_range_eq hrange rfl).symm, ?_⟩
      rw [hrange]
      exact disjoint_left.2 fun p hp hq => hrP ⟨p, hp, (he.mem_range_parallel_iff.1 hq).2⟩
    · have hfix : (z.map φ).curve k = z.curve k :=
        SimpleClosedCurve.ext_toFun <| funext fun t => hh.apply_of_notMem fun hm =>
          disjoint_left.1 (CutVertex.subset_complExcept_iff.1 subset_rfl k hne) ⟨t, rfl⟩ hm
      rw [hfix]
      exact hgood k ((Finset.mem_insert.1 hk).resolve_left hne)

/-- **General position.**  Three cut systems are isotopic to systems which are transverse in
pairs and have no triple point. -/
theorem exists_generalPosition (o : ManifoldOrientation (𝓡 2) F) (x : Fin 3 → CutVertex n F) :
    ∃ z : Fin 3 → CutVertex n F, (∀ c, (x c).IsIsotopyStep (z c)) ∧
      (∀ c c', c ≠ c' → ∀ i j, ((z c).curve i).IsTransverse ((z c').curve j)) ∧
      ∀ i j l, Disjoint (((z 0).curve i).range ∩ ((z 1).curve j).range)
        ((z 2).curve l).range := by
  obtain ⟨y, hy, hy'⟩ := exists_isIsotopyStep_avoiding o (x 0).curve finite_empty (x 1)
  obtain ⟨w, hw, hw'⟩ := exists_isIsotopyStep_avoiding o (Sum.elim (x 0).curve y.curve)
    (P := ⋃ i, ⋃ j, ((x 0).curve i).range ∩ (y.curve j).range)
    (finite_iUnion fun i => finite_iUnion fun j => finite_inter_range o ((hy' j).1 i)) (x 2)
  refine ⟨![x 0, y, w], fun c => ?_, fun c c' hne i j => ?_, fun i j l => ?_⟩
  · fin_cases c
    · exact CutVertex.IsIsotopyStep.refl _
    · exact hy
    · exact hw
  · fin_cases c <;> fin_cases c'
    · exact absurd rfl hne
    · exact (hy' j).1 i
    · exact (hw' j).1 (.inl i)
    · exact ((hy' i).1 j).symm
    · exact absurd rfl hne
    · exact (hw' j).1 (.inr i)
    · exact ((hw' i).1 (.inl j)).symm
    · exact ((hw' i).1 (.inr j)).symm
    · exact absurd rfl hne
  · exact (hw' l).2.mono_left
      ((subset_iUnion (fun j => ((x 0).curve i).range ∩ (y.curve j).range) j).trans
        (subset_iUnion (fun i => ⋃ j, ((x 0).curve i).range ∩ (y.curve j).range) i))

end HandleCalculus
