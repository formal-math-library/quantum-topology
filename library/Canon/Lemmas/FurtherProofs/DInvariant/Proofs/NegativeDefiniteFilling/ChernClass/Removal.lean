import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.StraightPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.SmoothHomologyBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.LineComplement
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Removing a one-manifold

A class of degree two which vanishes off a closed set straight at every interior point vanishes:
it vanishes on every union of the complement with finitely many straight pieces by Mayer-Vietoris,
and a map into a compact part of the interior is homotopic to the identity.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.eq_zero_of_map_compl_eq_zero`.
* `FurtherProofs.DInvariant.FloerAnalysis.injective_restrict_compl_oneManifold`.
-/

open scoped Manifold ContDiff

open Set TopologicalSpace AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- A class vanishing on an open set containing the complement of `C` vanishes on its union with
a straight piece. -/
theorem map_union_eq_zero {C W B : Set X} (hW : IsOpen W) (hWC : Cᶜ ⊆ W) (hB : IsOpen B)
    (e : B ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)) (he : ∀ x : B, (x : X) ∈ C → (e x).2 = 0)
    {a : singularCohomologyB R X R 2}
    (ha : singularCohomologyB.map R R 2 (subsetInclusion W) a = 0) :
    singularCohomologyB.map R R 2 (subsetInclusion (W ∪ B)) a = 0 := by
  let U : Set ↥(W ∪ B) := Subtype.val ⁻¹' W
  let V : Set ↥(W ∪ B) := Subtype.val ⁻¹' B
  let A : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {q | (e.symm q : X) ∉ W}
  have hA : IsClosed A :=
    hW.isClosed_compl.preimage (continuous_subtype_val.comp e.symm.continuous)
  have hA0 : A ⊆ {q | q.2 = 0} := fun q hq => by
    have h := he (e.symm q) (by_contra fun h => hq (hWC h))
    rwa [e.apply_symm_apply] at h
  let ε : ↥(U ∩ V) ≃ₜ ↥Aᶜ :=
    { toFun := fun p => ⟨e ⟨p.1.1, p.2.2⟩, fun h => h (by rw [e.symm_apply_apply]; exact p.2.1)⟩
      invFun := fun q => ⟨⟨e.symm q.1, Or.inr (e.symm q.1).2⟩, not_not.1 q.2, (e.symm q.1).2⟩
      left_inv := fun p => by
        refine Subtype.ext (Subtype.ext ?_)
        simp
      right_inv := fun q => by
        refine Subtype.ext ?_
        simp
      continuous_toFun := (e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
  have := subsingleton_cohomology_one_compl_axis (R := R) A hA hA0
  have : Subsingleton (singularCohomologyB R ↥(U ∩ V) R 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv R R 1 ε.toHomotopyEquiv).symm.toEquiv.subsingleton
  have : ContractibleSpace B := e.contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace R B R (n := 2) two_ne_zero
  refine singularCohomologyB.eq_zero_of_openCover (hW.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun p => p.2)
    (fun g => ⟨0, 0, Subsingleton.elim _ _⟩) _ ?_ ?_
  · let f : C(U, W) := ⟨fun p => ⟨p.1.1, p.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (subsetInclusion (W ∪ B)).comp (subsetInclusion U) = (subsetInclusion W).comp f from rfl,
      singularCohomologyB.map_comp, LinearMap.comp_apply, ha, map_zero]
  · let f : C(V, B) := ⟨fun p => ⟨p.1.1, p.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (subsetInclusion (W ∪ B)).comp (subsetInclusion V) = (subsetInclusion B).comp f from rfl,
      singularCohomologyB.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (singularCohomologyB.map R R 2 (subsetInclusion B) a) 0, map_zero]

/-- A class vanishing off a closed set straight at the points of a compact set vanishes on a
neighbourhood of the compact set. -/
theorem exists_map_eq_zero_of_straight {C K : Set X} (hC : IsClosed C) (hK : IsCompact K)
    (hs : ∀ p ∈ K ∩ C, IsStraightAt C p) {a : singularCohomologyB R X R 2}
    (ha : singularCohomologyB.map R R 2 (subsetInclusion Cᶜ) a = 0) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧
      singularCohomologyB.map R R 2 (subsetInclusion W) a = 0 := by
  classical
  choose B e hB hmem he using hs
  obtain ⟨t, ht⟩ := (hK.inter_right hC).elim_finite_subcover
    (fun p : ↥(K ∩ C) => B p.1 p.2) (fun p => hB p.1 p.2)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hmem p hp⟩
  have key : ∀ s : Finset ↥(K ∩ C), ∃ W : Set X, IsOpen W ∧ Cᶜ ⊆ W ∧
      (⋃ p ∈ s, B p.1 p.2) ⊆ W ∧
      singularCohomologyB.map R R 2 (subsetInclusion W) a = 0 := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨Cᶜ, hC.isOpen_compl, Subset.rfl, by simp, ha⟩
    | insert p s _ ih =>
      obtain ⟨W, hW, hWC, hWs, hWa⟩ := ih
      refine ⟨W ∪ B p.1 p.2, hW.union (hB p.1 p.2), hWC.trans subset_union_left, ?_,
        map_union_eq_zero hW hWC (hB p.1 p.2) (e p.1 p.2) (he p.1 p.2) hWa⟩
      rw [Finset.set_biUnion_insert]
      exact union_subset subset_union_right (hWs.trans subset_union_left)
  obtain ⟨W, hW, hWC, hWt, hWa⟩ := key t
  refine ⟨W, hW, fun x hx => ?_, hWa⟩
  by_cases hxC : x ∈ C
  · exact hWt (ht ⟨hx, hxC⟩)
  · exact hWC hxC

variable [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- **A class of degree two vanishing off a closed set which is straight at its interior points
vanishes.** -/
theorem eq_zero_of_map_compl_eq_zero {C : Set X} (hC : IsClosed C)
    (hs : ∀ p ∈ C, (𝓡∂ 4).IsInteriorPoint p → IsStraightAt C p)
    {a : singularCohomologyB R X R 2}
    (ha : singularCohomologyB.map R R 2 (subsetInclusion Cᶜ) a = 0) : a = 0 := by
  obtain ⟨G, φ, hG, hφ, h0, h1⟩ := Manifold.exists_homotopy_interior (n := 4) (X := X)
  have hc : Continuous fun x => (φ x : X) := continuous_subtype_val.comp hφ.continuous
  obtain ⟨W, -, hKW, hW⟩ := exists_map_eq_zero_of_straight hC (isCompact_range hc)
    (fun p hp => hs p hp.2 (by
      obtain ⟨x, rfl⟩ := hp.1
      exact (φ x).2)) ha
  let f : C(X, W) := ⟨fun x => ⟨φ x, hKW ⟨x, rfl⟩⟩, hc.subtype_mk _⟩
  have h : ((subsetInclusion W).comp f).Homotopic (ContinuousMap.id X) := by
    refine ⟨⟨⟨fun p => G ((1 - (p.1 : ℝ)), p.2), hG.continuous.comp (by fun_prop)⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · show G ((1 - ((0 : unitInterval) : ℝ)), x) = φ x
      simp [h1]
    · show G ((1 - ((1 : unitInterval) : ℝ)), x) = x
      simp [h0]
  have e := singularCohomologyB.map_eq_of_homotopic R R 2 h
  rw [singularCohomologyB.map_comp, singularCohomologyB.map_id] at e
  have := LinearMap.congr_fun e a
  rw [LinearMap.comp_apply, hW, map_zero] at this
  exact this.symm

/-- **Removing a compact one-manifold loses no class of degree two.** -/
theorem injective_restrict_compl_oneManifold {C : Set X} (hC : IsEmbeddedOneManifold C) :
    Function.Injective (singularCohomologyB.map R R 2 (subsetInclusion Cᶜ)) :=
  (injective_iff_map_eq_zero _).2 fun _ ha => eq_zero_of_map_compl_eq_zero
    (by
      obtain ⟨m, n, u, v, -, -, -, -, hemb, rfl⟩ := hC
      exact (isCompact_range hemb.continuous).isClosed)
    (fun _ hp hi => isStraightAt_of_isEmbeddedOneManifold hC hp hi) ha

/-- Removing finitely many interior points loses no class of degree two. -/
theorem injective_restrict_compl_finite {C : Set X} (hC : C.Finite) :
    Function.Injective (singularCohomologyB.map R R 2 (subsetInclusion Cᶜ)) :=
  (injective_iff_map_eq_zero _).2 fun _ ha => eq_zero_of_map_compl_eq_zero hC.isClosed
    (fun _ _ hi => isStraightAt_of_finite hC hi) ha

end FurtherProofs.DInvariant.FloerAnalysis

end
