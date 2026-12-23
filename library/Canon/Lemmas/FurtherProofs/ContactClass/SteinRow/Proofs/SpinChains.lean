/-
Chains on the generators of one structure and the hat homology of this structure.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.SumHomology
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# Chains on the generators of one structure

The hat homology of a diagram in one structure is that of the chains on its generators.  So it
vanishes when each cycle of such generators is the boundary of a chain of such generators, and if
it does not vanish, some cycle is no such boundary.

## Main results

* `FurtherProofs.ContactClass.isLabelledDifferential_mem_spinGenerators`: the differential keeps
  the generators of a structure;
* `FurtherProofs.ContactClass.exists_hatFloerDifferential_eq`: the homology vanishes.
* `FurtherProofs.ContactClass.exists_hatFloerDifferential_ne`: it does not.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.TwoHandle
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

section Labels

variable {G ι : Type*} {σ : G → ι} {s : ι}

/-- The inclusion of a label is zero elsewhere. -/
private theorem labelInclusion_apply (v : (σ ⁻¹' {s} : Set G) × Flavour.hat.levels →₀ ZMod 2)
    {z : G} (hz : σ z ≠ s) : labelInclusion σ s v z = 0 :=
  (DFunLike.congr_fun (hatLevelEquiv_labelInclusion σ s v) (z, ⟨0, rfl⟩)).trans
    (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨p, hp⟩ => hz
      ((congrArg (σ ∘ Prod.fst) hp).symm.trans p.1.2))

/-- A chain on one label is the inclusion of its part. -/
private theorem labelInclusion_labelProjection {x : G →₀ ZMod 2} (hx : ∀ z, σ z ≠ s → x z = 0) :
    labelInclusion σ s (labelProjection σ s x) = x := by
  refine Finsupp.ext fun z => ?_
  rcases eq_or_ne (σ z) s with rfl | hz
  · exact (DFunLike.congr_fun (hatLevelEquiv_labelInclusion σ _ _)
      (z, (⟨0, rfl⟩ : Flavour.hat.levels))).trans
        (Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id)
          (labelProjection σ (σ z) x) (⟨z, rfl⟩, ⟨0, rfl⟩))
  · rw [labelInclusion_apply _ hz, hx z hz]

variable [Finite G] {c : G → G → ℤ → ZMod 2} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- If the homology of a label vanishes, its cycles are boundaries. -/
theorem exists_eq_of_subsingleton_blockHomology (D : IsLabelledDifferential c σ d)
    (h : Subsingleton (blockHomology c σ s)) {x : G →₀ ZMod 2} (hx : ∀ z, σ z ≠ s → x z = 0)
    (h0 : d x = 0) : ∃ y, (∀ z, σ z ≠ s → y z = 0) ∧ d y = x := by
  have hv := (D.comm_projection s x).symm.trans (by rw [h0, map_zero])
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (D.commute s) (hv := hv)).1 (h.elim _ _)
  exact ⟨labelInclusion σ s u, fun z => labelInclusion_apply u, by
    rw [D.comm_inclusion, hu, labelInclusion_labelProjection hx]⟩

/-- If the homology of a label does not vanish, some cycle on it is no boundary. -/
theorem exists_ne_of_nontrivial_blockHomology (D : IsLabelledDifferential c σ d)
    (h : Nontrivial (blockHomology c σ s)) : ∃ x : G →₀ ZMod 2, (∀ z, σ z ≠ s → x z = 0) ∧ d x = 0 ∧
      ∀ y, (∀ z, σ z ≠ s → y z = 0) → d y ≠ x := by
  obtain ⟨a, ha⟩ := exists_ne (0 : blockHomology c σ s)
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (D.commute s) a
  refine ⟨labelInclusion σ s v, fun z => labelInclusion_apply v, by
    rw [D.comm_inclusion, hv, map_zero], fun y hy h => ha ((cycleClass_eq_zero _).2
      ⟨labelProjection σ s y, ?_⟩)⟩
  rw [← D.comm_projection, h, labelProjection_labelInclusion]

end Labels

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation) {J : D.StructurePath}
  {s : X.SpinClass}

/-- The generators of a structure are those with one label. -/
theorem preimage_mem_spinGenerators :
    (· ∈ D.spinGenerators s) ⁻¹' {True} = D.spinGenerators s := by
  ext
  simp

/-- **The hat differential keeps the generators of a structure.** -/
theorem isLabelledDifferential_mem_spinGenerators (J : D.StructurePath) (s : X.SpinClass) :
    IsLabelledDifferential (fun x y => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1 y.1) (· ∈ D.spinGenerators s)
      (hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J) where
  neg _ _ _ hn := if_pos hn
  label x y n hne := by
    by_cases hn : n < 0
    · exact absurd (if_pos hn) hne
    rw [levelCount, if_neg hn] at hne
    obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    have hx := SpinClass.existsUnique_mem_spinGenerators D x
    have hy := SpinClass.existsUnique_mem_spinGenerators D y
    obtain ⟨t, ht⟩ := hx.exists
    obtain ⟨t', ht'⟩ := hy.exists
    obtain rfl := SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D ht ht' φ
    exact propext ⟨fun h => hx.unique ht h ▸ ht', fun h => hy.unique ht' h ▸ ht⟩
  entries x y :=
    have := AnalyticBridge.finite_generator D
    MinusTriangle.levelCount_zero (fun _ : Fin 1 => D.basepoint) 0 J x y

/-- **The hat homology of a structure vanishes**: its cycles are boundaries. -/
theorem exists_hatFloerDifferential_eq
    (h : Subsingleton (D.homology J Flavour.hat (D.spinGenerators s))) {x : D.Generator →₀ ZMod 2}
    (hx : ∀ z ∉ D.spinGenerators s, x z = 0)
    (h0 : hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J x = 0) :
    ∃ y : D.Generator →₀ ZMod 2, (∀ z ∉ D.spinGenerators s, y z = 0) ∧
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J y = x := by
  have := AnalyticBridge.finite_generator D
  rw [← preimage_mem_spinGenerators] at h hx ⊢
  exact exists_eq_of_subsingleton_blockHomology (isLabelledDifferential_mem_spinGenerators D J s)
    h hx h0

/-- **The hat homology of a structure does not vanish**: some cycle is no boundary. -/
theorem exists_hatFloerDifferential_ne
    (h : Nontrivial (D.homology J Flavour.hat (D.spinGenerators s))) :
    ∃ x : D.Generator →₀ ZMod 2, (∀ z ∉ D.spinGenerators s, x z = 0) ∧
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J x = 0 ∧
      ∀ y : D.Generator →₀ ZMod 2, (∀ z ∉ D.spinGenerators s, y z = 0) →
        hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J y ≠ x := by
  have := AnalyticBridge.finite_generator D
  rw [← preimage_mem_spinGenerators] at h ⊢
  exact exists_ne_of_nontrivial_blockHomology (isLabelledDifferential_mem_spinGenerators D J s) h

end FurtherProofs.ContactClass

end
