/-
The index of a linear relation between sets of sections.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The index of a linear relation

A linear operator between sets of sections, given as a relation, has an index if its kernel and a
complement of its image have finite bases.  Linear bijections of the sections that respect the
relations preserve the index and surjectivity.

## Main definitions

* `GaugeAnalysis.HasRelationIndex`: the index of a relation.
* `GaugeAnalysis.RelationIso`: the bijections.

## Main results

* `GaugeAnalysis.RelationIso.onto_iff`, `GaugeAnalysis.RelationIso.hasRelationIndex_iff`: invariance.
-/

open Set

namespace GaugeAnalysis

variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  {D : Set V} {R : Set W} {S : V → W → Prop} {D' : Set V'} {R' : Set W'} {S' : V' → W' → Prop}

/-- The relation `S` from `D` to `R` has the index `d`: the number of elements of a basis of its
kernel less that of a complement of its image. -/
def HasRelationIndex (D : Set V) (R : Set W) (S : V → W → Prop) (d : ℤ) : Prop :=
  ∃ (k m : ℕ) (u : Fin k → V) (z : Fin m → W), (k : ℤ) - m = d ∧ LinearIndependent ℝ u ∧
    (∀ j, u j ∈ D ∧ S (u j) 0) ∧ (∀ r ∈ D, S r 0 → r ∈ Submodule.span ℝ (range u)) ∧
    (∀ j, z j ∈ R) ∧ ∀ y ∈ R, ∃! c : Fin m → ℝ, ∃ r ∈ D, S r (y - ∑ j, c j • z j)

/-- Linear maps that are inverse to each other on the sections and respect the relations. -/
structure RelationIso (D : Set V) (R : Set W) (S : V → W → Prop) (D' : Set V') (R' : Set W')
    (S' : V' → W' → Prop) where
  /-- The map of the sources. -/
  source : V →ₗ[ℝ] V'
  /-- Its inverse. -/
  sourceInv : V' →ₗ[ℝ] V
  /-- The map of the targets. -/
  target : W →ₗ[ℝ] W'
  /-- Its inverse. -/
  targetInv : W' →ₗ[ℝ] W
  /-- They map the sections of the sources to each other. -/
  source_mem : (∀ u ∈ D, source u ∈ D') ∧ ∀ u ∈ D', sourceInv u ∈ D
  /-- They map the sections of the targets to each other. -/
  target_mem : (∀ v ∈ R, target v ∈ R') ∧ ∀ v ∈ R', targetInv v ∈ R
  /-- They are inverse to each other on the sources. -/
  source_inv : (∀ u ∈ D, sourceInv (source u) = u) ∧ ∀ u ∈ D', source (sourceInv u) = u
  /-- They are inverse to each other on the targets. -/
  target_inv : (∀ v ∈ R, targetInv (target v) = v) ∧ ∀ v ∈ R', target (targetInv v) = v
  /-- They respect the relations. -/
  rel : ∀ u ∈ D, ∀ v ∈ Submodule.span ℝ R, S u v ↔ S' (source u) (target v)

namespace RelationIso

/-- The inverse. -/
def symm (e : RelationIso D R S D' R' S') : RelationIso D' R' S' D R S where
  source := e.sourceInv
  sourceInv := e.source
  target := e.targetInv
  targetInv := e.target
  source_mem := e.source_mem.symm
  target_mem := e.target_mem.symm
  source_inv := e.source_inv.symm
  target_inv := e.target_inv.symm
  rel u hu v hv := by
    have hv' : e.targetInv v ∈ Submodule.span ℝ R := by
      refine Submodule.span_mono (image_subset_iff.2 e.target_mem.2) ?_
      exact Submodule.apply_mem_span_image_of_mem_span _ hv
    have h : e.target (e.targetInv v) = v :=
      LinearMap.eqOn_span (f := e.target ∘ₗ e.targetInv) (g := LinearMap.id) e.target_inv.2 hv
    rw [e.rel _ (e.source_mem.2 u hu) _ hv', e.source_inv.2 u hu, h]

/-- The composite. -/
def trans {V'' W'' : Type*} [AddCommGroup V''] [Module ℝ V''] [AddCommGroup W''] [Module ℝ W'']
    {D'' : Set V''} {R'' : Set W''} {S'' : V'' → W'' → Prop} (e : RelationIso D R S D' R' S')
    (e' : RelationIso D' R' S' D'' R'' S'') : RelationIso D R S D'' R'' S'' where
  source := e'.source ∘ₗ e.source
  sourceInv := e.sourceInv ∘ₗ e'.sourceInv
  target := e'.target ∘ₗ e.target
  targetInv := e.targetInv ∘ₗ e'.targetInv
  source_mem := ⟨fun u hu => e'.source_mem.1 _ (e.source_mem.1 u hu),
    fun u hu => e.source_mem.2 _ (e'.source_mem.2 u hu)⟩
  target_mem := ⟨fun v hv => e'.target_mem.1 _ (e.target_mem.1 v hv),
    fun v hv => e.target_mem.2 _ (e'.target_mem.2 v hv)⟩
  source_inv := ⟨fun u hu => by simp [e'.source_inv.1 _ (e.source_mem.1 u hu), e.source_inv.1 u hu],
    fun u hu => by simp [e.source_inv.2 _ (e'.source_mem.2 u hu), e'.source_inv.2 u hu]⟩
  target_inv := ⟨fun v hv => by simp [e'.target_inv.1 _ (e.target_mem.1 v hv), e.target_inv.1 v hv],
    fun v hv => by simp [e.target_inv.2 _ (e'.target_mem.2 v hv), e'.target_inv.2 v hv]⟩
  rel u hu v hv := (e.rel u hu v hv).trans (e'.rel _ (e.source_mem.1 u hu) _
    (Submodule.span_mono (image_subset_iff.2 e.target_mem.1)
      (Submodule.apply_mem_span_image_of_mem_span e.target hv)))

variable (e : RelationIso D R S D' R' S')
include e

/-- Surjectivity is carried over. -/
theorem onto (h : ∀ v ∈ R, ∃ u ∈ D, S u v) : ∀ v ∈ R', ∃ u ∈ D', S' u v := fun v hv => by
  obtain ⟨u, hu, hs⟩ := h _ (e.target_mem.2 v hv)
  refine ⟨e.source u, e.source_mem.1 u hu, ?_⟩
  have := (e.rel u hu _ (Submodule.subset_span (e.target_mem.2 v hv))).1 hs
  rwa [e.target_inv.2 v hv] at this

/-- **Surjectivity is invariant.** -/
theorem onto_iff : (∀ v ∈ R, ∃ u ∈ D, S u v) ↔ ∀ v ∈ R', ∃ u ∈ D', S' u v :=
  ⟨e.onto, e.symm.onto⟩

/-- The index is carried over. -/
theorem hasRelationIndex {d : ℤ} (h : HasRelationIndex D R S d) : HasRelationIndex D' R' S' d := by
  obtain ⟨k, m, u, z, hkm, hli, hu, hspan, hz, hex⟩ := h
  refine ⟨k, m, e.source ∘ u, e.target ∘ z, hkm, ?_, fun j => ⟨e.source_mem.1 _ (hu j).1, ?_⟩,
    fun r hr hr0 => ?_, fun j => e.target_mem.1 _ (hz j), fun y hy => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 hli a ?_
    have h := congrArg e.sourceInv ha
    simpa only [map_sum, map_smul, map_zero, Function.comp, e.source_inv.1 _ (hu _).1] using h
  · have h := (e.rel _ (hu j).1 0 (zero_mem _)).1 (hu j).2
    rwa [map_zero] at h
  · have h := hspan _ (e.source_mem.2 r hr) ((e.rel _ (e.source_mem.2 r hr) 0 (zero_mem _)).2
      (by rwa [map_zero, e.source_inv.2 r hr]))
    have h2 := Submodule.apply_mem_span_image_of_mem_span e.source h
    rwa [e.source_inv.2 r hr, ← range_comp] at h2
  · refine (existsUnique_congr fun a => ?_).1 (hex _ (e.target_mem.2 y hy))
    have hs : e.targetInv y - ∑ j, a j • z j ∈ Submodule.span ℝ R :=
      sub_mem (Submodule.subset_span (e.target_mem.2 y hy)) (sum_mem fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (hz j)))
    have ht : e.target (e.targetInv y - ∑ j, a j • z j) = y - ∑ j, a j • (e.target ∘ z) j := by
      simp only [map_sub, map_sum, map_smul, e.target_inv.2 y hy, Function.comp]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨e.source r, e.source_mem.1 r hr, ht ▸ (e.rel r hr _ hs).1 h⟩
    · rintro ⟨r, hr, h⟩
      refine ⟨e.sourceInv r, e.source_mem.2 r hr, (e.rel _ (e.source_mem.2 r hr) _ hs).2 ?_⟩
      rwa [e.source_inv.2 r hr, ht]

/-- **The index is invariant.** -/
theorem hasRelationIndex_iff {d : ℤ} : HasRelationIndex D R S d ↔ HasRelationIndex D' R' S' d :=
  ⟨e.hasRelationIndex, e.symm.hasRelationIndex⟩

end RelationIso

/-- Relations that agree on the sections have the same index. -/
theorem hasRelationIndex_congr {S₁ : V → W → Prop} (h : ∀ u ∈ D, ∀ v, S u v ↔ S₁ u v) {d : ℤ} :
    HasRelationIndex D R S d ↔ HasRelationIndex D R S₁ d :=
  RelationIso.hasRelationIndex_iff
    { source := LinearMap.id
      sourceInv := LinearMap.id
      target := LinearMap.id
      targetInv := LinearMap.id
      source_mem := ⟨fun _ h => h, fun _ h => h⟩
      target_mem := ⟨fun _ h => h, fun _ h => h⟩
      source_inv := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      target_inv := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      rel := fun u hu v _ => h u hu v }

end GaugeAnalysis
