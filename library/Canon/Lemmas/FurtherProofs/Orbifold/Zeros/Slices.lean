/-
Sections without zeros over three-dimensional orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Sections

/-!
# Sections without zeros

A quaternionic bundle over a three-dimensional orbifold has a section without zeros on a given
compact set: over the cylinder the zeros of a section are moved away from one slice.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_mem_ne_zero`: sections without zeros on a
  compact set.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- A section which does not depend on the time is smooth where it is so on the slices. -/
theorem MetricBundle.IsSmoothAt.comp_snd {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {f : X → V} {p : ℝ × X}
    (hf : F.IsSmoothAt f p.2) : F.cylinder.IsSmoothAt (fun q => f q.2) p :=
  ContMDiffAt.comp (g := F.cover.read (T.cover.index (lift p.2)) (f ∘ proj))
    (p.1, (lift p.2 : Cover I X)) hf contMDiffAt_snd

variable [I.Boundaryless] [T2Space X]

/-- **Sections without zeros** on a compact subset of a three-dimensional orbifold.  The section `f`
is given by the smooth sections `g i * f` over the open sets `A i`, which cover the compact set. -/
theorem QuaternionBundle.exists_forall_mem_ne_zero {T : MetricFrame I X 3} (F : QuaternionBundle T)
    (h : IsLocallyDouble I X) {ι : Type*} {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    {g : ι → X → ℍ[ℝ]} (hg : ∀ i x, g i x ≠ 0)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x) {K : Set X}
    (hK : IsCompact K) (hKA : K ⊆ ⋃ i, A i) :
    ∃ f : X → ℍ[ℝ], (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) ∧
      ∀ x ∈ K, f x ≠ 0 := by
  have hK' : IsCompact ({0} ×ˢ K : Set (ℝ × X)) := isCompact_singleton.prod hK
  have hA' : ⋃ i, (univ ×ˢ A i : Set (ℝ × X)) = univ ×ˢ ⋃ i, A i := prod_iUnion.symm
  obtain ⟨f, hf, -, h0⟩ := F.cylinder.exists_forall_zero_mem_of_iUnion
    (A := fun i => univ ×ˢ A i) (fun i => isOpen_univ.prod (hA i))
    (fun _ p _ => h.prod.isDoubleAt (lift p)) (g := fun i p => g i p.2) (fun i p => hg i p.2)
    (fun i j p hp => MetricBundle.IsSmoothAt.comp_snd (hgA i j p.2 ⟨hp.1.2, hp.2.2⟩))
    hK'.isClosed.isOpen_compl (fun p hp => ⟨univ ×ˢ {p.2}, by
      rw [hA'] at hp ⊢
      exact prod_mono subset_rfl (singleton_subset_iff.2 hp.2), isPreconnected_univ.prod
      isPreconnected_singleton, ⟨mem_univ _, rfl⟩, ⟨(1, p.2), ⟨mem_univ _, rfl⟩, by simp⟩,
      fun y hy => by rw [singularSet_prod, mem_prod, mem_prod, mem_singleton_iff.1 hy.2]; simp⟩)
    (f := 0) (fun i p _ => (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq
      (.of_forall fun y => mul_zero (g i y.2))) hK' (hA' ▸ prod_mono (subset_univ _) hKA)
    fun x hx _ => hx
  exact ⟨fun x => f (0, x), fun i x hx => (hf i (0, x) ⟨mem_univ _, hx⟩).slice,
    fun x hx h1 => h0 (0, x) h1 ⟨rfl, hx⟩⟩

/-- **Sections without zeros** over a closed three-dimensional orbifold. -/
theorem QuaternionBundle.exists_forall_ne_zero [CompactSpace X] {T : MetricFrame I X 3}
    (F : QuaternionBundle T) (h : IsLocallyDouble I X) {ι : Type*} {A : ι → Set X}
    (hA : ∀ i, IsOpen (A i)) (hAX : ∀ x, ∃ i, x ∈ A i) {g : ι → X → ℍ[ℝ]} (hg : ∀ i x, g i x ≠ 0)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x) :
    ∃ f : X → ℍ[ℝ], (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) ∧ ∀ x, f x ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := F.exists_forall_mem_ne_zero h hA hg hgA isCompact_univ
    fun x _ => mem_iUnion.2 (hAX x)
  exact ⟨f, hf, fun x => h0 x (mem_univ x)⟩

end FurtherProofs.Orbifold
