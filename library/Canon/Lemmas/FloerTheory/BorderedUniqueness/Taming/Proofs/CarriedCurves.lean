/-
Curves and crossings carried along a homeomorphism of surfaces, and the surface of a handlebody.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType

/-!
# Carried curves

Curves carried along a homeomorphism of surfaces keep their properties on the surface.

## Main results

* `FloerTheory.BorderedUniqueness.IsCarried.isEmbedding`
* `FloerTheory.BorderedUniqueness.IsCarried.exists_crossingChart`
* `FloerTheory.BorderedUniqueness.isOfType_inter_of_handlebody`
-/

open Set Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {S S' : Set M} {h : S ≃ₜ S'} {ι κ : Type*}
  {a a' : ι → Circle → M} {c c' : κ → Circle → M}

/-- A carried curve is the image of the curve. -/
theorem IsCarried.apply_eq (ha : IsCarried h a a') (i : ι) (u : Circle) (hu : a i u ∈ S) :
    (h ⟨a i u, hu⟩ : M) = a' i u := by
  obtain ⟨x, hx, hx'⟩ := ha i u
  rwa [show (⟨a i u, hu⟩ : S) = x from Subtype.ext hx.symm]

/-- Membership of the image of a point in a carried curve. -/
theorem IsCarried.mem_range_iff (ha : IsCarried h a a') {i : ι} (y : S) :
    (h y : M) ∈ range (a' i) ↔ (y : M) ∈ range (a i) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨x, hx, hx'⟩ := ha i u
    rw [hu, ← Subtype.ext_iff, h.injective.eq_iff] at hx'
    exact ⟨u, hx' ▸ hx.symm⟩
  · rintro ⟨u, hu⟩
    obtain ⟨x, hx, hx'⟩ := ha i u
    exact ⟨u, by rw [← hx', show x = y from Subtype.ext (hx.trans hu)]⟩

/-- Carried simple closed curves are simple closed curves on the surface. -/
theorem IsCarried.isEmbedding (ha : IsCarried h a a') (i : ι) (he : IsEmbedding (a i)) :
    IsEmbedding (a' i) ∧ range (a' i) ⊆ S' := by
  have hS : ∀ u, a i u ∈ S := fun u => by
    obtain ⟨x, hx, -⟩ := ha i u
    exact hx ▸ x.2
  have heq : a' i = Subtype.val ∘ h ∘ fun u => ⟨a i u, hS u⟩ :=
    funext fun u => (ha.apply_eq i u (hS u)).symm
  refine ⟨heq ▸ IsEmbedding.subtypeVal.comp (h.isEmbedding.comp (he.codRestrict S hS)), ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, -, hx⟩ := ha i u
  exact hx ▸ (h x).2

/-- Carried disjoint curves are disjoint. -/
theorem IsCarried.disjoint (ha : IsCarried h a a') (hc : IsCarried h c c') {i : ι} {j : κ}
    (hd : Disjoint (range (a i)) (range (c j))) : Disjoint (range (a' i)) (range (c' j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hy
  obtain ⟨x, hx, hx'⟩ := ha i u
  rw [← hx', hc.mem_range_iff] at hy
  exact disjoint_left.1 hd ⟨u, hx.symm⟩ hy

/-- Two carried curves meet at the images of their meeting points. -/
theorem IsCarried.inter_eq_singleton (ha : IsCarried h a a') {i j : ι} {u : Circle}
    (hd : range (a i) ∩ range (a j) = {a i u}) :
    range (a' i) ∩ range (a' j) = {a' i u} := by
  obtain ⟨x, hx, hx'⟩ := ha i u
  ext y
  constructor
  · rintro ⟨⟨v, rfl⟩, hy⟩
    obtain ⟨z, hz, hz'⟩ := ha i v
    rw [← hz', ha.mem_range_iff] at hy
    have : (z : M) = a i u := hd.subset ⟨⟨v, hz.symm⟩, hy⟩
    rw [mem_singleton_iff, ← hz', ← hx', show z = x from Subtype.ext (this.trans hx.symm)]
  · rintro rfl
    refine ⟨mem_range_self u, ?_⟩
    rw [← hx', ha.mem_range_iff, hx]
    exact (hd.symm.subset rfl).2

/-- A crossing of two curves is carried to a crossing. -/
theorem IsCarried.exists_crossingChart (ha : IsCarried h a a') {i j : ι} {u : Circle}
    (hx : ∃ c, Manifold3.IsCrossingChart S (range (a i)) (range (a j)) (a i u) c) :
    ∃ c, Manifold3.IsCrossingChart S' (range (a' i)) (range (a' j)) (a' i u) c := by
  obtain ⟨c, hct, hc0, hc⟩ := hx
  refine ⟨h.symm.transOpenPartialHomeomorph c, hct, ?_, fun z hz => ?_⟩
  · obtain ⟨x, hxu, hx'⟩ := ha i u
    show (h (c.symm 0) : M) = a' i u
    rw [← hx', show c.symm 0 = x from Subtype.ext (hc0.trans hxu.symm)]
  · show ((h (c.symm z) : M) ∈ range (a' i) ↔ _) ∧ ((h (c.symm z) : M) ∈ range (a' j) ↔ _)
    rw [ha.mem_range_iff, ha.mem_range_iff]
    exact hc z hz

/-- The surface of a handlebody has its genus. -/
theorem isOfType_inter_of_handlebody [T2Space M] {C U : Set M} {m : ℕ}
    (e : U ≃ₜ Manifold3.handlebody m)
    (he : ∀ x : U, (x : M) ∈ C ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody m)) :
    Surface.IsOfType ↥(C ∩ U) m 0 0 := by
  obtain ⟨e', -⟩ :=
    exists_homeomorph_inter (Manifold3.isClosed_handlebody m).frontier_subset e he
  exact (Manifold3.isOfType_frontier_handlebody m).of_homeomorph
    (e'.symm.trans (Homeomorph.setCongr (inter_comm U C)))

end FloerTheory.BorderedUniqueness

end
