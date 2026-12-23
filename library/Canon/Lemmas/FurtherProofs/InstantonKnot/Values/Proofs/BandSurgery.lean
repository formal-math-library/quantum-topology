/-
Surgery on a closed surface along a band.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.TypeUnion

/-!
# Surgery on a surface

A closed surface is cut along the core of a band and closed up by two discs.  If the core does not
separate the surface, the genus drops by one.

## Main results

* `InstantonKnot.isOfType_surgered`: the type of the new surface.
-/

open Set Metric Topology Function Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A surface with two boundary circles and a disc on each of them make a closed surface of the same
genus. -/
private theorem isOfType_two_caps {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Set Y} {k : ℕ}
    (hA : IsOfType ↥A k 2 0) (d : Fin 2 → C(closedBall (0 : ℂ) 1, Y))
    (hdi : ∀ i, Injective (d i)) (hdd : Disjoint (range (d 0)) (range (d 1)))
    (hdA : ∀ i z, d i z ∈ A ↔ ‖(z : ℂ)‖ = 1)
    (hnp : ∀ i z (h : d i z ∈ A), ¬ IsPlanarAt (⟨d i z, h⟩ : A)) :
    IsOfType ↥(A ∪ ⋃ i, range (d i)) k 0 0 := by
  have hB : ∀ i, IsClosed (range (d i)) := fun i => (isCompact_range (d i).continuous).isClosed
  let e : ∀ i, closedBall (0 : ℂ) 1 ≃ₜ ↥(range (d i)) := fun i =>
    ((d i).continuous.isClosedEmbedding (hdi i)).isEmbedding.toHomeomorph
  let γ : Fin 2 → Circle → Y := fun i u => d i (Circle.toClosedBall u)
  have hγ : ∀ i, Continuous (γ i) := fun i => (d i).continuous.comp (by fun_prop)
  have hγi : ∀ i, Injective (γ i) := fun i u v h =>
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) (hdi i h))
  have hγr : ∀ i, A ∩ range (d i) = range (γ i) := by
    intro i
    ext y
    constructor
    · rintro ⟨hy, z, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((hdA i z).1 hy)⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(hdA i _).2 (Circle.norm_coe u), mem_range_self _⟩
  have hγB : ∀ i (x : ↥(range (d i))), (x : Y) ∈ range (γ i) → ¬ IsPlanarAt x := by
    rintro i x ⟨u, hu⟩
    rw [← show e i (Circle.toClosedBall u) = x from Subtype.ext hu, isPlanarAt_homeomorph_iff,
      not_isPlanarAt_closedBall_iff]
    exact Circle.norm_coe u
  have h0 := hA.union_of_inter_eq_range (n₁ := 1) (isOfType_closedBall_complex.of_homeomorph (e 0))
    (hγ 0) (hγi 0) (hγr 0) (by
      rintro ⟨_, hx⟩ ⟨u, rfl⟩
      exact hnp 0 _ hx) (hγB 0)
  have h1 := h0.union_of_inter_eq_range (n₁ := 0)
    (isOfType_closedBall_complex.of_homeomorph (e 1)) (hγ 1) (hγi 1)
    (by rw [union_inter_distrib_right, hdd.inter_eq, union_empty, hγr]) (by
      rintro ⟨_, hx⟩ ⟨u, rfl⟩
      have h2 : γ 1 u ∈ A := ((hγr 1).symm.subset ⟨u, rfl⟩).1
      exact (isPlanarAt_union_iff (hB 0) h2 fun h =>
        disjoint_left.1 hdd h (mem_range_self _)).not.2 (hnp 1 _ h2)) (hγB 1)
  rwa [union_assoc, ← show ⋃ i, range (d i) = range (d 0) ∪ range (d 1) by
    ext
    simp [Fin.exists_fin_two]] at h1

/-- **Surgery on a surface.**  A closed surface without an open band whose core does not separate
it is closed up by two discs to a surface of genus one less. -/
theorem isOfType_surgered {S N : Type} [TopologicalSpace S] [TopologicalSpace N] [T2Space N] {g : ℕ}
    (hS : IsOfType S g 0 0) {β : Circle × ℝ → S} (hβ : IsOpenEmbedding β)
    (hconn : IsConnected (range fun u : Circle => β (u, 0))ᶜ) {φ : S → N}
    (hφ : ContinuousOn φ (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ)
    (hφi : InjOn φ (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) (d : Fin 2 → C(closedBall (0 : ℂ) 1, N))
    (hdi : ∀ i, Injective (d i)) (hdd : Disjoint (range (d 0)) (range (d 1)))
    (hd : ∀ i (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ∃ u s, |s| = 1 ∧ φ (β (u, s)) = d i z)
    (hd' : ∀ i z, d i z ∈ φ '' (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ → ‖(z : ℂ)‖ = 1) :
    IsOfType ↥(φ '' (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∪ ⋃ i, range (d i)) (g - 1) 0 0 := by
  obtain ⟨k, rfl, hQ⟩ := isOfType_compl_band hS hβ hconn
  have := hQ.compactSpace
  set Q := (β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ
  have hemb : IsClosedEmbedding (Q.domRestrict φ) :=
    hφ.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hφi)
  let e : Q ≃ₜ ↥(φ '' Q) := hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict φ Q))
  have hbQ : ∀ u (s : ℝ), |s| = 1 → β (u, s) ∈ Q := fun u s hs => by
    rintro ⟨p, ⟨-, hp⟩, hps⟩
    rw [hβ.injective hps, mem_Ioo, ← abs_lt, hs] at hp
    exact lt_irrefl _ hp
  refine isOfType_two_caps (hQ.of_homeomorph e) d hdi hdd (fun i z => ⟨hd' i z, fun hz => ?_⟩)
    fun i z hz => ?_
  · obtain ⟨u, s, hs, h⟩ := hd i z hz
    exact ⟨_, hbQ u s hs, h⟩
  · obtain ⟨u, s, hs, h⟩ := hd i z (hd' i z hz)
    rw [← show e ⟨_, hbQ u s hs⟩ = ⟨_, hz⟩ from Subtype.ext h, isPlanarAt_homeomorph_iff]
    refine not_isPlanarAt_of_mem_closure_compl (hbQ u s hs) (hS.isPlanarAt_of_closed _) ?_
    rw [compl_compl]
    refine image_closure_subset_closure_image hβ.continuous ⟨(u, s), ?_, rfl⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    exact ⟨mem_univ _, abs_le.1 hs.le⟩

end FurtherProofs.InstantonKnot
