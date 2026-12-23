/-
The groups of complete hyperbolic 3-manifolds of finite volume are finitely generated.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.LimitSet
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts

/-!
# Lattices are finitely generated

By the thick–thin decomposition a lattice has a system of cusps, so the translates of a tile, a ball
with finitely many parts of horoballs, cover hyperbolic space.  Only finitely many translates meet
the tile, and as hyperbolic space is connected the elements that belong to them generate the
lattice.

## Main results

* `Published3.Links.LatticeGroup.fg_of_isTorsionFreeLattice`: lattices of the upper half-space.
* `Published3.Links.LatticeGroup.isTorsionFreeLattice_of_volume_lt_top`: the group of a complete
  hyperbolic 3-manifold of finite volume is such a lattice.
* `Published3.Links.LatticeGroup.fg_of_volume_lt_top`: it is finitely generated.
-/

open Set Metric MeasureTheory Hyperbolic Hyperbolic.HalfSpaceModel LowDimensionalTopology

namespace Published3.Links.LatticeGroup

/-- **Lattices are finitely generated.** A torsion-free lattice of the upper half-space is generated
by the elements that take a point of the tile of a system of cusps into the tile. -/
theorem fg_of_isTorsionFreeLattice {n : ℕ} (hn : n ≠ 0)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hΓ : IsTorsionFreeLattice Γ) :
    Γ.FG := by
  let p₀ : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem hn p₀
  refine (Subgroup.fg_iff _).2 ⟨{f | f ∈ Γ ∧ ∃ x ∈ tile a p₀ R, f⁻¹ x ∈ tile a p₀ R},
    le_antisymm ((Subgroup.closure_le _).2 fun f hf => hf.1) ?_, finite_neighbours hΓ hc⟩
  set H := Subgroup.closure {f | f ∈ Γ ∧ ∃ x ∈ tile a p₀ R, f⁻¹ x ∈ tile a p₀ R}
  have hH : H ≤ Γ := (Subgroup.closure_le _).2 fun f hf => hf.1
  let U (A : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : Set (HalfSpaceModel n) :=
    ⋃ g : A, {x | (g.1)⁻¹ x ∈ tile a p₀ R}
  have hU {A : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {g x} (hg : g ∈ A)
      (hx : g⁻¹ x ∈ tile a p₀ R) : x ∈ U A := mem_iUnion.2 ⟨⟨g, hg⟩, hx⟩
  intro g hg
  by_contra hgH
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_univ (U H) (U (Γ \ H))
    (isClosed_iUnion_tile hΓ hc hH) (isClosed_iUnion_tile hΓ hc sdiff_subset) (fun x _ => by
      obtain ⟨f, hf, hx⟩ := exists_mem_tile hc x
      exact (em (f ∈ H)).imp (fun h => hU h hx) fun h => hU ⟨hf, h⟩ hx)
    ⟨p₀, mem_univ _, hU H.one_mem (base_mem_tile a p₀ R)⟩
    ⟨g p₀, mem_univ _, hU ⟨hg, hgH⟩ (by
      rw [IsometryEquiv.inv_apply_self]
      exact base_mem_tile a p₀ R)⟩
  obtain ⟨⟨f, hf⟩, hfx⟩ := mem_iUnion.1 hx
  obtain ⟨⟨h, hh, hhH⟩, hhx⟩ := mem_iUnion.1 hx'
  refine hhH ?_
  rw [← mul_inv_cancel_left f h]
  refine H.mul_mem hf (Subgroup.subset_closure ⟨Γ.mul_mem (Γ.inv_mem (hH hf)) hh, _, hfx, ?_⟩)
  rwa [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Disjoint balls of one radius in a hyperbolic 3-manifold of finite volume are bounded in
number. -/
theorem exists_card_le_of_volume_lt_top (hS : S.volume < ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ s : Finset UpperHalfSpace,
      (∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ S.Γ, dist (g x) y < 2 * r → x = y ∧ g = 1) → s.card ≤ N := by
  set o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt
    (isOpen_ball.measure_pos volume (nonempty_ball (x := o).2 hr)).ne' hS.ne
  refine ⟨N, fun s hs => ?_⟩
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ S.Γ, ∀ p ∈ ball x r, g p ∈ ball y r → x = y ∧ g = 1 := by
    intro x hx y hy g hg p hp hq
    refine hs x hx y hy g hg ((dist_triangle (g x) (g p) y).trans_lt ?_)
    rw [g.dist_eq, dist_comm, two_mul]
    exact add_lt_add hp hq
  by_contra! hcard
  refine (hN.trans_le ?_).not_ge (le_iSup₂_of_le (⋃ x ∈ s, ball x r)
    ⟨s.measurableSet_biUnion fun _ _ => measurableSet_ball, fun g hg hne => ?_⟩ le_rfl)
  · rw [measure_biUnion_finset (fun x hx y hy hne => Set.disjoint_left.2 fun p hp hq =>
        hne (key x hx y hy 1 S.Γ.one_mem p hp hq).1) fun _ _ => measurableSet_ball,
      Finset.sum_congr rfl fun x _ => UpperHalfSpace.volume_ball_eq x o r, Finset.sum_const,
      nsmul_eq_mul]
    gcongr
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hgp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨y, hy, hgp⟩ := mem_iUnion₂.1 hgp
    exact hne (key x hx y hy g hg p hp hgp).2

variable {S}

/-- The group of a complete hyperbolic 3-manifold of finite volume is a torsion-free lattice. -/
theorem isTorsionFreeLattice_of_volume_lt_top (hS : S.volume < ⊤) :
    IsTorsionFreeLattice S.modelGroup := by
  classical
  set ι := upperHalfSpaceIsometryEquiv
  refine ⟨S.free_modelGroup, S.finite_dist_le_modelGroup, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := exists_card_le_of_volume_lt_top S hS (half_pos hδ)
  refine ⟨N, fun s h1 h2 => ?_⟩
  rw [← Finset.card_image_of_injective s ι.symm.injective]
  refine hN _ fun x' hx' y' hy' g hg h => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  have hd : dist (conjUpperHalfSpace g x) y < δ := by
    rw [← ι.symm.dist_eq, ← ι.apply_symm_apply x, conjUpperHalfSpace_apply, ι.symm_apply_apply]
    linarith
  obtain rfl : x = y := by_contra fun hne => hd.not_ge (h2 x hx y hy hne _ ⟨g, hg, rfl⟩)
  exact ⟨rfl, by_contra fun hne => hd.not_ge (h1 x hx _ ⟨g, hg, rfl⟩ fun h =>
    hne (CompleteStructure.conjUpperHalfSpace_inj (h.trans (map_one _).symm)))⟩

/-- **The group of a complete hyperbolic 3-manifold of finite volume is finitely generated.** -/
theorem fg_of_volume_lt_top (hS : S.volume < ⊤) : Group.FG S.Γ := by
  have : Group.FG (S.Γ.map conjUpperHalfSpace) := (Group.fg_iff_subgroup_fg _).2
    (fg_of_isTorsionFreeLattice two_ne_zero (isTorsionFreeLattice_of_volume_lt_top hS))
  let e := S.Γ.equivMapOfInjective conjUpperHalfSpace
    fun _ _ => CompleteStructure.conjUpperHalfSpace_inj
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

end Published3.Links.LatticeGroup
