import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Cusps
import Canon.Lemmas.Links.Hyperbolic.CuspVolume
import Canon.Lemmas.Links.Hyperbolic.TorsionFreeLattice
import Canon.Lemmas.Links.Proofs.Hyperbolic.CuspSystem

/-!
# Torsion-free lattices of hyperbolic isometries by their thick part

A torsion-free lattice of the isometry group of hyperbolic space is a discrete subgroup `Γ` without
torsion that has finite covolume. The library has this notion twice.
`Published.Hyperbolic.IsTorsionFreeLattice` uses the finite invariant measure of the quotient of the
isometry group. `Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice` does not use the volume: `Γ` acts
freely and properly discontinuously, and for each `δ > 0` there is a bound on the number of points
that `Γ` moves by at least `δ` and whose orbits have distances at least `δ`. Both are the same in
all dimensions.

If `Γ` has finite covolume, the balls of radius `δ / 2` about such points are disjoint in the orbit
space, so that there are finitely many. Conversely, the bounds imply that `Γ` has a cusp system, and
the orbit space of a group with a cusp system has finite volume. On the hyperbolic line `Γ` consists
of translations, and the orbit space is compact.

## Main results

* `Published.Links.TorsionFreeLattice.isTorsionFreeLattice_iff`: the two notions agree.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel MeasureTheory Metric Set
open scoped ENNReal

namespace Published.Links.TorsionFreeLattice

variable {n : ℕ}

/-- If finitely many elements of a group move a point by a bounded amount, then the group acts
properly discontinuously. -/
theorem properlyDiscontinuousSMul {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {x : HalfSpaceModel n} (h : ∀ r : ℝ, {g | g ∈ Γ ∧ dist (g x) x ≤ r}.Finite) :
    ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) := by
  rw [Subgroup.properlyDiscontinuousSMul_iff]
  intro K L hK hL
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x
  obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall x
  refine (h (r + s)).subset ?_
  rintro g ⟨hg, _, ⟨y, hy, rfl⟩, hz⟩
  refine ⟨hg, (dist_triangle _ (g y) _).trans (add_le_add ?_ (hs hz))⟩
  rw [g.dist_eq, dist_comm]
  exact hr hy

/-- If a set of finite volume meets each orbit, then the points that are moved by at least `δ` and
whose orbits have distances at least `δ` are bounded in number. -/
theorem exists_card_le {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    [ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)] {D : Set (HalfSpaceModel n)}
    (hD : Published.Hyperbolic.hyperbolicVolume D < ∞) (hcov : ∀ x, ∃ γ ∈ Γ, γ x ∈ D) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ s : Finset (HalfSpaceModel n),
      (∀ x ∈ s, ∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g x) x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g ∈ Γ, δ ≤ dist (g x) y) → s.card ≤ N := by
  let _ : MeasurableSpace (HalfSpaceModel n) := borel _
  have : BorelSpace (HalfSpaceModel n) := ⟨rfl⟩
  let μ := Published.Hyperbolic.volumeMeasure n
  let o : HalfSpaceModel n := mk' 0 1 one_pos
  have hcount : Countable Γ := by
    refine Set.Countable.to_subtype (((countable_iUnion fun k : ℕ =>
      (CuspSystem.finite_setOf_dist_le (Γ := Γ) o k).countable)).mono fun g hg => ?_)
    exact mem_iUnion.2 ((exists_nat_ge _).imp fun k hk => ⟨hg, hk⟩)
  have hinv : SMulInvariantMeasure Γ (HalfSpaceModel n) μ :=
    ⟨fun g s hs => (Published.Hyperbolic.measurePreserving_volumeMeasure g.1).measure_preimage
      hs.nullMeasurableSet⟩
  have hsmul : MeasurableConstSMul Γ (HalfSpaceModel n) := ⟨fun g => g.1.continuous.measurable⟩
  have hball : ∀ x, μ (ball x (δ / 2)) = μ (ball o (δ / 2)) := fun x => by
    obtain ⟨g, hg⟩ := Published.Hyperbolic.exists_apply_eq o x
    rw [Published.Hyperbolic.volumeMeasure_apply, Published.Hyperbolic.volumeMeasure_apply,
      ← Published.Hyperbolic.hyperbolicVolume_image g (ball o _), g.image_ball, hg]
  have h0 : μ (ball o (δ / 2)) ≠ 0 := by
    rw [Published.Hyperbolic.volumeMeasure_apply]
    exact (Published.Hyperbolic.hyperbolicVolume_pos isOpen_ball
      (nonempty_ball.2 (half_pos hδ))).ne'
  rw [← Published.Hyperbolic.volumeMeasure_apply] at hD
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 hD.ne
  refine ⟨N, fun s h1 h2 => ?_⟩
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ g ∈ Γ, ∀ p ∈ ball x (δ / 2), g p ∈ ball y (δ / 2) →
      x = y ∧ g = 1 := fun x hx y hy g hg p hp hgp => by
    have hd : dist (g x) y < δ := by
      have h3 := dist_triangle (g x) (g p) y
      rw [g.dist_eq, dist_comm x p] at h3
      linarith [mem_ball.1 hp, mem_ball.1 hgp]
    obtain rfl : x = y := by_contra fun hne => hd.not_ge (h2 x hx y hy hne g hg)
    exact ⟨rfl, by_contra fun hne => hd.not_ge (h1 x hx g hg hne)⟩
  have hle := measure_le_of_forall_disjoint_of_covers (G := Γ) (μ := μ)
    (B := ⋃ x ∈ s, ball x (δ / 2)) (s.measurableSet_biUnion fun x _ => measurableSet_ball)
    (fun g hg => disjoint_left.2 ?_) (measurableSet_toMeasurable μ D) fun x =>
      let ⟨γ, hγ, hx⟩ := hcov x
      ⟨⟨γ, hγ⟩, subset_toMeasurable μ D hx⟩
  · rw [measure_toMeasurable, measure_biUnion_finset (fun x hx y hy hne => disjoint_left.2
      fun p hp hq => hne (key x hx y hy 1 (one_mem _) p hp hq).1) fun x _ => measurableSet_ball,
      Finset.sum_congr rfl fun x _ => hball x, Finset.sum_const, nsmul_eq_mul] at hle
    by_contra! hs
    refine (hN.trans_le (le_trans ?_ hle)).false
    gcongr
  · rintro _ ⟨p, hp, rfl⟩ hgp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨y, hy, hgp⟩ := mem_iUnion₂.1 hgp
    exact hg (Subtype.ext (key x hx y hy g g.2 p hp hgp).2)

/-- On the hyperbolic line, the elements of a torsion-free lattice move all points by the same
amount. -/
theorem dist_apply_eq {Γ : Subgroup (HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0)}
    (hΓ : IsTorsionFreeLattice Γ) {g : HalfSpaceModel 0 ≃ᵢ HalfSpaceModel 0} (hg : g ∈ Γ)
    (x y : HalfSpaceModel 0) : dist (g x) x = dist (g y) y := by
  by_cases hg1 : g = 1
  · rw [hg1, IsometryEquiv.coe_one, id, id, dist_self, dist_self]
  have hinf : boundaryMap g OnePoint.infty = OnePoint.infty := by
    obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hΓ.free hΓ.finite_le hg hg1
    rw [mem_fixedBoundary] at hξ
    by_contra hne
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h : ξ = OnePoint.infty => hne (h ▸ hξ)
    have h1 := boundaryMap_symm_apply g OnePoint.infty
    rw [← hv, Subsingleton.elim v w, ← hξ, boundaryMap_symm_apply] at h1
    exact OnePoint.coe_ne_infty w h1
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity_of_boundaryMap_infty hinf
  have h : ∀ z : HalfSpaceModel 0,
      Real.cosh (dist (similarity s hs L b z) z) = 1 + (s - 1) ^ 2 / (2 * s) := fun z => by
    have hz : 0 < z.height := height_pos' z
    rw [cosh_dist_horiz, Subsingleton.elim (horiz (similarity s hs L b z)) (horiz z), sub_self,
      norm_zero, height_similarity]
    field_simp
    ring
  exact Real.cosh_strictMonoOn.injOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)
    ((h x).trans (h y).symm)

/-- A set of finite volume meets each orbit of a torsion-free lattice. -/
theorem exists_hyperbolicVolume_lt_top {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hΓ : IsTorsionFreeLattice Γ) :
    ∃ D, Published.Hyperbolic.hyperbolicVolume D < ∞ ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ D := by
  let o : HalfSpaceModel n := mk' 0 1 one_pos
  have := properlyDiscontinuousSMul (hΓ.finite_le o)
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨e, he, h⟩ := CuspSystem.exists_lt_dist hΓ.free (isCompact_singleton (x := o))
    obtain ⟨R, -, hR⟩ := hΓ.exists_radius o he
    refine ⟨closedBall o R, Published.Hyperbolic.hyperbolicVolume_lt_top (isCompact_closedBall o R),
      fun x => ?_⟩
    obtain ⟨g, hg, hx⟩ := hR x fun g hg hg1 =>
      (h g hg hg1 o rfl).le.trans_eq (dist_apply_eq hΓ hg o x)
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    rwa [mem_closedBall, ← g.dist_eq, show g (g⁻¹ x) = x from g.apply_symm_apply x]
  · obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem hn o
    obtain ⟨s, hs, -, h⟩ := CuspSystem.exists_isCuspSystem hc
    exact h.exists_hyperbolicVolume_lt_top hn

/-- **Torsion-free lattices.** For a group of isometries of hyperbolic space,
`Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice` and `Published.Hyperbolic.IsTorsionFreeLattice`
mean the same. -/
theorem isTorsionFreeLattice_iff (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    IsTorsionFreeLattice Γ ↔ Published.Hyperbolic.IsTorsionFreeLattice Γ := by
  rw [Published.Hyperbolic.isTorsionFreeLattice_iff]
  exact ⟨fun h => ⟨properlyDiscontinuousSMul (h.finite_le (mk' 0 1 one_pos)), h.free,
    exists_hyperbolicVolume_lt_top h⟩, fun ⟨_, h, _, hD, hcov⟩ =>
      ⟨h, CuspSystem.finite_setOf_dist_le, fun _ => exists_card_le hD hcov⟩⟩

end Published.Links.TorsionFreeLattice
