/-
Lemmas only: layered chains of lattice squares on a curve as layered systems of tiles.
-/
import Canon.Lemmas.Grid.CubicalTiles.Curve
import Canon.Lemmas.Grid.TileSurface.LayeredSystem

/-!
# Layered chains of squares

Let a lattice curve be recorded by a diagram `G` and let signed squares with levels have all
vertices on the curve, those of level `0` bounded by the curve.  If in each level the boundary
vanishes off the edges of the curve and of the lower levels, and some weights of the level make
every other edge of it positive, read from the even to the odd end, the tiles of the squares are a
layered system of `G` (`Grid.Cubical.Records.exists_isLayeredSystem`).  With the two counts of
states this gives the greatest grading of nonzero hat homology
(`Grid.Cubical.Records.isGreatest_nontrivial_gridHomology`).
-/

open scoped DirectSum Manifold

namespace Grid

/-- Exactly the corners of a tile have a nonzero corner sign. -/
theorem isTileCorner_iff_cornerChain_ne_zero {n : ℕ} (T : RectB n) (p : Fin n × Fin n) :
    IsTileCorner T p ↔ cornerChain T p ≠ 0 := by
  refine ⟨fun h => ?_, fun h => by_contra fun hp => h (cornerChain_eq_zero hp)⟩
  have h₁ := T.left_ne_right
  have h₂ := T.bottom_ne_top
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [cornerChain, cornerSum, h₁, h₁.symm, h₂, h₂.symm]

namespace Cubical

variable {ι : Type*} [Fintype ι]

/-- Signed squares with levels and weights over a curve: those of level `0` are bounded by the
curve, and each level is balanced and positively weighted off the edges of the curve and of the
lower levels. -/
structure IsLayers (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (a : ι → ℤ) (lev : ι → ℕ) : Prop where
  /-- The squares of level `0` are bounded by the curve. -/
  boundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0),
    (τ t : ℤ) * (sq t).boundary u v = curveChain S next u v
  /-- The boundary of each level vanishes off the curve and the lower levels. -/
  balanced : ∀ j u v, curveChain S next u v = 0 →
    (∀ t, lev t < j → (sq t).boundary u v = 0) →
      ∑ t ∈ Finset.univ.filter (fun t => lev t = j), (τ t : ℤ) * (sq t).boundary u v = 0
  /-- The weights of each level are positive on its other edges, from the even to the odd end. -/
  weights : ∀ j u v, u.level % 2 = 0 → curveChain S next u v = 0 →
    (∀ t, lev t < j → (sq t).boundary u v = 0) →
      (∃ t, lev t = j ∧ (sq t).boundary u v ≠ 0) →
        0 < ∑ t ∈ Finset.univ.filter (fun t => lev t = j), a t * (sq t).boundary u v

/-- Layers of squares with all vertices on the curve. -/
structure IsLayeredChain (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (a : ι → ℤ) (lev : ι → ℕ) : Prop extends IsLayers S next sq τ a lev where
  /-- The vertices of the squares are on the curve. -/
  mem : ∀ t, (sq t).base ∈ S ∧ (sq t).middle₁ ∈ S ∧ (sq t).middle₂ ∈ S ∧ (sq t).top ∈ S

variable {n : ℕ} {cols rows : Fin n → Vertex} {G : Diagram n} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}

open Classical in
/-- **Layered squares are layered tiles.** -/
theorem Records.exists_isLayeredSystem (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hc : IsLayeredChain S next sq τ a lev) :
    ∃ (T : ι → RectB n) (σ : ι → ℤˣ) (a' : ι → ℤ), (∀ t, (sq t).IsTileOf cols rows (T t)) ∧
      (∀ t p, (σ t : ℤ) * cornerChain (T t) p =
        -((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2))) ∧
      G.IsLayeredSystem T σ a' lev := by
  choose T hT using fun t => h.exists_isTileOf (hc.mem t)
  choose ε hε using fun t => (hT t).exists_cornerChain_eq h.straightened h.bipartite
  have hee : ∀ t, (ε t : ℤ) * (ε t : ℤ) = 1 := fun t => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hσ : ∀ t p, ((-(τ t * ε t) : ℤˣ) : ℤ) * cornerChain (T t) p =
      -((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2)) := fun t p => by
    rw [hε t p, Units.val_neg, Units.val_mul]
    linear_combination
      (-((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2))) * hee t
  have hcorner : ∀ t p, IsTileCorner (T t) p ↔ (sq t).boundary (cols p.1) (rows p.2) ≠ 0 :=
    fun t p => by
    rw [isTileCorner_iff_cornerChain_ne_zero, hε t p, mul_ne_zero_iff]
    exact and_iff_right (Units.ne_zero _)
  have hcells : ∀ j p, p ∉ layeredCells G T lev j → curveChain S next (cols p.1) (rows p.2) = 0 ∧
      ∀ t, lev t < j → (sq t).boundary (cols p.1) (rows p.2) = 0 := fun j p hp => by
    simp only [layeredCells, Diagram.markCells, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_exists, not_and, hcorner, ne_eq, Classical.not_not] at hp
    exact ⟨by rw [h.curveChain_eq, if_neg hp.1.2, if_neg hp.1.1, sub_zero], hp.2⟩
  refine ⟨T, fun t => -(τ t * ε t), fun t => (ε t : ℤ) * a t, hT, hσ,
    not_inTileBlock_corner h.straightened hT, fun t p hp => ?_, fun p => ?_, fun j p hp => ?_,
    fun j p hp hex => ?_⟩
  · obtain ⟨i, k⟩ := p
    have hk : G.X i = k ∨ G.O i = k := hp
    refine (hT t).not_inTileBlock h.straightened ?_
    rcases hk with rfl | rfl
    · exact (h.isEdgeCell hcv i).2
    · exact (h.isEdgeCell hcv i).1
  · rw [Finset.sum_congr rfl fun t _ => hσ t p, Finset.sum_neg_distrib, hc.boundary,
      h.curveChain_eq, neg_sub]
  · obtain ⟨h₁, h₂⟩ := hcells j p hp
    rw [Finset.sum_congr rfl fun t _ => hσ t p, Finset.sum_neg_distrib, hc.balanced j _ _ h₁ h₂,
      neg_zero]
  · obtain ⟨h₁, h₂⟩ := hcells j p hp
    obtain ⟨t, ht, hcp⟩ := hex
    have := hc.weights j _ _ (h.bipartite.cols_level _) h₁ h₂ ⟨t, ht, (hcorner t p).1 hcp⟩
    refine lt_of_lt_of_eq this (Finset.sum_congr rfl fun t _ => ?_)
    rw [hε t p]
    linear_combination (-(a t * (sq t).boundary (cols p.1) (rows p.2))) * hee t

open Classical in
/-- **The greatest grading of hat homology from layered squares.**  A layered chain of squares on
a curve of `2 n` vertices recorded by a diagram `G` of the knot, with `R` squares of level `0`,
`R - n + 1 = 2 g`, whose tiles have both signed counts nonzero, makes `g` the greatest Alexander
grading of nonzero hat homology of every diagram of the knot. -/
theorem Records.isGreatest_nontrivial_gridHomology
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (h : Records G cols rows S next) (hcv : IsCurve S next)
    (hc : IsLayeredChain S next sq τ a lev) {g : ℤ}
    (hg : ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - n + 1 = 2 * g)
    (hcount : ∀ (T : ι → RectB n) (σ : ι → ℤˣ), (∀ t, (sq t).IsTileOf cols rows (T t)) →
      (∀ t p, (σ t : ℤ) * cornerChain (T t) p =
        -((τ t : ℤ) * (sq t).boundary (cols p.1) (rows p.2))) →
      (∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
          (Equiv.Perm.sign x : ℤ) ≠ 0) ∧
        ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T (fun t => -σ t) Set.univ),
          (Equiv.Perm.sign x : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S' : SignAssignment m) (i : Fin m) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G'.gridHomology ℤ S'.sign {i} d fun _ => (t : ℚ))}
      g := by
  obtain ⟨T, σ, a', hT, hσ, hsys⟩ := h.exists_isLayeredSystem hcv hc
  obtain ⟨hp, hn⟩ := hcount T σ hT hσ
  exact hsys.isGreatest_nontrivial_gridHomology hK hg hp hn G' hK' S' i

end Cubical

end Grid
