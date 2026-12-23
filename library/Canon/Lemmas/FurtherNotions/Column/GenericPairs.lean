/-
General position of the vertical segments of a column against isotopies of bands.
-/
import Canon.Lemmas.FurtherNotions.Column.Lines
import Canon.Lemmas.Skein.Relative.IsoStep

/-!
# Isotopies of relative framed links and the cocores of the dent

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  A family of subsets `κ w` of `W`,
each contained in the vertical line over a point `p w`, is in general position with respect to the
isotopies of bands of every region (`Skein.HasGenericPairs`) as soon as the points `p w` fill an
open subset of the plane.  This is the case of the cocores `FurtherNotions.Column.cocore Φ w` of the
dent, `w` in the open unit disc.

So two relative framed links of a region of `W`, each of which misses a cocore, and which are
isotopic in the region, are joined by a finite chain of isotopies of bands each of which misses one
cocore (`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink`), provided the region has
junctions (`Skein.HasJunctions`).

## Main results

* `FurtherNotions.Column.IsColumn.hasGenericPairs_of_subset`: general position of subsets of vertical
  lines.
* `FurtherNotions.Column.IsColumn.hasGenericPairs`: general position of the cocores of the dent.
-/

open Set Function Skein
open scoped Manifold ContDiff

namespace FurtherNotions.Column.IsColumn

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- **General position of subsets of vertical lines.**  Let `Φ` be a column in a three-manifold `W`,
and let `κ w` be a subset of the vertical line over the point `p w`, where the points `p w` fill an
open subset of the plane.  Then the sets `κ w` are in general position with respect to the isotopies
of bands of every region `N`. -/
theorem hasGenericPairs_of_subset [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) (N : Set W)
    {k : ℕ} (ξ : Fin k → ℝ → W) {ι : Type*} {κ : ι → Set W} {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : (interior (range p)).Nonempty) (hκ : ∀ w, κ w ⊆ line Φ (p w)) :
    HasGenericPairs I N ξ κ := by
  intro n m b a hb ha _
  obtain ⟨w₁, hw₁, w₂, hw₂, -, hpair, hT⟩ := hΦ.exists_pair_cores_forall_not hb ha
    isOpen_interior hp isOpen_interior hp
  obtain ⟨v₁, rfl⟩ := interior_subset hw₁
  obtain ⟨v₂, rfl⟩ := interior_subset hw₂
  -- a centre line which meets `κ v` meets the vertical line over `p v`
  have hmeet : ∀ (u : ℝ) (v : ι), ¬Disjoint (relCoreSet (b u) (a u)) (κ v) →
      (∃ i s, b u i (s, 0) ∈ line Φ (p v)) ∨
        ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a u j (s, 0) ∈ line Φ (p v) := by
    intro u v hnd
    obtain ⟨x, hx, hxκ⟩ := not_disjoint_iff.1 hnd
    rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
    · exact Or.inl ⟨i, s, hκ v hxκ⟩
    · exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, hκ v hxκ⟩
  have hends : ∀ u ∈ ({0, 1} : Set ℝ),
      Disjoint (relCoreSet (b u) (a u)) (κ v₁ ∪ κ v₂) := by
    intro u hu
    rw [disjoint_union_right]
    obtain ⟨hbu, hau⟩ := hT u hu
    constructor
    · by_contra hnd
      rcases hmeet u v₁ hnd with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
      · exact (hbu i s).1 h
      · exact (hau j s hs).1 h
    · by_contra hnd
      rcases hmeet u v₂ hnd with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
      · exact (hbu i s).2 h
      · exact (hau j s hs).2 h
  refine ⟨v₁, v₂, fun u _ => ?_, hends 0 (by simp), hends 1 (by simp)⟩
  by_contra hnot
  rw [not_or] at hnot
  exact hpair u ⟨hmeet u v₁ hnot.1, hmeet u v₂ hnot.2⟩

/-- **General position of the cocores of the dent.**  The cocores `{w} × [3/4, 1]`, `w` in the open
unit disc, are in general position with respect to the isotopies of bands of every region. -/
theorem hasGenericPairs [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) :
    HasGenericPairs I N ξ fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => cocore Φ w := by
  refine hΦ.hasGenericPairs_of_subset N ξ (p := Subtype.val) ?_ fun w => cocore_subset_line Φ w
  rw [Subtype.range_coe, Metric.isOpen_ball.interior_eq]
  exact ⟨0, Metric.mem_ball_self one_pos⟩

end FurtherNotions.Column.IsColumn
