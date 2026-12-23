import Canon.Lemmas.FurtherNotions.SingularManifold.WallSlides

/-!
# The collars of the walls of the cut-open strata

Near a wall the cut-open stratum is the product of the wall with the half-line of the radial
coordinate, with the structure that the links give.

## Main results

* `ConeMaps.CollarSystem.mem_core_iff`: the points of the cones that belong to the cut-open stratum.
* `ConeMaps.CollarSystem.IsBody.isCollared`: the collars of the walls.
-/

open Bundle HigherBord Set Function

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ} {i : Fin k}
  {j : Fin (k + 1)} (h : (j : ℕ) ≤ i)

/-- A point of a cone is in the core exactly when its distance is at least `a / 2`, the point
beneath is in the core and the point of the link is as far off the walls of the link. -/
theorem mem_core_iff {x : S.linkPoints i (linkIdx h)} (hx : x ∈ S.openLinkPoints i (linkIdx h))
    {t : ℝ} (h0 : 0 < t) (ht : t < 4 * C.a) {y : S.Stratum j}
    (hy : y.1 = S.cone i (t, .mk (linkIdx h) x)) : y ∈ C.core j ↔
      C.a / 2 ≤ t ∧ x.1.2 ∈ C.core i.succ ∧ ∀ q < (i : ℕ) - j, C.a / 2 ≤ x.1.1 q := by
  have ha := C.pos
  obtain ⟨h1, h2, -⟩ := C.apply_cone i j h ⟨x.1.2⟩ x hx t h0 ht y hy
  have hgt : ∀ i' : Fin k, i < i' → C.height i' i.succ x.1.2 = C.height i' j y := fun i' hi => by
    rw [← h2]
    exact C.height_foot i' i j h hi _ y (h1.trans_lt ht)
  have hlt : ∀ (i' : Fin k) (h' : (j : ℕ) ≤ i') (hi : i' < i), C.a / 2 ≤ C.height i' j y ↔
      C.a / 2 ≤ x.1.1 (radialCoord i i') := fun i' h' hi => by
    rw [(C.height_link i i' j h' hi x hx t h0 ht y hy).1, le_min_iff]
    exact and_iff_left (by linarith)
  constructor
  · refine fun H => ⟨h1 ▸ H i h, fun i' hi => (H i' ?_).trans_eq (hgt i' hi).symm, fun q hq => ?_⟩
    · exact h.trans (Nat.le_of_lt hi)
    · obtain ⟨i', hi, rfl⟩ : ∃ i' : Fin k, ((j : ℕ) ≤ i' ∧ i' < i) ∧ radialCoord i i' = q :=
        ⟨⟨i - 1 - q, by omega⟩, ⟨by simp only; omega, Fin.lt_def.2 (by simp only; omega)⟩, by
          simp only [radialCoord]; omega⟩
      exact (hlt i' hi.1 hi.2).1 (H i' hi.1)
  · rintro ⟨H1, H2, H3⟩ i' h'
    rcases lt_trichotomy i' i with hi | rfl | hi
    · exact (hlt i' h' hi).2 (H3 _ (by simp only [radialCoord]; omega))
    · exact H1.trans_eq h1.symm
    · exact (H2 i' hi).trans_eq (hgt i' hi)

/-- Near a wall the cut-open stratum is the product with the half-line. -/
theorem IsBody.mem_graph_iff (hS : S.IsSingularManifold) (B : C.IsBody r β)
    {z : X.toStructuredShape.Graph j 0} (hz : z.1.1.1 (radialCoord k i) < C.a) :
    z ∈ C.graph β r j ↔ z ∈ X.toStructuredShape.coneGraph i (linkIdx h) (C.graph β r i.succ)
      (C.wallGraph β r h) := by
  have ha := C.pos
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hlt : C.height i j w.1 < C.a := by
      refine (levelOff_lt_iff ha (by linarith)).1 (not_le.1 fun hle => hz.not_ge ?_)
      exact ((B.cut_fst_radialCoord h w).trans (stretch_of_le hle)).ge.trans' hle
    have h0 := C.height_pos i j w.1
    obtain ⟨x, hx, hy⟩ := C.exists_cone i j h w.1 (by linarith)
    obtain ⟨u, b, v, hv⟩ := hS.exists_mem_link (j := linkIdx h) (y := w.1) hx h0
      ((hlt.trans (by linarith)).trans (C.lt_width _)) hy w.2
    obtain ⟨h1, h2, h3⟩ := (mem_core_iff h hx h0 (by linarith) hy).1 hw
    obtain ⟨w₀, hw₀, hv₀⟩ := exists_cone_vector h hS hx h0 hlt (half_pos ha) (half_lt_self ha) hy
      hv 0
    have hs : ∀ {t : ℝ}, C.a / 2 ≤ t → 0 ≤ stretch C.a t := fun ht =>
      le_min (by linarith) (by linarith)
    have hoff : C.offWalls (i - j) (mapFirst (stretch C.a) (i - j) x.1.1) = x.1.1 := by
      funext q
      unfold offWalls mapFirst
      split_ifs
      · exact squeeze_stretch
      · rfl
    have hE : (((mapFirst (stretch C.a) (i - j) x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)),
        S.frame j w) ∈ X.link i (linkIdx h) := by
      refine (C.offWalls_mem_link h fun q hq => ?_).1 (hoff.symm ▸ hv)
      rw [mapFirst, if_pos hq]
      exact hs (h3 q hq)
    have hc := B.cut_cone_eq_add h hS hx (hs h1) ((min_le_left _ _).trans_lt hlt) hw₀
      (by rw [squeeze_stretch]; exact hy) hv₀ hv
    refine ⟨_, ⟨⟨x.1.2, v⟩, h2, rfl⟩, _, hE, _, ⟨⟨x.1.2, v⟩, (_, u), w₀, h2,
      ⟨_, hE, Prod.ext (S.proj_frame _ _) rfl⟩, ?_, rfl⟩, _, b, hs h1, rfl,
      Prod.ext (congrArg Prod.fst hc :) rfl, Prod.ext (congrArg Prod.snd hc :) rfl, rfl⟩
    simp only [IsWallVector, hoff]
    exact ⟨⟨x.2, hw₀⟩, hv₀⟩
  · rintro ⟨_, ⟨v', -, rfl⟩, ⟨⟨q, b', y⟩, z'⟩, hE, p, ⟨v, q', w, hv, -, ⟨⟨hq, hwc⟩, hwl⟩, e⟩, t, b,
      ht0, hb, h1, h2, h3⟩
    obtain rfl : v' = v := B.injective_cut i.succ (Prod.ext (congrArg (fun g => g.1.1.1.1) e)
      (congrArg (fun g => g.1.1.2.1) e))
    obtain rfl : q = q' := congrArg (fun g => g.1.2) e
    obtain rfl : p = C.cut β r j w := congrArg Prod.snd e
    obtain ⟨rfl, rfl⟩ : b' = b ∧ y = S.frame i.succ v' := Prod.ext_iff.1 hb
    have he : ∀ p < (i : ℕ) - j, 0 ≤ q.1 p := fun p hp => nonneg_of_mem_linkVectors ⟨_, hE, rfl⟩ hp
    have hx := offWalls_mem_openLinkPoints h he hq
    have ht : t < C.a := by
      refine hz.trans_eq' ?_
      rw [h1]
      change (Pi.single (radialCoord k i) t + (C.cut β r j w).1 : ℕ → ℝ) _ = t
      rw [Pi.add_apply, Pi.single_eq_same, B.cut_fst_radialCoord h,
        C.height_eq h hx (half_pos ha) (by linarith) hwc, levelOff_of_le ha (by linarith),
        ← squeeze_zero ha.le, stretch_squeeze, add_zero]
    have h0 := half_le_squeeze (a := C.a) ht0
    obtain ⟨w', hw', hv'⟩ := exists_cone_vector h hS hx (half_pos ha) (half_lt_self ha)
      (by linarith) (squeeze_lt ht) hwc hwl b'
    have hc := B.cut_cone_eq_add h hS hx ht0 ht hwc hw' hwl hv'
    refine ⟨w', (mem_core_iff h hx (by linarith) ((squeeze_lt ht).trans (by linarith)) hw').2
      ⟨h0, hv, fun p hp => ?_⟩, ?_⟩
    · change _ ≤ C.offWalls (i - j) q.1 p
      rw [offWalls, mapFirst, if_pos hp]
      exact half_le_squeeze (he p hp)
    · rw [hc]
      exact Prod.ext (Prod.ext h1 h2)
        (h3.trans (X.eq_of_mem_link ((C.offWalls_mem_link h he).2 hE) hv'))

/-- **The collars of the walls.** -/
theorem IsBody.isCollared (hS : S.IsSingularManifold) (B : C.IsBody r β) {i : Fin k}
    {j : Fin ((i : ℕ) + 1)} :
    X.toStructuredShape.IsCollared i j (fun _ => C.a) (C.graph β r i.succ)
      (C.graph β r (linkCodim j))
      (C.wallGraph β r (j := linkCodim j) (Nat.lt_succ_iff.1 j.isLt)) := fun _ hz =>
  B.mem_graph_iff (j := linkCodim j) _ hS hz

end ConeMaps.CollarSystem

end CobordismSingularities
