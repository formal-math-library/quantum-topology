/-
Faces of a combinatorial map that are discs in its surface.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Cells
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Sectors

/-!
# Faces that are discs

A face of a combinatorial map is a polygon if its corners are different vertices and no edge has it
on both sides.  Then the closed face is a disc in the surface of the map: its triangles are glued
like the sectors of the disc.

## Main definitions

* `FurtherTheory.MapSurface.IsPolygon`: the faces that are polygons.

## Main results

* `FurtherTheory.MapSurface.IsPolygon.exists_chart`: the closed face is a disc, with its vertices
  equally spaced on the circle.
* `FurtherTheory.MapSurface.exists_faceChart`: this holds for the shaded faces of a medial map.
-/

open Equiv Equiv.Perm Set Metric Function Topology

namespace FurtherTheory.MapSurface

open Polygon

variable {Dart Vertex Edge Face : Type*} [Finite Dart] {P : CombinatorialMapB Dart Vertex Edge Face}
  {b : Dart}

/-- The number of darts of the face of `b`. -/
noncomputable abbrev numSides (P : CombinatorialMapB Dart Vertex Edge Face) (b : Dart) : ℕ :=
  minimalPeriod P.dual.rot b

instance : NeZero (numSides P b) :=
  ⟨(minimalPeriod_pos_of_mem_periodicPts (P.dual.rot.injective.mem_periodicPts b)).ne'⟩

/-- The walk round a face returns after as many steps as the face has darts. -/
theorem pow_rot_eq_iff {k l : ℕ} :
    (P.dual.rot ^ k) b = (P.dual.rot ^ l) b ↔ k ≡ l [MOD numSides P b] := by
  rw [← iterate_eq_pow, ← iterate_eq_pow, ← iterate_mod_minimalPeriod_eq (n := k),
    ← iterate_mod_minimalPeriod_eq (n := l),
    iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ (NeZero.pos (numSides P b)))
      (Nat.mod_lt _ (NeZero.pos (numSides P b)))]
  rfl

/-- The walk round a face stays at the face. -/
theorem face_pow_rot (b : Dart) (k : ℕ) : P.face ((P.dual.rot ^ k) b) = P.face b :=
  (P.face_eq_iff _ _).2 (SameCycle.symm ⟨k, by rw [zpow_natCast]; rfl⟩)

/-- The walk round a face meets all its darts. -/
theorem exists_pow_rot_eq {d : Dart} (h : P.face d = P.face b) :
    ∃ k : Fin (numSides P b), (P.dual.rot ^ k.1) b = d := by
  obtain ⟨k, -, hk⟩ := ((P.face_eq_iff _ _).1 h.symm).exists_pow_eq'
  exact ⟨⟨k % numSides P b, Nat.mod_lt _ (NeZero.pos (numSides P b))⟩,
    (pow_rot_eq_iff.2 (Nat.mod_modEq _ _)).trans hk⟩

/-- A dart ends where the next dart of its face starts. -/
theorem vert_flip (d : Dart) : P.vert (P.flip d) = P.vert (P.dual.rot d) :=
  (P.vert_eq_iff _ _).2 ⟨-1, by rw [zpow_neg_one]; rfl⟩

/-- The face of the dart `b` is a **polygon**: its corners are different vertices, and no edge has
it on both sides. -/
structure IsPolygon (P : CombinatorialMapB Dart Vertex Edge Face) (b : Dart) : Prop where
  /-- The corners are different vertices. -/
  injOn_vert : InjOn P.vert {d | P.face d = P.face b}
  /-- The other side of an edge belongs to another face. -/
  face_flip_ne : ∀ d, P.face d = P.face b → P.face (P.flip d) ≠ P.face b

/-- The corners of a polygon have numbers up to full turns. -/
theorem IsPolygon.vert_pow_eq_iff (hb : IsPolygon P b) {k l : ℕ} :
    P.vert ((P.dual.rot ^ k) b) = P.vert ((P.dual.rot ^ l) b) ↔ k ≡ l [MOD numSides P b] := by
  rw [hb.injOn_vert.eq_iff (face_pow_rot b k) (face_pow_rot b l), pow_rot_eq_iff]

/-- A point of the triangle number `k` of the face of `b`. -/
noncomputable def facePoint (P : CombinatorialMapB Dart Vertex Edge Face) (b : Dart)
    (p : Fin (numSides P b) × stdSimplex ℝ (Fin 3)) : Surface P :=
  point P ((P.dual.rot ^ p.1.1) b) p.2

/-- The triangles of a polygon are glued like the sectors of the disc. -/
theorem IsPolygon.facePoint_eq_iff (hb : IsPolygon P b)
    {p q : Fin (numSides P b) × stdSimplex ℝ (Fin 3)} :
    facePoint P b p = facePoint P b q ↔ sectorPoint _ p = sectorPoint _ q := by
  obtain ⟨k, x⟩ := p
  obtain ⟨l, y⟩ := q
  have hnext (k l : ℕ) : (P.dual.rot ^ l) b = (P.rot⁻¹ * P.flip) ((P.dual.rot ^ k) b) ↔
      k + 1 ≡ l [MOD numSides P b] := by
    rw [← pow_rot_eq_iff, pow_succ']
    exact eq_comm
  have hend (k : ℕ) : P.vert (P.flip ((P.dual.rot ^ k) b)) = P.vert ((P.dual.rot ^ (k + 1)) b) := by
    rw [vert_flip, pow_succ']
    rfl
  have hx := sum_coord x
  have hy := sum_coord y
  have hx₀ := stdSimplex.zero_le x
  have hy₀ := stdSimplex.zero_le y
  rw [facePoint, facePoint, point_eq_point_iff, sectorPoint_eq_iff]
  simp only [hnext, hend]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, h', -⟩ | ⟨v, ⟨h₀, h⟩ | ⟨h₀, h⟩, ⟨h₁, h'⟩ | ⟨h₁, h'⟩⟩ |
      ⟨h, ⟨-, h'⟩ | ⟨h₀, h'⟩ | ⟨h₀, h'⟩⟩)
    · exact .inr (.inl (Prod.ext (Fin.ext ((pow_rot_eq_iff.1 h).eq_of_lt_of_lt k.2 l.2)) rfl))
    · exact .inl ⟨h, h'⟩
    · have hkl := hb.vert_pow_eq_iff.1 (h.trans h'.symm)
      exact .inr (.inl (Prod.ext (Fin.ext (hkl.eq_of_lt_of_lt k.2 l.2))
        (simplex_ext (by linarith) (by linarith [hx₀ 1, hx₀ 2, hy₀ 1, hy₀ 2]))))
    · exact .inr (.inr (.inr ⟨by linarith [hy₀ 0, hy₀ 2], by linarith [hx₀ 1, hx₀ 2],
        by linarith [hx₀ 1, hx₀ 2, hy₀ 0, hy₀ 2], hb.vert_pow_eq_iff.1 (h'.trans h.symm)⟩))
    · exact .inr (.inr (.inl ⟨by linarith [hx₀ 0, hx₀ 2], by linarith [hy₀ 1, hy₀ 2],
        by linarith [hx₀ 0, hx₀ 2, hy₀ 1, hy₀ 2], hb.vert_pow_eq_iff.1 (h.trans h'.symm)⟩))
    · have hkl := (hb.vert_pow_eq_iff.1 (h.trans h'.symm)).add_right_cancel' 1
      exact .inr (.inl (Prod.ext (Fin.ext (hkl.eq_of_lt_of_lt k.2 l.2))
        (simplex_ext (by linarith [hx₀ 0, hx₀ 2, hy₀ 0, hy₀ 2]) (by linarith))))
    · exact (hb.face_flip_ne _ (face_pow_rot b k) (h' ▸ face_pow_rot b l)).elim
    · exact .inr (.inr (.inl ⟨h₀, (h 1).trans h₀, (h 2).symm, h'⟩))
    · exact .inr (.inr (.inr ⟨h₀, (h 0).symm.trans h₀, h 2, h'⟩))
  · rintro (⟨h, h'⟩ | h | ⟨h₀, h₁, h₂, h₃⟩ | ⟨h₀, h₁, h₂, h₃⟩)
    · exact .inr (.inl ⟨h, h', (face_pow_rot b k).trans (face_pow_rot b l).symm⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inl ⟨rfl, rfl⟩
    · refine .inr (.inr (.inr ⟨fun i => ?_, .inr (.inl ⟨h₀, h₃⟩)⟩))
      fin_cases i
      exacts [(by linarith : y 0 = x 1), h₁.trans h₀.symm, h₂.symm]
    · refine .inr (.inr (.inr ⟨fun i => ?_, .inr (.inr ⟨h₀, h₃⟩)⟩))
      fin_cases i
      exacts [h₀.trans h₁.symm, (by linarith : y 1 = x 0), h₂]

/-- A closed polygon is a disc, in which its triangles are the sectors. -/
theorem IsPolygon.exists_isEmbedding (hb : IsPolygon P b) :
    ∃ χ : closedBall (0 : ℂ) 1 → Surface P, IsEmbedding χ ∧
      ∀ z p, χ z = facePoint P b p ↔ z.1 = sectorPoint _ p := by
  let s : C(Fin (numSides P b) × stdSimplex ℝ (Fin 3), closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨_, sectorPoint_mem p⟩, continuous_sectorPoint.subtype_mk sectorPoint_mem⟩
  have hs : Surjective s := fun z =>
    (exists_sectorPoint_eq (mem_closedBall_zero_iff.1 z.2)).imp fun p hp => Subtype.ext hp
  have hq : IsQuotientMap s := s.continuous.isClosedMap.isQuotientMap s.continuous hs
  have hc : Continuous (facePoint P b) := continuous_prod_of_discrete_left.2 fun k =>
    (continuous_quot_mk (r := Glued P)).comp
      (continuous_sigmaMk (σ := fun _ : Dart => stdSimplex ℝ (Fin 3)) (i := (P.dual.rot ^ k.1) b))
  have hf (p q) : s p = s q ↔ facePoint P b p = facePoint P b q :=
    Subtype.ext_iff.trans hb.facePoint_eq_iff.symm
  let χ := hq.lift ⟨_, hc⟩ fun p q => (hf p q).1
  have hχ (p) : χ (s p) = facePoint P b p :=
    DFunLike.congr_fun (hq.lift_comp ⟨_, hc⟩ fun p q => (hf p q).1) p
  refine ⟨χ, (χ.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding, fun z p => ?_⟩
  · obtain ⟨p, rfl⟩ := hs z
    obtain ⟨q, rfl⟩ := hs w
    rwa [hχ, hχ, ← hf] at h
  · obtain ⟨q, rfl⟩ := hs z
    rw [hχ, ← hf]
    exact Subtype.ext_iff

/-- **A closed polygon is a disc**, with its vertices equally spaced on the circle. -/
theorem IsPolygon.exists_chart (hb : IsPolygon P b) :
    ∃ χ : closedBall (0 : ℂ) 1 → Surface P, IsEmbedding χ ∧
      χ '' {z | ‖z.1‖ < 1} = openFace P (P.face b) ∧ range χ = closure (openFace P (P.face b)) ∧
      (∀ (k : ℕ) (z : closedBall (0 : ℂ) 1), z.1 = turn (numSides P b) k →
        χ z = vertex P (P.vert ((P.dual.rot ^ k) b))) ∧
      ∀ z v, χ z = vertex P v → ∃ k < numSides P b, z.1 = turn (numSides P b) k := by
  obtain ⟨χ, hχ, h⟩ := hb.exists_isEmbedding
  have hn := NeZero.pos (numSides P b)
  have hz (z : closedBall (0 : ℂ) 1) : ∃ p, z.1 = sectorPoint (numSides P b) p ∧
      χ z = facePoint P b p := by
    obtain ⟨p, hp⟩ := exists_sectorPoint_eq (n := numSides P b) (mem_closedBall_zero_iff.1 z.2)
    exact ⟨p, hp.symm, (h z p).2 hp.symm⟩
  have hp (p) : ∃ z : closedBall (0 : ℂ) 1, z.1 = sectorPoint (numSides P b) p ∧
      χ z = facePoint P b p := ⟨⟨_, sectorPoint_mem p⟩, rfl, (h _ p).2 rfl⟩
  have hvert (k : ℕ) (z : closedBall (0 : ℂ) 1) (hk : z.1 = turn (numSides P b) k) :
      χ z = vertex P (P.vert ((P.dual.rot ^ k) b)) := by
    have hk' := Nat.mod_modEq k (numSides P b)
    rw [vertex_vert, corner, ← pow_rot_eq_iff.2 hk']
    refine (h z (⟨k % numSides P b, Nat.mod_lt _ hn⟩, stdSimplex.vertex 0)).2 ?_
    rw [hk, ← (turn_natCast_eq_turn_iff hn).2 hk']
    simp [sectorPoint]
  have hrange : range χ = closure (openFace P (P.face b)) := by
    rw [closure_openFace]
    ext c
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, -, hp'⟩ := hz z
      exact ⟨_, p.2, face_pow_rot b p.1, hp'.symm⟩
    · rintro ⟨d, x, hd, rfl⟩
      obtain ⟨k, rfl⟩ := exists_pow_rot_eq hd
      obtain ⟨z, -, hz'⟩ := hp (k, x)
      exact ⟨z, hz'⟩
  refine ⟨χ, hχ, ?_, hrange, hvert, fun z v hv => ?_⟩
  · ext c
    constructor
    · rintro ⟨z, (hz₁ : ‖z.1‖ < 1), rfl⟩
      obtain ⟨p, hp, hp'⟩ := hz z
      rw [hp, norm_sectorPoint] at hz₁
      exact ⟨_, p.2, face_pow_rot b p.1, by linarith, hp'.symm⟩
    · rintro ⟨d, x, hd, hx, rfl⟩
      obtain ⟨k, rfl⟩ := exists_pow_rot_eq hd
      obtain ⟨z, hz, hz'⟩ := hp (k, x)
      refine ⟨z, (?_ : ‖z.1‖ < 1), hz'⟩
      rw [hz, norm_sectorPoint]
      linarith
  · obtain ⟨d, rfl, hd⟩ := (vertex_mem_closure_iff (P := P) (F := P.face b)).1 (by
      rw [← hrange, ← hv]
      exact mem_range_self z)
    obtain ⟨k, rfl⟩ := exists_pow_rot_eq hd
    have hk : turn (numSides P b) k ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 norm_turn.le
    exact ⟨k, k.2, congrArg Subtype.val (hχ.injective (hv.trans (hvert k ⟨_, hk⟩ rfl).symm))⟩

section Medial

variable {D V E F : Type*} [Finite D] {Q : CombinatorialMapB D V E F}

/-- The walk round a shaded face of the medial map turns round a vertex. -/
theorem pow_rot_medialMap (d : D) (k : ℕ) :
    ((medialMap Q).dual.rot ^ k) (d, false) = ((Q.rot ^ k) d, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, ih]
    rfl

/-- A shaded face of the medial map has as many sides as the vertex has darts. -/
theorem numSides_medialMap (d : D) :
    numSides (medialMap Q) (d, false) = minimalPeriod Q.rot d := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  rw [IsPeriodicPt, IsFixedPt, iterate_eq_pow, pow_rot_medialMap, IsPeriodicPt, IsFixedPt,
    iterate_eq_pow, Prod.mk_left_inj]

/-- The shaded faces of the medial map are polygons if no edge of the given map is a loop. -/
theorem isPolygon_medialMap (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) (d : D) :
    IsPolygon (medialMap Q) (d, false) where
  injOn_vert := by
    rintro ⟨x, _ | _⟩ hx ⟨y, _ | _⟩ hy h
    · obtain rfl | rfl := (Q.edge_eq_iff x y).1 h
      · rfl
      · exact (hne x (Sum.inr_injective (hx.trans hy.symm))).elim
    all_goals first | exact (Sum.inl_ne_inr hx).elim | exact (Sum.inl_ne_inr hy).elim
  face_flip_ne := by
    rintro ⟨x, _ | _⟩ hx
    exacts [Sum.inl_ne_inr, (Sum.inl_ne_inr hx).elim]

/-- **A closed shaded face is a disc**, with its ideal vertices equally spaced on the circle. -/
theorem exists_faceChart (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) (d : D) :
    ∃ χ : closedBall (0 : ℂ) 1 → Surface (medialMap Q), IsEmbedding χ ∧
      χ '' {z | ‖z.1‖ < 1} = openFace (medialMap Q) (.inr (Q.vert d)) ∧
      range χ = closure (openFace (medialMap Q) (.inr (Q.vert d))) ∧
      (∀ (k : ℕ) (z : closedBall (0 : ℂ) 1), z.1 = turn (minimalPeriod Q.rot d) k →
        χ z = vertex (medialMap Q) (Q.edge ((Q.rot ^ k) d))) ∧
      ∀ z v, χ z = vertex (medialMap Q) v →
        ∃ k < minimalPeriod Q.rot d, z.1 = turn (minimalPeriod Q.rot d) k := by
  have h := (isPolygon_medialMap hne d).exists_chart
  simp only [numSides_medialMap, pow_rot_medialMap] at h
  exact h

end Medial

end FurtherTheory.MapSurface
