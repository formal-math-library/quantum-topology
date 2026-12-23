/-
Disjoint arcs in triangles and the official normal patterns of arcs.
-/
import Canon.Export.Knot.NormalPattern
import Canon.Lemmas.Links2.Proofs.NormalSurface.ArcSystem

/-!
# Disjoint arcs in triangles

The proofs use arc systems `NormalSurfaces.Knottedness.PatternedComplex.IsArcSystem` in the regions
of a cell complex, which may be polygons with any number of sides.  The official patterns
`Export.ArcPattern` are patterns of arcs in triangles.  If the regions are triangles, up to sides
without points such as the cut corners of truncated tetrahedra, then the arc systems are exactly the
permutations that are an official normal pattern in each region.

## Main definitions and results

* `Published2.Links.NormalSurface.IsTriangle`: three darts that carry all points of a region.
* `Published2.Links.NormalSurface.IsPatternOf`: an official pattern of arcs on a triangle consists
  of the arcs in a region.
* `Published2.Links.NormalSurface.isArcSystem_iff_arcPattern`: the comparison.
-/

open Equiv NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Published2.Links.NormalSurface

variable {C : PatternedComplex} {count : Fin C.size → ℕ} {a : Perm (Point count)}
  {e : Fin 3 → Fin C.size}

/-- The darts `e 0`, `e 1`, `e 2` follow one another along the rim of a region and carry all its
points: up to sides without points the region is a triangle. -/
structure IsTriangle (count : Fin C.size → ℕ) (e : Fin 3 → Fin C.size) : Prop where
  /-- The darts are of one region. -/
  sameRegion : ∀ k, C.SameRegion (e 0) (e k)
  /-- They follow one another along its rim. -/
  strictMono : StrictMono fun k => dartDist (e 0) (e k)
  /-- The other darts of the region have no points. -/
  mem_range : ∀ d, C.SameRegion (e 0) d → count d ≠ 0 → d ∈ Set.range e

/-- The point number `i` on the side number `k` of a triangle whose rim is run through from the
vertex `0` by way of `1` and `2`. -/
def trianglePoint (k : Fin 3) (i : ℕ) : Finset (Fin 3) × ℤ :=
  (![{0, 1}, {1, 2}, {0, 2}] k, ![(i : ℤ), i, -i] k)

/-- The pattern `P` on the triangle with the vertices `0`, `1`, `2` consists of the points and arcs
of the region with the sides `e 0`, `e 1`, `e 2`. -/
def IsPatternOf (P : Export.ArcPattern (⊤ : PreAbstractSimplicialComplex (Fin 3)))
    (a : Perm (Point count)) (e : Fin 3 → Fin C.size) : Prop :=
  (∀ x, x ∈ P.points ↔ ∃ k, ∃ i : Fin (count (e k)), trianglePoint k i = x) ∧
    ∀ k (i : Fin (count (e k))), ∃ l, ∃ j : Fin (count (e l)), a ⟨e k, i⟩ = ⟨e l, j⟩ ∧
      P.partner Finset.univ (trianglePoint k i) = trianglePoint l j

/-- The place of a point on the official rim of the triangle. -/
theorem rimPlace_trianglePoint (k : Fin 3) (i : ℕ) :
    Export.rimPlace Finset.univ (trianglePoint k i) = toLex ((k : ℕ), (i : ℤ)) := by
  have h₁ : ∃ w : Fin 3, 1 < w := ⟨2, by decide⟩
  have h₂ : ¬ ∃ w : Fin 3, 2 < w := by decide
  have h₃ : ∃ w : Fin 3, w < 2 := ⟨0, by decide⟩
  fin_cases k
  · simpa [Export.rimPlace, trianglePoint, h₁] using ⟨1, by decide⟩
  · simp [Export.rimPlace, trianglePoint, h₂, h₃]
  · simp [Export.rimPlace, trianglePoint, h₂]

/-- Different points have different names. -/
theorem trianglePoint_inj {k l : Fin 3} {i j : ℕ} (h : trianglePoint k i = trianglePoint l j) :
    k = l ∧ i = j := by
  have := congrArg (Export.rimPlace Finset.univ) h
  simp only [rimPlace_trianglePoint, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at this
  exact ⟨Fin.ext this.1, by exact_mod_cast this.2⟩

/-- Different sides are different edges. -/
theorem eq_of_trianglePoint_fst_eq {k l : Fin 3} {i j : ℕ}
    (h : (trianglePoint k i).1 = (trianglePoint l j).1) : k = l := by
  revert h
  simp only [trianglePoint]
  revert k l
  decide

/-- The points on the rim of a triangle with one triangle are the points of the pattern. -/
theorem isRimPoint_iff {S : Finset (Finset (Fin 3) × ℤ)} {F : Finset (Fin 3)}
    {x : Finset (Fin 3) × ℤ} : Export.IsRimPoint ⊤ S F x ↔ F = Finset.univ ∧ x ∈ S := by
  refine ⟨fun h => ⟨(Finset.card_eq_iff_eq_univ F).1 h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨Finset.univ_nonempty, rfl, h, Finset.subset_univ _⟩

namespace IsTriangle

/-- The points follow one another along the rim of the region as on the official rim. -/
theorem rimPos_lt_iff (he : IsTriangle count e) {k l : Fin 3} (i : Fin (count (e k)))
    (j : Fin (count (e l))) :
    rimPos (e 0) (⟨e k, i⟩ : Point count) < rimPos (e 0) (⟨e l, j⟩ : Point count) ↔
      Export.rimPlace Finset.univ (trianglePoint k i) <
        Export.rimPlace Finset.univ (trianglePoint l j) := by
  rw [rimPlace_trianglePoint, rimPlace_trianglePoint, Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy k l with h | rfl | h
  · exact iff_of_true (rimPos_lt_rimPos_of_dartDist_lt (he.sameRegion k) (he.strictMono h))
      (Or.inl h)
  · simp [rimPos]
  · refine iff_of_false (rimPos_lt_rimPos_of_dartDist_lt (he.sameRegion l)
      (he.strictMono h)).asymm ?_
    simp only [Fin.lt_def, not_or, not_and, not_lt] at h ⊢
    exact ⟨h.le, fun e => absurd e h.ne'⟩

/-- The points of a triangle are on its three sides. -/
theorem exists_eq (he : IsTriangle count e) {p : Point count} (hp : C.SameRegion (e 0) p.1) :
    ∃ k, ∃ i : Fin (count (e k)), p = ⟨e k, i⟩ := by
  obtain ⟨d, i⟩ := p
  obtain ⟨k, rfl⟩ := he.mem_range d hp i.pos.ne'
  exact ⟨k, i, rfl⟩

/-- The three sides are different. -/
theorem injective (he : IsTriangle count e) : Function.Injective e := fun _ _ h =>
  he.strictMono.injective (congrArg (dartDist (e 0)) h)

/-- The arcs of an arc system in a triangle are an official normal pattern. -/
theorem exists_isPatternOf (he : IsTriangle count e) (h : IsArcSystem a) :
    ∃ P, P.IsNormal ∧ IsPatternOf P a e := by
  classical
  have ha (s : Σ k, Fin (count (e k))) : ∃ t : Σ k, Fin (count (e k)),
      a ⟨e s.1, s.2⟩ = ⟨e t.1, t.2⟩ := by
    obtain ⟨l, j, hj⟩ := he.exists_eq ((he.sameRegion s.1).trans (h.sameRegion ⟨e s.1, s.2⟩))
    exact ⟨⟨l, j⟩, hj⟩
  choose σ hσ using ha
  have hσσ (s) : σ (σ s) = s := by
    have h1 := h.arc_arc ⟨e s.1, s.2⟩
    rw [hσ, hσ] at h1
    obtain ⟨k, i⟩ := s
    generalize σ (σ ⟨k, i⟩) = t at h1
    obtain ⟨l, j⟩ := t
    obtain rfl := he.injective (congrArg Sigma.fst h1)
    exact congrArg (Sigma.mk l) (by simpa using h1)
  have hσ1 (s) : (σ s).1 ≠ s.1 := fun e1 => h.dart_ne ⟨e s.1, s.2⟩ (by
    rw [hσ]
    exact congrArg e e1)
  let g (s : Σ k, Fin (count (e k))) : Finset (Fin 3) × ℤ := trianglePoint s.1 s.2
  have hg : Function.Injective g := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hst
    obtain ⟨rfl, hij⟩ := trianglePoint_inj hst
    exact congrArg (Sigma.mk k) (Fin.ext hij)
  have hF {F x} (hx : Export.IsRimPoint ⊤ (Finset.univ.image g) F x) :
      F = Finset.univ ∧ ∃ s, g s = x := by
    obtain ⟨rfl, hx'⟩ := isRimPoint_iff.1 hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx'
    exact ⟨rfl, s, rfl⟩
  have hmem (s) : Export.IsRimPoint ⊤ (Finset.univ.image g) Finset.univ (g s) :=
    isRimPoint_iff.2 ⟨rfl, Finset.mem_image_of_mem g (Finset.mem_univ s)⟩
  let f (F : Finset (Fin 3)) (x : Finset (Fin 3) × ℤ) : Finset (Fin 3) × ℤ :=
    if F = Finset.univ then Function.extend g (g ∘ σ) id x else x
  have hf (s) : f Finset.univ (g s) = g (σ s) := (if_pos rfl).trans (hg.extend_apply _ _ s)
  refine ⟨{
    points := Finset.univ.image g
    edge_mem := fun x hx => ?_
    partner := f
    partner_mem := fun F x hx => ?_
    partner_ne := fun F x hx => ?_
    partner_partner := fun F x hx => ?_
    partner_eq_self := fun F x hx => ?_
    not_crossing := fun F x z hx hz h1 h2 => ?_ }, fun F x hx => ?_, fun x => by simp [g],
    fun k i => ⟨_, _, hσ ⟨k, i⟩, hf ⟨k, i⟩⟩⟩
  · obtain ⟨⟨k, i⟩, -, rfl⟩ := Finset.mem_image.1 hx
    fin_cases k <;> exact ⟨Finset.insert_nonempty _ _, rfl⟩
  · obtain ⟨rfl, s, rfl⟩ := hF hx
    exact hf s ▸ hmem _
  · obtain ⟨rfl, s, rfl⟩ := hF hx
    exact hf s ▸ fun e1 => hσ1 s (congrArg Sigma.fst (hg e1))
  · obtain ⟨rfl, s, rfl⟩ := hF hx
    rw [hf, hf, hσσ]
  · by_cases h1 : F = Finset.univ
    · subst h1
      refine (if_pos rfl).trans (Function.extend_apply' _ _ _ ?_)
      rintro ⟨s, rfl⟩
      exact hx (hmem s)
    · exact if_neg h1
  · obtain ⟨rfl, s, rfl⟩ := hF hx
    obtain ⟨-, t, rfl⟩ := hF hz
    rw [hf] at h2
    rw [hf, hf, ← he.rimPos_lt_iff, ← he.rimPos_lt_iff]
    rw [← he.rimPos_lt_iff] at h1 h2
    have h3 := h.between ⟨e s.1, s.2⟩ ⟨e t.1, t.2⟩
    rw [hσ, hσ, between_place_iff (d := e 0) (he.sameRegion _) (he.sameRegion _)
      (he.sameRegion _), between_place_iff (d := e 0) (he.sameRegion _) (he.sameRegion _)
      (he.sameRegion _)] at h3
    omega
  · obtain ⟨rfl, s, rfl⟩ := hF hx
    exact fun e1 => hσ1 s (eq_of_trianglePoint_fst_eq ((congrArg Prod.fst (hf s)).symm.trans e1))

end IsTriangle

/-- **In triangles the arc systems of the proofs are the official normal patterns of arcs**: when
the points of every region are on three of its sides, a permutation of the points is an arc system
exactly when it gives a normal pattern of arcs in every region. -/
theorem isArcSystem_iff_arcPattern
    (hC : ∀ p : Point count, ∃ e, IsTriangle count e ∧ C.SameRegion (e 0) p.1) :
    IsArcSystem a ↔
      ∀ e : Fin 3 → Fin C.size, IsTriangle count e → ∃ P, P.IsNormal ∧ IsPatternOf P a e := by
  refine ⟨fun h e he => he.exists_isPatternOf h, fun h => ?_⟩
  have h₁ (p : Point count) : a (a p) = p := by
    obtain ⟨e, he, hp⟩ := hC p
    obtain ⟨P, -, hx, hP⟩ := h e he
    obtain ⟨k, i, rfl⟩ := he.exists_eq hp
    obtain ⟨l, j, ha, hl⟩ := hP k i
    obtain ⟨l', j', ha', hl'⟩ := hP l j
    have h2 := P.partner_partner Finset.univ (trianglePoint k i)
      (isRimPoint_iff.2 ⟨rfl, (hx _).2 ⟨k, i, rfl⟩⟩)
    rw [hl, hl'] at h2
    obtain ⟨rfl, hij⟩ := trianglePoint_inj h2
    rw [ha, ha']
    exact congrArg (Sigma.mk _) (Fin.ext hij)
  have h₂ (p : Point count) : C.SameRegion p.1 (a p).1 := by
    obtain ⟨e, he, hp⟩ := hC p
    obtain ⟨P, -, -, hP⟩ := h e he
    obtain ⟨k, i, rfl⟩ := he.exists_eq hp
    obtain ⟨l, j, ha, -⟩ := hP k i
    rw [ha]
    exact (he.sameRegion k).symm.trans (he.sameRegion l)
  refine ⟨h₁, h₂, fun p q hpq => ?_, fun p hp' => ?_⟩
  · obtain ⟨e, he, hp⟩ := hC p
    have hq : C.SameRegion (e 0) q.1 := by
      obtain ⟨k, -, hk, -⟩ := hpq
      have := sameRegion_iterate_succPlace p.place k
      rw [hk] at this
      exact hp.trans this
    refine (between_iff_not_interleave h₁ h₂ (e 0)).2 (fun p' q' hp' hq' => ?_) p q hp hq hpq
    obtain ⟨P, -, hx, hP⟩ := h e he
    obtain ⟨k, i, rfl⟩ := he.exists_eq hp'
    obtain ⟨l, j, rfl⟩ := he.exists_eq hq'
    obtain ⟨k', i', ha, hk⟩ := hP k i
    obtain ⟨l', j', ha', hl⟩ := hP l j
    rw [ha, ha', he.rimPos_lt_iff, he.rimPos_lt_iff, he.rimPos_lt_iff, ← hk, ← hl]
    rintro ⟨h3, h4, h5⟩
    exact h5.asymm (P.not_crossing _ _ _ (isRimPoint_iff.2 ⟨rfl, (hx _).2 ⟨k, i, rfl⟩⟩)
      (isRimPoint_iff.2 ⟨rfl, (hx _).2 ⟨l, j, rfl⟩⟩) h3 h4).2
  · obtain ⟨e, he, hp⟩ := hC p
    obtain ⟨P, hn, hx, hP⟩ := h e he
    obtain ⟨k, i, rfl⟩ := he.exists_eq hp
    obtain ⟨l, j, ha, hl⟩ := hP k i
    rw [ha] at hp'
    obtain rfl := he.injective hp'
    exact hn _ _ (isRimPoint_iff.2 ⟨rfl, (hx _).2 ⟨l, i, rfl⟩⟩) (by rw [hl]; rfl)

end Published2.Links.NormalSurface
