/-
The corners of a nice domain of index one, point by point.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.EdgeSides
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Corners of a nice domain

For two tuples on both tori of a crossing pair of curve families every circle holds one point of
each.  A nice domain of index one between them vanishes around their common points, so a circle
along which it jumps holds a corner, and from a corner the jump stays the same up to the other
corner on the circle.  Two corners share both circles through them only for a bigon.

## Main results

* `FloerTheory.BorderedPairing.existsUnique_mem_circle`: one point on each circle.
* `FloerTheory.BorderedPairing.exists_path_to_corner`: the path from a corner to the next one.
* `FloerTheory.BorderedPairing.not_shared_circles`: four corners form a rectangle.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Cells

noncomputable section

namespace FloerTheory.BorderedPairing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {z w : SymmetricProductSpace S d}

omit [RiemannSurface S] in
/-- A tuple on both tori has one point on each circle. -/
theorem existsUnique_mem_circle
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) (c : Bool) (i : Fin d) :
    ∃! p, p ∈ SymmetricProductSpace.points z ∧ p ∈ range (P.curve c i) := by
  obtain ⟨t, ht, hmem, -⟩ := CurvePair.exists_lift_of_mem_torus (P := P) c
    (show z ∈ torus (P.circles c) by cases c; exacts [hz.1, hz.2])
  refine ⟨t i, ⟨by rw [← ht, SymmetricProductSpace.mem_points_mk]; exact ⟨i, rfl⟩, hmem i⟩, ?_⟩
  rintro p ⟨hp, hpi⟩
  rw [← ht, SymmetricProductSpace.mem_points_mk] at hp
  obtain ⟨j, rfl⟩ := hp
  by_contra hne
  exact disjoint_left.1 ((P.isCurveFamily c).disjoint fun e : j = i => hne (by rw [e])) (hmem j) hpi

/-- A dart lies on its circle. -/
theorem mem_range_dart (e : P.Dart) :
    (e.1 : S) ∈ range (P.curve (P.family e) (P.curveIndex e)) := by
  rw [← P.path_angleOf e]
  exact mem_range_self _

variable {f : S → ℤ} {Ws : Set S}
  (hN : P.dartMap.IsNiceDomain (P.IsMarked Ws) (P.vertexSet z) (P.vertexSet w) (P.dartValue f))

include hN

/-- The circle of a jump holds a point of the first tuple that is not one of the second. -/
theorem exists_corner_of_jump [Fintype P.Dart]
    (h4 : DartMap.indexSum P.dartMap (P.vertexSet z) (P.vertexSet w) (P.dartValue f) = 4)
    {g : P.Dart} (hg : P.dartValue f g ≠ P.dartValue f (P.flipDart g)) :
    ∃ p, p ∈ range (P.curve (P.family g) (P.curveIndex g)) ∧
      p ∈ SymmetricProductSpace.points z ∧ p ∉ SymmetricProductSpace.points w := by
  have hj : P.dartValue f g - P.dartValue f
      (P.dartMap.rot (P.dartMap.rot (P.dartMap.rot g))) ≠ 0 := by
    have h := hN.faceConstant (P.flipDart g)
    rw [DartMap.next_apply, show P.dartMap.flip (P.flipDart g) = g from
      P.flipDart_flipDart g] at h
    rw [h]
    exact sub_ne_zero.2 hg
  obtain ⟨m, hm⟩ := hN.fst_line g
  obtain ⟨h1, h2⟩ := P.east_iterate_spec g m
  refine ⟨_, h1 ▸ h2 ▸ mem_range_dart (P.dartMap.east^[m] g), hm, fun hw => ?_⟩
  have hpos := hN.vertexSum_pos_of_jump hj (m := m) (Or.inl hm)
  have hz : ∀ r, P.dartMap.AtVertex (P.dartMap.east^[m] g) r → P.dartValue f r = 0 := fun r hr =>
    hN.apply_eq_zero_of_both h4 ((hr.iff hN.fst_rot).2 hm) ((hr.iff hN.snd_rot).2 hw)
  have r := P.dartMap.atVertex_refl (P.dartMap.east^[m] g)
  simp only [DartMap.vertexSum, hz _ r, hz _ r.rot, hz _ r.rot.rot, hz _ r.rot.rot.rot] at hpos
  omega

/-- From a dart at a corner the jump is constant until the next corner on the circle, which is at
another crossing. -/
theorem exists_path_to_corner {g : P.Dart} {u : S} (hu : u ≠ (g.1 : S))
    (huc : u ∈ range (P.curve (P.family g) (P.curveIndex g)))
    (hcor : ¬ (u ∈ SymmetricProductSpace.points z ↔ u ∈ SymmetricProductSpace.points w))
    (hu' : u ∈ P.crossings) :
    ∃ l, 0 < l ∧ (((P.dartMap.east^[l] g).1 : S) ≠ g.1 ∧
        ¬ (P.vertexSet z (P.dartMap.east^[l] g) ↔ P.vertexSet w (P.dartMap.east^[l] g))) ∧
      ∀ m < l, P.dartValue f (P.dartMap.east^[m] g) -
          P.dartValue f (P.dartMap.rot (P.dartMap.rot (P.dartMap.rot (P.dartMap.east^[m] g)))) =
        P.dartValue f g - P.dartValue f (P.dartMap.rot (P.dartMap.rot (P.dartMap.rot g))) := by
  classical
  obtain ⟨s, rfl⟩ := huc
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨n, hn⟩ := P.exists_east_iterate g (φ := φ) hu'
  have hex : ∃ l, ((P.dartMap.east^[l] g).1 : S) ≠ g.1 ∧
      ¬ (P.vertexSet z (P.dartMap.east^[l] g) ↔ P.vertexSet w (P.dartMap.east^[l] g)) := by
    refine ⟨n, by rw [hn]; exact hu, ?_⟩
    simp only [CurvePair.vertexSet, hn]
    exact hcor
  set l := Nat.find hex with hl
  have hspec := Nat.find_spec hex
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun e => (hl.symm ▸ hspec).1 (by rw [e]; rfl)
  refine ⟨l, hl0, hspec, fun m hm => ?_⟩
  refine DartMap.jump_iterate hN.faceConstant g m fun r hr0 hrm => hN.balanced _ ?_
  by_contra hc
  by_cases hat : ((P.dartMap.east^[r] g).1 : S) = g.1
  · -- the circle came back to the dart itself
    have hfwd : ∀ r, P.forward (P.dartMap.east^[r] g) = P.forward g := fun r => by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', (P.east_spec _).2.1, ih]
    have hper : P.dartMap.east^[r] g = g :=
      P.dart_ext hat (P.east_iterate_spec g r).1 (hfwd r)
    refine Nat.find_min hex (m := l - r) (by omega) ?_
    have he : P.dartMap.east^[l - r] g = P.dartMap.east^[l] g := by
      conv_rhs => rw [show l = l - r + r by omega, Function.iterate_add_apply, hper]
    rw [he]
    exact hspec
  · exact Nat.find_min hex (m := r) (by omega) ⟨hat, hc⟩

/-- **Four corners form a rectangle**: they are not two pairs, each pair sharing both circles
through its points. -/
theorem not_shared_circles [Fintype P.Dart]
    (h4 : DartMap.indexSum P.dartMap (P.vertexSet z) (P.vertexSet w) (P.dartValue f) = 4)
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hw : w ∈ torus (P.circles false) ∩ torus (P.circles true))
    {a b a' b' : S} (ha : a ∈ SymmetricProductSpace.points z)
    (hb : b ∈ SymmetricProductSpace.points w) (ha' : a' ∈ SymmetricProductSpace.points z)
    (hb' : b' ∈ SymmetricProductSpace.points w) (han : a ∉ SymmetricProductSpace.points w)
    (hbn : b ∉ SymmetricProductSpace.points z) (ha'n : a' ∉ SymmetricProductSpace.points w)
    (haa : a ≠ a')
    (hab : ∀ c, ∃ i, a ∈ range (P.curve c i) ∧ b ∈ range (P.curve c i))
    (hab' : ∀ c, ∃ i, a' ∈ range (P.curve c i) ∧ b' ∈ range (P.curve c i))
    (hall : ∀ p, ¬ (p ∈ SymmetricProductSpace.points z ↔ p ∈ SymmetricProductSpace.points w) →
      p = a ∨ p = b ∨ p = a' ∨ p = b') : False := by
  obtain ⟨-, hcase⟩ := hN.rectangle_or_bigon h4
  have hcor : ∀ p, p ∈ SymmetricProductSpace.points z → p ∉ SymmetricProductSpace.points w →
      ¬ (p ∈ SymmetricProductSpace.points z ↔ p ∈ SymmetricProductSpace.points w) :=
    fun p h1 h2 e => h2 (e.1 h1)
  have hcor' : ∀ p, p ∈ SymmetricProductSpace.points w → p ∉ SymmetricProductSpace.points z →
      ¬ (p ∈ SymmetricProductSpace.points z ↔ p ∈ SymmetricProductSpace.points w) :=
    fun p h1 h2 e => h2 (e.2 h1)
  have hdart : ∀ p : S, ¬ (p ∈ SymmetricProductSpace.points z ↔
      p ∈ SymmetricProductSpace.points w) → ∃ e : P.Dart, (e.1 : S) = p := fun p hp => by
    by_cases h : p ∈ SymmetricProductSpace.points z
    · exact ⟨(⟨p, CurvePair.mem_crossings_of_mem_points hz h⟩, 0), rfl⟩
    · exact ⟨(⟨p, CurvePair.mem_crossings_of_mem_points hw (by tauto)⟩, 0), rfl⟩
  have hvert : ∀ {v e : P.Dart}, P.dartMap.AtVertex v e → (e.1 : S) = v.1 := by
    rintro v e (rfl | rfl | rfl | rfl) <;> rfl
  rcases hcase with ⟨h, L, n, hC, -, hR, -, hiff, -, -, -⟩ |
    ⟨h, -, -, c, hc, L, n, -, -, -, hiff, -, -⟩
  · -- the partner of a corner on both of its circles
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
        ∀ p i c, ¬ (p ∈ SymmetricProductSpace.points z ↔ p ∈ SymmetricProductSpace.points w) →
          p ≠ (h.1 : S) → p ∈ range (P.curve c i) → (h.1 : S) ∈ range (P.curve c i) → p = w₀ := by
      have huniq : ∀ {v : SymmetricProductSpace S d},
          v ∈ torus (P.circles false) ∩ torus (P.circles true) → ∀ {p q : S} {c : Bool} {i : Fin d},
          p ∈ SymmetricProductSpace.points v → q ∈ SymmetricProductSpace.points v →
          p ∈ range (P.curve c i) → q ∈ range (P.curve c i) → p = q := fun hv _ _ c i h1 h2 h3 h4 =>
        (existsUnique_mem_circle hv c i).unique ⟨h1, h3⟩ ⟨h2, h4⟩
      have hsame : ∀ {u v : S} {c : Bool} {i j : Fin d}, u ∈ range (P.curve c i) →
          u ∈ range (P.curve c j) → v ∈ range (P.curve c i) → v ∈ range (P.curve c j) := by
        intro u v c i j h1 h2 h3
        by_cases e : i = j
        · exact e ▸ h3
        · exact absurd h2 (disjoint_left.1 ((P.isCurveFamily c).disjoint e) h1)
      rcases hall _ hC with e | e | e | e
      · refine ⟨b, fun p i c hp hne h1 h2 => ?_⟩
        obtain ⟨j, ja, jb⟩ := hab c
        rw [e] at h2 hne
        by_cases hpz : p ∈ SymmetricProductSpace.points z
        · exact absurd (huniq hz hpz ha h1 h2) hne
        · exact huniq hw (by tauto) hb h1 (hsame ja h2 jb)
      · refine ⟨a, fun p i c hp hne h1 h2 => ?_⟩
        obtain ⟨j, ja, jb⟩ := hab c
        rw [e] at h2 hne
        by_cases hpz : p ∈ SymmetricProductSpace.points z
        · exact huniq hz hpz ha h1 (hsame jb h2 ja)
        · exact absurd (huniq hw (by tauto) hb h1 h2) hne
      · refine ⟨b', fun p i c hp hne h1 h2 => ?_⟩
        obtain ⟨j, ja, jb⟩ := hab' c
        rw [e] at h2 hne
        by_cases hpz : p ∈ SymmetricProductSpace.points z
        · exact absurd (huniq hz hpz ha' h1 h2) hne
        · exact huniq hw (by tauto) hb' h1 (hsame ja h2 jb)
      · refine ⟨a', fun p i c hp hne h1 h2 => ?_⟩
        obtain ⟨j, ja, jb⟩ := hab' c
        rw [e] at h2 hne
        by_cases hpz : p ∈ SymmetricProductSpace.points z
        · exact huniq hz hpz ha' h1 (hsame jb h2 ja)
        · exact absurd (huniq hw (by tauto) hb' h1 h2) hne
    set u₁ := P.dartMap.pos h L 0
    set u₂ := P.dartMap.pos h 0 n
    have hL := hR.width_pos
    have hn := hR.height_pos
    -- positions at one crossing are one position
    have hdist : ∀ i j s t, i ≤ L → j ≤ L → s ≤ n → t ≤ n →
        ((P.dartMap.pos h i s).1 : S) = (P.dartMap.pos h j t).1 → i = j ∧ s = t := by
      intro i j s t hi hj hs ht e
      have hcol : P.dartMap.colour (P.dartMap.pos h i s) = P.dartMap.colour (P.dartMap.pos h j t) :=
        by rw [DartMap.colour_pos, DartMap.colour_pos]
      rcases P.atVertex_of_fst_eq (h := P.dartMap.pos h j t) (k := P.dartMap.pos h i s)
        (Subtype.ext e) with e' | e' | e' | e'
      · exact hR.injective i j s t hi hj hs ht e'
      · rw [e', DartMap.colour_rot] at hcol
        exact absurd hcol (Bool.not_ne_self _)
      · exact absurd e' (hR.pos_ne_rot_rot i j s t hi hj hs ht)
      · rw [e', DartMap.colour_rot, DartMap.colour_rot, DartMap.colour_rot, Bool.not_not] at hcol
        exact absurd hcol (Bool.not_ne_self _)
    have hC₁ : ¬ (P.vertexSet z u₁ ↔ P.vertexSet w u₁) := (hiff u₁).2
      ⟨L, 0, Or.inr rfl, Or.inl rfl, P.dartMap.atVertex_refl _⟩
    have hC₂ : ¬ (P.vertexSet z u₂ ↔ P.vertexSet w u₂) := (hiff u₂).2
      ⟨0, n, Or.inl rfl, Or.inr rfl, P.dartMap.atVertex_refl _⟩
    have heast : ∀ m, P.dartMap.rot (P.dartMap.pos h 0 m) =
        P.dartMap.east^[m] (P.dartMap.rot h) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [DartMap.pos_succ_right, Function.iterate_succ_apply', ← ih, DartMap.east_apply,
          DartMap.north_apply]
    have he₁ : (u₁.1 : S) = w₀ := by
      obtain ⟨h1, h2⟩ := P.east_iterate_spec h L
      refine hw₀ _ (P.curveIndex h) (P.family h) hC₁ (fun e => ?_) ?_ (mem_range_dart h)
      · exact hL.ne' (hdist L 0 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) e).1
      · rw [← h1, ← h2]
        exact mem_range_dart (P.dartMap.east^[L] h)
    have he₂ : (u₂.1 : S) = w₀ := by
      obtain ⟨h1, h2⟩ := P.east_iterate_spec (P.dartMap.rot h) n
      refine hw₀ _ (P.curveIndex (P.dartMap.rot h)) (P.family (P.dartMap.rot h)) hC₂ (fun e => ?_)
        ?_ (mem_range_dart (P.dartMap.rot h))
      · exact hn.ne' (hdist 0 0 n 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl (Nat.zero_le _) e).2
      · rw [← h1, ← h2, ← heast]
        exact mem_range_dart (P.dartMap.rot u₂)
    exact hL.ne' (hdist L 0 0 n le_rfl (Nat.zero_le _) (Nat.zero_le _) le_rfl (he₁.trans he₂.symm)).1
  · have two : ∀ p, ¬ (p ∈ SymmetricProductSpace.points z ↔ p ∈ SymmetricProductSpace.points w) →
        p = (h.1 : S) ∨ p = ((P.dartMap.pos h L 0).1 : S) := fun p hp => by
      obtain ⟨e, rfl⟩ := hdart p hp
      exact ((hiff e).1 hp).imp (fun h => hvert h) fun h => hvert h
    have h1 := two a (hcor a ha han)
    have h2 := two a' (hcor a' ha' ha'n)
    have h3 := two b (hcor' b hb hbn)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
        | exact haa (h1.trans h2.symm)
        | exact hbn (h3.trans h1.symm ▸ ha)
        | exact hbn (h3.trans h2.symm ▸ ha')

end FloerTheory.BorderedPairing
