/-
The first and the last step of the movie of an annulus as essential maps of three stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusTowers
import Canon.Lemmas.FoamCategories.Kirby.Moves.CircleMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteAnnuli

/-!
# The ends of the movie of an annulus

Over a field the birth and the death of the small circle at the marked point are stage moves of the
window of the first segment, since the one has a retraction and the other a section, and the saddle
at the marked point is not zero in the window of the last segment.

## Main results

* `FoamCat.isStageMove_birth`, `FoamCat.isStageMove_death`: the small circle.
* `FoamCat.isNonzeroLift_saddle_birth`, `FoamCat.isNonzeroLift_saddle_death`: the saddle.
-/

open CategoryTheory BarNatan Bicategory Diagram.Layered

noncomputable section

namespace FoamCat

open TangleMarking

variable {K : Type} [Field K]

section Lifts

variable {n b pos pos' l l' : ℕ} {S S' X Y : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b} {hX : towerAfter n X = b} {hY : towerAfter n Y = b}

/-- Unit multiples of nonzero lifts. -/
theorem IsNonzeroLift.of_eqUpToUnit
    {f f' : towerArrow K n S hS ⟶ towerArrow K n S' hS'} (h : IsNonzeroLift pos l l' f')
    (e : EqUpToUnit K f f') : IsNonzeroLift pos l l' f := by
  obtain ⟨m', c, B, B', hB, hB', G, l, l', hG, hlift⟩ := h
  obtain ⟨x, rfl⟩ := e
  exact ⟨m', c, B, B', hB, hB', (x : K) • G, l, l', smul_ne_zero x.ne_zero hG, hlift.smul _⟩

/-- A saddle is not zero in a window if a move between equal towers is not. -/
theorem IsMorseMove.isNonzeroLift {w w' : List PlanarPiece}
    {s : towerArrow K n S hS ⟶ towerArrow K n S' hS'} (hs : IsMorseMove pos w w' s) {F : towerArrow K n X hX ⟶ towerArrow K n Y hY}
    (hF : IsTopMove pos F) (h : IsNonzeroLift pos' l l' F) (e : S = X) (e' : S' = Y) :
    IsNonzeroLift pos' l l' s := by
  subst e e'
  exact h.of_eqUpToUnit (hs.eqUpToUnit hF)

end Lifts

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {t : Fin r → ℤ} {m : Fin r → ℕ} {i : Fin r} {a p q : ℕ} {w w' : List PlanarPiece}

/-- **The saddle of a birth** in the window of the last segment is not zero. -/
theorem isNonzeroLift_saddle_birth (ha : a ≤ m i) (hq : q + 2 = (M.path i).length)
    {hS : towerAfter u.length (M.movieTower t m i a (-1) (q + 2)) = v.length}
    {hS' : towerAfter u.length (M.colourTower t (addTwo m i)) = v.length}
    {s : towerArrow K u.length _ hS ⟶ towerArrow K u.length _ hS'}
    (hs : IsMorseMove (2 * (M.point i).1) w w' s) :
    IsNonzeroLift (2 * M.stepLevel i (q + 1)) 3 3 s := by
  obtain ⟨R⟩ := M.nonempty_soloMoves K ha
  refine hs.isNonzeroLift (R.isTopMove_up (t - (Pi.single i (-1) : Fin r → ℤ)))
    (R.exists_markWindows _ hq).1 (movieTower_last_eq M ha hq.symm.le) ?_
  rw [Pi.single_neg, sub_neg_eq_add, add_sub_cancel_right]

/-- **The saddle of a death** in the window of the last segment is not zero. -/
theorem isNonzeroLift_saddle_death (ha : a ≤ m i) (hq : q + 2 = (M.path i).length)
    {hS : towerAfter u.length (M.colourTower t (addTwo m i)) = v.length}
    {hS' : towerAfter u.length (M.movieTower t m i a 1 (q + 2)) = v.length}
    {s : towerArrow K u.length _ hS ⟶ towerArrow K u.length _ hS'}
    (hs : IsMorseMove (2 * (M.point i).1) w w' s) :
    IsNonzeroLift (2 * M.stepLevel i (q + 1)) 3 3 s := by
  obtain ⟨R⟩ := M.nonempty_soloMoves K ha
  refine hs.isNonzeroLift (R.isTopMove_down (t - (Pi.single i 1 : Fin r → ℤ)))
    (R.exists_markWindows _ hq).2 ?_ (movieTower_last_eq M ha hq.symm.le)
  rw [sub_add_cancel]

variable (K M) in
/-- There are stage moves out of the towers of the movie of a birth. -/
theorem exists_isStageMove_birthTower (t : Fin r → ℤ) (ha : a ≤ m i) (hp : p < (M.path i).length)
    {S : List TowerStage} (e : S = M.birthTower t t m (addTwo m i) i a p)
    (hS : towerAfter u.length S = v.length) :
    ∃ (Y : List TowerStage) (hY : towerAfter u.length Y = v.length) (F : _),
      IsStageMove (k := K) (2 * M.stepLevel i p) S Y hS hY F := by
  subst e
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
    M.exists_birth_step t m i K (tY := t) (mY := addTwo m i) ha (by simp [addTwo]) rfl
      (fun c hc => by simp [addTwo, hc]) hp
  rw [← M.stepLevel_eq_getD] at hpre
  obtain ⟨F, hF, -⟩ := exists_spanning_isStageMove e e' hpre hS
    (M.towerAfter_birthTower t t m (addTwo m i) i a (p + 1)) hfree
  exact ⟨_, _, F, hF⟩

variable (K M) in
/-- There are stage moves into the towers of the movie of a death. -/
theorem exists_isStageMove_deathTower (t : Fin r → ℤ) (ha : a ≤ m i)
    (hp : p + q + 1 = (M.path i).length) {S : List TowerStage}
    (e : S = M.deathTower t t (addTwo m i) m i a (q + 1))
    (hS : towerAfter u.length S = v.length) :
    ∃ (Y : List TowerStage) (hY : towerAfter u.length Y = v.length) (F : _),
      IsStageMove (k := K) (2 * M.stepLevel i p) Y S hY hS F := by
  subst e
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
    M.exists_death_step t m i K (tY := t) (mY := addTwo m i) ha (by simp [addTwo]) rfl
      (fun c hc => by simp [addTwo, hc]) (p := q) (by omega)
  rw [show (M.path i).length - 1 - q = p by omega, ← M.stepLevel_eq_getD] at hpre
  obtain ⟨F, hF, -⟩ := exists_spanning_isStageMove e e' hpre
    (M.towerAfter_deathTower t t (addTwo m i) m i a q) hS hfree
  exact ⟨_, _, F, hF⟩

/-- The levels next to the marked point. -/
theorem point_level (M : TangleMarking T) (i : Fin r) :
    (M.point i).1 = M.stepLevel i 0 ∨ (M.point i).1 = M.stepLevel i 0 + 1 := by
  have h2 := M.one_lt_length_path i
  have h0 : 0 < (M.path i).length := by omega
  rw [M.stepLevel_eq h0]
  exact (M.path_layer i h0).2 (Or.inl rfl)

/-- A stage move changes three stages. -/
theorem le_length_of_isStageMove {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow K n S hS ⟶ towerArrow K n S' hS'}
    (h : IsStageMove pos S S' hS hS' f) : pos + 3 ≤ S.length ∧ pos + 3 ≤ S'.length := by
  obtain ⟨p₁, q₁, x₁, y₁, z₁, x₁', y₁', z₁', rfl, rfl, -, -, -, -, -, rfl, -⟩ := h
  simp

/-- **The birth at the start of the movie** is a stage move of the first window. -/
theorem isStageMove_birth (ha : a ≤ m i) {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {h₀ : towerAfter u.length (M.movieTower t m i a (-1) 0) = v.length}
    {b : towerArrow K u.length _ hX ⟶ towerArrow K u.length _ h₀}
    (hb : IsMorseMove (2 * (M.point i).1) w w' b) :
    IsStageMove (2 * M.stepLevel i 0) _ _ hX h₀ b := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_circle_cut M t m i a (-1)
  have hpost : towerAfter (markStrands T m (M.point i).1).sum post = v.length := by
    have := hX
    rwa [e, towerAfter_append, hm, towerAfter_append] at this
  obtain ⟨R, hR⟩ := (exists_isWindowRetract_circle (markedPlace_add_le M m i (c := 0) ha rfl) hl
    hm hpost e e').1 (sub_eq_add_neg q 1).symm b hb
  have h2 := M.one_lt_length_path i
  obtain ⟨Y, hY, F, hF⟩ := exists_isStageMove_birthTower K M t ha (p := 0) (by omega)
    (by simp [birthTower]) hX
  have hlen := (le_length_of_isStageMove hF).1
  have hJ := point_level M i
  exact ((hR.widen (lo := 2 * M.stepLevel i 0) (L := 3) (L' := 3) (by omega) (by omega) hlen
    rfl).isStageMove_of_source (Or.inl ⟨F, hF⟩)).1

/-- **The death at the end of the movie** is a stage move of the first window. -/
theorem isStageMove_death (ha : a ≤ m i) {hX : towerAfter u.length (M.colourTower t m) = v.length}
    {h₀ : towerAfter u.length (M.movieTower t m i a 1 0) = v.length}
    {d : towerArrow K u.length _ h₀ ⟶ towerArrow K u.length _ hX}
    (hd : IsMorseMove (2 * (M.point i).1) w w' d) :
    IsStageMove (2 * M.stepLevel i 0) _ _ h₀ hX d := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_circle_cut M t m i a 1
  have hpost : towerAfter (markStrands T m (M.point i).1).sum post = v.length := by
    have := hX
    rwa [e, towerAfter_append, hm, towerAfter_append] at this
  obtain ⟨R, hR⟩ := (exists_isWindowRetract_circle (markedPlace_add_le M m i (c := 0) ha rfl) hl
    hm hpost e e').2 rfl d hd
  have h2 := M.one_lt_length_path i
  obtain ⟨Y, hY, F, hF⟩ := exists_isStageMove_birthTower K M t ha (p := 0) (by omega)
    (by simp [birthTower]) hX
  have hlen := (le_length_of_isStageMove hF).1
  have hJ := point_level M i
  exact ((hR.widen (lo := 2 * M.stepLevel i 0) (L := 3) (L' := 3) (by omega) (by omega) hlen
    rfl).isStageMove_of_source (Or.inl ⟨F, hF⟩)).2

end FoamCat

end
