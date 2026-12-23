/-
Lemmas only: a forest of pushes read in one state is a tongue path.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# Forests of pushes

A *forest of pushes* (`FloerLinks.Detection.PushForest`) gives some squares of a state a door
and two new vertices: the door is an edge of the curve or one of the three new sides of a square
of lower rank, no door is used twice and no new vertex is new for two squares.  All its conditions
are read in the state itself, so forests on different parts glue by union.

The squares can be pushed in the order of the ranks
(`FloerLinks.Detection.PushForest.exists_isTonguePath`): a square that was pushed has all its
vertices on the curve, so the pushes before a square change neither signs nor levels round its
new vertices.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} {sq : ι → Square}

/-- Squares with the same signs round a vertex are free there together. -/
theorem IsFreeAt.congr_signs {τ τ' : ι → ℤˣ} {t : ι} {v : Vertex} (h : IsFreeAt sq τ t v)
    (hτ : ∀ r, v ∈ squareVertices (sq r) → τ' r = τ r) : IsFreeAt sq τ' t v := by
  obtain ⟨o, p, hface, hsees, hsees'⟩ := h
  have key : ∀ o, SeesOneSign sq τ v o → SeesOneSign sq τ' v o := fun o ⟨b, hb⟩ =>
    ⟨b, fun o' p' r hs hr => by
      rw [hτ r (hr ▸ mem_squareVertices.2 (Lattice.vertex_octantFace v o' p'))]
      exact hb o' p' r hs hr⟩
  exact ⟨o, p, hface, key o hsees, key _ hsees'⟩

/-- A tongue path goes on by a push. -/
theorem IsTonguePath.concat {a b c : TongueState ι} {l : List ι} {t : ι} {u p q : Vertex}
    (h : IsTonguePath sq a l b) (hp : IsPush sq b t u p q c) :
    IsTonguePath sq a (l ++ [t]) c := by
  induction h with
  | nil a => exact .cons hp (.nil c)
  | cons h' _ ih => exact .cons h' (ih hp)

/-- The three new sides of a push from the door from `u` to `v` onto `p` and `q`. -/
def IsNewSide (u v p q x y : Vertex) : Prop :=
  (x = u ∧ y = p) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = v)

variable (sq) in
/-- Pushes of distinct squares, each through the curve or a new side of one of lower rank, with
all conditions read in one state. -/
structure PushForest (a : TongueState ι) where
  /-- The squares to push. -/
  pushed : Finset ι
  /-- Doors come from lower ranks. -/
  rank : ι → ℕ
  /-- The first end of the door. -/
  start : ι → Vertex
  /-- The second end of the door. -/
  stop : ι → Vertex
  /-- The first new vertex. -/
  fst : ι → Vertex
  /-- The second new vertex. -/
  snd : ι → Vertex
  /-- The square runs from the first end of its door on round the new vertices. -/
  circle : ∀ t ∈ pushed, ∀ x y, edgeSign sq a.τ t x y =
    edgeChain (start t) (stop t) x y + edgeChain (stop t) (snd t) x y +
      edgeChain (snd t) (fst t) x y + edgeChain (fst t) (start t) x y
  /-- The new vertices are off the curve. -/
  notMem : ∀ t ∈ pushed, fst t ∉ a.S ∧ snd t ∉ a.S
  /-- The two new vertices are different. -/
  ne : ∀ t ∈ pushed, fst t ≠ snd t
  /-- No vertex is new for two squares. -/
  disjoint : ∀ t ∈ pushed, ∀ r ∈ pushed, ∀ w, (w = fst t ∨ w = snd t) →
    (w = fst r ∨ w = snd r) → t = r
  /-- A door is on the curve or a new side of a square of lower rank. -/
  door : ∀ t ∈ pushed, (start t ∈ a.S ∧ a.next (start t) = stop t) ∨
    ∃ r ∈ pushed, rank r < rank t ∧
      IsNewSide (start r) (stop r) (fst r) (snd r) (start t) (stop t)
  /-- No door is used twice. -/
  door_inj : ∀ t ∈ pushed, ∀ r ∈ pushed, start t = start r → stop t = stop r → t = r
  /-- On a new side every other square runs against the square. -/
  against : ∀ t ∈ pushed, ∀ r x y, r ≠ t → edgeSign sq a.τ r x y ≠ 0 →
    IsNewSide (start t) (stop t) (fst t) (snd t) x y →
      edgeSign sq a.τ r x y = -edgeSign sq a.τ t x y
  /-- The square is free at its new vertex of even level. -/
  free : ∀ t ∈ pushed, ∀ w, w = fst t ∨ w = snd t → w.level % 2 = 0 → IsFreeAt sq a.τ t w
  /-- A square of a higher level reaches vertices off the first level. -/
  fresh : ∀ t ∈ pushed, a.lev t ≠ 0 → ∀ r, a.lev r = 0 →
    fst t ∉ squareVertices (sq r) ∧ snd t ∉ squareVertices (sq r)
  /-- A square of level `0` with its door on the curve has one square of level `1` there. -/
  slit_root : ∀ t ∈ pushed, a.lev t = 0 → start t ∈ a.S → a.next (start t) = stop t →
    ∃! r, a.lev r = 1 ∧ edgeSign sq a.τ r (start t) (stop t) ≠ 0
  /-- A square of level `0` is entered from level `0` where no square has level `1`. -/
  slit_child : ∀ t ∈ pushed, ∀ r ∈ pushed, a.lev t = 0 →
    IsNewSide (start r) (stop r) (fst r) (snd r) (start t) (stop t) →
      a.lev r = 0 ∧ ∀ s, a.lev s = 1 → edgeSign sq a.τ s (start t) (stop t) = 0

namespace PushForest

variable {a : TongueState ι} (F : PushForest sq a)

/-- A new side has an end that is new for its square. -/
theorem exists_new_of_isNewSide {t : ι} {x y : Vertex}
    (h : IsNewSide (F.start t) (F.stop t) (F.fst t) (F.snd t) x y) :
    ∃ w, (w = F.fst t ∨ w = F.snd t) ∧ (w = x ∨ w = y) := by
  rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [⟨_, .inl rfl, .inr rfl⟩, ⟨_, .inl rfl, .inl rfl⟩, ⟨_, .inr rfl, .inl rfl⟩]

/-- The ends of a door are on the curve or new for a square of lower rank. -/
theorem door_end (hc : IsCurve a.S a.next) {t : ι} (ht : t ∈ F.pushed) {w : Vertex}
    (hw : w = F.start t ∨ w = F.stop t) :
    w ∈ a.S ∨ ∃ r ∈ F.pushed, F.rank r < F.rank t ∧ (w = F.fst r ∨ w = F.snd r) := by
  induction hn : F.rank t using Nat.strong_induction_on generalizing t w with
  | _ n ih =>
    subst hn
    rcases F.door t ht with ⟨hs, he⟩ | ⟨r, hr, hlt, hside⟩
    · rcases hw with rfl | rfl
      exacts [.inl hs, .inl (he ▸ (hc.mem _).1 hs)]
    · have hcase : (w = F.fst r ∨ w = F.snd r) ∨ (w = F.start r ∨ w = F.stop r) := by
        rcases hside with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
          rcases hw with rfl | rfl <;> simp [e₁, e₂]
      rcases hcase with h | h
      · exact .inr ⟨r, hr, hlt, h⟩
      · rcases ih _ hlt hr h rfl with h' | ⟨r', hr', hlt', h'⟩
        exacts [.inl h', .inr ⟨r', hr', hlt'.trans hlt, h'⟩]

/-- The sides of a square of the forest. -/
theorem side_cases {t : ι} (ht : t ∈ F.pushed) {x y : Vertex}
    (h : edgeSign sq a.τ t x y ≠ 0) :
    ((x = F.start t ∧ y = F.stop t) ∨ (y = F.start t ∧ x = F.stop t)) ∨
      IsNewSide (F.start t) (F.stop t) (F.fst t) (F.snd t) x y ∨
      IsNewSide (F.start t) (F.stop t) (F.fst t) (F.snd t) y x := by
  by_contra hn
  simp only [IsNewSide, not_or] at hn
  obtain ⟨⟨n₁, n₂⟩, ⟨n₃, n₄, n₅⟩, n₆, n₇, n₈⟩ := hn
  refine h ?_
  rw [F.circle t ht]
  simp only [edgeChain]
  rw [if_neg n₁, if_neg fun e => n₂ ⟨e.2, e.1⟩, if_neg fun e => n₈ ⟨e.2, e.1⟩, if_neg n₅,
    if_neg fun e => n₇ ⟨e.2, e.1⟩, if_neg n₄, if_neg fun e => n₆ ⟨e.2, e.1⟩, if_neg n₃]
  norm_num

/-- The vertices of a square of the forest. -/
theorem mem_four {t : ι} (ht : t ∈ F.pushed) {w : Vertex} (hw : w ∈ squareVertices (sq t)) :
    w = F.start t ∨ w = F.stop t ∨ w = F.fst t ∨ w = F.snd t := by
  obtain ⟨x, hx⟩ := exists_boundary_ne_zero hw
  rcases F.side_cases ht ((edgeSign_ne_zero_iff a.τ t w x).2 hx) with
    (⟨rfl, -⟩ | ⟨-, rfl⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) |
      (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) <;> simp

/-- The doors and new sides of a square of the forest in the direction of its circle. -/
theorem sign_sides (hc : IsCurve a.S a.next) {t : ι} (ht : t ∈ F.pushed) {x y : Vertex} :
    (x = F.start t ∧ y = F.stop t → edgeSign sq a.τ t x y = 1) ∧
      (IsNewSide (F.start t) (F.stop t) (F.fst t) (F.snd t) x y →
        edgeSign sq a.τ t x y = -1) := by
  have hne : ∀ w, (w = F.fst t ∨ w = F.snd t) → w ≠ F.start t ∧ w ≠ F.stop t := by
    intro w hw
    constructor <;> intro e
    all_goals
      obtain h | ⟨r, hr, hlt, h⟩ := F.door_end hc ht (w := w) (by simp [e])
      · exact hw.elim (fun e' => (F.notMem t ht).1 (e' ▸ h)) fun e' => (F.notMem t ht).2 (e' ▸ h)
      · exact absurd (F.disjoint t ht r hr w hw h ▸ hlt) (lt_irrefl _)
  obtain ⟨h₁, h₂⟩ := hne _ (.inl rfl)
  obtain ⟨h₃, h₄⟩ := hne _ (.inr rfl)
  have h₅ := F.ne t ht
  have h₀ : F.start t ≠ F.stop t := by
    intro e
    rcases F.door t ht with ⟨hs, he⟩ | ⟨r, hr, -, hside⟩
    · exact hc.not_back _ hs (by rw [he, ← e, he, e])
    · rcases hside with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · obtain h | ⟨r', hr', hlt', h⟩ := F.door_end hc hr (w := F.fst r)
          (.inl (e₂.symm.trans (e.symm.trans e₁)))
        · exact (F.notMem r hr).1 h
        · exact absurd (F.disjoint r hr r' hr' _ (.inl rfl) h ▸ hlt') (lt_irrefl _)
      · exact F.ne r hr (e₁.symm.trans (e.trans e₂))
      · obtain h | ⟨r', hr', hlt', h⟩ := F.door_end hc hr (w := F.snd r)
          (.inr (e₁.symm.trans (e.trans e₂)))
        · exact (F.notMem r hr).2 h
        · exact absurd (F.disjoint r hr r' hr' _ (.inr rfl) h ▸ hlt') (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    simp [F.circle t ht, edgeChain, h₀, h₀.symm, h₁.symm, h₂.symm, h₃.symm, h₄.symm]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [F.circle t ht, edgeChain, h₀, h₀.symm, h₁, h₁.symm, h₂, h₂.symm, h₃, h₃.symm, h₄,
        h₄.symm, h₅, h₅.symm]

/-- Two squares of the forest have no new side in common, read both ways. -/
theorem not_opposite_sides (hc : IsCurve a.S a.next) {r s : ι} (hr : r ∈ F.pushed)
    (hs : s ∈ F.pushed) (hne : r ≠ s) {x y : Vertex}
    (h : IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y) :
    ¬ IsNewSide (F.start s) (F.stop s) (F.fst s) (F.snd s) y x := by
  intro h'
  have key : ∀ {r s : ι}, r ∈ F.pushed → s ∈ F.pushed → r ≠ s → ∀ {x y : Vertex},
      IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y →
      ∀ w, (w = F.fst s ∨ w = F.snd s) → (w = x ∨ w = y) → F.rank s < F.rank r := by
    intro r s hr hs hne x y h w hw hxy
    have hmem : (w = F.start r ∨ w = F.stop r) ∨ (w = F.fst r ∨ w = F.snd r) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rcases hmem with hd | hn
    · obtain hS | ⟨r', hr', hlt, hw'⟩ := F.door_end hc hr hd
      · exact absurd hS (hw.elim (fun e => e ▸ (F.notMem s hs).1) fun e => e ▸ (F.notMem s hs).2)
      · rwa [F.disjoint s hs r' hr' w hw hw']
    · exact absurd (F.disjoint r hr s hs w hn hw) hne
  obtain ⟨w, hw, hxy⟩ := F.exists_new_of_isNewSide h
  obtain ⟨w', hw', hxy'⟩ := F.exists_new_of_isNewSide h'
  exact lt_asymm (key hr hs hne h w' hw' hxy'.symm) (key hs hr hne.symm h' w hw hxy.symm)

/-- The state reached after pushing the squares of `s`. -/
def IsReached [DecidableEq ι] (s : Finset ι) (b : TongueState ι) : Prop :=
  IsCurve b.S b.next ∧
    (∀ v, v ∈ b.S ↔ v ∈ a.S ∨ ∃ r ∈ s, v = F.fst r ∨ v = F.snd r) ∧
    (∀ r, b.τ r = if r ∈ s then -a.τ r else a.τ r) ∧
    (∀ r, b.lev r = if r ∈ s then (if a.lev r = 0 then 1 else 0) else a.lev r) ∧
    ∀ x y, ((x ∈ a.S ∧ a.next x = y) ∨
        ∃ r ∈ s, IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y) →
      (∀ r ∈ s, ¬ (F.start r = x ∧ F.stop r = y)) → x ∈ b.S ∧ b.next x = y

open Classical in
/-- A square of greatest rank is pushed after all the others. -/
theorem IsReached.exists_push (hc : IsCurve a.S a.next) {s : Finset ι} {b : TongueState ι}
    (hb : F.IsReached s b) {t : ι} (hts : t ∉ s) (htF : t ∈ F.pushed) (hsF : s ⊆ F.pushed)
    (hmax : ∀ x ∈ s, F.rank x ≤ F.rank t)
    (hdown : ∀ x ∈ insert t s, ∀ r ∈ F.pushed, F.rank r < F.rank x → r ∈ insert t s) :
    ∃ c, IsPush sq b t (F.start t) (F.fst t) (F.snd t) c ∧ F.IsReached (insert t s) c := by
  obtain ⟨hcb, hS, hτ, hlev, hnext⟩ := hb
  have hnot : ∀ w, (w = F.fst t ∨ w = F.snd t) → w ∉ b.S := by
    intro w hw hb
    rcases (hS w).1 hb with h | ⟨r, hr, h⟩
    · exact hw.elim (fun e => (F.notMem t htF).1 (e ▸ h)) fun e => (F.notMem t htF).2 (e ▸ h)
    · exact hts (F.disjoint t htF r (hsF hr) w hw h ▸ hr)
  have hmem : ∀ r ∈ s, ∀ w ∈ squareVertices (sq r), w ∈ b.S := by
    intro r hr w hw
    rcases F.mem_four (hsF hr) hw with h | h | h
    rotate_left 2
    · exact (hS w).2 (.inr ⟨r, hr, h⟩)
    all_goals
      rcases F.door_end hc (hsF hr) (w := w) (by simp [h]) with h' | ⟨r', hr', hlt, h'⟩
      · exact (hS w).2 (.inl h')
      · refine (hS w).2 (.inr ⟨r', (Finset.mem_insert.1 (hdown r (Finset.mem_insert_of_mem hr)
          r' hr' hlt)).resolve_left fun e => ?_, h'⟩)
        subst e
        exact absurd (hmax r hr) (not_le.2 hlt)
  have hround : ∀ w, (w = F.fst t ∨ w = F.snd t) → ∀ r, w ∈ squareVertices (sq r) → r ∉ s :=
    fun w hw r hr hrs => hnot w hw (hmem r hrs w hr)
  have hsigns : ∀ r x y, r ∉ s → edgeSign sq b.τ r x y = edgeSign sq a.τ r x y := fun r x y hr => by
    simp only [edgeSign, hτ r, if_neg hr]
  have hends : ∀ {r x y}, edgeSign sq a.τ r x y ≠ 0 →
      x ∈ squareVertices (sq r) ∧ y ∈ squareVertices (sq r) := fun {r x y} h => by
    have h' := (edgeSign_ne_zero_iff a.τ r x y).1 h
    exact ⟨mem_squareVertices_of_boundary_ne_zero h', mem_squareVertices_of_boundary_ne_zero
      (u := y) (v := x) (by rw [boundary_swap]; exact neg_ne_zero.2 h')⟩
  have hdoor : F.start t ∈ b.S ∧ b.next (F.start t) = F.stop t := by
    refine hnext _ _ ?_ fun r hr e => hts (F.door_inj t htF r (hsF hr) e.1.symm e.2.symm ▸ hr)
    rcases F.door t htF with h | ⟨r, hr, hlt, hside⟩
    · exact .inl h
    · exact .inr ⟨r, (Finset.mem_insert.1 (hdown t (Finset.mem_insert_self t s) r hr hlt))
        |>.resolve_left fun e => absurd (e ▸ hlt) (lt_irrefl _), hside⟩
  have hh : ∀ v, b.next v ∈ b.S ↔ v ∈ b.S := fun v => (hcb.mem v).symm
  obtain ⟨e₁, e₂, e₃, e₄⟩ := flipNext_values hh hdoor.1 (hnot _ (.inl rfl)) (hnot _ (.inr rfl))
    (F.ne t htF)
  rw [hdoor.2] at e₃
  let c : TongueState ι :=
    ⟨insert (F.fst t) (insert (F.snd t) b.S),
      flipNext b.S b.next hh (F.start t) (F.fst t) (F.snd t),
      Function.update b.τ t (-b.τ t), Function.update b.lev t (if b.lev t = 0 then 1 else 0)⟩
  have hlev_t : b.lev t = a.lev t := by rw [hlev, if_neg hts]
  have hpush : IsPush sq b t (F.start t) (F.fst t) (F.snd t) c := by
    refine ⟨hdoor.1, hnot _ (.inl rfl), hnot _ (.inr rfl), F.ne t htF, fun x y => ?_,
      fun r x y hrt hne hside => ?_, fun w hw hev => ?_, fun h0 r hr => ?_, fun h0 => ?_,
      ⟨rfl, hh, rfl⟩, ⟨by simp [c], fun r hr => by simp [c, hr]⟩,
      ⟨by simp [c], fun r hr => by simp [c, hr]⟩⟩
    · rw [hsigns t x y hts, F.circle t htF, hdoor.2]
    · have hside' : IsNewSide (F.start t) (F.stop t) (F.fst t) (F.snd t) x y := by
        rwa [IsNewSide, ← hdoor.2]
      obtain ⟨w, hw, hxy⟩ := F.exists_new_of_isNewSide hside'
      have hb' : (sq r).boundary x y ≠ 0 := (edgeSign_ne_zero_iff _ _ _ _).1 hne
      have hv := hends ((edgeSign_ne_zero_iff a.τ r x y).2 hb')
      have hrs : r ∉ s := hround w hw r (by rcases hxy with rfl | rfl; exacts [hv.1, hv.2])
      rw [hsigns r x y hrs] at hne ⊢
      rw [hsigns t x y hts]
      exact F.against t htF r x y hrt hne hside'
    · refine (F.free t htF w hw hev).congr_signs fun r hr => ?_
      rw [hτ, if_neg (hround w hw r hr)]
    · by_cases hrs : r ∈ s
      · exact ⟨fun h => hnot _ (.inl rfl) (hmem r hrs _ h),
          fun h => hnot _ (.inr rfl) (hmem r hrs _ h)⟩
      · rw [hlev_t] at h0
        rw [hlev, if_neg hrs] at hr
        exact F.fresh t htF h0 r hr
    · rw [hlev_t] at h0
      rw [hdoor.2]
      rcases F.door t htF with ⟨hst, hst'⟩ | ⟨r₁, hr₁, hlt, hside⟩
      · -- at the curve no square was pushed
        have hclean : ∀ r ∈ s, edgeSign sq a.τ r (F.start t) (F.stop t) = 0 := by
          intro r hr
          by_contra hne
          have hst₂ : F.stop t ∈ a.S := hst' ▸ (hc.mem _).1 hst
          have hold : ∀ {x y}, x ∈ a.S → y ∈ a.S →
              ¬ IsNewSide (F.start r) (F.stop r) (F.fst r) (F.snd r) x y := fun {x y} hx hy h => by
            obtain ⟨w, hw, hxy⟩ := F.exists_new_of_isNewSide h
            have hwS : w ∈ a.S := by rcases hxy with rfl | rfl; exacts [hx, hy]
            exact hw.elim (fun e => (F.notMem r (hsF hr)).1 (e ▸ hwS))
              fun e => (F.notMem r (hsF hr)).2 (e ▸ hwS)
          rcases F.side_cases (hsF hr) hne with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | h | h
          · exact hts (F.door_inj t htF r (hsF hr) h₁ h₂ ▸ hr)
          · rcases F.door r (hsF hr) with ⟨-, hr'⟩ | ⟨r', hr', -, h⟩
            · rw [← h₁, ← h₂] at hr'
              exact hc.not_back _ hst (by rw [hst', hr'])
            · rw [← h₁, ← h₂] at h
              obtain ⟨w, hw, hxy⟩ := F.exists_new_of_isNewSide h
              have hwS : w ∈ a.S := by rcases hxy with rfl | rfl; exacts [hst₂, hst]
              exact hw.elim (fun e => (F.notMem r' hr').1 (e ▸ hwS))
                fun e => (F.notMem r' hr').2 (e ▸ hwS)
          · exact hold hst hst₂ h
          · exact hold hst₂ hst h
        obtain ⟨r, ⟨h1, hne⟩, huniq⟩ := F.slit_root t htF h0 hst hst'
        have hrs : r ∉ s := fun h => hne (hclean r h)
        refine ⟨r, ⟨by rw [hlev, if_neg hrs, h1], by rwa [hsigns r _ _ hrs]⟩, fun r' hr' => ?_⟩
        by_cases h : r' ∈ s
        · obtain ⟨-, hne'⟩ := hr'
          rw [edgeSign_ne_zero_iff, ← edgeSign_ne_zero_iff (sq := sq) a.τ] at hne'
          exact absurd (hclean r' h) hne'
        · obtain ⟨hl', hne'⟩ := hr'
          rw [hlev, if_neg h] at hl'
          rw [hsigns r' _ _ h] at hne'
          exact huniq r' ⟨hl', hne'⟩
      · -- the parent is the square of level one
        obtain ⟨hl₁, hnone⟩ := F.slit_child t htF r₁ hr₁ h0 hside
        have hr₁s : r₁ ∈ s := (Finset.mem_insert.1
          (hdown t (Finset.mem_insert_self t s) r₁ hr₁ hlt)).resolve_left fun e =>
            absurd (e ▸ hlt) (lt_irrefl _)
        have hsgn := (F.sign_sides hc hr₁).2 hside
        refine ⟨r₁, ⟨by rw [hlev, if_pos hr₁s, if_pos hl₁], ?_⟩, fun r hr => ?_⟩
        · rw [edgeSign_ne_zero_iff, ← edgeSign_ne_zero_iff (sq := sq) a.τ, hsgn]
          norm_num
        obtain ⟨hlevr, hner⟩ := hr
        rw [edgeSign_ne_zero_iff, ← edgeSign_ne_zero_iff (sq := sq) a.τ] at hner
        by_cases hrs : r ∈ s
        swap
        · rw [hlev, if_neg hrs] at hlevr
          exact absurd (hnone r hlevr) hner
        by_contra hne
        have hag := F.against r₁ hr₁ r _ _ hne hner hside
        rw [hsgn, neg_neg] at hag
        rcases F.side_cases (hsF hrs) hner with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | h | h
        · exact hts (F.door_inj t htF r (hsF hrs) h₁ h₂ ▸ hrs)
        · have := (F.sign_sides hc (hsF hrs) (x := F.stop t) (y := F.start t)).1 ⟨h₁, h₂⟩
          rw [edgeSign_swap, hag] at this
          norm_num at this
        · have := (F.sign_sides hc (hsF hrs)).2 h
          rw [hag] at this
          norm_num at this
        · exact F.not_opposite_sides hc hr₁ (hsF hrs) (Ne.symm hne) hside h
  refine ⟨c, hpush, (hpush.curve hcb).1, fun v => ?_, fun r => ?_, fun r => ?_,
    fun x y hxy hfree => ?_⟩
  · simp only [c, Finset.mem_insert, hS v]
    constructor
    · rintro (h | h | h | ⟨r, hr, h⟩)
      exacts [.inr ⟨t, .inl rfl, .inl h⟩, .inr ⟨t, .inl rfl, .inr h⟩, .inl h,
        .inr ⟨r, .inr hr, h⟩]
    · rintro (h | ⟨r, rfl | hr, h⟩)
      exacts [.inr (.inr (.inl h)), h.imp_right .inl, .inr (.inr (.inr ⟨r, hr, h⟩))]
  · rcases eq_or_ne r t with rfl | hr
    · simp [c, hτ, hts]
    · simp [c, hτ, hr]
  · rcases eq_or_ne r t with rfl | hr
    · simp [c, hlev, hts]
    · simp [c, hlev, hr]
  · have hstart : ¬ (F.start t = x ∧ F.stop t = y) := hfree t (Finset.mem_insert_self t s)
    have hcS : ∀ w, w ∈ b.S → w ∈ c.S := fun w hw => by simp [c, hw]
    rcases hxy with h | ⟨r, hr, hside⟩
    swap
    rcases Finset.mem_insert.1 hr with rfl | hrs
    · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hcS _ hdoor.1, e₁⟩, ⟨by simp [c], e₂⟩, ⟨by simp [c], e₃⟩]
    all_goals
      obtain ⟨hx, hxy⟩ := hnext x y
        (by first | exact .inl h | exact .inr ⟨r, hrs, hside⟩)
        fun r' hr' => hfree r' (Finset.mem_insert_of_mem hr')
      refine ⟨hcS x hx, ?_⟩
      have hxu : x ≠ F.start t := fun e => hstart ⟨e.symm, by rw [← hxy, e, hdoor.2]⟩
      rw [← hxy]
      exact e₄ x hx hxu

open Classical in
/-- **A forest of pushes is a tongue path.** -/
theorem exists_isTonguePath (hc : IsCurve a.S a.next) :
    ∃ (l : List ι) (b : TongueState ι),
      IsTonguePath sq a l b ∧ (∀ r, r ∈ l ↔ r ∈ F.pushed) ∧ F.IsReached F.pushed b := by
  suffices key : ∀ s : Finset ι, s ⊆ F.pushed →
      (∀ t ∈ s, ∀ r ∈ F.pushed, F.rank r < F.rank t → r ∈ s) →
      ∃ (l : List ι) (b : TongueState ι),
        IsTonguePath sq a l b ∧ (∀ r, r ∈ l ↔ r ∈ s) ∧ F.IsReached s b from
    key F.pushed subset_rfl fun _ _ r hr _ => hr
  intro s
  induction s using Finset.induction_on_max_value (f := F.rank) with
  | empty =>
    exact fun _ _ => ⟨[], a, .nil a, by simp, hc, by simp, by simp, by simp,
      fun x y h _ => by simpa using h⟩
  | insert t s hts hmax ih =>
    intro hsub hdown
    rw [Finset.insert_subset_iff] at hsub
    obtain ⟨htF, hsF⟩ := hsub
    obtain ⟨l, b, hpath, hl, hb⟩ := ih hsF fun x hx r hr hlt =>
      (Finset.mem_insert.1 (hdown x (Finset.mem_insert_of_mem hx) r hr hlt)).resolve_left
        fun e => by
          subst e
          exact absurd (hmax x hx) (not_le.2 hlt)
    obtain ⟨c, hpush, hc'⟩ := hb.exists_push F hc hts htF hsF hmax hdown
    exact ⟨l ++ [t], c, hpath.concat hpush, fun r => by simp [hl r, or_comm], hc'⟩

/-- When every vertex of the squares off the curve is new for a pushed square, pushing covers all
squares. -/
theorem IsReached.covered [DecidableEq ι] {b : TongueState ι} (hb : F.IsReached F.pushed b)
    (hall : ∀ t, ∀ v ∈ squareVertices (sq t), v ∉ a.S →
      ∃ r ∈ F.pushed, v = F.fst r ∨ v = F.snd r) (t : ι) :
    squareVertices (sq t) ⊆ b.S := fun v hv =>
  (hb.2.1 v).2 (or_iff_not_imp_left.2 (hall t v hv))

end PushForest

end FloerLinks.Detection
