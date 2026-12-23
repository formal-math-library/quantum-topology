/-
Chains on the words of hexagons as labels of gaps.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.StateSum

/-!
# The gaps along the word of a hexagon

A chain on a word is given by the labels of its gaps and a junction at each point. In the word of
a hexagon the left end of a chord is the inner end, seen from the outer gap, when the root goes out
and the other end when it comes in, so the weights of the chords are those of their inner ends.

## Main definitions

* `LatticeConjectures.Modular.IsGapPath`: gaps that follow each other along a word.
* `LatticeConjectures.Modular.pathChain`: the chain of labels and junctions along a word.
* `LatticeConjectures.Modular.leftGap`, `LatticeConjectures.Modular.rightGap`: the gaps beside a
  point in the word of its hexagon.

## Main results

* `LatticeConjectures.Modular.chordWeight_eq_prod`: the weight of a chain as a product.
* `LatticeConjectures.Modular.prod_leftEnds_eq`: left ends against inner ends.
* `LatticeConjectures.Modular.prod_hexagons_innerEnds`: the product over all hexagons.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB

universe u v

/-! ### Words with labelled gaps -/

section Path

variable {α : Type*} {G : Type v}

/-- The gaps `lf a` on the left and `rt a` on the right of the points `a` of a word lead from `g`
to `h`. -/
def IsGapPath (lf rt : α → G) : List α → G → G → Prop
  | [], g, h => g = h
  | a :: l, g, h => lf a = g ∧ IsGapPath lf rt l (rt a) h

variable {lf rt : α → G}

/-- Paths that meet join. -/
theorem IsGapPath.append : ∀ {l₁ l₂ : List α} {g k h : G},
    IsGapPath lf rt l₁ g k → IsGapPath lf rt l₂ k h → IsGapPath lf rt (l₁ ++ l₂) g h
  | [], _, _, _, _, h₁, h₂ => by cases h₁; exact h₂
  | _ :: _, _, _, _, _, h₁, h₂ => ⟨h₁.1, h₁.2.append h₂⟩

/-- A path may be given by equal ends. -/
theorem IsGapPath.congr {l : List α} {g g' h h' : G} (hp : IsGapPath lf rt l g h) (hg : g = g')
    (hh : h = h') : IsGapPath lf rt l g' h' :=
  hg ▸ hh ▸ hp

/-- A map of the gaps carries paths to paths. -/
theorem IsGapPath.map {G' : Type*} (f : G → G') : ∀ {l : List α} {g h : G},
    IsGapPath lf rt l g h → IsGapPath (f ∘ lf) (f ∘ rt) l (f g) (f h)
  | [], _, _, h => congrArg f h
  | _ :: _, _, _, h => ⟨congrArg f h.1, h.2.map f⟩

/-- A path read backwards. -/
theorem IsGapPath.reverse : ∀ {l : List α} {g h : G},
    IsGapPath lf rt l g h → IsGapPath rt lf l.reverse h g
  | [], _, _, h => h.symm
  | _ :: _, _, _, h => by
    rw [List.reverse_cons]
    exact h.2.reverse.append ⟨rfl, h.1⟩

/-- Numbered gaps between numbered points form a path. -/
theorem isGapPath_finRange : ∀ {n : ℕ} (f : Fin n → α) (G' : Fin (n + 1) → G),
    (∀ i, lf (f i) = G' i.castSucc) → (∀ i, rt (f i) = G' i.succ) →
      IsGapPath lf rt ((List.finRange n).map f) (G' 0) (G' (Fin.last n))
  | 0, _, _, _, _ => rfl
  | n + 1, f, G', hl, hr => by
    rw [List.finRange_succ, List.map_cons, List.map_map]
    refine ⟨hl 0, ?_⟩
    rw [hr 0]
    exact isGapPath_finRange (f ∘ Fin.succ) (G' ∘ Fin.succ)
      (fun i => (hl i.succ).trans (congrArg G' (Fin.castSucc_succ i)))
      fun i => hr i.succ

end Path

/-! ### Chains along paths -/

section Chain

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

/-- The chain with given labels of the gaps along a word and given junctions at its points. -/
def pathChain (lf rt : α → M) : ∀ {l : List α}, (∀ a ∈ l, Step T (pt a) (lf a) (rt a)) →
    ∀ {g h : M}, IsGapPath lf rt l g h → Chain T pt l g h
  | [], _, _, _, hp => ⟨⟨⟩, hp⟩
  | a :: _, φ, _, _, hp =>
    ⟨rt a, hp.1 ▸ φ a List.mem_cons_self,
      pathChain lf rt (fun b hb => φ b (List.mem_cons_of_mem _ hb)) hp.2⟩

variable [DecidableEq α]

/-- The junctions of the chain of given labels and junctions. -/
theorem junctionAt_pathChain (lf rt : α → M) : ∀ {l : List α}
    (φ : ∀ a ∈ l, Step T (pt a) (lf a) (rt a)) {g h : M} (hp : IsGapPath lf rt l g h) {x : α}
    (hx : x ∈ l), junctionAt (pathChain lf rt φ hp) x = some ⟨pt x, lf x, rt x, φ x hx⟩
  | [], _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | a :: l, φ, g, h, ⟨hg, hp⟩, x, hx => by
    subst hg
    by_cases hxa : x = a
    · subst hxa
      simp [pathChain, junctionAt]
    · simp only [pathChain, junctionAt, if_neg hxa]
      exact junctionAt_pathChain lf rt _ hp ((List.mem_cons.1 hx).resolve_left hxa)

/-- A chain has a junction at each point of its word. -/
theorem exists_junctionAt : ∀ {l : List α} {g h : M} (c : Chain T pt l g h) {x : α}, x ∈ l →
    ∃ J, junctionAt c x = some J
  | [], _, _, _, _, hx => absurd hx List.not_mem_nil
  | a :: _, g, _, ⟨k, φ, c⟩, x, hx => by
    by_cases hxa : x = a
    · exact ⟨⟨pt a, g, k, φ⟩, by simp [junctionAt, hxa]⟩
    · obtain ⟨J, hJ⟩ := exists_junctionAt c ((List.mem_cons.1 hx).resolve_left hxa)
      exact ⟨J, by simp [junctionAt, hxa, hJ]⟩

/-- The gap label on the left of a point of a chain. -/
def leftLabel {l : List α} {g h : M} (c : Chain T pt l g h) (x : α) : M :=
  (junctionAt c x).elim g fun J => J.2.1

/-- The gap label on the right of a point of a chain. -/
def rightLabel {l : List α} {g h : M} (c : Chain T pt l g h) (x : α) : M :=
  (junctionAt c x).elim h fun J => J.2.2.1

/-- The labels of a chain lead from its leftmost gap to its rightmost one. -/
theorem isGapPath_chain : ∀ {l : List α}, l.Nodup → ∀ {g h : M} (c : Chain T pt l g h),
    IsGapPath (leftLabel c) (rightLabel c) l g h
  | [], _, _, _, c => c.2
  | a :: l, hl, g, h, ⟨k, φ, c⟩ => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    refine ⟨by simp [leftLabel, junctionAt], ?_⟩
    rw [show rightLabel (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h) a = k by
      simp [rightLabel, junctionAt]]
    have key : ∀ {l' : List α} {g' h' : M}, a ∉ l' →
        IsGapPath (leftLabel c) (rightLabel c) l' g' h' → (∀ x ∈ l', x ∈ l) →
          IsGapPath (leftLabel (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h))
            (rightLabel (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h)) l' g' h' := by
      intro l'
      induction l' with
      | nil => intro g' h' _ hp _; exact hp
      | cons b l' ih =>
        intro g' h' hb hp hs
        simp only [List.mem_cons, not_or] at hb
        obtain ⟨J, hJ⟩ := exists_junctionAt c (hs b List.mem_cons_self)
        obtain ⟨hp₁, hp₂⟩ := hp
        simp only [leftLabel, rightLabel, hJ, Option.elim] at hp₁ hp₂
        refine ⟨by simp [leftLabel, junctionAt, Ne.symm hb.1, hJ, hp₁], ?_⟩
        simpa [rightLabel, junctionAt, Ne.symm hb.1, hJ] using
          ih hb.2 hp₂ fun x hx => hs x (List.mem_cons_of_mem _ hx)
    exact key ha (isGapPath_chain hl' c) fun x hx => hx

/-- The left ends of the pairs in a word. -/
def leftEnds (σ : α → α) (l : List α) : Finset α :=
  l.toFinset.filter fun x => σ x ∈ l ∧ l.idxOf x < l.idxOf (σ x)

open Classical in
/-- **The weight of a chain.** The product over the left ends of the roots of the ratios of the
gaps on the right and on the left. -/
theorem chordWeight_eq_prod (σ : α → α) : ∀ {l : List α}, l.Nodup → ∀ {g h : M}
    (c : Chain T pt l g h), chordWeight σ c =
      ∏ x ∈ leftEnds σ l, √(T.qdim (rightLabel c x) / T.qdim (leftLabel c x))
  | [], _, _, _, _ => by simp [chordWeight, leftEnds]
  | a :: l, hl, g, h, ⟨k, φ, c⟩ => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rw [chordWeight, chordWeight_eq_prod σ hl' c]
    have htail : ∀ x ∈ l, (x ∈ leftEnds σ (a :: l) ↔ x ∈ leftEnds σ l) := fun x hx => by
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      simp only [leftEnds, Finset.mem_filter, List.mem_toFinset, List.mem_cons, hx, or_true,
        true_and, List.idxOf_cons_ne _ hxa.symm]
      by_cases hσ : σ x = a
      · simp [hσ, ha]
      · simp [hσ, List.idxOf_cons_ne _ (Ne.symm hσ)]
    have hhead : a ∈ leftEnds σ (a :: l) ↔ σ a ∈ l := by
      simp only [leftEnds, Finset.mem_filter, List.mem_toFinset, List.mem_cons, true_or,
        true_and, List.idxOf_cons_self]
      by_cases hσ : σ a = a
      · simp [hσ, ha]
      · simp [hσ, List.idxOf_cons_ne _ (Ne.symm hσ)]
    have hsub : ∀ x ∈ leftEnds σ l, x ∈ l := fun x hx =>
      List.mem_toFinset.1 (Finset.mem_filter.1 hx).1
    have hset : leftEnds σ (a :: l) =
        if σ a ∈ l then insert a (leftEnds σ l) else leftEnds σ l := by
      ext x
      by_cases hxl : x ∈ l
      · have hxa : x ≠ a := fun e => ha (e ▸ hxl)
        rw [htail x hxl]
        split_ifs <;> simp [hxa]
      · have hx' : x ∉ leftEnds σ l := fun e => hxl (hsub x e)
        by_cases hxa : x = a
        · subst hxa
          rw [hhead]
          split_ifs with h₁ <;> simp [h₁, hx']
        · have : x ∉ leftEnds σ (a :: l) := fun e => by
            have := List.mem_toFinset.1 (Finset.mem_filter.1 e).1
            simp [hxa, hxl] at this
          split_ifs <;> simp [this, hx', hxa]
    have hrest : ∀ x ∈ leftEnds σ l,
        √(T.qdim (rightLabel (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h) x) /
          T.qdim (leftLabel (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h) x)) =
        √(T.qdim (rightLabel c x) / T.qdim (leftLabel c x)) := fun x hx => by
      have hxl := hsub x hx
      have hxa : x ≠ a := fun e => ha (e ▸ hxl)
      obtain ⟨J, hJ⟩ := exists_junctionAt c hxl
      simp [rightLabel, leftLabel, junctionAt, hxa, hJ]
    rw [hset]
    split_ifs with h₁
    · rw [Finset.prod_insert fun e => ha (hsub a e), Finset.prod_congr rfl hrest]
      simp [rightLabel, leftLabel, junctionAt]
    · rw [Finset.prod_congr rfl hrest, one_mul]

end Chain

/-! ### The word of a hexagon -/

section Hexagon

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The gap on the left of a point in the word of its hexagon. -/
def leftGap (out : Bool) (x : Γ.SidePoint L.mid L.corner) : L.Gap :=
  bif out then gapBefore L x else gapAfter L x

/-- The gap on the right of a point in the word of its hexagon. -/
def rightGap (out : Bool) (x : Γ.SidePoint L.mid L.corner) : L.Gap :=
  bif out then gapAfter L x else gapBefore L x

/-- The gaps along one side. -/
theorem isGapPath_sideWord (out : Bool) (d : D) (c t : Bool) :
    IsGapPath (leftGap L out) (rightGap L out) (sideWord L d c t out)
      ⟨d, c, t, if out then 0 else Fin.last _⟩ ⟨d, c, t, if out then Fin.last _ else 0⟩ := by
  have h : IsGapPath (gapBefore L) (gapAfter L)
      ((List.finRange (Γ.sidePoints L.mid L.corner d c t)).map
        fun i => (⟨d, c, t, i⟩ : Γ.SidePoint L.mid L.corner))
      ⟨d, c, t, 0⟩ ⟨d, c, t, Fin.last _⟩ :=
    isGapPath_finRange _ (fun i => (⟨d, c, t, i⟩ : L.Gap)) (fun _ => rfl) fun _ => rfl
  cases out
  · exact h.reverse
  · exact h

variable {L}

/-- Of two points of the word the one of smaller rank is further left exactly when the root goes
out. -/
theorem idxOf_hexagonWord_lt_iff {r : D} {out t : Bool} {x y : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ hexagonWord L r out t) (hy : y ∈ hexagonWord L r out t) :
    (hexagonWord L r out t).idxOf x < (hexagonWord L r out t).idxOf y ↔
      bif out then wordKey L r out x < wordKey L r out y
      else wordKey L r out y < wordKey L r out x := by
  have hp := List.pairwise_iff_getElem.1 (pairwise_hexagonWord (L := L) r out t)
  have hi := List.idxOf_lt_length_of_mem hx
  have hj := List.idxOf_lt_length_of_mem hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using hp _ _ hi hj h
  · rcases lt_trichotomy ((hexagonWord L r out t).idxOf x) ((hexagonWord L r out t).idxOf y)
      with h' | h' | h'
    · exact h'
    · obtain rfl := (List.idxOf_inj hx).1 h'
      cases out <;> exact absurd h (lt_irrefl _)
    · have := hp _ _ hj hi h'
      simp only [List.getElem_idxOf] at this
      cases out <;> exact absurd h (lt_asymm this)

/-- Seen from the outer gap the inner end of a chord is the end of smaller rank. -/
theorem isInnerEnd_iff_wordKey (base : V → Bool → L.Gap) {r : D} {out : Bool}
    {x : Γ.SidePoint L.mid L.corner} (hx : Γ.vert x.1 = Γ.vert r)
    (hb : base (Γ.vert r) x.2.2.1 = outerGap L r out x.2.2.1) :
    IsInnerEnd L base x ↔ wordKey L r out x < wordKey L r out (L.chord x) := by
  have hv : Γ.vert (outerGap L r out x.2.2.1).1 = Γ.vert x.1 := hx.symm
  unfold IsInnerEnd
  rw [hx, hb, isInside_iff_cyclic L r x _ hx hv rfl]
  have hne := L.chord_ne x
  have hy : Γ.vert (L.chord x).1 = Γ.vert r := (L.chord_vert x).trans hx
  have hyt := L.chord_sheet x
  revert hne hy hyt
  generalize L.chord x = y
  intro hne hy hyt
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  dsimp only at hx hy hyt
  subst hyt
  have hxy : dx = dy → cx = cy → (ix : ℕ) = iy → False := by
    intro e₁ e₂ e₃
    subst e₁ e₂
    exact hne (by rw [Fin.ext e₃])
  have hr : dx = r → cx = false → (ix : ℕ) < L.mid (Γ.edge r) ty := by
    intro e₁ e₂
    subst e₁ e₂
    exact ix.isLt
  have hr' : dy = r → cy = false → (iy : ℕ) < L.mid (Γ.edge r) ty := by
    intro e₁ e₂
    subst e₁ e₂
    exact iy.isLt
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw pointKey gapKey placeKey wordKey outerGap
  dsimp only
  simp only [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
  have h1 := L.trivalent.rot_ne r
  have h2 := L.trivalent.rot_rot_ne r
  have h3 := L.trivalent.rot_rot_ne_rot r
  generalize (ix : ℕ) = i, (iy : ℕ) = j at hxy hr hr' ⊢
  clear hne
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hx with e | e | e <;>
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hy with e' | e' | e' <;>
    subst e e' <;> cases cx <;> cases cy <;> cases out <;>
    simp [sideNumber, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      at hxy hr hr' ⊢ <;>
    omega

/-- **Left ends against inner ends.** When partners have equal gaps, the product of the ratios at
the left ends of a hexagon is that at its inner ends. -/
theorem prod_leftEnds_eq (base : V → Bool → L.Gap) (r : D) (out t : Bool)
    (hb : base (Γ.vert r) t = outerGap L r out t) (f : L.Gap → ℝ)
    (hf : ∀ x ∈ hexagonWord L r out t, f (gapAfter L x) = f (gapBefore L (L.chord x))) :
    open Classical in
    ∏ x ∈ leftEnds L.chord (hexagonWord L r out t),
        √(f (rightGap L out x) / f (leftGap L out x)) =
      ∏ x ∈ (hexagonWord L r out t).toFinset.filter (IsInnerEnd L base),
        √(f (gapAfter L x) / f (gapBefore L x)) := by
  classical
  have inner : ∀ x ∈ hexagonWord L r out t, (IsInnerEnd L base x ↔
      wordKey L r out x < wordKey L r out (L.chord x)) := fun x hx => by
    obtain ⟨hv, rfl⟩ := mem_hexagonWord.1 hx
    exact isInnerEnd_iff_wordKey base hv hb
  have left : ∀ x ∈ hexagonWord L r out t, (x ∈ leftEnds L.chord (hexagonWord L r out t) ↔
      if out then IsInnerEnd L base x else IsInnerEnd L base (L.chord x)) := fun x hx => by
    have hy := chord_mem_hexagonWord hx
    simp only [leftEnds, Finset.mem_filter, List.mem_toFinset, hx, hy, true_and]
    rw [idxOf_hexagonWord_lt_iff hx hy, inner x hx, inner _ hy, L.chord_chord]
    cases out <;> rfl
  cases out
  · refine Finset.prod_nbij' L.chord L.chord (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => L.chord_chord x) (fun x _ => L.chord_chord x) fun x hx => ?_
    · have hxl := List.mem_toFinset.1 (Finset.mem_filter.1 hx).1
      exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (chord_mem_hexagonWord hxl),
        by simpa using (left x hxl).1 hx⟩
    · obtain ⟨hxl, hx'⟩ := Finset.mem_filter.1 hx
      have hxl := List.mem_toFinset.1 hxl
      exact (left _ (chord_mem_hexagonWord hxl)).2 (by simpa [L.chord_chord] using hx')
    · have hxl := List.mem_toFinset.1 (Finset.mem_filter.1 hx).1
      simp only [leftGap, rightGap, cond_false]
      rw [hf x hxl, hf _ (chord_mem_hexagonWord hxl), L.chord_chord]
  · refine Finset.prod_congr ?_ fun x _ => rfl
    ext x
    by_cases hx : x ∈ hexagonWord L r true t
    · simp [left x hx, hx]
    · simp [leftEnds, hx]

/-- **The inner ends of all hexagons.** A product over the hexagons, each read from a chosen
root, of products over their inner ends is the product over all inner ends. -/
theorem prod_hexagons_innerEnds [Fintype V] {R : Type*} [CommMonoid R]
    (base : V → Bool → L.Gap) [DecidablePred (IsInnerEnd L base)]
    [Fintype {x // IsInnerEnd L base x}] (root : V → D) (hroot : ∀ v, Γ.vert (root v) = v)
    (out : V → Bool) (F : Γ.SidePoint L.mid L.corner → R) :
    ∏ k : V × Bool, ∏ x ∈ (hexagonWord L (root k.1) (out k.1) k.2).toFinset.filter
        (IsInnerEnd L base), F x =
      ∏ x : {x // IsInnerEnd L base x}, F x.1 := by
  classical
  rw [← Finset.prod_subtype (Finset.univ.filter (IsInnerEnd L base)) (by simp) F,
    ← Finset.prod_fiberwise _ fun x : Γ.SidePoint L.mid L.corner => (Γ.vert x.1, x.2.2.1)]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, mem_hexagonWord, hroot, Finset.mem_univ,
    true_and, Prod.ext_iff]
  tauto

end Hexagon

end LatticeConjectures.Modular
