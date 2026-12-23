/-
The cylinders of a third move at its normal state and back undo each other.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.GluedActs
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleSeams

/-!
# The cylinder back at the normal state

At the normal state of a third move the cylinder with minimal seams followed by the one back is the
identity, without a power of `ω`.  None or two of the three crossings are then smoothed against the
directions, and the smoothings on both sides of the move are the same.  So strand, colour and
direction leave one partner to each mark: either all seams lead to the other side, or all turn back,
around arcs that have the fringe on different sides before and after the move.

## Main results

* `FurtherTheory.comp_eq_id_of_normalState`
-/

noncomputable section

namespace FurtherTheory

open BarNatan CategoryTheory Diagram.PD _root_.ClarkMorrisonWalker
  _root_.ClarkMorrisonWalker.Triangle Relation Sum
open BarNatan.OrientedTangleDiagram (triangle triangle' triangleStart)
attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin
  QuickDecide.forallFunSucc QuickDecide.forallFunZero QuickDecide.forallSigma QuickDecide.forallSum

/-- None or two of the crossings are smoothed against the directions. -/
def evenlyAgainst (a b c : Bool) (u : Fin 3 → Bool) : Bool :=
  isAgainst a b c u 0 == (isAgainst a b c u 1 ^^ isAgainst a b c u 2)

/-- The normal state smooths none or two of the crossings against the directions. -/
theorem evenlyAgainst_normalState : ∀ (h : Equiv.Perm (Fin 3)) (a b c : Bool),
    evenlyAgainst a b c (fun k => normalState h a b c k == heights h k) = true := by
  decide +kernel

theorem exists_isAgainst_iff {a b c : Bool} {u : Fin 3 → Bool} (h : evenlyAgainst a b c u = true) :
    (∀ k, isAgainst a b c u k = false) ∨
      ∃ x : Bool → Fin 3, x false ≠ x true ∧ ∀ k, isAgainst a b c u k = true ↔ ∃ e, x e = k := by
  have key : ∀ g : Fin 3 → Bool, (g 0 == (g 1 ^^ g 2)) = true → (∀ k, g k = false) ∨
      ∃ x y, x ≠ y ∧ ∀ k, g k = true ↔ x = k ∨ y = k := by
    decide
  refine (key _ h).imp_right fun ⟨x, y, hne, hk⟩ => ⟨fun e => cond e y x, hne, fun k => ?_⟩
  rw [hk, Bool.exists_bool]
  rfl

/-- With evenly many such crossings a picture without circles shows the smoothings. -/
theorem eq_of_evenlyAgainst : ∀ u u' : Fin 3 → Bool,
    (∀ q, (sideModel false u).pair q = (sideModel true u').pair q) →
    Fintype.card (sideModel false u).Loop + Fintype.card (sideModel true u').Loop = 0 →
    ∀ a b c, evenlyAgainst a b c u = true → ∀ k, u' k = u k := by
  decide +kernel

/-- Two marks, named by side, crossing and kind, lie on one strand of two sides with the same
smoothings and have one colour, and a seam that starts at one of them ends at the other. -/
def CanJoin (a b c : Bool) (u : Fin 3 → Bool) (s : Bool) (k : Fin 3) (t : Bool) (s' : Bool)
    (k' : Fin 3) (t' : Bool) : Prop :=
  isAgainst a b c u k = true ∧ isAgainst a b c u k' = true ∧ (t' ^^ s') = (!(t ^^ s)) ∧
    sideColour s' a b c k' = sideColour s a b c k ∧
    ∃ p, triangleStart a b c (inr ⟨k, p⟩) = (!t) ∧
      ∃ p', triangleStart a b c (inr ⟨k', p'⟩) = (!t') ∧
        strandNo s (!s) u u (inr ⟨k, p⟩) = strandNo s' (!s') u u (inr ⟨k', p'⟩)

instance (a b c u s k t s' k' t') : Decidable (CanJoin a b c u s k t s' k' t') := by
  unfold CanJoin; infer_instance

/-- Whether a strand leads from a point of a side to an end by some arcs without passing a mark. -/
def goesOut (a b c s : Bool) (u : Fin 3 → Bool) : ℕ → ArcEnd (Fin 3) (fun _ => 4) 6 → Bool
  | 0, _ => false
  | n + 1, x => Sum.elim (fun _ => true) (fun y => !isAgainst a b c u y.1 &&
      goesOut a b c s u n (inr ⟨y.1, turn (u y.1) y.2⟩)) ((sideArcs s).pair x)

/-- Either all marks can only be joined to the other side, or all only to the same side; then the
arcs between them have the fringe on different sides before and after the move. -/
theorem canJoin_or : ∀ u : Fin 3 → Bool,
    (∀ q, (sideModel false u).pair q = (sideModel true u).pair q) →
    ∀ a b c, evenlyAgainst a b c u = true →
      (∀ s k t s' k' t', CanJoin a b c u s k t s' k' t' → k' ≠ k ∧ s' = (!s) ∧ t' = t) ∨
      (∀ s k t s' k' t', CanJoin a b c u s k t s' k' t' → k' ≠ k ∧ s' = s ∧ t' = (!t)) ∧
        ∃ f : Bool, ∀ s k, isAgainst a b c u k = true →
          ∀ p, triangleStart a b c (inr ⟨k, p + 1⟩) = (f ^^ s) →
            goesOut a b c s u 7 (inr ⟨k, p⟩) = true := by
  decide +kernel

section Side

variable {a b c i : Bool} {u : Fin 3 → Bool}
  {L L' : OrientedTangleDiagram [a, b, c, !a, !b, !c]} {v : L.State} {w : L'.State}
  {e : Fin L.numCrossings → Fin 3} {e' : Fin L'.numCrossings → Fin 3}

/-- A strand of a side leads out of the hole. -/
theorem IsMoveSide.leadsOut (h : IsMoveSide i u L v e) : ∀ n x,
    goesOut a b c i u n (pointNo e x) = true → LeadsOut L v x := by
  intro n
  induction n with
  | zero => exact fun x hx => absurd hx Bool.false_ne_true
  | succ n ih =>
    intro x hx
    have hp := h.pair x
    rcases hy : L.arcs.pair x with q | ⟨k, p⟩
    · exact .arc hy
    · rw [hy] at hp
      simp only [goesOut, ← hp, pointNo, Sum.map_inr, Sum.elim_inr, Bool.and_eq_true,
        Bool.not_eq_true'] at hx
      refine .pass hy (fun hd => ?_) (ih _ ?_)
      · exact Bool.false_ne_true (hx.1.symm.trans ((h.isAgainst_eq k).2 hd))
      · exact (congrArg (fun p => goesOut a b c i u n (inr ⟨e k, p⟩)) (h.turn k p)).trans hx.2

/-- Marks on one strand of two sides that have one colour and opposite directions can be joined. -/
theorem canJoin_of_isSide {i' : Bool} (h : IsMoveSide i u L v e) (h' : IsMoveSide i' u L' w e')
    (hi : i' = !i) {χ χ'} (hχ : Alternates L.arcs χ) (hχ' : Alternates L'.arcs χ')
    (hends : ∀ q, χ (inl q) = χ' (inl q)) {n n' : HoleMark L L'} {x y}
    (hx : LiesAtDart L L' v w n x) (hy : LiesAtDart L L' v w n' y)
    (hxy : EqvGen (_root_.ClarkMorrisonWalker.StrandStep L L' v w) x y)
    (henters : markEnters L L' n' = !markEnters L L' n)
    (hcol : holeColour L L' χ χ' n' = holeColour L L' χ χ' n) :
    CanJoin a b c u (Sum.elim (fun _ => i) (fun _ => i') n)
      (Sum.elim (fun x => e x.1) (fun x => e' x.1) n) (Sum.elim Prod.snd Prod.snd n)
      (Sum.elim (fun _ => i) (fun _ => i') n') (Sum.elim (fun x => e x.1) (fun x => e' x.1) n')
      (Sum.elim Prod.snd Prod.snd n') := by
  subst hi
  let side : HoleMark L L' → Bool := Sum.elim (fun _ => i) fun _ => !i
  let no : HoleMark L L' → Fin 3 := Sum.elim (fun x => e x.1) fun x => e' x.1
  let kind : HoleMark L L' → Bool := Sum.elim Prod.snd Prod.snd
  have hcolour : ∀ n, holeColour L L' χ χ' n =
      (χ (inl (0 : Fin 6)) ^^ sideColour (side n) a b c (no n)) := by
    rintro (⟨k, t⟩ | ⟨k, t⟩)
    · exact h.crossingColour_eq hχ k
    · exact (h'.crossingColour_eq hχ' k).trans (congrArg (· ^^ _) (hends _).symm)
  have henter : ∀ n, (kind n ^^ side n) = (i ^^ markEnters L L' n) := by
    rintro (⟨k, t⟩ | ⟨k, t⟩) <;> cases i <;> cases t <;> rfl
  have hdart : ∀ n x, LiesAtDart L L' v w n x → isAgainst a b c u (no n) = true ∧
      ∃ p, triangleStart a b c (inr ⟨no n, p⟩) = (!kind n) ∧
        Sum.elim (fun x => strandNo i (!i) u u (pointNo e x))
          (fun x => strandNo (!i) i u u (pointNo e' x)) x =
            strandNo (side n) (!side n) u u (inr ⟨no n, p⟩) := by
    rintro (⟨k, t⟩ | ⟨k, t⟩) _ ⟨hk, p, rfl, hp⟩
    · exact ⟨(h.isAgainst_eq k).2 hk, p, (h.start k p).symm.trans hp, rfl⟩
    · exact ⟨(h'.isAgainst_eq k).2 hk, p, (h'.start k p).symm.trans hp,
        congrArg (fun i' => strandNo (!i) i' u u (inr ⟨e' k, p⟩)) (Bool.not_not i).symm⟩
  obtain ⟨h₁, p, h₂, h₃⟩ := hdart n x hx
  obtain ⟨h₁', p', h₂', h₃'⟩ := hdart n' y hy
  refine ⟨h₁, h₁', ?_, ?_, p, h₂, p', h₂', h₃.symm.trans (Eq.trans ?_ h₃')⟩
  · exact (henter n').trans ((congrArg (i ^^ ·) henters).trans
      ((Bool.xor_not _ _).trans (congrArg Bool.not (henter n).symm)))
  · exact Bool.xor_right_inj.1 ((hcolour n').symm.trans (hcol.trans (hcolour n)))
  · exact congrArg (Quot.lift _ (strandNo_strandStep h h')) (Quot.eqvGen_sound hxy)

end Side

section Act

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {a b c : Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {L L' : OrientedTangleDiagram [a, b, c, !a, !b, !c]}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {s : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {t : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
  {u : Fin 3 → Bool} {e : Fin L.numCrossings ≃ Fin 3} {e' : Fin L'.numCrossings ≃ Fin 3}

/-- The partner of a mark in the hole is the mark that the marks to which it can be joined are. -/
theorem mate_eq_of_canJoin {i i' : Bool} (h : IsMoveSide i u L (holeState L T s) e)
    (h' : IsMoveSide i' u L' (holeState L' T t) e') (hi : i' = !i)
    (hL : IsEmpty (L.smoothing (holeState L T s)).Loop)
    (hL' : IsEmpty (L'.smoothing (holeState L' T t)).Loop) {mate : HoleMark L L' → HoleMark L L'}
    (hs : StaysOnStrands L L' (holeState L T s) (holeState L' T t) mate)
    (hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := s) (a' := t))))
    (hχ : (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0)
    {n n₁ : HoleMark L L'} (hn : IsPresentMark L L' (holeState L T s) (holeState L' T t) n)
    (key : ∀ s' k' t', CanJoin a b c u (Sum.elim (fun _ => i) (fun _ => i') n)
      (Sum.elim (fun x => e x.1) (fun x => e' x.1) n) (Sum.elim Prod.snd Prod.snd n) s' k' t' →
      s' = Sum.elim (fun _ => i) (fun _ => i') n₁ ∧
        k' = Sum.elim (fun x => e x.1) (fun x => e' x.1) n₁ ∧ t' = Sum.elim Prod.snd Prod.snd n₁) :
    mate n = n₁ := by
  obtain ⟨χ, χ', hc, hc', hends, hmate⟩ := exists_liesAtDart_mate (D := D) (J := J) (ν := ν)
    (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ') (a := s) (a' := t)
    (by rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]; exact Nat.zero_le _)
  obtain ⟨x, hx, -⟩ := exists_liesAtDart_side hn true
  obtain ⟨y, hy, hxy, h₁, h₂⟩ := hmate mate hs hm hχ n x hx
  have := key _ _ _ (canJoin_of_isSide h h' hi hc hc' hends hx hy hxy h₁ h₂)
  generalize mate n = n' at this
  subst hi
  rcases n' with ⟨k, t⟩ | ⟨k, t⟩ <;> rcases n₁ with ⟨k₁, t₁⟩ | ⟨k₁, t₁⟩
  · exact congrArg inl (Prod.ext (e.injective this.2.1) this.2.2)
  · exact absurd this.1 (Bool.self_ne_not i)
  · exact absurd this.1 (Bool.not_ne_self i)
  · exact congrArg inr (Prod.ext (e'.injective this.2.1) this.2.2)

/-- **The cylinder forth and the one back undo each other** if none or two of the crossings are
smoothed against the directions and both sides have the same smoothings. -/
theorem comp_eq_id_of_isMoveSide (h : IsMoveSide false u L (holeState L T s) e)
    (h' : IsMoveSide true u L' (holeState L' T t) e')
    (hu : ∀ q, (sideModel false u).pair q = (sideModel true u).pair q)
    (heven : evenlyAgainst a b c u = true)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') t}
    {y' : stateObject R ω (D.composite (withActive L' T) J' ν' hJ') t ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) s}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' s t y)
    (hy' : IsSeamSurface D T J' ν' hJ' J ν hJ t s y') : y ≫ y' = 𝟙 _ := by
  obtain ⟨⟨-, hL, hL'⟩, hout, mate, ⟨hs, hm, hχ⟩, -, rfl⟩ := isSeamSurface_iff.1 hy
  obtain ⟨-, -, mate', ⟨hs', hm', hχ'⟩, -, rfl⟩ := isSeamSurface_iff.1 hy'
  have key := fun n n₁ => mate_eq_of_canJoin (n := n) (n₁ := n₁) h h' rfl hL hL' hs hm hχ
  have key' := fun n n₁ => mate_eq_of_canJoin (n := n) (n₁ := n₁) h' h rfl hL' hL hs' hm' hχ'
  rcases exists_isAgainst_iff heven with h0 | ⟨x, hne, hx⟩
  · have h₁ : ∀ c, ¬IsDisorientedIn L (holeState L T s) c := fun k hk =>
      Bool.false_ne_true ((h0 _).symm.trans ((h.isAgainst_eq k).2 hk))
    have h₂ : ∀ c, ¬IsDisorientedIn L' (holeState L' T t) c := fun k hk =>
      Bool.false_ne_true ((h0 _).symm.trans ((h'.isAgainst_eq k).2 hk))
    exact comp_eq_id_of_vertical hout hL hL' (e.trans e'.symm) (fun c => iff_of_false (h₂ _) (h₁ c))
      (fun c _ hc => (h₁ c hc).elim) hm hm' hχ hχ'
  let σ := Equiv.swap (x false) (x true)
  have hσ : ∀ i, σ (x i) = x !i := by
    rintro (_ | _)
    exacts [Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _]
  have hσσ : ∀ k, σ (σ k) = k := Equiv.congr_fun (Equiv.swap_swap _ _)
  have other : ∀ {s k t s' k' t'}, CanJoin a b c u s k t s' k' t' → k' ≠ k → k' = σ k := by
    intro s k t s' k' t' hj hk
    obtain ⟨i, rfl⟩ := (hx k).1 hj.1
    obtain ⟨i', rfl⟩ := (hx k').1 hj.2.1
    rw [hσ]
    exact congrArg x (Bool.eq_not_of_ne fun e => hk (congrArg x e))
  rcases canJoin_or u hu a b c heven with hv | ⟨hb, f, hf⟩
  · have sel : ∀ {s k t s' k' t'}, CanJoin a b c u s k t s' k' t' →
        ∀ {k₁}, σ k = k₁ → s' = (!s) ∧ k' = k₁ ∧ t' = t := fun hj _ hk =>
      have ⟨h₁, h₂, h₃⟩ := hv _ _ _ _ _ _ hj
      ⟨h₂, (other hj h₁).trans hk, h₃⟩
    let κ := e.trans (σ.trans e'.symm)
    have hκ : ∀ c, σ (e c) = e' (κ c) := fun c => (e'.apply_symm_apply _).symm
    have hκ' : ∀ c, σ (e' (κ c)) = e c := fun c => by rw [← hκ, hσσ]
    have hd : ∀ c, IsDisorientedIn L' (holeState L' T t) (κ c) ↔
        IsDisorientedIn L (holeState L T s) c := fun c => by
      rw [← h'.isAgainst_eq, ← h.isAgainst_eq, ← hκ, hx, hx]
      exact ⟨fun ⟨i, hi⟩ => ⟨!i, by rw [← hσ, hi, hσσ]⟩, fun ⟨i, hi⟩ => ⟨!i, by rw [← hσ, hi]⟩⟩
    exact comp_eq_id_of_vertical hout hL hL' κ hd (fun c t hc =>
      ⟨key _ _ hc fun _ _ _ hj => sel hj (hκ c),
        key _ _ ((hd c).2 hc) fun _ _ _ hj => sel hj (hκ' c),
        key' _ _ ((hd c).2 hc) fun _ _ _ hj => sel hj (hκ' c),
        key' _ _ hc fun _ _ _ hj => sel hj (hκ c)⟩) hm hm' hχ hχ'
  · have sel : ∀ {s k t s' k' t'}, CanJoin a b c u s k t s' k' t' →
        ∀ {i k₁}, k = x i → x (!i) = k₁ → s' = s ∧ k' = k₁ ∧ t' = !t := fun hj _ _ hk hk₁ =>
      have ⟨h₁, h₂, h₃⟩ := hb _ _ _ _ _ _ hj
      ⟨h₂, (other hj h₁).trans (((congrArg σ hk).trans (hσ _)).trans hk₁), h₃⟩
    have hd : ∀ c, IsDisorientedIn L (holeState L T s) c ↔ ∃ i, e.symm (x i) = c := fun c => by
      rw [← h.isAgainst_eq, hx]
      exact exists_congr fun i => e.symm_apply_eq.symm
    have hd' : ∀ c, IsDisorientedIn L' (holeState L' T t) c ↔ ∃ i, e'.symm (x i) = c := fun c => by
      rw [← h'.isAgainst_eq, hx]
      exact exists_congr fun i => e'.symm_apply_eq.symm
    have hE : ∀ i, e (e.symm (x i)) = x i := fun i => e.apply_symm_apply _
    have hE' : ∀ i, e' (e'.symm (x i)) = x i := fun i => e'.apply_symm_apply _
    refine comp_eq_id_of_turned hout hL hL' hd hd' (e.symm.injective.ne hne)
      (e'.symm.injective.ne hne)
      ⟨fun i t => key _ _ ((hd _).2 ⟨i, rfl⟩) fun _ _ _ hj => sel hj (hE i) (hE _).symm,
        fun i t => key _ _ ((hd' _).2 ⟨i, rfl⟩) fun _ _ _ hj => sel hj (hE' i) (hE' _).symm⟩
      ⟨fun i t => key' _ _ ((hd' _).2 ⟨i, rfl⟩) fun _ _ _ hj => sel hj (hE' i) (hE' _).symm,
        fun i t => key' _ _ ((hd _).2 ⟨i, rfl⟩) fun _ _ _ hj => sel hj (hE i) (hE _).symm⟩
      (b := f) (fun i p hp => h.leadsOut 7 _ (hf false _ ?_ p ?_))
      (fun i p hp => h'.leadsOut 7 _ (hf true _ ?_ p ?_)) hm hm' hχ hχ'
    · exact (h.isAgainst_eq _).2 ((hd _).2 ⟨i, rfl⟩)
    · exact (h.start _ _).symm.trans (hp.trans (Bool.xor_false f).symm)
    · exact (h'.isAgainst_eq _).2 ((hd' _).2 ⟨i, rfl⟩)
    · exact (h'.start _ _).symm.trans (hp.trans (Bool.xor_true f).symm)

end Act

section Move

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

/-- **The cylinder at the normal state and the one back undo each other.** -/
theorem comp_eq_id_of_normalState {s t}
    (hs : holeState (moveSide h a b c false).1 T s = normalState h a b c)
    {y : stateObject R ω (D.composite (withActive _ T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive _ T) J' ν' hJ') t}
    {y' : stateObject R ω (D.composite (withActive _ T) J' ν' hJ') t ⟶
      stateObject R ω (D.composite (withActive _ T) J ν hJ) s}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' s t y)
    (hy' : IsSeamSurface D T J' ν' hJ' J ν hJ t s y') : y ≫ y' = 𝟙 _ := by
  obtain ⟨h₁, h₂⟩ := smoothing_moveSide false (holeState (moveSide h a b c false).1 T s)
  obtain ⟨h₁', h₂'⟩ := smoothing_moveSide true (holeState (moveSide h a b c true).1 T t)
  obtain ⟨hp, hl, hl'⟩ := hy.2.1
  have hq := fun q => (h₁ q).symm.trans ((congrFun hp q).trans (h₁' q))
  have heven : evenlyAgainst a b c (sideState false (holeState (moveSide h a b c false).1 T s)) =
      true := by
    rw [hs]
    exact evenlyAgainst_normalState h a b c
  have e : sideState true (holeState (moveSide h a b c true).1 T t) =
      sideState false (holeState (moveSide h a b c false).1 T s) := funext <|
    eq_of_evenlyAgainst _ _ hq (by
      rw [← h₂, ← h₂', Fintype.card_eq_zero_iff.2 hl, Fintype.card_eq_zero_iff.2 hl']) a b c heven
  exact comp_eq_id_of_isMoveSide (isMoveSide_moveSide false _) (e ▸ isMoveSide_moveSide true _)
    (e ▸ hq) heven hy hy'

end Move

end FurtherTheory
