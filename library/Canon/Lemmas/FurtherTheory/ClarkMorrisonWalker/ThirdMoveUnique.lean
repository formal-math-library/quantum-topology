/-
Two chain maps of one third Reidemeister move are homotopic.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EdgeFaithful
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SlideIso
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveCore
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TriangleSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TripleEquivalence

/-!
# A third move has at most one class of chain maps

A chain map of a third move is given up to homotopy by the map between the retracts of the two
sides.  That map takes each state to the one with the same picture, by a multiple of one cylinder.
It is a chain map, so the coefficient at the normal state gives all others, as no multiple of an
edge of the cube is zero but those that are zero on its ends.

## Main results

* `ClarkMorrisonWalker.IsThirdMoveMap.homotopic`: two maps of one move are homotopic.
* `ClarkMorrisonWalker.IsThirdMoveMap.exists_homotopyEquiv`: they are homotopy equivalences.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Function Sum Triangle

/-- An edge of the cube of states. -/
abbrev IsEdge {n : ℕ} (v w : Fin n → Bool) : Prop := ∃ k, v k = false ∧ w = update v k true

section Edges

variable {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}

/-- **Multiples of isomorphisms cancel at the edges of a cube.** -/
theorem smul_eq_zero_of_edgeMap {c : R} {s t : Fin X.numCrossings → Bool} {k} (hk : s k = false)
    (ht : t = update s k true) {Z : DisCob R ω} :
    (∀ y : Z ⟶ stateObject R ω X s, IsIso y → (c • y) ≫ statesDiff R ω X s t = 0 → c • y = 0) ∧
    ∀ y : stateObject R ω X t ⟶ Z, IsIso y → statesDiff R ω X s t ≫ (c • y) = 0 → c • y = 0 := by
  subst ht
  have key : c • statesDiff R ω X s (update s k true) = 0 → c • 𝟙 (stateObject R ω X s) = 0 ∧
      c • 𝟙 (stateObject R ω X (update s k true)) = 0 := FurtherTheory.smul_id_eq_zero_of_edgeMap hk
  constructor <;> intro y hy h
  · rw [Linear.smul_comp, ← Linear.comp_smul, Preadditive.IsIso.comp_left_eq_zero] at h
    rw [← Category.comp_id y, ← Linear.comp_smul, (key h).1, Limits.comp_zero]
  · rw [Linear.comp_smul, ← Linear.smul_comp, Preadditive.IsIso.comp_right_eq_zero] at h
    rw [← Category.id_comp y, ← Linear.smul_comp, (key h).2, Limits.zero_comp]

variable {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}

/-- Multiples of isomorphisms cancel at the edges of a cube in a hole. -/
theorem smul_eq_zero_of_statesDiff {v w : L.State} (hw : IsEdge v w) {o} {c : R} {Z : DisCob R ω} :
    (∀ y : Z ⟶ stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o), IsIso y →
      (c • y) ≫ statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)
        (joinState L T w o) = 0 → c • y = 0) ∧
    ∀ y : stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T w o) ⟶ Z, IsIso y →
      statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)
        (joinState L T w o) ≫ (c • y) = 0 → c • y = 0 := by
  obtain ⟨k, hk, rfl⟩ := hw
  exact smul_eq_zero_of_edgeMap ((congrFun holeState_joinState k).trans hk)
    (update_joinState_inl k true).symm

/-- The differential of the retract at an edge along which no other path leads. -/
theorem restDiff_joinState {s : Fin 3 → L.State}
    (t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ))
      (FurtherTheory.tripleJoin s))
    {v w : L.State} (hv : ∀ i, s i ≠ v) (hw : ∀ i, s i ≠ w)
    (h : (¬IsEdge v (s 1) ∨ ¬IsEdge (s 0) w) ∧ (¬IsEdge v (s 2) ∨ ¬IsEdge (s 1) w)) (o) :
    t.restDiff (joinState L T v o) (joinState L T w o) =
      statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)
        (joinState L T w o) := by
  have ne : ∀ {v o}, (∀ i, s i ≠ v) → ∀ z, FurtherTheory.tripleJoin (T := T) s z ≠
      joinState L T v o := fun hv z e => hv z.1 (joinState_injective e).1
  have zero : ∀ {v w : L.State} {o o'}, v ≠ w → ¬IsEdge v w → statesDiff R ω
      (D.composite (withActive L T) J ν hJ) (joinState L T v o) (joinState L T w o') = 0 :=
    fun hne he => statesDiff_joinState_eq_zero (fun e => he e.2) fun e => hne e.1
  refine (t.restDiff_apply (ne hv) (ne hw)).trans
    (sub_eq_self.2 (Finset.sum_eq_zero fun o' _ => ?_))
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · rcases h.1 with h | h
    · exact (congrArg (· ≫ _) (zero (hv 1).symm h)).trans Limits.zero_comp
    · exact (congrArg (_ ≫ _ ≫ ·) (zero (hw 0) h)).trans
        ((congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero)
  · rcases h.2 with h | h
    · exact (congrArg (· ≫ _) (zero (hv 2).symm h)).trans Limits.zero_comp
    · exact (congrArg (_ ≫ _ ≫ ·) (zero (hw 1) h)).trans
        ((congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero)

end Edges

namespace Triangle

/-- No other path leads along an edge of the retract. -/
theorem not_isEdge_cancelledState : ∀ (h : Equiv.Perm (Fin 3)) (v w : Fin 3 → Bool),
    IsRetractState h v → IsRetractState h w → IsEdge v w →
      (¬IsEdge v (cancelledState h 1) ∨ ¬IsEdge (cancelledState h 0) w) ∧
        (¬IsEdge v (cancelledState h 2) ∨ ¬IsEdge (cancelledState h 1) w) := by
  decide +kernel

/-- The coefficient at a state of the retracts gives that at another one. -/
def Carries (h : Equiv.Perm (Fin 3)) (v w : Fin 3 → Bool) : Prop :=
  v = w ∨ IsRetractState h v ∧ IsRetractState h w ∧
    (IsEdge v w ∨ IsEdge (slideState h w) (slideState h v))

instance (h : Equiv.Perm (Fin 3)) (v w : Fin 3 → Bool) : Decidable (Carries h v w) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The retract is connected. -/
theorem exists_carries : ∀ (h : Equiv.Perm (Fin 3)) (v : {v // IsOrthogonal h v})
    (w : {w // IsRetractState h w}), ∃ x y, Carries h v x ∧ Carries h x y ∧ Carries h y w := by
  decide +kernel

end Triangle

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

variable {f f' : statesObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) ⟶
    statesObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ')}
  (hf : ∀ s t, IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t (f s t))
  (hf' : ∀ s t, IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t (f' s t))

include hf hf'

/-- Two entries between states of the retracts are multiples of one isomorphism or both zero. -/
theorem eq_or_exists_isIso {v w} (hv : IsRetractState h (holeState (moveSide h a b c false).1 T v))
    (hw : IsRetractState h (holeState (moveSide h a b c true).1 T w)) : f v w = f' v w ∨
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
        holeState (moveSide h a b c true).1 T w =
          slideState h (holeState (moveSide h a b c false).1 T v) ∧
        ∃ (k k' : R) (y : _), IsIso y ∧
          (holeState (moveSide h a b c false).1 T v = normalState h a b c → k = k') ∧
            f v w = k • y ∧ f' v w = k' • y := by
  by_cases ho : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
      holeState (moveSide h a b c true).1 T w =
        slideState h (holeState (moveSide h a b c false).1 T v)
  swap
  · exact .inl ((((hf v w).eq_zero_or hv hw).resolve_right ho).trans
      (((hf' v w).eq_zero_or hv hw).resolve_right ho).symm)
  refine .inr ⟨ho.1, ho.2, ?_⟩
  obtain ⟨k, -, hk, y, hy, e⟩ := (hf v w).exists_isUnit ho.1 hv ho.2
  obtain ⟨k', -, hk', y', hy', e'⟩ := (hf' v w).exists_isUnit ho.1 hv ho.2
  obtain ⟨hp, hy⟩ := FurtherTheory.isSeamSurface_iff.1 hy
  obtain rfl := FurtherTheory.eq_of_isSpanned_moveSide Bool.false_ne_true (.inl hp)
    ⟨(0 : Fin 6), congrFun hp.1 _⟩ hy (FurtherTheory.isSeamSurface_iff.1 hy').2
  exact ⟨k, k', y, FurtherTheory.isIso_of_isSpannedWithMinimalSeams hp.2.1 hp.2.2 hy,
    fun e => (hk e).trans (hk' e).symm, e, e'⟩

/-- **Two matrices with the entries of one third move agree between the retracts** if they commute
with the differentials. -/
theorem onRest_eq (hd : f ≫ statesDiff R ω _ = statesDiff R ω _ ≫ f)
    (hd' : f' ≫ statesDiff R ω _ = statesDiff R ω _ ≫ f')
    {t : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
      (FurtherTheory.tripleJoin (cancelledState h))} {u} (hu : FurtherTheory.HasDiscs t u)
    {t' : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
      (FurtherTheory.tripleJoin (cancelledState h))} {u'} (hu' : FurtherTheory.HasDiscs t' u') :
    t.ofRest ≫ f ≫ t'.toRest = t.ofRest ≫ f' ≫ t'.toRest := by
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = t.ofRest ≫ f ≫ t'.toRest - t.ofRest ≫ f' ≫ t'.toRest := ⟨_, rfl⟩
  have comm : Δ ≫ t'.restDiff = t.restDiff ≫ Δ := by
    have e := t.onRest_comp_restDiff t' statesDiff_comp_statesDiff statesDiff_comp_statesDiff hd
    have e' := t.onRest_comp_restDiff t' statesDiff_comp_statesDiff statesDiff_comp_statesDiff hd'
    rw [hΔ, Preadditive.sub_comp, Preadditive.comp_sub, e, e']
  have hsub : ∀ v w, Δ v w = (t.ofRest ≫ f ≫ t'.toRest) v w - (t.ofRest ≫ f' ≫ t'.toRest) v w :=
    fun v w => congrFun (congrFun hΔ v) w
  -- the difference takes each state to the one with the same picture, by a multiple of a cylinder
  have entry : ∀ v w, Δ v w = 0 ∨ IsRetractState h (holeState L T v) ∧ AgreesOutside L L' T v w ∧
      holeState L' T w = slideState h (holeState L T v) ∧ ∃ (k : R) (y : _), IsIso y ∧
        (holeState L T v = normalState h a b c → k = 0) ∧ Δ v w = k • y := fun v w => by
    by_cases hv : IsRetractState h (holeState L T v)
    swap
    · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hv ((tripleJoin_cancelledState_ne.1 v).1 e)
      exact .inl ((hsub _ w).trans (sub_eq_zero.2 (((t.onRest_apply_part t' f).1 z w).trans
        ((t.onRest_apply_part t' f').1 z w).symm)))
    by_cases hw : IsRetractState h (holeState L' T w)
    swap
    · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hw ((tripleJoin_cancelledState_ne.2 w).1 e)
      exact .inl ((hsub v _).trans (sub_eq_zero.2 (((t.onRest_apply_part t' f).2 v z).trans
        ((t.onRest_apply_part t' f').2 v z).symm)))
    have core : Δ v w = f v w - f' v w := (hsub v w).trans (congrArg₂ (· - ·)
      (ofRest_comp_toRest_apply hf hu hu' hv hw) (ofRest_comp_toRest_apply hf' hu hu' hv hw))
    rcases eq_or_exists_isIso hf hf' hv hw with e | ⟨ho, hs, k, k', y, hy, hk, e, e'⟩
    · exact .inl (core.trans (sub_eq_zero.2 e))
    · exact .inr ⟨hv, ho, hs, k - k', y, hy, fun e => sub_eq_zero.2 (hk e),
        core.trans ((congrArg₂ (· - ·) e e').trans (sub_smul k k' y).symm)⟩
  have eq_join : ∀ {L : OrientedTangleDiagram [a, b, c, !a, !b, !c]} {s v o},
      holeState L T s = v → outsideState L T s = o → s = joinState L T v o := fun e e' => by
    rw [← e, ← e', joinState_parts]
  have step : ∀ {v w} o, Δ (joinState L T v o) (joinState L' T (slideState h v) o) ≫
      t'.restDiff (joinState L' T (slideState h v) o) (joinState L' T (slideState h w) o) =
        t.restDiff (joinState L T v o) (joinState L T w o) ≫
          Δ (joinState L T w o) (joinState L' T (slideState h w) o) := fun {v w} o => by
    refine (Finset.sum_eq_single (f := fun x => Δ (joinState L T v o) x ≫ t'.restDiff x _) _
      (fun x _ hx => ?_) fun h => absurd (Finset.mem_univ _) h).symm.trans
        ((congrFun (congrFun comm (joinState L T v o)) (joinState L' T (slideState h w) o)).trans
          (Finset.sum_eq_single (f := fun x => t.restDiff _ x ≫ Δ x _) _ (fun x _ hx => ?_)
            fun h => absurd (Finset.mem_univ _) h))
    · rcases entry (joinState L T v o) x with e | ⟨-, ho, hs, -⟩
      · exact (congrArg (· ≫ _) e).trans Limits.zero_comp
      · exact absurd (eq_join (hs.trans (congrArg (slideState h) holeState_joinState))
          ((funext ho).symm.trans outsideState_joinState)) hx
    · rcases entry x (joinState L' T (slideState h w) o) with e | ⟨-, ho, hs, -⟩
      · exact (congrArg (_ ≫ ·) e).trans Limits.comp_zero
      · exact absurd (eq_join ((slideState_slideState h _).1.symm.trans ((congrArg (slideState h)
          (hs.symm.trans holeState_joinState)).trans (slideState_slideState h _).1))
            ((funext ho).trans outsideState_joinState)) hx
  have carry : ∀ {v w}, Carries h v w → ∀ o,
      Δ (joinState L T v o) (joinState L' T (slideState h v) o) = 0 →
        Δ (joinState L T w o) (joinState L' T (slideState h w) o) = 0 := by
    rintro v w (rfl | ⟨hv, hw, he⟩) o h₀
    · exact h₀
    rcases entry (joinState L T w o) (joinState L' T (slideState h w) o) with
      e | ⟨-, -, -, k, y, hy, -, e⟩
    · exact e
    have keeps := fun v => (slideState_slideState h v).2.1.2
    rw [e]
    rcases he with he | he
    · have := step (v := v) (w := w) o
      rw [h₀, Limits.zero_comp, e, restDiff_joinState t ((isRetractState_iff h v).1 hv)
        ((isRetractState_iff h w).1 hw) (not_isEdge_cancelledState h v w hv hw he)] at this
      exact (smul_eq_zero_of_statesDiff he).2 y hy this.symm
    · have := step (v := w) (w := v) o
      rw [h₀, Limits.comp_zero, e, restDiff_joinState t' ((isRetractState_iff h _).1 (keeps _ hw))
        ((isRetractState_iff h _).1 (keeps _ hv))
          (not_isEdge_cancelledState h _ _ (keeps _ hw) (keeps _ hv) he)] at this
      exact (smul_eq_zero_of_statesDiff he).1 y hy this
  rw [← sub_eq_zero, ← hΔ]
  ext v w
  rcases entry v w with e | ⟨hv, ho, hw, -⟩
  · exact e
  obtain rfl := eq_join hw (funext ho).symm
  obtain ⟨x, y, h₁, h₂, h₃⟩ :=
    exists_carries h ⟨normalState h a b c, isOrthogonal_normalState⟩ ⟨_, hv⟩
  have := carry h₃ (outsideState L T v) (carry h₂ _ (carry h₁ _ ?_))
  · exact (congrArg (fun x => Δ x _ = 0) (joinState_parts v)).mp this
  · rcases entry (joinState L T (normalState h a b c) (outsideState L T v)) _ with
      e | ⟨-, -, -, k, y, -, hk, e⟩
    · exact e
    · rw [e, hk holeState_joinState, zero_smul]

omit hf hf'

/-- **Two chain maps of one third move are homotopic.** -/
theorem IsThirdMoveMap.homotopic
    {φ ψ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')} (hφ : IsThirdMoveMap h a b c φ)
    (hψ : IsThirdMoveMap h a b c ψ) : Nonempty (Homotopy φ ψ) := by
  obtain ⟨-, φ₀, ⟨H⟩, hφ⟩ := hφ
  obtain ⟨-, ψ₀, ⟨H'⟩, hψ⟩ := hψ
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  obtain ⟨t, ht⟩ := FurtherTheory.exists_triples (J := J) (ν := ν) (hJ := hJ) h₁ hu R ω
  obtain ⟨t', ht'⟩ := FurtherTheory.exists_triples (J := J') (ν := ν') (hJ := hJ') h₂ hu' R ω
  obtain ⟨H₀⟩ := Triples.homotopic (φ := φ₀) (ψ := ψ₀) (onRest_eq hφ hψ
    (statesHom_comp_statesDiff φ₀) (statesHom_comp_statesDiff ψ₀) ht ht')
  exact ⟨H.trans (H₀.trans H'.symm)⟩

/-- **The chain maps of a third move are homotopy equivalences.** -/
theorem IsThirdMoveMap.exists_homotopyEquiv
    {φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')} (hφ : IsThirdMoveMap h a b c φ) :
    ∃ e : HomotopyEquiv _ _, e.hom = φ := by
  obtain ⟨-, φ₀, ⟨H⟩, hφ⟩ := hφ
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  obtain ⟨t, ht⟩ := FurtherTheory.exists_triples (J := J) (ν := ν) (hJ := hJ) h₁ hu R ω
  obtain ⟨t', ht'⟩ := FurtherTheory.exists_triples (J := J') (ν := ν') (hJ := hJ') h₂ hu' R ω
  have slide := slideState_slideState h
  have part := t.onRest_apply_part t' (statesHom φ₀)
  have retract := (tripleJoin_cancelledState_ne (h := h) (a := a) (b := b) (c := c) (T := T)).1
  have retract' := (tripleJoin_cancelledState_ne (h := h) (a := a) (b := b) (c := c) (T := T)).2
  have key : ∃ n, (t.ofRest ≫ statesHom φ₀ ≫ t'.toRest) ≫ n =
        Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) ∧
      n ≫ t.ofRest ≫ statesHom φ₀ ≫ t'.toRest =
        Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) := by
    refine Triples.exists_inverse_of_matching t.injective t'.injective
      (r := fun v w => IsRetractState h (holeState L T v) ∧ AgreesOutside L L' T v w ∧
        holeState L' T w = slideState h (holeState L T v)) (fun v => ?_) (fun w => ?_)
      (fun v w w' hw hw' => ?_) (fun v v' w hv hv' => ?_) (fun v w hvw => ?_) fun v w hvw => ?_
    · refine (retract v).trans ⟨fun hv => ?_, fun ⟨w, hv, _⟩ => hv⟩
      exact ⟨joinState L' T (slideState h (holeState L T v)) (outsideState L T v), hv,
        congrFun outsideState_joinState.symm, holeState_joinState⟩
    · refine (retract' w).trans ⟨fun hw => ?_, fun ⟨v, hv, _, e⟩ => e ▸ (slide _).2.1.2 hv⟩
      have e : holeState L T (joinState L T (slideState h (holeState L' T w))
        (outsideState L' T w)) = slideState h (holeState L' T w) := holeState_joinState
      exact ⟨joinState L T (slideState h (holeState L' T w)) (outsideState L' T w),
        e.symm ▸ (slide _).2.1.2 hw, congrFun outsideState_joinState, e.symm ▸ (slide _).1.symm⟩
    · exact eq_of_agreesOutside (fun y => (hw'.2.1 y).symm.trans (hw.2.1 y))
        (hw.2.2.trans hw'.2.2.symm)
    · exact eq_of_agreesOutside (fun y => (hv'.2.1 y).trans (hv.2.1 y).symm) ((slide _).1.symm.trans
        ((congrArg (slideState h) (hv.2.2.symm.trans hv'.2.2)).trans (slide _).1))
    · obtain ⟨hv, ho, hw⟩ := hvw
      obtain ⟨k, hk, -, y, hy, e⟩ := (hφ v w).exists_isUnit ho hv hw
      obtain ⟨hp, hy⟩ := FurtherTheory.isSeamSurface_iff.1 hy
      have := FurtherTheory.isIso_of_isSpannedWithMinimalSeams hp.2.1 hp.2.2 hy
      have core := ofRest_comp_toRest_apply (f := statesHom φ₀) hφ ht ht' hv
        (hw ▸ (slide _).2.1.2 hv : IsRetractState h (holeState L' T w))
      exact (core.trans e) ▸ isIso_unit_smul hk.unit y
    · by_cases hv : IsRetractState h (holeState L T v)
      · by_cases hw : IsRetractState h (holeState L' T w)
        · exact (ofRest_comp_toRest_apply (f := statesHom φ₀) hφ ht ht' hv hw).trans
            (((hφ v w).eq_zero_or hv hw).resolve_right fun e => hvw ⟨hv, e⟩)
        · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hw ((retract' w).1 e)
          exact part.2 v z
      · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hv ((retract v).1 e)
        exact part.1 z w
  obtain ⟨n, hn, hn'⟩ := key
  obtain ⟨e, he⟩ := Triples.exists_homotopyEquiv hn hn'
  subst he
  exact ⟨⟨φ, e.inv, (H.compRight _).trans e.homotopyHomInvId,
    (H.compLeft _).trans e.homotopyInvHomId⟩, rfl⟩

end ClarkMorrisonWalker
