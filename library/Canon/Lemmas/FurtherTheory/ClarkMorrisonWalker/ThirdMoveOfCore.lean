/-
Chain maps are maps of a third move if they are so between the states of the retracts.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveCore
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TripleEquivalence

/-!
# Chain maps of a third move from their core

Up to homotopy a chain map between the two sides of a third move goes through the retracts.  If
between these it takes each state to the one with the same picture, by a unit times the cylinder,
its entries are those of a third move: every other entry goes through one state of the retract, by a
cap or a birth before it or after it.

## Main results

* `ClarkMorrisonWalker.isThirdMoveMap_of_core`
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Function Sum Triangle
open FurtherTheory (RetractsTo ExpandsTo)
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace Triangle

/-- The state `v` of the retract lies between the state `s` of the first side and the state `t` of
the second. -/
def IsBetween (h : Equiv.Perm (Fin 3)) (s v t : Fin 3 → Bool) : Prop :=
  IsRetractState h v ∧ RetractsTo (cancelledState h) s v ∧
    ExpandsTo (cancelledState h) (slideState h v) t

instance (h : Equiv.Perm (Fin 3)) (s v t : Fin 3 → Bool) : Decidable (IsBetween h s v t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (h : Equiv.Perm (Fin 3)) : Decidable (IsOrthogonalFirst h) :=
  inferInstanceAs (Decidable (_ = _))

instance (h : Equiv.Perm (Fin 3)) (v : Fin 3 → Bool) : Decidable (IsExtreme h v) :=
  inferInstanceAs (Decidable (_ = _))

/-- At most one state lies between two others. -/
theorem IsBetween.eq {h : Equiv.Perm (Fin 3)} {s v v' t : Fin 3 → Bool} (hv : IsBetween h s v t)
    (hv' : IsBetween h s v' t) : v = v' := by
  revert h s v v' t
  decide +kernel

/-- The layers of two states with a state of the retract between them. -/
theorem IsBetween.layer {h : Equiv.Perm (Fin 3)} {s v t : Fin 3 → Bool} (hv : IsBetween h s v t) :
    if IsOrthogonal h s then
      if IsOrthogonal h t then s = v ∧ t = slideState h v else IsOrthogonalFirst h
    else if IsOrthogonal h t then ¬IsOrthogonalFirst h else ¬(IsExtreme h s ∨ IsExtreme h t) := by
  revert h s v t
  decide +kernel

/-- Between two parallel states that are not extreme lies the straight one. -/
theorem isBetween_straightState {h : Equiv.Perm (Fin 3)} {s t : Fin 3 → Bool}
    (hs : ¬IsOrthogonal h s) (ht : ¬IsOrthogonal h t) (hst : ¬(IsExtreme h s ∨ IsExtreme h t)) :
    IsBetween h s (straightState h) t ∧ (s = straightState h ∧ t = straightState h ∨
      s = cancelledState h 1 ∨ t = cancelledState h 1) := by
  revert h s t
  decide +kernel

/-- A state that retracts to another one shows the same picture, apart from that with the circle,
and so does one to which another expands. -/
theorem smoothing_of_retractsTo {h : Equiv.Perm (Fin 3)} (a b c : Bool) {v w : Fin 3 → Bool}
    (hw : IsRetractState h w) (hv : v ≠ cancelledState h 1) :
    (RetractsTo (cancelledState h) v w → ((moveSide h a b c false).1.smoothing v).pair =
      ((moveSide h a b c false).1.smoothing w).pair ∧
        IsEmpty ((moveSide h a b c false).1.smoothing v).Loop) ∧
    (ExpandsTo (cancelledState h) w v → ((moveSide h a b c true).1.smoothing v).pair =
      ((moveSide h a b c true).1.smoothing w).pair ∧
        IsEmpty ((moveSide h a b c true).1.smoothing v).Loop) := by
  have key : ∀ (h : Equiv.Perm (Fin 3)) (v w : Fin 3 → Bool), IsRetractState h w →
      v ≠ cancelledState h 1 → (RetractsTo (cancelledState h) v w →
        (∀ q, (triModelL ((TangleDiagram.triangle h).overState v)).pair q =
          (triModelL ((TangleDiagram.triangle h).overState w)).pair q) ∧
        Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop = 0) ∧
      (ExpandsTo (cancelledState h) w v →
        (∀ q, (triModelR ((TangleDiagram.triangle' h).overState v)).pair q =
          (triModelR ((TangleDiagram.triangle' h).overState w)).pair q) ∧
        Fintype.card (triModelR ((TangleDiagram.triangle' h).overState v)).Loop = 0) := by
    decide +kernel
  obtain ⟨k₁, k₂⟩ := key h v w hw hv
  have e := FurtherTheory.smoothing_moveSide (h := h) (a := a) (b := b) (c := c) false
  have e' := FurtherTheory.smoothing_moveSide (h := h) (a := a) (b := b) (c := c) true
  exact ⟨fun h => ⟨funext fun q => ((e v).1 q).trans (((k₁ h).1 q).trans ((e w).1 q).symm),
      Fintype.card_eq_zero_iff.1 ((e v).2.trans (k₁ h).2)⟩,
    fun h => ⟨funext fun q => ((e' v).1 q).trans (((k₂ h).1 q).trans ((e' w).1 q).symm),
      Fintype.card_eq_zero_iff.1 ((e' v).2.trans (k₂ h).2)⟩⟩

/-- **States with one between them show one picture**, apart from those with the circle. -/
theorem IsBetween.showsSamePicture {h : Equiv.Perm (Fin 3)} (a b c : Bool) {s v t : Fin 3 → Bool}
    (hv : IsBetween h s v t) (hs : s ≠ cancelledState h 1) (ht : t ≠ cancelledState h 1) :
    ShowsSamePicture (triangle h a b c) (triangle' h a b c) s t := by
  obtain ⟨h₁, h₂, h₃⟩ := hv
  obtain ⟨e₁, l₁⟩ := (smoothing_of_retractsTo a b c h₁ hs).1 h₂
  obtain ⟨e₂, l₂⟩ := (smoothing_of_retractsTo a b c ((slideState_slideState h v).2.1.2 h₁) ht).2 h₃
  exact ⟨e₁.trans ((showsSamePicture_slideState a b c h₁).1.trans e₂.symm), l₁, l₂⟩

end Triangle

/-- An entry of a product of three matrices with at most one summand. -/
theorem comp_comp_apply {C : Type*} [Category C] [Preadditive C] {M N K P : Mat_ C} (f : M ⟶ N)
    (g : N ⟶ K) (e : K ⟶ P) (i l) :
    ((∀ x y, f i x ≫ g x y ≫ e y l = 0) → (f ≫ g ≫ e) i l = 0) ∧
      ∀ x₀ y₀, (∀ x y, ¬(x = x₀ ∧ y = y₀) → f i x ≫ g x y ≫ e y l = 0) →
        (f ≫ g ≫ e) i l = f i x₀ ≫ g x₀ y₀ ≫ e y₀ l := by
  have h : (f ≫ g ≫ e) i l = ∑ x : N.ι × K.ι, f i x.1 ≫ g x.1 x.2 ≫ e x.2 l :=
    (Finset.sum_congr rfl fun _ _ => Preadditive.comp_sum _ _ _).trans
      (Fintype.sum_prod_type fun x : N.ι × K.ι => f i x.1 ≫ g x.1 x.2 ≫ e x.2 l).symm
  exact ⟨fun h₀ => h.trans (Finset.sum_eq_zero fun x _ => h₀ x.1 x.2),
    fun x₀ y₀ h₀ => h.trans (Finset.sum_eq_single (x₀, y₀) (fun x _ hx => h₀ x.1 x.2 fun e =>
      hx (Prod.ext e.1 e.2)) fun h => absurd (Finset.mem_univ _) h)⟩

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
  {μ : statesObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) ⟶
    statesObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ')}
  {t : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
    (FurtherTheory.tripleJoin (cancelledState h))} {u} (ht : FurtherTheory.HasDiscs t u)
  {t' : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
    (FurtherTheory.tripleJoin (cancelledState h))} {u'} (ht' : FurtherTheory.HasDiscs t' u')
  (hμ : ∀ v w, ¬(IsRetractState h (holeState (moveSide h a b c false).1 T v) ∧
    AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
      holeState (moveSide h a b c true).1 T w =
        slideState h (holeState (moveSide h a b c false).1 T v)) → μ v w = 0)

/-- **Between states of the two sides with one picture there are the cylinders with minimal seams**,
forth and back, if they agree outside the hole. -/
theorem exists_isSeamSurface {v w}
    (ho : AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w)
    (hp : ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 (holeState _ T v)
      (holeState _ T w)) :
    (∃ y, IsSeamSurface (R := R) (ω := ω) D T J ν hJ J' ν' hJ' v w y) ∧
      ∃ y, IsSeamSurface (R := R) (ω := ω) D T J' ν' hJ' J ν hJ w v y := by
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := exists_isSpannedWithMinimalSeams_samePicture (R := R) (ω := ω)
    (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ') ho hp
  exact ⟨⟨y, FurtherTheory.isSeamSurface_iff.2 ⟨hp, hy⟩⟩,
    y', FurtherTheory.isSeamSurface_iff.2 ⟨⟨hp.1.symm, hp.2.2, hp.2.1⟩, hy'⟩⟩

include hμ in
/-- Only the state of the retract between two others gives an entry. -/
theorem through_core_eq_zero {v w : Fin 3 → Bool} {o o' : (Σ j, Fin (T j).numCrossings) → Bool}
    {x y} (hxy : ∀ v', IsBetween h v v' w → ¬(o = o' ∧
      x = joinState (moveSide h a b c false).1 T v' o ∧
      y = joinState (moveSide h a b c true).1 T (slideState h v') o)) :
    t.toRest (joinState (moveSide h a b c false).1 T v o) x ≫ μ x y ≫
      t'.ofRest y (joinState (moveSide h a b c true).1 T w o') = 0 := by
  obtain ⟨v', p, rfl⟩ : ∃ v' p, joinState (moveSide h a b c false).1 T v' p = x :=
    ⟨_, _, joinState_parts x⟩
  obtain ⟨w', p', rfl⟩ : ∃ w' p', joinState (moveSide h a b c true).1 T w' p' = y :=
    ⟨_, _, joinState_parts y⟩
  by_cases hc : IsRetractState h v' ∧ p = p' ∧ w' = slideState h v'
  swap
  · rw [hμ _ _ fun e => hc ?_, Limits.zero_comp, Limits.comp_zero]
    rw [holeState_joinState, holeState_joinState] at e
    exact ⟨e.1, outsideState_joinState.symm.trans ((funext e.2.1).trans outsideState_joinState),
      e.2.2⟩
  obtain ⟨hr, rfl, rfl⟩ := hc
  by_cases h₁ : o = p ∧ RetractsTo (cancelledState h) v v'
  swap
  · exact (congrArg (· ≫ _) (FurtherTheory.toRest_eq_zero (t := t)
      ((isRetractState_iff h v').1 hr) h₁)).trans Limits.zero_comp
  by_cases h₂ : p = o' ∧ ExpandsTo (cancelledState h) (slideState h v') w
  swap
  · exact (congrArg (_ ≫ _ ≫ ·) (FurtherTheory.ofRest_eq_zero (t := t') ((isRetractState_iff h _).1
      ((slideState_slideState h v').2.1.2 hr)) h₂)).trans
        ((congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero)
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨rfl, h₂⟩ := h₂
  exact absurd ⟨rfl, rfl, rfl⟩ (hxy v' ⟨hr, h₁, h₂⟩)

include ht ht' in
/-- **An entry through a state of the retract is a multiple of a surface that joins copies**, with a
disc if one of the states has the circle. -/
theorem isCopyMultiple_through (hω : (ω : R) ^ 2 = -1)
    {g : CodePoint (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ).toCode → Bool}
    {g' : CodePoint (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ').toCode → Bool}
    (hg : FurtherTheory.IsCopyColour g g') {v v₀ w : Fin 3 → Bool}
    {o : (Σ j, Fin (T j).numCrossings) → Bool} (hv : IsBetween h v v₀ w)
    (hμ : ∃ k, IsMinimalMultiple D T J ν hJ J' ν' hJ' k
      (joinState (moveSide h a b c false).1 T v₀ o)
      (joinState (moveSide h a b c true).1 T (slideState h v₀) o) (μ _ _)) :
    FurtherTheory.IsCopyMultiple g g'
      (fun Y => (v = cancelledState h 1 ∨ w = cancelledState h 1 → HasDiscOnCircle Y) ∧
        (v ≠ cancelledState h 1 → w ≠ cancelledState h 1 → Y.IsCylinders))
      (t.toRest (joinState (moveSide h a b c false).1 T v o)
          (joinState (moveSide h a b c false).1 T v₀ o) ≫
        μ _ (joinState (moveSide h a b c true).1 T (slideState h v₀) o) ≫
          t'.ofRest _ (joinState (moveSide h a b c true).1 T w o)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hv
  obtain ⟨k, y, hy, e⟩ := hμ
  obtain ⟨Y, hY, hc, rfl⟩ := FurtherTheory.exists_isCopySurface hg hy
  have h₁' := (slideState_slideState h v₀).2.1.2 h₁
  obtain ⟨c₁, c₂⟩ := isCircleTriple_cancelledState h a b c
  have m₁ := ht.isCopyMultiple_toRest hg.self (o := o) hω c₁ ((isRetractState_iff h v₀).1 h₁)
    (isEmpty_loop_moveSide h₁).1 h₂
  have m₂ := ht'.isCopyMultiple_ofRest hg.symm.self (o := o) hω c₂ ((isRetractState_iff h _).1 h₁')
    (isEmpty_loop_moveSide h₁').2 h₃
  have m : FurtherTheory.IsCopyMultiple g g' DisorientedSurface.IsCylinders _ := ⟨k, Y, hY, hc, e⟩
  refine m₁.comp (m.comp m₂ (P'' := fun Y => (w = cancelledState h 1 → ∃ c, Y.HasDiscAt (inr c)) ∧
    (w ≠ cancelledState h 1 → Y.IsCylinders)) fun Y Y' hY hY' =>
      ⟨fun e => ⟨_, (hY'.1 e).comp_inr⟩, fun e => hY.comp (hY'.2 e)⟩) fun Y Y' hY hY' =>
        ⟨fun e => ?_, fun e e' => (hY.2 e).comp (hY'.2 e')⟩
  obtain ⟨c, hc⟩ : ∃ c, (Y.comp Y').HasDiscAt c := by
    rcases e with e | e
    · exact ⟨_, (hY.1 e).comp_inl⟩
    · obtain ⟨c, hc⟩ := hY'.1 e
      exact ⟨_, hc.comp_inr⟩
  exact ⟨_, hc.euler, c, rfl, hc.alone⟩

include hμ in
/-- An entry goes through the state of the retract between the two states. -/
theorem through_core_apply {v v₀ w : Fin 3 → Bool} {o : (Σ j, Fin (T j).numCrossings) → Bool}
    (hv : IsBetween h v v₀ w) :
    (t.toRest ≫ μ ≫ t'.ofRest) (joinState (moveSide h a b c false).1 T v o)
        (joinState (moveSide h a b c true).1 T w o) =
      t.toRest _ (joinState (moveSide h a b c false).1 T v₀ o) ≫
        μ _ (joinState (moveSide h a b c true).1 T (slideState h v₀) o) ≫ t'.ofRest _ _ := by
  refine (comp_comp_apply _ _ _ _ _).2 _ _ fun x y hx => through_core_eq_zero hμ fun v' hv' e => ?_
  obtain rfl := hv.eq hv'
  exact hx e.2

include hμ in
/-- Between states of the retracts with one picture the entry is that of the core. -/
theorem through_core_apply_self {v : Fin 3 → Bool} {o : (Σ j, Fin (T j).numCrossings) → Bool}
    (hv : IsRetractState h v) :
    (t.toRest ≫ μ ≫ t'.ofRest) (joinState (moveSide h a b c false).1 T v o)
        (joinState (moveSide h a b c true).1 T (slideState h v) o) = μ _ _ := by
  have h₁ : ∀ z, FurtherTheory.tripleJoin (cancelledState h) z ≠
      joinState (moveSide h a b c false).1 T v o := fun z e =>
    (isRetractState_iff h v).1 hv z.1 (joinState_injective e).1
  have h₂ : ∀ z, FurtherTheory.tripleJoin (cancelledState h) z ≠
      joinState (moveSide h a b c true).1 T (slideState h v) o := fun z e =>
    (isRetractState_iff h _).1 ((slideState_slideState h v).2.1.2 hv) z.1 (joinState_injective e).1
  refine (through_core_apply hμ ⟨hv, .inl rfl, .inl rfl⟩).trans ?_
  exact (congrArg₂ (fun f g => f ≫ μ _ _ ≫ g)
    (((t.toRest_apply h₁).1 _ h₁).trans (Mat_.id_apply_self _ _))
    (((t'.ofRest_apply h₂).1 _ h₂).trans (Mat_.id_apply_self _ _))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

include ht ht' hμ in
/-- **The entries through the retracts are those of a third move.** -/
theorem isThirdMoveEntry_through_core (hω : (ω : R) ^ 2 = -1)
    (hμ' : ∀ v w, IsRetractState h (holeState (moveSide h a b c false).1 T v) →
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w →
      holeState (moveSide h a b c true).1 T w =
        slideState h (holeState (moveSide h a b c false).1 T v) →
      ∃ k, IsUnit k ∧ (holeState (moveSide h a b c false).1 T v = normalState h a b c →
        k = normalCoefficient h a b c ω) ∧ IsMinimalMultiple D T J ν hJ J' ν' hJ' k v w (μ v w))
    (s z) : IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s z ((t.toRest ≫ μ ≫ t'.ofRest) s z) := by
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  obtain ⟨v, o, rfl⟩ : ∃ v o, joinState L T v o = s := ⟨_, _, joinState_parts s⟩
  obtain ⟨w, o', rfl⟩ : ∃ v o, joinState L' T v o = z := ⟨_, _, joinState_parts z⟩
  have hv : ∀ v, holeState L T (joinState L T v o) = v := fun v => holeState_joinState
  have hw : ∀ w, holeState L' T (joinState L' T w o') = w := fun w => holeState_joinState
  unfold IsThirdMoveEntry
  rw [hv, hw]
  by_cases ho : AgreesOutside L L' T (joinState L T v o) (joinState L' T w o')
  swap
  · rw [if_pos ho]
    exact (comp_comp_apply _ _ _ _ _).1 fun x y => through_core_eq_zero hμ fun v' _ e => ho
      (congrFun (outsideState_joinState.trans (e.1.trans outsideState_joinState.symm)))
  rw [if_neg (not_not_intro ho)]
  obtain rfl : o = o' :=
    outsideState_joinState.symm.trans ((funext ho).trans outsideState_joinState)
  have core : ∀ v, IsRetractState h v → ∃ k, IsUnit k ∧ (v = normalState h a b c →
      k = normalCoefficient h a b c ω) ∧ IsMinimalMultiple D T J ν hJ J' ν' hJ' k
        (joinState L T v o) (joinState L' T (slideState h v) o) (μ _ _) := fun v hr => by
    obtain ⟨k, hk, hk', hm⟩ := hμ' (joinState L T v o) (joinState L' T (slideState h v) o)
      ((hv v).symm ▸ hr) (congrFun (outsideState_joinState.trans outsideState_joinState.symm))
      ((hw _).trans (congrArg (slideState h) (hv v).symm))
    exact ⟨k, hk, fun e => hk' ((hv v).trans e), hm⟩
  generalize hx : (t.toRest ≫ μ ≫ t'.ofRest) (joinState L T v o) (joinState L' T w o) = x
  have same : IsRetractState h v → w = slideState h v → ∃ k, IsUnit k ∧ (v = normalState h a b c →
      k = normalCoefficient h a b c ω) ∧ IsMinimalMultiple D T J ν hJ J' ν' hJ' k
        (joinState L T v o) (joinState L' T w o) x := by
    rintro hr rfl
    obtain ⟨k, hk, hk', hm⟩ := core v hr
    exact ⟨k, hk, hk', ((through_core_apply_self hμ hr).symm.trans hx) ▸ hm⟩
  have zero : (∀ v₀, ¬IsBetween h v v₀ w) → x = 0 := fun hb =>
    hx.symm.trans ((comp_comp_apply _ _ _ _ _).1 fun x y =>
      through_core_eq_zero hμ fun v' hv' _ => hb v' hv')
  have circle : ShowsSamePicture L L' v w →
      v ≠ cancelledState h 1 ∧ w ≠ cancelledState h 1 := fun hp => by
    obtain ⟨l₁, l₂, -⟩ := loop_triangle h a b c
    constructor <;> rintro rfl
    exacts [hp.2.1.elim l₁.some, hp.2.2.elim l₂.some]
  obtain ⟨g, g', hg⟩ := FurtherTheory.exists_isCopyColour D L L' T J ν hJ J' ν' hJ'
  have copy := fun v₀ (hb : IsBetween h v v₀ w) => by
    have hm := isCopyMultiple_through ht ht' hω hg hb ((core v₀ hb.1).imp fun _ hk => hk.2.2)
    rwa [(through_core_apply hμ hb).symm.trans hx] at hm
  have disc : ∀ v₀, IsBetween h v v₀ w → ¬ShowsSamePicture L L' v w → ∃ (k : R) (y : _),
      IsDiscSurface D T J ν hJ J' ν' hJ' (joinState L T v o) (joinState L' T w o) y ∧
        x = k • y := fun v₀ hb hp => by
    obtain ⟨k, Y, hY, hP, e⟩ := copy v₀ hb
    refine ⟨k, _, ⟨ho, Y, hY.dots, hY.joinsCopies, hP.1 ?_, rfl⟩, e⟩
    by_contra hC
    exact hp (hb.showsSamePicture a b c (fun e => hC (.inl e)) fun e => hC (.inr e))
  have forward : x = 0 ∨
      (∃ k, IsMinimalMultiple D T J ν hJ J' ν' hJ' k (joinState L T v o) (joinState L' T w o) x) ∨
      ∃ (k : R) (y : _), IsDiscSurface D T J ν hJ J' ν' hJ' (joinState L T v o) (joinState L' T w o)
        y ∧ x = k • y := by
    by_cases hb : ∃ v₀, IsBetween h v v₀ w
    · by_cases hp : ShowsSamePicture L L' v w
      · have hY := (copy _ hb.choose_spec).imp fun Y hY => hY.2 (circle hp).1 (circle hp).2
        exact .inr (.inl (hY.exists_isMinimalMultiple hω hg
          (exists_isSeamSurface ho (by rwa [hv, hw])).1.choose_spec))
      · exact .inr (.inr (disc _ hb.choose_spec hp))
    · exact .inl (zero (not_exists.1 hb))
  by_cases h₁ : IsOrthogonal h v <;> by_cases h₂ : IsOrthogonal h w
  · rw [if_pos h₁, if_pos h₂]
    split_ifs with hp
    · exact same (.inl h₁) (eq_slideState_of_showsSamePicture (.inl h₁) (.inl h₂) hp)
    · refine zero fun v₀ hb => hp ?_
      have e := hb.layer
      rw [if_pos h₁, if_pos h₂] at e
      exact e.1 ▸ e.2 ▸ showsSamePicture_slideState a b c hb.1
  · rw [if_pos h₁, if_neg h₂]
    by_cases hf : IsOrthogonalFirst h
    · rwa [if_pos hf]
    · rw [if_neg hf]
      exact zero fun v₀ hb => by simpa [h₁, h₂, hf] using hb.layer
  · rw [if_neg h₁, if_pos h₂]
    by_cases hf : IsOrthogonalFirst h
    · rw [if_pos hf]
      exact zero fun v₀ hb => by simpa [h₁, h₂, hf] using hb.layer
    · rwa [if_neg hf]
  · rw [if_neg h₁, if_neg h₂]
    split_ifs with he hp
    · exact zero fun v₀ hb => by simpa [h₁, h₂, he] using hb.layer
    · obtain ⟨-, ⟨rfl, rfl⟩ | e | e⟩ := isBetween_straightState h₁ h₂ he
      · obtain ⟨k, hk, -, hm⟩ :=
          same (.inr rfl) (slideState_slideState h (straightState h)).2.2.symm
        exact ⟨k, hk, hm⟩
      exacts [absurd e (circle hp).1, absurd e (circle hp).2]
    · exact disc _ (isBetween_straightState h₁ h₂ he).1 hp

omit hμ

include ht ht' in
/-- **A chain map that is one of a third move between the retracts is a map of the third move.** -/
theorem isThirdMoveMap_of_core (hω : (ω : R) ^ 2 = -1)
    {φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}
    (hφ : ∀ v w, IsRetractState h (holeState (moveSide h a b c false).1 T v) →
      IsRetractState h (holeState (moveSide h a b c true).1 T w) →
      ¬(AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
        holeState (moveSide h a b c true).1 T w =
          slideState h (holeState (moveSide h a b c false).1 T v)) →
      (t.ofRest ≫ statesHom φ ≫ t'.toRest) v w = 0)
    (hφ' : ∀ v w, IsRetractState h (holeState (moveSide h a b c false).1 T v) →
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w →
      holeState (moveSide h a b c true).1 T w =
        slideState h (holeState (moveSide h a b c false).1 T v) →
      ∃ k, IsUnit k ∧ (holeState (moveSide h a b c false).1 T v = normalState h a b c →
        k = normalCoefficient h a b c ω) ∧
          IsMinimalMultiple D T J ν hJ J' ν' hJ' k v w ((t.ofRest ≫ statesHom φ ≫ t'.toRest) v w)) :
    IsThirdMoveMap h a b c φ := by
  obtain ⟨ψ, H, e⟩ := Triples.exists_homotopy_between t t' φ
  refine ⟨hω, ψ, H, fun s z => ?_⟩
  rw [show chainEntry ψ s z = _ from congrFun (congrFun e s) z]
  refine isThirdMoveEntry_through_core ht ht' (fun v w hvw => ?_) hω hφ' s z
  obtain ⟨h₁, h₂⟩ := t.onRest_apply_part t' (statesHom φ)
  by_cases hv : IsRetractState h (holeState (moveSide h a b c false).1 T v)
  · by_cases hw : IsRetractState h (holeState (moveSide h a b c true).1 T w)
    · exact hφ v w hv hw fun e => hvw ⟨hv, e⟩
    · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hw ((tripleJoin_cancelledState_ne.2 w).1 e)
      exact h₂ v z
  · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hv ((tripleJoin_cancelledState_ne.1 v).1 e)
    exact h₁ z w

end ClarkMorrisonWalker
