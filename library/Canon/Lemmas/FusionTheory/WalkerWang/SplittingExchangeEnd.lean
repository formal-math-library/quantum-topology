/-
Where two visits at a splitting vertex start, or end, on one leg.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeFamilies
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingLocal
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingOrder
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingShared

/-!
# The steps of two ends on one leg

An end with label `t` at a point beside a standing one with label `s` becomes the latter at its
own point beside the former standing, by two steps from the standing positions, each against the
sheet of the chord of the other end (`SplittingVertex.endMove`). On two legs nothing happens but
the exchange of the names; on one leg this is the exchange of the two ends on the edge, in a sense
read off from the sheets and from the order of the points (`FusionTheory.exchangeSense`).

## Main results

* `FusionTheory.SplittingVertex.doubleVec_comp_endMove`: the steps on states with two junctions.
* `FusionTheory.SplittingVertex.edgeExchange_transpose`: an exchange on an edge seen against the
  strings.
-/

open CategoryTheory MonoidalCategory BraidSlide

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

open BondPair

section Lift

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
  {R C : Type*} [DecidableEq R] [DecidableEq C]

/-- Blocks read from the other side. -/
theorem liftBlocks_conjTranspose (e : (Σ i, α i) → R) (f : (Σ i, β i) → C)
    (K : ∀ i, Matrix (α i) (β i) ℂ) (r : R) (c : C) :
    liftBlocks f e (fun i => (K i).conjTranspose) c r = Star.star (liftBlocks e f K r c) := by
  simp only [liftBlocks, star_sum, apply_ite Star.star, star_zero, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr and_comm rfl rfl)

/-- Blocks read through injections of the rows and the columns. -/
theorem liftBlocks_comp {R' C' : Type*} [DecidableEq R'] [DecidableEq C'] {g : R → R'}
    {g' : C → C'} (hg : Function.Injective g) (hg' : Function.Injective g')
    (e : (Σ i, α i) → R) (f : (Σ i, β i) → C) (K : ∀ i, Matrix (α i) (β i) ℂ) (r : R) (c : C) :
    liftBlocks (g ∘ e) (g' ∘ f) K (g r) (g' c) = liftBlocks e f K r c := by
  simp only [liftBlocks, Function.comp_apply, hg.eq_iff, hg'.eq_iff]

end Lift

variable (B : T.Braiding)

/-- The exchange of the junctions `j`, `k` read against the strings. -/
theorem SplittingVertex.edgeExchange_transpose (σ r : Bool) (s t : M)
    (k j j₁ k₁ : Σ a b c, T.V a b c) :
    edgeExchange B σ r s t (k, j) (j₁, k₁) =
      Star.star (edgeExchange B (!σ) (!r) s t (k₁, j₁) (j, k)) := by
  cases r <;> simp only [edgeExchange, Bool.not_true, Bool.not_false]
  · rw [← liftBlocks_conjTranspose]
    simp only [conjTranspose_exchangeGauge, Bool.not_not]
    exact liftBlocks_comp Prod.swap_injective Prod.swap_injective _ _ _ (j, k) (k₁, j₁)
  · rw [← liftBlocks_conjTranspose]
    simp only [conjTranspose_exchangeGauge, Bool.not_not]
    exact (liftBlocks_comp Prod.swap_injective Prod.swap_injective _ _ _ (k, j) (j₁, k₁)).symm

/-- An entry of an exchange along an edge. -/
theorem edgeExchange_true_pairJunctions (σ : Bool) {s t D U : M} (r : Pairs T t s D U)
    (p : Pairs T s t D U) :
    edgeExchange B σ true s t (pairJunctions ⟨(D, U), r⟩) (pairJunctions ⟨(D, U), p⟩) =
      exchangeGauge B σ t s D U r p :=
  liftBlocks_apply pairJunctions_injective pairJunctions_injective (D, U) r p

/-- An entry of an exchange against an edge. -/
theorem edgeExchange_false_pairJunctions (σ : Bool) {s t D U : M} (r : Pairs T s t D U)
    (p : Pairs T t s D U) :
    edgeExchange B σ false s t (pairJunctions ⟨(D, U), r⟩).swap (pairJunctions ⟨(D, U), p⟩).swap =
      exchangeGauge B σ s t D U r p :=
  liftBlocks_apply (Prod.swap_injective.comp pairJunctions_injective)
    (Prod.swap_injective.comp pairJunctions_injective) (D, U) r p

/-- Conjugating an entry of the exchange gauge gives the transposed entry in the other sense. -/
theorem star_exchangeGauge (σ : Bool) {t s D U : M} (r : Pairs T t s D U) (p : Pairs T s t D U) :
    Star.star (exchangeGauge B σ t s D U r p) = exchangeGauge B (!σ) s t D U p r := by
  rw [← conjTranspose_exchangeGauge, Matrix.conjTranspose_apply]

namespace SplittingVertex

/-- Negating the sense of an exchange negates the order and the direction. -/
theorem exchangeSense_not (lt along o o' : Bool) :
    (!exchangeSense lt along o o') = exchangeSense (!lt) (!along) o o' := by
  cases lt <;> cases along <;> simp [exchangeSense]

/-- The exchange of two ends on the legs `a` and `a'` where the strings come in: nothing on two
legs, the conjugate exchange on one. -/
noncomputable def legExchange (σ : Bool) (s t : M) (a a' : Leg)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  if a = a' then Star.star (edgeExchange B σ (decide (a = .root)) s t y z)
  else if y = z.swap then 1 else 0

/-- A state with two junctions is determined by the state and the junctions. -/
theorem double_ext {s t : M} {d₁ d₂ : Leg} {F : Frame M} {D D' : Double T s t d₁ d₂ F}
    (h₁ : D.2.2.state = D'.2.2.state) (h₂ : D.2.2.junction = D'.2.2.junction)
    (h₃ : D.2.1.toSigma = D'.2.1.toSigma) : D = D' := by
  obtain ⟨e, j, x⟩ := D
  obtain ⟨e', j', x'⟩ := D'
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1
    (toSigma_injective d₂ F (a₁ := (⟨e, j⟩ : Σ e, StandJunction T s d₂ e F)) (a₂ := ⟨e', j'⟩) h₃)
  obtain rfl := eq_of_heq hj
  have h := eq_of_state_junction h₁ h₂
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  rw [h]

/-- The steps from a standing end to the point `A` and from the point `A'` to a standing end. -/
noncomputable def endMove (s t : M) (F : Frame M) (o o' : Bool) (A A' : Stop) :
    standWord T s t F (standSlot A.leg (gap A'.pos)) ⟶
      standWord T t s F (standSlot A'.leg (gap A.pos)) :=
  letI := B.braidedCategory
  eqToHom (congrArg (standWord T s t F) (standSlot_eq A.leg A')) ≫
    (moveFirst (!o') (!o') (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] (slotOf (restKey A.leg) A'.key)
        (slotOf A.key A'.key)).hom ≫
      (moveSecond (!o) (!o) (simpleObj T s) (simpleObj T t)
        [simpleObj T (F .fst), simpleObj T (F .snd)] (slotOf A.key A'.key)
        (slotOf A.key (restKey A'.leg))).hom ≫
      (swapPair (simpleObj T s) (simpleObj T t) (slotOf A.key (restKey A'.leg))
        [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
      eqToHom (congrArg (standWord T t s F)
        ((swap_slotOf (A.key_ne_restKey _)).trans (standSlot_eq A'.leg A).symm))

/-- The regrouping of two ends on different legs swaps the two inserted strings. -/
theorem regroupIso_hom (s t : M) (F : Frame M) {d₁ d₂ : Leg} (h : d₁ ≠ d₂)
    (h' : standWord T t s F (standSlot d₂ (gap (d₁, true))).swap =
      standWord T t s F (standSlot d₁ (gap (d₂, true)))) :
    (regroupIso s t F h).hom =
      (swapPair (simpleObj T s) (simpleObj T t) (standSlot d₂ (gap (d₁, true)))
        [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫ eqToHom h' := by
  cases d₁ <;> cases d₂ <;> first
    | exact absurd rfl h
    | exact (Category.comp_id _).symm

/-- On two legs the steps exchange the names. -/
theorem endMove_of_ne (s t : M) (F : Frame M) (o o' : Bool) {a a' : Leg} (h : a' ≠ a) (i i' : ℕ)
    (h₁ : standWord T s t F (standSlot a (gap (a', true))) = _)
    (h₂ : standWord T t s F (standSlot a' (gap (⟨a, false, i⟩ : Stop).pos)) =
      standWord T t s F (standSlot a' (gap (a, true)))) :
    eqToHom h₁ ≫ endMove B s t F o o' ⟨a, false, i⟩ ⟨a', false, i'⟩ ≫ eqToHom h₂ =
      (regroupIso s t F h).hom := by
  let _ := B.braidedCategory
  have e₁ := slotOf_restKey_left (x := ⟨a', false, i'⟩) (l := a) (fun _ => h) i
  have e₂ := slotOf_restKey_right (x := ⟨a, false, i⟩) (l := a') (fun _ => h.symm) i'
  have e₃ : slotOf (Stop.key ⟨a, false, i⟩) (restKey a') = standSlot a (gap (a', true)) := by
    rw [← e₂, ← e₁, ← standSlot_eq, Stop.pos_mid]
  have e₄ : (standSlot a (gap (a', true))).swap = standSlot a' (gap (a, true)) := by
    rw [← e₃, swap_slotOf (Stop.key_ne_restKey _ _), ← standSlot_eq, Stop.pos_mid]
  rw [regroupIso_hom s t F h (congrArg (standWord T t s F) e₄), endMove,
    moveFirst_of_eq _ _ _ _ _ e₁, moveSecond_of_eq _ _ _ _ _ e₂, swapPair_congr _ _ _ e₃]
  simp

/-- On one leg the steps are the step of the second end, or of the first, past the other. -/
theorem endMove_self (s t : M) (F : Frame M) (o o' : Bool) (a : Leg) (i i' : ℕ)
    (h₁ : standWord T s t F (standSlot a (gap (a, true))) = _)
    (h₂ : standWord T t s F (standSlot a (gap (⟨a, false, i⟩ : Stop).pos)) =
      standWord T t s F (standSlot a (gap (a, true)))) :
    letI := B.braidedCategory
    eqToHom h₁ ≫ endMove B s t F o o' ⟨a, false, i⟩ ⟨a, false, i'⟩ ≫ eqToHom h₂ =
      (bif decide (i < i') == decide (a = .root) then
        (moveFirst (!o') (!o') (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot a (gap (a, true)))
          (standSlot a (gap (a, true))).swap).hom
      else (moveSecond (!o) (!o) (simpleObj T s) (simpleObj T t)
          [simpleObj T (F .fst), simpleObj T (F .snd)] (standSlot a (gap (a, true)))
          (standSlot a (gap (a, true))).swap).hom) ≫
        (swapPair (simpleObj T s) (simpleObj T t) (standSlot a (gap (a, true))).swap
          [simpleObj T (F .fst), simpleObj T (F .snd)]).hom ≫
        eqToHom (congrArg (standWord T t s F) (swap_swap _)) := by
  let _ := B.braidedCategory
  have hp : slotOf (restKey a) (Stop.key ⟨a, false, i'⟩) = standSlot a (gap (a, true)) := by
    rw [← standSlot_eq, Stop.pos_mid]
  have hq : slotOf (Stop.key ⟨a, false, i⟩) (restKey a) = (standSlot a (gap (a, true))).swap := by
    rw [← swap_slotOf (Stop.key_ne_restKey _ _).symm, ← standSlot_eq, Stop.pos_mid]
  have hr : slotOf (Stop.key ⟨a, false, i⟩) (Stop.key ⟨a, false, i'⟩) =
      bif decide (i < i') == decide (a = .root) then
        slotOf (Stop.key ⟨a, false, i⟩) (restKey a)
      else slotOf (restKey a) (Stop.key ⟨a, false, i'⟩) := by
    by_cases hlt : i < i' <;> cases a <;>
      simp [slotOf, keyGap, restKey, Stop.key, Stop.side, Prod.Lex.toLex_lt_toLex, hlt]
  cases hb : (decide (i < i') == decide (a = .root)) <;>
    simp only [hb, cond_true, cond_false] at hr ⊢
  · rw [endMove, reassoc_of% moves_of_eq_left (σ := !o') (ρ := !o) (simpleObj T s) (simpleObj T t)
      [simpleObj T (F .fst), simpleObj T (F .snd)] hr hp hq]
    simp
  · rw [endMove, reassoc_of% moves_of_eq_right (σ := !o') (ρ := !o) (simpleObj T s)
      (simpleObj T t) [simpleObj T (F .fst), simpleObj T (F .snd)] hr hp hq]
    simp

/-- Sums over some of the states with two junctions. -/
theorem comp_eq_sum_of_injective {s t : M} {d₁ d₂ : Leg} {F : Frame M} {ι : Type*} [Fintype ι]
    {X : simpleObj T (F .root) ⟶ standWord T s t F (standSlot d₂ (gap (d₁, true)))}
    (φ : ι → Double T s t d₁ d₂ F) (hφ : Function.Injective φ) (g : ι → ℂ)
    (c : Double T s t d₁ d₂ F → ℂ) (hX : X = ∑ r, g r • doubleVec (φ r))
    (hg : ∀ r, c (φ r) = g r) (h0 : ∀ D, c D ≠ 0 → ∃ r, φ r = D) :
    X = ∑ D, c D • doubleVec D :=
  hX.trans (Fintype.sum_of_injective φ hφ _ _
    (fun D hD => by rw [not_not.1 fun h => hD (h0 D h), zero_smul])
    fun r => by rw [hg r])

/-- **The steps at an end, on states with two junctions.** -/
theorem doubleVec_comp_endMove {s t : M} {F : Frame M} (o o' : Bool) : ∀ (a a' : Leg) (i i' : ℕ)
    (h₁ : standWord T s t F (standSlot a (gap (a', true))) = _)
    (h₂ : standWord T t s F (standSlot a' (gap (⟨a, false, i⟩ : Stop).pos)) =
      standWord T t s F (standSlot a' (gap (a, true))))
    (D : Double T s t a' a F),
    doubleVec D ≫ eqToHom h₁ ≫ endMove B s t F o o' ⟨a, false, i⟩ ⟨a', false, i'⟩ ≫ eqToHom h₂ =
      ∑ D₁ : Double T t s a a' F, (if D₁.2.2.state = D.2.2.state then
        legExchange B (exchangeSense (decide (i < i')) (decide (a = .root)) o o') s t a a'
          (D₁.2.1.toSigma, D₁.2.2.junction) (D.2.1.toSigma, D.2.2.junction) else 0) •
        doubleVec D₁ := by
  intro a a' i i' h₁ h₂ D
  by_cases h : a' = a
  swap
  · rw [endMove_of_ne B s t F o o' h, doubleVec_regroup]
    refine (Finset.sum_eq_single (regroup h D) (fun D₁ _ hne => ?_) (by simp)).trans ?_ |>.symm
    · rw [legExchange, if_neg (Ne.symm h)]
      refine (congrArg (· • _) ?_).trans (zero_smul _ _)
      split_ifs with h1 h2
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h2
        exact absurd (double_ext (h1.trans (regroup_state h D).symm)
          (h2.2.trans (regroup_junction h D).symm) (h2.1.trans (regroup_stand h D).symm)) hne
      all_goals rfl
    · rw [legExchange, if_neg (Ne.symm h), if_pos (regroup_state h D),
        if_pos (by rw [regroup_stand h D, regroup_junction h D]; rfl), one_smul]
  subst h
  rw [endMove_self]
  let _ := B.braidedCategory
  have hσ : ∀ (lt along : Bool), exchangeSense lt along o o' =
      bif lt == along then (bif lt then o' else !o') else (bif lt then o else !o) := by
    intro lt along
    cases lt <;> cases along <;> rfl
  cases a' <;> obtain ⟨e, j, d, jt, st⟩ := D
  · refine comp_eq_sum_of_injective (fun r : Pairs T t s d (F .root) =>
      (⟨r.1, r.2.1, d, r.2.2, st⟩ : Double T t s .root .root F))
      (fun r r' h => by obtain ⟨_, _, _⟩ := r; obtain ⟨_, _, _⟩ := r'; cases h; rfl)
      (fun r => exchangeGauge B (!exchangeSense (decide (i < i')) true o o') s t d (F .root)
        ⟨e, j, jt⟩ r) _ ?_ (fun r => ?_) ?_
    · simp only [hσ, decide_true]
      cases decide (i < i') <;>
        simp only [beq_self_eq_true, Bool.false_beq, Bool.not_true, cond_true, cond_false,
          Bool.not_not]
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_root_moveSecond B (!o) (!o) j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_root_moveFirst B (!o') (!o') j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
    · refine (if_pos rfl).trans ?_
      rw [legExchange, if_pos rfl, ← star_exchangeGauge, ← edgeExchange_true_pairJunctions]
      rfl
    · rintro ⟨e₁, k₁, d₁, j₁, st₁⟩ hne
      rw [ite_ne_right_iff] at hne
      obtain ⟨hst, -⟩ := hne
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨e₁, k₁, j₁⟩, rfl⟩
  · refine comp_eq_sum_of_injective (fun r : Pairs T s t (F .fst) d =>
      (⟨r.1, r.2.2, d, r.2.1, st⟩ : Double T t s .fst .fst F))
      (fun r r' h => by obtain ⟨_, _, _⟩ := r; obtain ⟨_, _, _⟩ := r'; cases h; rfl)
      (fun r => exchangeGauge B (!exchangeSense (decide (i < i')) false o o') t s (F .fst) d
        ⟨e, jt, j⟩ r) _ ?_ (fun r => ?_) ?_
    · simp only [hσ, reduceCtorEq, decide_false]
      cases decide (i < i') <;>
        simp only [beq_self_eq_true, Bool.true_beq, cond_true, cond_false, Bool.not_not]
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_fst_moveFirst B (!o') (!o') j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_fst_moveSecond B (!o) (!o) j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
    · refine (if_pos rfl).trans ?_
      rw [legExchange, if_pos rfl, ← star_exchangeGauge, ← edgeExchange_false_pairJunctions]
      rfl
    · rintro ⟨e₁, k₁, d₁, j₁, st₁⟩ hne
      rw [ite_ne_right_iff] at hne
      obtain ⟨hst, -⟩ := hne
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨e₁, j₁, k₁⟩, rfl⟩
  · refine comp_eq_sum_of_injective (fun r : Pairs T s t (F .snd) d =>
      (⟨r.1, r.2.2, d, r.2.1, st⟩ : Double T t s .snd .snd F))
      (fun r r' h => by obtain ⟨_, _, _⟩ := r; obtain ⟨_, _, _⟩ := r'; cases h; rfl)
      (fun r => exchangeGauge B (!exchangeSense (decide (i < i')) false o o') t s (F .snd) d
        ⟨e, jt, j⟩ r) _ ?_ (fun r => ?_) ?_
    · simp only [hσ, reduceCtorEq, decide_false]
      cases decide (i < i') <;>
        simp only [beq_self_eq_true, Bool.true_beq, cond_true, cond_false, Bool.not_not]
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_snd_moveFirst B (!o') (!o') j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (stand_snd_moveSecond B (!o) (!o) j jt st)).trans ?_)
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Linear.smul_comp, Category.assoc, reassoc_of% swapPair_comp_swapPair]
        simp [doubleVec]
        rfl
    · refine (if_pos rfl).trans ?_
      rw [legExchange, if_pos rfl, ← star_exchangeGauge, ← edgeExchange_false_pairJunctions]
      rfl
    · rintro ⟨e₁, k₁, d₁, j₁, st₁⟩ hne
      rw [ite_ne_right_iff] at hne
      obtain ⟨hst, -⟩ := hne
      simp only [Tree.state] at hst
      cases hst
      exact ⟨⟨e₁, j₁, k₁⟩, rfl⟩

end SplittingVertex

end FusionTheory
