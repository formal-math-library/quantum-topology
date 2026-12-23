/-
The cups of one sheet while an end runs through a visit.
-/
import Canon.Lemmas.LatticeConjectures.Modular.PushPart
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.WordFamily

/-!
# The cups of one sheet during a visit

A sheet without the end has the cups of its word.  A sheet with the end `z` has the cups of the
points that are done, the partner of `z` put in its place, and `z` between the two parts of the
word.  An end that comes in makes the second form from the first, and one that leaves for its
place the first from the second, times the scalar of the exchange of the pair if the partner
comes first in the word.

## Main definitions

* `LatticeConjectures.Modular.singlePush`: a point put in its place.
* `LatticeConjectures.Modular.closedSheet`, `LatticeConjectures.Modular.openSheet`.

## Main results

* `closedSheet_comp_open`: an end comes in.
* `openSheet_comp_push`, `openSheet_comp_pushInto`: an end leaves.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} [BraidedCategory T.Obj]

variable (T pt) in
/-- A point put in its place in a word. -/
noncomputable def singlePush (k : α) (l l' : List α) :
    pointObj T (pt k) ⊗ pointsObj T pt l ⟶ pointsObj T pt l' :=
  (ρ_ (pointObj T (pt k))).inv ▷ _ ≫ wordShuffle pt [k] l l'

/-- A point is put in its place by an interleaving. -/
theorem isShuffle_singlePush {k : α} {l l' : List α}
    (h : ∃ h, IsShuffle (fun a => pointObj T (pt a)) [k] l l' h) :
    IsShuffle (fun a => pointObj T (pt a)) [k] l l'
      ((ρ_ (pointObj T (pt k))).hom ▷ _ ≫ singlePush T pt k l l') := by
  rw [singlePush, hom_inv_whiskerRight_assoc]
  exact isShuffle_wordShuffle h

/-- A word without repetitions has one way to put a point in its place. -/
theorem eq_singlePush {k : α} {l l' : List α}
    {m : pointObj T (pt k) ⊗ pointsObj T pt l ⟶ pointsObj T pt l'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [k] l l'
      ((ρ_ (pointObj T (pt k))).hom ▷ _ ≫ m))
    (hl : l'.Nodup) : m = singlePush T pt k l l' :=
  ((cancel_epi ((ρ_ (pointObj T (pt k))).hom ▷ _)).1
    ((isShuffle_singlePush ⟨_, s⟩).unique hl s))

/-- The other points of an interleaving of one point with a word. -/
theorem IsShuffle.filter_ne [DecidableEq α] {k : α} {l l' : List α}
    {h : pointsObj T pt [k] ⊗ pointsObj T pt l ⟶ pointsObj T pt l'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [k] l l' h) (hl : l'.Nodup) :
    l'.filter (fun x => decide (x ≠ k)) = l := by
  have h1 : ∀ {a r w : List α} {h : wordObj (fun a => pointObj T (pt a)) a ⊗
      wordObj (fun a => pointObj T (pt a)) r ⟶ wordObj (fun a => pointObj T (pt a)) w},
      IsShuffle (fun a => pointObj T (pt a)) a r w h → a ⊆ [k] → k ∉ r →
        w.filter (fun x => decide (x ≠ k)) = r := by
    intro a r w h s
    induction s with
    | nil => simp
    | left x s ih =>
      intro ha hr
      obtain rfl : x = k := List.mem_singleton.1 (ha List.mem_cons_self)
      rw [List.filter_cons_of_neg (by simp), ih (fun y hy => ha (List.mem_cons_of_mem _ hy)) hr]
    | right x s ih =>
      intro ha hr
      obtain ⟨hx, hr⟩ := not_or.1 (mt List.mem_cons.2 hr)
      rw [List.filter_cons_of_pos (by simpa using Ne.symm hx), ih ha hr]
  exact h1 s (List.Subset.refl _) (s.disjoint hl k List.mem_cons_self)

/-- A point of a word without repetitions is put in its place among the others. -/
theorem exists_isShuffle_single [DecidableEq α] {y : α} {l : List α} (hl : l.Nodup) (hy : y ∈ l) :
    ∃ h, IsShuffle (fun a => pointObj T (pt a)) [y] (l.filter fun x => decide (x ≠ y)) l h := by
  have h1 : l.filter (fun x => decide (x = y)) = [y] :=
    (List.filter_eq y).trans (by rw [List.count_eq_one_of_mem hl hy]; rfl)
  have h := exists_isShuffle_filter (obj := fun a => pointObj T (pt a))
    (fun x => decide (x = y)) l
  rw [h1, List.filter_congr (q := fun x => decide (x ≠ y)) (fun x _ => by simp)] at h
  exact h

variable {τ : α → α} (hτ : ∀ a, pt (τ a) = opposite (pt a)) {R V V' R' : T.Obj}

/-- The word of a sheet without the end, the end standing for the unit. -/
noncomputable def closedSheet (l : List α) (a : pointsObj T pt l ≅ R ⊗ V) :
    𝟙_ T.Obj ⟶ R ⊗ (𝟙_ T.Obj ⊗ V) :=
  wordCups hτ l ≫ a.hom ≫ R ◁ (λ_ V).inv

/-- The word of a sheet with the end `z`, whose partner is in its place in `l`. -/
noncomputable def openSheet [DecidableEq α] (z : α) (l : List α)
    (a : pointsObj T pt l ≅ R ⊗ V) : 𝟙_ T.Obj ⟶ R ⊗ (pointObj T (pt z) ⊗ V) :=
  openState (cupAt hτ z) (wordCups hτ (l.filter fun x => decide (x ≠ τ z)))
    (singlePush T pt (τ z) (l.filter fun x => decide (x ≠ τ z)) l) a

variable [DecidableEq α] {z : α} {l l' : List α} {a : pointsObj T pt l ≅ R ⊗ V}

/-- An end comes into a sheet. -/
theorem closedSheet_comp_open {b : pointsObj T pt l' ≅ R ⊗ V'}
    {m : pointObj T (pt (τ z)) ⊗ V ⟶ V'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [τ z] l l'
      ((ρ_ (pointObj T (pt (τ z)))).hom ▷ _ ≫ pushPast a m b))
    (hl : l'.Nodup) :
    closedSheet hτ l a ≫ R ◁ (cupAt hτ z ▷ V ≫ (α_ _ _ _).hom ≫ pointObj T (pt z) ◁ m) =
      openSheet hτ z l' b := by
  rw [closedSheet, closedState_comp_open, openSheet, eq_singlePush s hl]
  obtain rfl := (IsShuffle.filter_ne s hl).symm
  rfl

/-- The pair of an end leaving, its points put in their places. -/
theorem openSheet_leave {c : ℂ} (hτi : Function.Involutive τ)
    (hc : cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    {m : pointObj T (pt z) ⊗ pointsObj T pt l ⟶ pointsObj T pt l'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [z] l l'
      ((ρ_ (pointObj T (pt z))).hom ▷ _ ≫ m))
    (hl : l'.Nodup) (hy : τ z ∈ l)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (l.filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) l' f) :
    (λ_ _).inv ≫ (cupAt hτ z ⊗ₘ wordCups hτ (l.filter fun x => decide (x ≠ τ z))) ≫
        (α_ _ _ _).hom ≫ pointObj T (pt z) ◁
          singlePush T pt (τ z) (l.filter fun x => decide (x ≠ τ z)) l ≫ m =
      (if l'.idxOf (τ z) < l'.idxOf z then c else 1) • wordCups hτ l' := by
  have h := IsCups.insert_pushes (obj := fun a => pointObj T (pt a)) (cup := cupAt hτ) hτi
    (y := τ z) rfl hc
    (isShuffle_singlePush (exists_isShuffle_single (s.sublist.2.nodup hl) hy)) s hl
    (isCups_wordCups hτ hf) (isCups_wordCups hτ hk)
  simpa using h

/-- An end leaves a sheet for a place behind the root part. -/
theorem openSheet_comp_push {c : ℂ} (hτi : Function.Involutive τ)
    (hc : cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    {b : pointsObj T pt l' ≅ R ⊗ V'} {m : pointObj T (pt z) ⊗ V ⟶ V'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [z] l l'
      ((ρ_ (pointObj T (pt z))).hom ▷ _ ≫ pushPast a m b))
    (hl : l'.Nodup) (hy : τ z ∈ l)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (l.filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) l' f) :
    openSheet hτ z l a ≫ R ◁ m =
      (if l'.idxOf (τ z) < l'.idxOf z then c else 1) • (wordCups hτ l' ≫ b.hom) := by
  rw [openSheet, openState_comp_push (b := b), openSheet_leave hτ hτi hc s hl hy hf hk,
    Linear.smul_comp]

/-- An end leaves a sheet for a place in the root part. -/
theorem openSheet_comp_pushInto {c : ℂ} (hτi : Function.Involutive τ)
    (hc : cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    {b : pointsObj T pt l' ≅ R' ⊗ V} {m : pointObj T (pt z) ⊗ R ⟶ R'}
    (s : IsShuffle (fun a => pointObj T (pt a)) [z] l l'
      ((ρ_ (pointObj T (pt z))).hom ▷ _ ≫ pushInto a m b))
    (hl : l'.Nodup) (hy : τ z ∈ l)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (l.filter fun x => decide (x ≠ τ z)) f)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) l' f) :
    openSheet hτ z l a ≫ (α_ R (pointObj T (pt z)) V).inv ≫
        ((β_ (pointObj T (pt z)) R).inv ≫ m) ▷ V =
      (if l'.idxOf (τ z) < l'.idxOf z then c else 1) • (wordCups hτ l' ≫ b.hom) := by
  rw [openSheet, openState_comp_pushInto (b := b), openSheet_leave hτ hτi hc s hl hy hf hk,
    Linear.smul_comp]

end LatticeConjectures.Modular
