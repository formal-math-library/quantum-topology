/-
A crossing at a side of a face, for two-valent vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcMoves
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.VertexBraids

/-!
# Crossings at a side of a face

For two-valent vertices a crossing of two neighbouring ends in one side of a face is a scalar. A
vertex with both legs at this side vanishes; with a source next to it this is a relation between the
crossing and the vertical strands.

## Main results

* `FurtherTheorems.SLnInjective.put_comp_back`: new strands that are pulled to one side.
* `FurtherTheorems.SLnInjective.IsFaceFunctional.side`: the value of the crossing.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b c d e m r s t u w : List Bool}

/-- Two nested cups beside two strands. -/
theorem put_nestedCups_two (x : Bool) :
    put (nestedCups (!x) 2) [x, x] [] rfl (by simp : [x, x, !x, !x, x, x] = _) =
      put (cupOf (!x)) [x, x] [] rfl (by simp : [x, x, !x, x] = _) ≫
        put (cupOf (!x)) [x, x, !x] [x] rfl (by simp) := by
  have h₁ : nestedCups (!x) 2 = cupOf (!x) ≫ put (cupOf (!x)) [!x] [!!x] rfl rfl :=
    (nestedCups_two (!x)).trans (congrArg (cupOf (!x) ≫ ·)
      (eq_of_heq ((putRight_putLeft _ _ _).symm.trans (heq_put ..).symm)))
  rw [h₁, put_comp', put_put]
  cases x <;> rfl

/-- Two nested caps are two layers. -/
theorem put_twoCaps (x : Bool) {a' : List Bool} (ha : a' = a ++ [x]) (hc : c = [!x] ++ b)
    {hs : s = a ++ [x, x, !x, !x] ++ b} {ht : t = a ++ [] ++ b} {hs' : s = a' ++ [x, !x] ++ c}
    {hm : m = a' ++ [] ++ c} {hm' : m = a ++ [x, !x] ++ b} :
    put (twoCaps x) a b hs ht =
      put (capOf x) a' c hs' hm ≫ put (capOf x) a b hm' ht := by
  subst ha hc hm'
  have h := put_put' (capOf x) (a := a) (b := b) (a' := [x]) (b' := [!x]) (hc := rfl) (hd := rfl)
    (hs := hs) (ht := rfl) (hs' := hs') (ht' := hm) rfl rfl
  rw [← h]
  exact put_comp' _ _ _ _ _ _

/-- Two bent strands are straightened. -/
theorem nestedCups_comp_twoCaps (x : Bool) :
    put (nestedCups (!x) 2) [x, x] [] rfl (by simp : [x, x, !x, !x, x, x] = _) ≫
      put (twoCaps x) [] [x, x] rfl rfl = 𝟙 (FT.of [x, x]) := by
  have e₁ : put (cupOf (!x)) [x, x, !x] [x] rfl (by simp : [x, x, !x, !x, x, x] = _) ≫
      put (capOf x) [x] [!x, x, x] rfl (rfl : [x, !x, x, x] = _) =
      put (capOf x) [x] [x] rfl (rfl : [x, x] = _) ≫
        put (cupOf (!x)) [x] [x] rfl (by simp) :=
    (put_comm (c := [x, !x]) (d := []) (c' := []) (d' := [!x, !!x]) (a := [x]) (b := [x])
      (a' := [x]) (b' := [x]) (a₁ := [x, x, !x]) (b₁ := [!x, x, x]) (capOf x) (cupOf (!x)) []
      rfl rfl rfl (by simp)).symm
  have e₂ : put (cupOf (!x)) [x, x] [] rfl (by simp : [x, x, !x, x] = _) ≫
      put (capOf x) [x] [x] rfl (rfl : [x, x] = _) = 𝟙 (FT.of [x, x]) :=
    put_cupOf_capOf' (a := [x]) (b := []) (a' := [x, x]) (b' := [x]) x rfl rfl
  have e₃ : put (cupOf (!x)) [x] [x] rfl (by simp : [x, !x, x, x] = _) ≫
      put (capOf x) [] [x, x] rfl (rfl : [x, x] = _) = 𝟙 (FT.of [x, x]) :=
    put_cupOf_capOf' (a := []) (b := [x]) (a' := [x]) (b' := [x, x]) x rfl rfl
  rw [put_nestedCups_two, put_twoCaps x (a' := [x]) (c := [!x, x, x]) (m := [x, !x, x, x])
    (hs' := rfl) (hm := rfl) (hm' := rfl) rfl rfl, Category.assoc, reassoc_of% e₁,
    reassoc_of% e₂, e₃]
  exact Category.comp_id _

/-- A crossing of two bent strands. -/
theorem nestedCups_crossing_comp_twoCaps (x : Bool) :
    put (nestedCups (!x) 2 ≫ putRight (fanCrossing (!x)) [!!x, !!x]) [x, x] [] rfl
        (by simp : [x, x, !x, !x, x, x] = _) ≫ put (twoCaps x) [] [x, x] rfl rfl =
      front [x] [x] := by
  have e₁ : put (front [!x] [!x]) [x, x] [x, x] rfl (rfl : [x, x, !x, !x, x, x] = _) ≫
      put (twoCaps x) [] [x, x] rfl (rfl : [x, x] = _) =
      put (front [x] [x]) [] [!x, !x, x, x] rfl (rfl : [x, x, !x, !x, x, x] = _) ≫
        put (twoCaps x) [] [x, x] rfl (rfl : [x, x] = _) := by
    rw [put_twoCaps x (a' := [x]) (c := [!x, x, x]) (m := [x, !x, x, x]) (hs' := rfl) (hm := rfl)
      (hm' := rfl) rfl rfl]
    exact (put_front_caps (capOf x) (capOf x) (c := [x]) (c' := [x]) (d := [!x]) (d' := [!x])
      (s := [x, x, !x, !x, x, x]) (a := []) (b := [x, x]) (t := [x, x])
      (x := [x, x, !x, !x, x, x]) (y := [x, !x, x, x]) (a₂ := [x]) (b₁ := [!x, !x, x, x])
      (b₂ := [!x, x, x]) rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm
  have e₂ : put (nestedCups (!x) 2) [x, x] [] rfl (by simp : [x, x, !x, !x, x, x] = _) ≫
      put (front [x] [x]) [] [!x, !x, x, x] rfl (rfl : [x, x, !x, !x, x, x] = _) =
      put (front [x] [x]) [] [] rfl (rfl : [x, x] = _) ≫
        put (nestedCups (!x) 2) [x, x] [] rfl (by simp) :=
    (put_comm (c := [x, x]) (d := [x, x]) (c' := []) (d' := [!x, !x, !!x, !!x]) (a := []) (b := [])
      (a' := [x, x]) (b' := []) (a₁ := [x, x]) (b₁ := [!x, !x, x, x]) (front [x] [x])
      (nestedCups (!x) 2) [] rfl rfl rfl (by simp)).symm
  have e₃ : put (nestedCups (!x) 2 ≫ putRight (fanCrossing (!x)) [!!x, !!x]) [x, x] [] rfl
        (by simp : [x, x, !x, !x, x, x] = _) =
      put (nestedCups (!x) 2) [x, x] [] rfl (by simp : [x, x, !x, !x, x, x] = _) ≫
        put (front [!x] [!x]) [x, x] [x, x] rfl rfl := by
    have h : (putRight (fanCrossing (!x)) [!!x, !!x] : FT.of [!x, !x, !!x, !!x] ⟶
        FT.of [!x, !x, !!x, !!x]) = put (front [!x] [!x]) [] [!!x, !!x] rfl rfl :=
      (put_nil_left _ _ rfl rfl).symm
    refine (put_comp' (nestedCups (!x) 2) (putRight (fanCrossing (!x)) [!!x, !!x]) [x, x] []
      rfl _).trans (comp_eq_comp _ _ _ _ (by simp) (heq_put_put _ _ _ _ _ rfl rfl) ?_)
    rw [h, put_put]
    exact heq_put_put _ _ _ _ _ rfl (by simp)
  rw [e₃, Category.assoc, e₁, reassoc_of% e₂, nestedCups_comp_twoCaps, put_nil_nil]
  exact Category.comp_id _

/-- New strands `d ++ e` that are pulled in front of the strands `b` to the left and capped there
with the strands `c` in their part `d`. -/
theorem put_comp_back (N : FT.of [] ⟶ FT.of (d ++ e)) (k : FT.of (c ++ d) ⟶ FT.of [])
    (h₁ : s = a ++ c ++ b ++ [] ++ w) (h₂ : t = a ++ c ++ b ++ (d ++ e) ++ w)
    (h₃ : t = a ++ c ++ (b ++ d) ++ (e ++ w)) (h₄ : m = a ++ c ++ (d ++ b) ++ (e ++ w))
    (h₅ : m = a ++ (c ++ d) ++ (b ++ e ++ w)) (h₆ : r = a ++ [] ++ (b ++ e ++ w))
    (h₇ : r = a ++ (b ++ e) ++ w) (h₈ : u = a ++ (e ++ b) ++ w) :
    put N (a ++ c ++ b) w h₁ h₂ ≫ put (back d b) (a ++ c) (e ++ w) h₃ h₄ ≫
        put k a (b ++ e ++ w) h₅ h₆ ≫ put (back e b) a w h₇ h₈ =
      put (put N c [] (by simp : c = _) (by simp : c ++ (d ++ e) = _) ≫
        put k [] e (by simp) (by simp : e = _)) a (b ++ w) (by simp [h₁]) (by simp [h₈]) := by
  obtain ⟨q, hq⟩ : ∃ q, q = a ++ c ++ (d ++ e) ++ (b ++ w) := ⟨_, rfl⟩
  have e₁ : put N (a ++ c) (b ++ w) (by simp [h₁]) hq ≫
      put (front (d ++ e) b) (a ++ c) w (by simp [hq]) (by simp [h₂]) =
        put N (a ++ c ++ b) w h₁ h₂ := by
    have h := put_slide_left N b (a := a ++ c) (b := w) (b' := b ++ w) (a' := a ++ c ++ b)
      (s := s) (t := q) (r := t) (h₁ := by simp [h₁]) (h₂ := hq) (h₃ := by simp [hq])
      (h₄ := by simp [h₂]) (h₅ := by simp [h₁]) (m := s) (h₆ := by simp [h₁]) (h₇ := h₁) (h₈ := h₂)
      rfl rfl
    rw [nil_front b (by simp), put_of_eq (by simp), eqToHom_refl, Category.id_comp] at h
    exact h
  have e₂ : put (front (d ++ e) b) (a ++ c) w (by simp [hq] : q = _) (by simp [h₂] : t = _) =
      put (front e b) (a ++ c ++ d) w (by simp [hq]) (by simp [h₄] : m = _) ≫
        put (front d b) (a ++ c) (e ++ w) h₄ (by simp [h₂]) :=
    put_front_left_append d e b rfl rfl rfl
  have e₃ : put (front e b) (a ++ c ++ d) w (by simp [hq] : q = _) (by simp [h₄] : m = _) ≫
      put k a (b ++ e ++ w) h₅ h₆ =
      put k a (e ++ b ++ w) (by simp [hq]) (by simp [h₈] : u = _) ≫
        put (front e b) a w h₈ (by simp [h₇]) :=
    (put_comm k (front e b) [] (by simp) (by simp) (by simp) (by simp)).symm
  have e₅ := put_front_back (a := a) (b := w) e b h₈ h₇ h₈
  have e₆ := put_front_back (a := a ++ c) (b := e ++ w) d b h₄ h₃ h₄
  rw [eqToHom_refl] at e₅ e₆
  rw [← e₁, e₂, Category.assoc, Category.assoc, reassoc_of% e₆, reassoc_of% e₃, e₅,
    Category.comp_id, put_comp', put_put, put_put]
  exact comp_eq_comp _ _ _ _ (by simp [hq]) (heq_put_put _ _ _ _ _ rfl (by simp))
    (heq_put_put _ _ _ _ _ (by simp) (by simp))

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

/-- New strands that are pulled in front of other strands to one side and capped there with two
strands of this side. -/
theorem put_comp_back_twoCaps (x : Bool) (β : FT.of [!x, !x] ⟶ FT.of [!x, !x])
    {g : FT.of [x, x] ⟶ FT.of [x, x]}
    (hg : put (nestedCups (!x) 2 ≫ putRight β [!!x, !!x]) [x, x] [] rfl
      (by simp : [x, x, !x, !x, x, x] = _) ≫ put (twoCaps x) [] [x, x] rfl rfl = g)
    (h₁ : s = a ++ [x, x] ++ b ++ [] ++ w)
    (h₂ : t = a ++ [x, x] ++ b ++ ([!x, !x] ++ [!!x, !!x]) ++ w)
    (h₃ : t = a ++ [x, x] ++ (b ++ [!x, !x]) ++ ([!!x, !!x] ++ w))
    (h₄ : m = a ++ [x, x] ++ ([!x, !x] ++ b) ++ ([!!x, !!x] ++ w))
    (h₅ : m = a ++ [x, x, !x, !x] ++ (b ++ [!!x, !!x] ++ w))
    (h₆ : r = a ++ [] ++ (b ++ [!!x, !!x] ++ w))
    (h₇ : r = a ++ (b ++ [!!x, !!x]) ++ w) (h₈ : s = a ++ ([!!x, !!x] ++ b) ++ w) :
    put (nestedCups (!x) 2 ≫ putRight β [!!x, !!x]) (a ++ [x, x] ++ b) w h₁ h₂ ≫
      put (back [!x, !x] b) (a ++ [x, x]) ([!!x, !!x] ++ w) h₃ h₄ ≫
        put (twoCaps x) a (b ++ [!!x, !!x] ++ w) h₅ h₆ ≫ put (back [!!x, !!x] b) a w h₇ h₈ =
      put g a (b ++ w) (by simp [h₁]) (by simp [h₁]) := by
  subst hg
  cases x
  · exact put_comp_back (c := [false, false]) (d := [true, true]) (e := [false, false]) _
      (twoCaps false) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · exact put_comp_back (c := [true, true]) (d := [false, false]) (e := [true, true]) _
      (twoCaps true) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

variable {p : Rˣ} {c : Fin 3 → List Bool} {L : FaceTangle 2 (portWord c) → Q}

/-- A first sink next to a source, for two-valent vertices. -/
theorem IsFaceFunctional.sinkSource_two (hL : IsFaceFunctional p c L) (v : List Bool) (x : Bool)
    (f : FT.of (portWord c ++ fans 2 (x :: (!x) :: v)) ⟶ FT.of []) :
    L ⟨x :: (!x) :: v, f⟩ = pairSum (p : R) (fanCrossing x) fun β =>
      L ⟨v, put (nestedCups x 2 ≫ putRight β [!x, !x]) (portWord c) (fans 2 v) (by simp)
        (by simp [fans]) ≫ f⟩ := by
  rw [← sum_permBraid_two]
  refine (hL.sinkSource [] v x f).trans (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  exact congrArg (fun g => L ⟨v, g ≫ f⟩) (put_congr _ _ _ (List.append_nil _) rfl)

/-- **A crossing at a side of a face is a scalar**, for two-valent vertices. -/
theorem IsFaceFunctional.side (hL : IsFaceFunctional p c L) (v a b : List Bool) (x : Bool)
    (h : portWord c ++ fans 2 v = a ++ [x, x] ++ (b ++ fans 2 v)) (hs : IsInSide c a [x, x])
    (f : FT.of (portWord c ++ fans 2 v) ⟶ FT.of []) :
    L ⟨v, put (front [x] [x]) a _ h h ≫ f⟩ = (p : R) • L ⟨v, f⟩ := by
  have hc : portWord c = a ++ [x, x] ++ b := List.append_cancel_right (h.trans (by simp))
  have h₁ : portWord c ++ fans 2 ((!x) :: (!!x) :: v) =
      a ++ [x, x] ++ (b ++ [!x, !x]) ++ fans 2 ((!!x) :: v) := by simp [hc, fans]
  have h₂ := hL.fork ((!!x) :: v) a b x 0 rfl h₁ hs
    (put (back [!!x, !!x] b) a (fans 2 v) (by simp [fans]) (by simp [h]) ≫ f)
  rw [hL.sinkSource_two, pairSum] at h₂
  have key (β : FT.of [!x, !x] ⟶ FT.of [!x, !x]) (g : FT.of [x, x] ⟶ FT.of [x, x])
      (hg : put (nestedCups (!x) 2 ≫ putRight β [!!x, !!x]) [x, x] [] rfl
        (by simp : [x, x, !x, !x, x, x] = _) ≫ put (twoCaps x) [] [x, x] rfl rfl = g) :
      put (nestedCups (!x) 2 ≫ putRight β [!!x, !!x]) (portWord c) (fans 2 v) (by simp)
        (by simp [fans] : portWord c ++ fans 2 ((!x) :: (!!x) :: v) = _) ≫
        put (back [!x, !x] b) (a ++ [x, x]) (fans 2 ((!!x) :: v)) h₁ rfl ≫
          put (twoCaps x) a (b ++ fans 2 ((!!x) :: v)) (by simp)
            (by simp : a ++ (b ++ fans 2 ((!!x) :: v)) = _) ≫
            put (back [!!x, !!x] b) a (fans 2 v) (by simp [fans]) (by simp [h]) ≫ f =
        put g a (b ++ fans 2 v) h h ≫ f := by
    have e := put_comp_back_twoCaps (a := a) (b := b) (w := fans 2 v)
      (s := portWord c ++ fans 2 v) (t := portWord c ++ fans 2 ((!x) :: (!!x) :: v))
      (m := a ++ [x, x] ++ ([!x, !x] ++ b) ++ fans 2 ((!!x) :: v))
      (r := a ++ (b ++ fans 2 ((!!x) :: v))) x β hg (by simp [h]) (by simp [hc, fans]) h₁ rfl
      (by simp [fans]) (by simp [fans]) (by simp [fans]) (by simp [h])
    rw [← e]
    simp only [Category.assoc]
    exact congrArg₂ (· ≫ ·) (put_congr _ _ _ hc rfl) (congrArg (_ ≫ ·) (congrArg (· ≫ _)
      (put_congr _ _ _ rfl (by simp [fans]))))
  have h₃ : -(p : R) ^ 2 • L ⟨v, f⟩ + (p : R) • L ⟨v, put (front [x] [x]) a _ h h ≫ f⟩ = 0 := by
    refine (congrArg₂ (fun A B => -(p : R) ^ 2 • L ⟨v, A⟩ + (p : R) • L ⟨v, B⟩) ?_ ?_).trans h₂
    · refine Eq.trans ?_ (key (𝟙 (FT.of [!x, !x])) (𝟙 (FT.of [x, x])) ?_).symm
      · rw [put_id, eqToHom_refl, Category.id_comp]
      · have h₄ : nestedCups (!x) 2 ≫ putRight (𝟙 (FT.of [!x, !x])) [!!x, !!x] =
            nestedCups (!x) 2 :=
          (congrArg (nestedCups (!x) 2 ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)
        rw [h₄, nestedCups_comp_twoCaps]
    · exact (key (fanCrossing (!x)) (front [x] [x]) (nestedCups_crossing_comp_twoCaps x)).symm
  refine (p.isUnit.smul_left_cancel).1 ?_
  rw [smul_smul, ← sq, ← sub_eq_zero, ← h₃]
  module

end FurtherTheorems.SLnInjective
