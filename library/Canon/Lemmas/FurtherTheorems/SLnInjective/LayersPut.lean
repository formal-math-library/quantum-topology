/-
Framed tangles between vertical strands, for words that are only propositionally equal.
-/
import Canon.Tangle.FramedRibbon

/-!
# Framed tangles between vertical strands

`put f a b hs ht` is the framed tangle `f` with vertical strands `a` to its left and `b` to its
right, as a morphism between any words `s` and `t` that are equal to `a ++ c ++ b` and
`a ++ d ++ b`.

## Main definitions

* `FurtherTheorems.SLnInjective.put`: a framed tangle between vertical strands.
* `FurtherTheorems.SLnInjective.front`, `FurtherTheorems.SLnInjective.back`: strands that pass in front of
  other strands to the right, and back to the left.

## Main results

* `FurtherTheorems.SLnInjective.put_comp`, `FurtherTheorems.SLnInjective.put_put`,
  `FurtherTheorems.SLnInjective.put_swap`: composites, nested strands, exchange of distant tangles.
* `FurtherTheorems.SLnInjective.put_front_right`, `FurtherTheorems.SLnInjective.put_front_left`: a tangle
  slides along strands in front of it or behind it.
* `FurtherTheorems.SLnInjective.put_front_append`, `FurtherTheorems.SLnInjective.put_append_front`:
  strands pass one after the other.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' b b' c c' d d' e m r s t u v v' w : List Bool}

/-- Vertical strands to the left of a framed tangle. -/
def putLeft (a : List Bool) (f : FT.of c ⟶ FT.of d) : FT.of (a ++ c) ⟶ FT.of (a ++ d) :=
  FT.of a ◁ f

/-- Vertical strands to the right of a framed tangle. -/
def putRight (f : FT.of c ⟶ FT.of d) (b : List Bool) : FT.of (c ++ b) ⟶ FT.of (d ++ b) :=
  f ▷ FT.of b

/-- Equal tangles between equal words have equal neighbours to the left. -/
theorem heq_putLeft {f : FT.of c ⟶ FT.of d} {g : FT.of c' ⟶ FT.of d'}
    (hc : c = c') (hd : d = d') (h : HEq f g) (a : List Bool) :
    HEq (putLeft a f) (putLeft a g) := by
  subst hc hd
  obtain rfl := eq_of_heq h
  rfl

/-- Equal tangles between equal words have equal neighbours to the right. -/
theorem heq_putRight {f : FT.of c ⟶ FT.of d} {g : FT.of c' ⟶ FT.of d'}
    (hc : c = c') (hd : d = d') (h : HEq f g) (b : List Bool) :
    HEq (putRight f b) (putRight g b) := by
  subst hc hd
  obtain rfl := eq_of_heq h
  rfl

/-- Strands to the left, in two steps. -/
theorem putLeft_append (f : FT.of c ⟶ FT.of d) (a b : List Bool) :
    HEq (putLeft (a ++ b) f) (putLeft a (putLeft b f)) := by
  have h : putLeft (a ++ b) f = (α_ (FT.of a) (FT.of b) (FT.of c)).hom ≫
      putLeft a (putLeft b f) ≫ (α_ (FT.of a) (FT.of b) (FT.of d)).inv := tensor_whiskerLeft _ _ _
  rw [h]
  exact (eqToHom_comp_heq _ (congrArg FT.of (List.append_assoc a b c))).trans
    (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc a b d).symm))

/-- Strands to the right, in two steps. -/
theorem putRight_append (f : FT.of c ⟶ FT.of d) (a b : List Bool) :
    HEq (putRight f (a ++ b)) (putRight (putRight f a) b) := by
  have h : putRight f (a ++ b) = (α_ (FT.of c) (FT.of a) (FT.of b)).inv ≫
      putRight (putRight f a) b ≫ (α_ (FT.of d) (FT.of a) (FT.of b)).hom :=
    whiskerRight_tensor _ _ _
  rw [h]
  exact (eqToHom_comp_heq _ (congrArg FT.of (List.append_assoc c a b).symm)).trans
    (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc d a b)))

/-- Strands on both sides, in any order. -/
theorem putRight_putLeft (f : FT.of c ⟶ FT.of d) (a b : List Bool) :
    HEq (putRight (putLeft a f) b) (putLeft a (putRight f b)) := by
  have h : putRight (putLeft a f) b = (α_ (FT.of a) (FT.of c) (FT.of b)).hom ≫
      putLeft a (putRight f b) ≫ (α_ (FT.of a) (FT.of d) (FT.of b)).inv := whisker_assoc _ _ _
  rw [h]
  exact (eqToHom_comp_heq _ (congrArg FT.of (List.append_assoc a c b))).trans
    (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc a d b).symm))

/-- No strands to the left. -/
theorem putLeft_nil (f : FT.of c ⟶ FT.of d) : putLeft [] f = f := by
  have h : putLeft [] f = (λ_ (FT.of c)).hom ≫ f ≫ (λ_ (FT.of d)).inv := id_whiskerLeft _
  rw [h]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- No strands to the right. -/
theorem putRight_nil (f : FT.of c ⟶ FT.of d) : HEq (putRight f []) f := by
  have h : putRight f [] = (ρ_ (FT.of c)).hom ≫ f ≫ (ρ_ (FT.of d)).inv := whiskerRight_id _
  rw [h]
  exact (eqToHom_comp_heq _ (congrArg FT.of (List.append_nil c))).trans
    (comp_eqToHom_heq _ (congrArg FT.of (List.append_nil d).symm))

/-- The framed tangle `f` between vertical strands. -/
def put (f : FT.of c ⟶ FT.of d) (a b : List Bool) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) :
    FT.of s ⟶ FT.of t :=
  eqToHom (congrArg FT.of hs) ≫ putRight (putLeft a f) b ≫ eqToHom (congrArg FT.of ht).symm

/-- The tangle between strands as a tangle between the literal words. -/
theorem heq_put (f : FT.of c ⟶ FT.of d) (a b : List Bool) (hs : s = a ++ c ++ b)
    (ht : t = a ++ d ++ b) : HEq (put f a b hs ht) (putRight (putLeft a f) b) := by
  subst hs ht
  exact heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))

/-- Composites of tangles between the same strands. -/
theorem put_comp (f : FT.of c ⟶ FT.of d) (g : FT.of d ⟶ FT.of e) (a b : List Bool)
    (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) (hr : r = a ++ e ++ b) :
    put f a b hs ht ≫ put g a b ht hr = put (f ≫ g) a b hs hr := by
  subst hs ht hr
  have h : putRight (putLeft a f) b ≫ putRight (putLeft a g) b = putRight (putLeft a (f ≫ g)) b :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (putRight · b) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
  simp [put, h]

/-- Vertical strands between vertical strands. -/
theorem put_id (a b : List Bool) (hs : s = a ++ c ++ b) (ht : t = a ++ c ++ b) :
    put (𝟙 (FT.of c)) a b hs ht = eqToHom (congrArg FT.of (hs.trans ht.symm)) := by
  subst hs
  have h : putRight (putLeft a (𝟙 (FT.of c))) b = 𝟙 (FT.of (a ++ c ++ b)) :=
    (congrArg (putRight · b) (MonoidalCategory.whiskerLeft_id _ _)).trans (id_whiskerRight _ _)
  simp [put, h]

/-- Strands to the left only. -/
theorem put_nil_right (f : FT.of c ⟶ FT.of d) (a : List Bool) (hs : a ++ c = a ++ c ++ [])
    (ht : a ++ d = a ++ d ++ []) : put f a [] hs ht = putLeft a f :=
  eq_of_heq ((heq_put ..).trans (putRight_nil _))

/-- Strands to the right only. -/
theorem put_nil_left (f : FT.of c ⟶ FT.of d) (b : List Bool) (hs : c ++ b = [] ++ c ++ b)
    (ht : d ++ b = [] ++ d ++ b) : put f [] b hs ht = putRight f b :=
  eq_of_heq ((heq_put ..).trans (by rw [putLeft_nil]))

/-- No strands beside a tangle. -/
theorem put_nil_nil (f : FT.of c ⟶ FT.of d) (hc : c = [] ++ c ++ []) (hd : d = [] ++ d ++ []) :
    put f [] [] hc hd = f := by
  refine eq_of_heq ((heq_put f [] [] hc hd).trans ?_)
  rw [putLeft_nil]
  exact putRight_nil f

/-- Nested strands. -/
theorem put_put (f : FT.of c ⟶ FT.of d) (hc : c' = a' ++ c ++ b')
    (hd : d' = a' ++ d ++ b') (a b : List Bool) (hs : s = a ++ c' ++ b) (ht : t = a ++ d' ++ b) :
    put (put f a' b' hc hd) a b hs ht = put f (a ++ a') (b' ++ b)
      (hs.trans (by simp [hc])) (ht.trans (by simp [hd])) := by
  refine eq_of_heq ((heq_put _ a b hs ht).trans (.trans ?_ (heq_put ..).symm))
  refine .trans ?_ (putRight_append _ b' b).symm
  refine heq_putRight (by simp [hc]) (by simp [hd]) ?_ b
  refine .trans (heq_putLeft hc hd (heq_put f a' b' hc hd) a) ?_
  refine .trans (putRight_putLeft (putLeft a' f) a b').symm ?_
  exact heq_putRight (by simp) (by simp) (putLeft_append f a a').symm b'

/-- Tangles on different strands commute. -/
theorem put_exchange (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d')
    (a m b : List Bool) (hs : s = a ++ c ++ (m ++ c' ++ b)) (ht : t = a ++ d ++ (m ++ c' ++ b))
    (he : e = a ++ c ++ (m ++ d' ++ b)) (hr : r = a ++ d ++ (m ++ d' ++ b)) :
    put f a (m ++ c' ++ b) hs ht ≫ put g (a ++ d ++ m) b (by simp [ht]) (by simp [hr]) =
      put g (a ++ c ++ m) b (by simp [hs]) (by simp [he]) ≫ put f a (m ++ d' ++ b) he hr := by
  have h : putLeft (a ++ c) (put g m b rfl rfl) ≫ putRight (putLeft a f) (m ++ d' ++ b) =
      putRight (putLeft a f) (m ++ c' ++ b) ≫ putLeft (a ++ d) (put g m b rfl rfl) :=
    whisker_exchange (FT.of a ◁ f) (put g m b rfl rfl)
  subst hs ht he hr
  have h₁ : put f a (m ++ c' ++ b) rfl rfl = putRight (putLeft a f) (m ++ c' ++ b) :=
    eq_of_heq (heq_put ..)
  have h₂ : put f a (m ++ d' ++ b) rfl rfl = putRight (putLeft a f) (m ++ d' ++ b) :=
    eq_of_heq (heq_put ..)
  rw [h₁, h₂]
  rw [← put_nil_right _ (a ++ c) (by simp) (by simp), put_put,
    ← put_nil_right _ (a ++ d) (by simp) (by simp), put_put] at h
  simpa using h.symm

/-- Two framed tangles on different strands commute. -/
theorem put_swap (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d') (m : List Bool)
    (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) (ht' : t = a' ++ c' ++ b')
    (hr : r = a' ++ d' ++ b') (hb : b = m ++ c' ++ b') (ha : a' = a ++ d ++ m) :
    put f a b hs ht ≫ put g a' b' ht' hr =
      put g (a ++ c ++ m) b' (by simp [hs, hb]) rfl ≫
        put f a (m ++ d' ++ b') (by simp) (by simp [hr, ha]) := by
  subst hb ha
  exact put_exchange f g a m b' hs ht (by simp) (by simp [hr])

/-- The word between two framed tangles may be written in any way. -/
theorem put_mid (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d') (hs : s = a ++ c ++ b)
    (ht : t = a ++ d ++ b) (ht' : t = a' ++ c' ++ b') (hr : r = a' ++ d' ++ b')
    (hm : m = a ++ d ++ b) (hm' : m = a' ++ c' ++ b') :
    put f a b hs ht ≫ put g a' b' ht' hr = put f a b hs hm ≫ put g a' b' hm' hr := by
  obtain rfl : t = m := ht.trans hm.symm
  rfl

/-- A composite between vertical strands. -/
theorem put_comp' (f : FT.of c ⟶ FT.of d) (g : FT.of d ⟶ FT.of e) (a b : List Bool)
    (hs : s = a ++ c ++ b) (hr : r = a ++ e ++ b) :
    put (f ≫ g) a b hs hr = put f a b hs rfl ≫ put g a b rfl hr :=
  (put_comp f g a b hs rfl hr).symm

/-- The strands `d` pass in front of the strands `v` to the right. -/
def front (d v : List Bool) : FT.of (d ++ v) ⟶ FT.of (v ++ d) :=
  (β_ (FT.of d) (FT.of v)).hom

/-- The strands `d` pass in front of the strands `v` to the left. -/
def back (d v : List Bool) : FT.of (v ++ d) ⟶ FT.of (d ++ v) :=
  (β_ (FT.of d) (FT.of v)).inv

/-- To the right and back. -/
theorem front_back (d v : List Bool) : front d v ≫ back d v = 𝟙 _ :=
  (β_ (FT.of d) (FT.of v)).hom_inv_id

/-- To the left and back. -/
theorem back_front (d v : List Bool) : back d v ≫ front d v = 𝟙 _ :=
  (β_ (FT.of d) (FT.of v)).inv_hom_id

/-- A tangle behind strands that pass. -/
theorem front_right (g : FT.of v ⟶ FT.of v') (d : List Bool) (hs : d ++ v = d ++ v ++ [])
    (ht : d ++ v' = d ++ v' ++ []) (hs' : v ++ d = [] ++ v ++ d) (ht' : v' ++ d = [] ++ v' ++ d) :
    put g d [] hs ht ≫ front d v' = front d v ≫ put g [] d hs' ht' := by
  rw [put_nil_right, put_nil_left]
  exact BraidedCategory.braiding_naturality_right (FT.of d) g

/-- A tangle whose strands pass in front. -/
theorem front_left (g : FT.of d ⟶ FT.of d') (v : List Bool) (hs : v ++ d = v ++ d ++ [])
    (ht : v ++ d' = v ++ d' ++ []) (hs' : d ++ v = [] ++ d ++ v) (ht' : d' ++ v = [] ++ d' ++ v) :
    put g [] v hs' ht' ≫ front d' v = front d v ≫ put g v [] hs ht := by
  rw [put_nil_right, put_nil_left]
  exact BraidedCategory.braiding_naturality_left g (FT.of v)

/-- Strands that pass in front of two words. -/
theorem front_append (d v w : List Bool) (h₁ : d ++ (v ++ w) = [] ++ (d ++ v) ++ w)
    (h₂ : v ++ w ++ d = v ++ (w ++ d) ++ []) :
    front d (v ++ w) = put (front d v) [] w h₁ rfl ≫ put (front d w) v [] (by simp) h₂ := by
  have h : front d (v ++ w) = ((α_ (FT.of d) (FT.of v) (FT.of w)).inv ≫ putRight (front d v) w ≫
      (α_ (FT.of v) (FT.of d) (FT.of w)).hom) ≫ putLeft v (front d w) ≫
        (α_ (FT.of v) (FT.of w) (FT.of d)).inv := by
    refine (BraidedCategory.braiding_tensor_right_hom (FT.of d) (FT.of v) (FT.of w)).trans ?_
    simp only [Category.assoc]
    rfl
  rw [h]
  refine eq_of_heq (heq_comp rfl (congrArg FT.of (List.append_assoc v d w).symm) rfl ?_ ?_)
  · refine (eqToHom_comp_heq _ (congrArg FT.of (List.append_assoc d v w).symm)).trans ?_
    refine (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc v d w))).trans ?_
    refine .trans ?_ (heq_put ..).symm
    rw [putLeft_nil]
  · refine (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc v w d).symm)).trans ?_
    exact .trans (putRight_nil _).symm (heq_put ..).symm

/-- Two words that pass in front of strands. -/
theorem append_front (d e v : List Bool) (h₁ : d ++ e ++ v = d ++ (e ++ v) ++ [])
    (h₂ : v ++ (d ++ e) = [] ++ (v ++ d) ++ e) :
    front (d ++ e) v = put (front e v) d [] h₁ rfl ≫ put (front d v) [] e (by simp) h₂ := by
  have h : front (d ++ e) v = ((α_ (FT.of d) (FT.of e) (FT.of v)).hom ≫ putLeft d (front e v) ≫
      (α_ (FT.of d) (FT.of v) (FT.of e)).inv) ≫ putRight (front d v) e ≫
        (α_ (FT.of v) (FT.of d) (FT.of e)).hom := by
    refine (BraidedCategory.braiding_tensor_left_hom (FT.of d) (FT.of e) (FT.of v)).trans ?_
    simp only [Category.assoc]
    rfl
  rw [h]
  refine eq_of_heq (heq_comp rfl
    (congrArg FT.of (show d ++ v ++ e = d ++ (v ++ e) ++ [] by simp)) rfl ?_ ?_)
  · refine (eqToHom_comp_heq _ (congrArg FT.of (List.append_assoc d e v))).trans ?_
    refine (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc d v e).symm)).trans ?_
    exact .trans (putRight_nil _).symm (heq_put ..).symm
  · refine (comp_eqToHom_heq _ (congrArg FT.of (List.append_assoc v d e))).trans ?_
    refine .trans ?_ (heq_put ..).symm
    rw [putLeft_nil]

/-- Strands that pass in front of nothing. -/
theorem front_nil (d : List Bool) (h : d ++ [] = [] ++ d) :
    front d [] = eqToHom (congrArg FT.of h) := by
  have h' : front d [] = (ρ_ (FT.of d)).hom ≫ (λ_ (FT.of d)).inv :=
    braiding_tensorUnit_right (FT.of d)
  rw [h']
  exact Category.comp_id _

/-- Nothing passes in front of strands. -/
theorem nil_front (v : List Bool) (h : [] ++ v = v ++ []) :
    front [] v = eqToHom (congrArg FT.of h) := by
  have h' : front [] v = (λ_ (FT.of v)).hom ≫ (ρ_ (FT.of v)).inv :=
    braiding_tensorUnit_left (FT.of v)
  rw [h']
  exact Category.id_comp _

/-- Strands that pass in front of a tangle. -/
theorem put_front_right (g : FT.of v ⟶ FT.of v') (d : List Bool) (h₁ : s = a' ++ v ++ b)
    (h₂ : t = a' ++ v' ++ b) (h₃ : t = a ++ (d ++ v') ++ b) (h₄ : r = a ++ (v' ++ d) ++ b)
    (ha : a' = a ++ d) :
    put g a' b h₁ h₂ ≫ put (front d v') a b h₃ h₄ =
      put (front d v) a b (by simp [h₁, ha]) rfl ≫ put g a (d ++ b) (by simp) (by simp [h₄]) := by
  subst ha
  subst h₃
  have h := congrArg (fun f => put f a b (s := s) (by simp [h₁]) h₄)
    (front_right g d (by simp) (by simp) (by simp) (by simp))
  simp only [put_comp', put_put, List.append_nil] at h
  exact h

/-- A tangle that passes in front of strands. -/
theorem put_front_left (g : FT.of d ⟶ FT.of d') (v : List Bool) (h₁ : s = a ++ d ++ b')
    (h₂ : t = a ++ d' ++ b') (h₃ : t = a ++ (d' ++ v) ++ b) (h₄ : r = a ++ (v ++ d') ++ b)
    (hb : b' = v ++ b) :
    put g a b' h₁ h₂ ≫ put (front d' v) a b h₃ h₄ =
      put (front d v) a b (by simp [h₁, hb]) rfl ≫ put g (a ++ v) b (by simp) (by simp [h₄]) := by
  subst hb
  subst h₃
  have h := congrArg (fun f => put f a b (s := s) (by simp [h₁]) h₄)
    (front_left g v (by simp) (by simp) (by simp) (by simp))
  simp only [put_comp', put_put, List.append_nil] at h
  exact h

/-- Strands that pass in front of two words, between strands. -/
theorem put_front_append (d v w : List Bool) (a b : List Bool) (hu : u = v ++ w)
    (hs : s = a ++ (d ++ u) ++ b) (ht : t = a ++ (u ++ d) ++ b) :
    put (front d u) a b hs ht = put (front d v) a (w ++ b) (by simp [hs, hu]) rfl ≫
      put (front d w) (a ++ v) b (by simp) (by simp [ht, hu]) := by
  subst hu
  rw [front_append d v w (by simp) (by simp), put_comp', put_put, put_put]
  simp only [List.append_nil]
  exact put_mid ..

/-- Two words that pass in front of strands, between strands. -/
theorem put_append_front (d e v : List Bool) (a b : List Bool) (hu : u = d ++ e)
    (hs : s = a ++ (u ++ v) ++ b) (ht : t = a ++ (v ++ u) ++ b) :
    put (front u v) a b hs ht = put (front e v) (a ++ d) b (by simp [hs, hu]) rfl ≫
      put (front d v) a (e ++ b) (by simp) (by simp [ht, hu]) := by
  subst hu
  rw [append_front d e v (by simp) (by simp), put_comp', put_put, put_put]
  simp only [List.append_nil]
  exact put_mid ..

/-- To the right and back, between strands. -/
theorem put_front_back (d v : List Bool) (hs : s = a ++ (d ++ v) ++ b)
    (ht : t = a ++ (v ++ d) ++ b) (hr : r = a ++ (d ++ v) ++ b) :
    put (front d v) a b hs ht ≫ put (back d v) a b ht hr =
      eqToHom (congrArg FT.of (hs.trans hr.symm)) := by
  rw [put_comp, front_back]
  exact put_id a b hs hr

/-- To the left and back, between strands. -/
theorem put_back_front (d v : List Bool) (hs : s = a ++ (v ++ d) ++ b)
    (ht : t = a ++ (d ++ v) ++ b) (hr : r = a ++ (v ++ d) ++ b) :
    put (back d v) a b hs ht ≫ put (front d v) a b ht hr =
      eqToHom (congrArg FT.of (hs.trans hr.symm)) := by
  rw [put_comp, back_front]
  exact put_id a b hs hr

end FurtherTheorems.SLnInjective
