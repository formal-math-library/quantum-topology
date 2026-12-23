/-
Strands and nested arcs; a vertex absorbs crossings of its strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRun

/-!
# Strands that pass arcs, and crossings at nested arcs

A strand between the ends of an arc passes it on either side, and a crossing of two strands slides
through nested arcs.  So a vertex absorbs a crossing of two neighbouring strands which it takes.

## Main results

* `FurtherTheorems.SLnInjective.put_front_cap`, `FurtherTheorems.SLnInjective.put_cap_front`: strands
  between the ends of an arc pass it on either side.
* `FurtherTheorems.SLnInjective.put_front_caps`: a crossing slides through two nested arcs.
* `FurtherTheorems.SLnInjective.WebFunctor.crossing_left_absorb`,
  `FurtherTheorems.SLnInjective.WebFunctor.crossing_right_absorb`: a vertex absorbs a crossing.
-/

open CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' b b' c c' d d' m r s t u v : List Bool}

/-- A tangle between strands, to an equal word. -/
theorem put_comp_eqToHom (f : FT.of c ⟶ FT.of d) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b)
    (h : FT.of t = FT.of r) : put f a b hs ht ≫ eqToHom h = put f a b hs (h.symm.trans ht) := by
  obtain rfl : t = r := h
  exact Category.comp_id _

/-- A tangle between strands, from an equal word. -/
theorem eqToHom_put (h : FT.of r = FT.of s) (f : FT.of c ⟶ FT.of d) (hs : s = a ++ c ++ b)
    (ht : t = a ++ d ++ b) : eqToHom h ≫ put f a b hs ht = put f a b (h.trans hs) ht := by
  obtain rfl : r = s := h
  exact Category.id_comp _

/-- The strands beside a tangle may be written in any way. -/
theorem put_congr (f : FT.of c ⟶ FT.of d) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b)
    (ha : a = a') (hb : b = b') : put f a b hs ht = put f a' b' (by rw [hs, ha, hb])
      (by rw [ht, ha, hb]) := by
  subst ha hb
  rfl

/-- Equal words between strands. -/
theorem put_eqToHom (h : FT.of c = FT.of d) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) :
    put (eqToHom h) a b hs ht =
      eqToHom (congrArg FT.of (hs.trans (by rw [ht, show c = d from h]))) := by
  obtain rfl : c = d := h
  exact put_id a b hs ht

/-- Strands behind an arc: the arc passes in front of them with its left or with its right part. -/
theorem put_front_cap (k : FT.of (c ++ d) ⟶ FT.of []) (v : List Bool)
    (h₁ : s = a ++ (c ++ v) ++ b') (h₂ : m = a ++ (v ++ c) ++ b') (h₃ : m = a' ++ (c ++ d) ++ b)
    (h₄ : t = a' ++ [] ++ b) (ha : a' = a ++ v) (hb : b' = d ++ b) :
    put (front c v) a b' h₁ h₂ ≫ put k a' b h₃ h₄ =
      put (back d v) (a ++ c) b (by simp [h₁, hb]) rfl ≫
        put k a (v ++ b) (by simp) (by simp [h₄, ha]) := by
  subst ha hb
  obtain rfl : s = a ++ c ++ (v ++ d) ++ b := by simp [h₁]
  obtain rfl : m = a ++ (v ++ (c ++ d)) ++ b := by simp [h₂]
  have e₁ := put_back_front (a := a ++ c) (b := b) d v rfl rfl rfl
  have e₂ := put_append_front c d v a b (u := c ++ d) (s := a ++ c ++ (d ++ v) ++ b) rfl (by simp)
    rfl
  have e₃ := put_front_left k v (s := a ++ c ++ (d ++ v) ++ b) (a := a) (b := b) (by simp) rfl
    (by simp) (r := t) (by simp [h₄]) rfl
  rw [nil_front v (by simp), put_eqToHom, put_comp_eqToHom, e₂, Category.assoc] at e₃
  rw [e₃, ← Category.assoc, e₁]
  exact (Category.id_comp _).symm

/-- Strands in front of an arc: they pass its right or its left part. -/
theorem put_cap_front (k : FT.of (c ++ d) ⟶ FT.of []) (v : List Bool)
    (h₁ : s = a' ++ (v ++ d) ++ b) (h₂ : m = a' ++ (d ++ v) ++ b) (h₃ : m = a ++ (c ++ d) ++ b')
    (h₄ : t = a ++ [] ++ b') (ha : a' = a ++ c) (hb : b' = v ++ b) :
    put (front v d) a' b h₁ h₂ ≫ put k a b' h₃ h₄ =
      put (back v c) a (d ++ b) (by simp [h₁, ha]) rfl ≫
        put k (a ++ v) b (by simp) (by simp [h₄, hb]) := by
  subst ha hb
  obtain rfl : s = a ++ (c ++ v) ++ (d ++ b) := by simp [h₁]
  obtain rfl : m = a ++ (c ++ d ++ v) ++ b := by simp [h₂]
  have e₁ := put_back_front (a := a) (b := d ++ b) v c rfl rfl rfl
  have e₂ := put_front_append v c d a b (u := c ++ d) (s := a ++ (v ++ c) ++ (d ++ b)) rfl (by simp)
    rfl
  have e₃ := put_front_right k v (s := a ++ (v ++ c) ++ (d ++ b)) (a := a) (b := b) (by simp) rfl
    (by simp) (r := t) (by simp [h₄]) rfl
  rw [front_nil v (by simp), put_eqToHom, put_comp_eqToHom, e₂, Category.assoc] at e₃
  rw [e₃, ← Category.assoc, e₁]
  exact (Category.id_comp _).symm

/-- **A crossing slides through two nested arcs.** -/
theorem put_front_caps (k : FT.of (c ++ d) ⟶ FT.of []) (l : FT.of (c' ++ d') ⟶ FT.of [])
    {x y a₂ b₁ b₂ : List Bool} (h₁ : s = a ++ (c ++ c') ++ b₁) (h₂ : x = a ++ (c' ++ c) ++ b₁)
    (h₃ : x = a₂ ++ (c ++ d) ++ b₂) (h₄ : y = a₂ ++ [] ++ b₂) (h₅ : y = a ++ (c' ++ d') ++ b)
    (h₆ : t = a ++ [] ++ b) (ha : a₂ = a ++ c') (hb : b₁ = d ++ b₂) (hb' : b₂ = d' ++ b) :
    put (front c c') a b₁ h₁ h₂ ≫ put k a₂ b₂ h₃ h₄ ≫ put l a b h₅ h₆ =
      put (front d d') (a ++ c ++ c') b (by simp [h₁, hb, hb']) rfl ≫
        put l (a ++ c) (d ++ b) (by simp) rfl ≫ put k a b (by simp) h₆ := by
  have e₁ := put_front_cap k c' h₁ h₂ h₃ h₄ ha hb
  have e₂ := put_cap_front l d (a := a ++ c) (b' := d ++ b) (s := s) (a' := a ++ c ++ c') (b := b)
    (by simp [h₁, hb, hb']) rfl (by simp) rfl rfl rfl
  rw [← Category.assoc, e₁, ← Category.assoc (put (front d d') _ _ _ _), e₂, Category.assoc,
    Category.assoc]
  subst hb'
  have e₃ := put_swap k l (a := a) (b := c' ++ (d' ++ b)) (a' := a) (b' := b)
    (s := a ++ c ++ (d ++ c') ++ (d' ++ b))
    (t := y) (r := t) [] (by simp) (by simp [h₄, ha]) h₅ h₆ (by simp) (by simp)
  refine congrArg (put (back d c') _ _ _ _ ≫ ·) (e₃.trans ?_)
  rw [put_congr l _ _ (show _ = a ++ c ++ d by simp) rfl,
    put_congr k (a' := a) (b' := b) _ _ rfl (by simp)]
  exact put_mid ..

/-- A crossing of the last two strands slides through three nested arcs. -/
theorem put_front_threeCaps_right (x : Bool) :
    put (front [x] [x]) [x] [!x, !x, !x] (rfl : [x, x, x, !x, !x, !x] = _) rfl ≫ threeCaps x =
      put (front [!x] [!x]) [x, x, x] [!x] (rfl : [x, x, x, !x, !x, !x] = _) rfl ≫
        threeCaps x := by
  have e := put_front_caps (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])
    (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) (c := [x]) (c' := [x]) (d := [!x]) (d' := [!x])
    (s := [x, x, x, !x, !x, !x]) (a := [x]) (b := [!x]) (t := [x, !x]) (x := [x, x, x, !x, !x, !x])
    (y := [x, x, !x, !x]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact (reassoc_of% e) (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])

/-- A crossing of the first two strands slides through three nested arcs. -/
theorem put_front_threeCaps_left (x : Bool) :
    put (front [x] [x]) [] [x, !x, !x, !x] (rfl : [x, x, x, !x, !x, !x] = _) rfl ≫ threeCaps x =
      put (front [!x] [!x]) [x, x, x, !x] [] (rfl : [x, x, x, !x, !x, !x] = _) rfl ≫
        threeCaps x := by
  have e₁ := put_swap (front [x] [x]) (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) (a := [])
    (b := [x, !x, !x, !x]) (a' := [x, x]) (b' := [!x, !x]) (s := [x, x, x, !x, !x, !x])
    (t := [x, x, x, !x, !x, !x]) (r := [x, x, !x, !x]) [] rfl rfl rfl rfl rfl rfl
  have e₂ := put_swap (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) (front [!x] [!x]) (a := [x, x])
    (b := [!x, !x]) (a' := [x, x]) (b' := []) (s := [x, x, x, !x, !x, !x])
    (t := [x, x, !x, !x]) (r := [x, x, !x, !x]) [] rfl rfl rfl rfl rfl rfl
  have e := put_front_caps (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])
    (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) (c := [x]) (c' := [x]) (d := [!x]) (d' := [!x])
    (s := [x, x, !x, !x]) (a := []) (b := []) (t := []) (x := [x, x, !x, !x])
    (y := [x, !x]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h := put_nil_nil (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) rfl rfl
  refine ((reassoc_of% e₁) _).trans (.trans ?_ ((reassoc_of% e₂) _))
  refine congrArg (put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) [x, x] [!x, !x] rfl rfl ≫ ·) ?_
  exact (congrArg (fun f => _ ≫ _ ≫ f) h).symm.trans (e.trans (congrArg (fun f => _ ≫ _ ≫ f) h))

/-- Equal composites with a tangle, between strands. -/
theorem put_comp_congr {f : FT.of c ⟶ FT.of d} {f' : FT.of c' ⟶ FT.of d'} {g : FT.of u ⟶ FT.of v}
    {e : List Bool} {a₁ b₁ a₁' b₁' a₂ b₂ : List Bool} (hw : u = a₁ ++ d ++ b₁)
    (hw' : u = a₁' ++ d' ++ b₁') (he : e = a₁ ++ c ++ b₁) (he' : e = a₁' ++ c' ++ b₁')
    (h : put f a₁ b₁ he hw ≫ g = put f' a₁' b₁' he' hw' ≫ g)
    (ha : a₂ = a ++ a₁) (hb : b₂ = b₁ ++ b) (hs : s = a₂ ++ c ++ b₂) (ht : t = a₂ ++ d ++ b₂)
    (ht' : t = a ++ u ++ b) (hr : r = a ++ v ++ b) {a₂' b₂' : List Bool} (ha' : a₂' = a ++ a₁')
    (hb' : b₂' = b₁' ++ b) (hs' : s = a₂' ++ c' ++ b₂') (ht'' : t = a₂' ++ d' ++ b₂') :
    put f a₂ b₂ hs ht ≫ put g a b ht' hr = put f' a₂' b₂' hs' ht'' ≫ put g a b ht' hr := by
  subst ha hb ha' hb'
  have h₁ := congrArg (fun f => put f a b (s := s) (t := r) (by simp [hs, he]) hr) h
  simp only [put_comp', put_put] at h₁
  refine (put_mid ..).trans (h₁.trans (put_mid ..))

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A vertex takes the last three strands after a crossing of the first two of them. -/
theorem crossing_left_absorb (x : Bool) (h : s = t ++ [x, x, x]) (h' : s = t ++ [x, x] ++ [x]) :
    F.map (put (front [x] [x]) t [x] h' h') ≫ F.absorb x h =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • F.absorb x h := by
  have e := put_comp_congr _ _ _ _ (put_front_threeCaps_left x) (a := t) (b := [])
    (a₂ := [] ++ t) (b₂ := [x] ++ [!x, !x, !x]) (s := s ++ [!x, !x, !x])
    (t := s ++ [!x, !x, !x]) (r := t) (by simp) rfl (by simp [h]) (by simp [h]) (by simp [h])
    (by simp) (a₂' := s ++ [!x]) (b₂' := []) (by simp [h]) rfl (by simp) (by simp)
  rw [absorb, ← Category.assoc, F.create_natural (!x) rfl rfl, Category.assoc, ← F.map_comp,
    put_put, e, F.map_comp, ← Category.assoc, F.create_crossing_right, Linear.smul_comp]

/-- A vertex takes the last three strands after a crossing of the last two of them. -/
theorem crossing_right_absorb (x : Bool) (h : s = t ++ [x, x, x])
    (h' : s = t ++ [x] ++ [x, x] ++ []) :
    F.map (put (front [x] [x]) (t ++ [x]) [] h' h') ≫ F.absorb x h =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • F.absorb x h := by
  have e := put_comp_congr _ _ _ _ (put_front_threeCaps_right x) (a := t) (b := [])
    (a₂ := [] ++ (t ++ [x])) (b₂ := [] ++ [!x, !x, !x]) (s := s ++ [!x, !x, !x])
    (t := s ++ [!x, !x, !x]) (r := t) (by simp) rfl (by simp [h]) (by simp [h]) (by simp [h])
    (by simp) (a₂' := s) (b₂' := [!x]) (by simp [h]) rfl (by simp) (by simp)
  rw [absorb, ← Category.assoc, F.create_natural (!x) rfl rfl, Category.assoc, ← F.map_comp,
    put_put, e, F.map_comp, ← Category.assoc, F.create_crossing_left, Linear.smul_comp]

/-- A tangle beside the last three strands, which a vertex takes. -/
theorem absorb_natural (x : Bool) (g : FT.of t ⟶ FT.of r) (h : s = t ++ [x, x, x])
    (h' : u = r ++ [x, x, x]) :
    F.map (put g [] [x, x, x] h h') ≫ F.absorb x h' = F.absorb x h ≫ F.map g := by
  have e := put_swap g (threeCaps x) (a := []) (b := [x, x, x] ++ [!x, !x, !x]) (a' := r) (b' := [])
    (s := s ++ [!x, !x, !x]) (t := u ++ [!x, !x, !x]) (r := r) [] (by simp [h]) (by simp [h'])
    (by simp [h']) (by simp) rfl (by simp)
  rw [absorb, absorb, ← Category.assoc, F.create_natural (!x) rfl rfl, Category.assoc,
    Category.assoc, ← F.map_comp, ← F.map_comp, put_put]
  refine congrArg (fun f => F.create (!x) rfl ≫ F.map f) (e.trans ?_)
  rw [put_congr (threeCaps x) (a' := t) (b' := []) _ _ (by simp) rfl]
  exact (put_mid (m := t) _ _ _ _ _ _ (by simp) (by simp)).trans
    (congrArg (put (threeCaps x) t [] _ _ ≫ ·) (put_nil_nil g (by simp) (by simp)))

/-- A vertex takes three neighbouring strands after a crossing of the first two of them. -/
theorem crossing_left_vert (x : Bool) (hs : s = a ++ [x, x, x] ++ b) (ht : t = a ++ b)
    (h : s = a ++ [x, x] ++ ([x] ++ b)) :
    F.map (put (front [x] [x]) a ([x] ++ b) h h) ≫ F.vert x a b hs ht =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • F.vert x a b hs ht := by
  subst ht
  have e := put_front_left (put (front [x] [x]) [] [x] (rfl : [x, x, x] = _) (rfl : [x, x, x] = _))
    b (a := a) (b' := b) (b := []) hs hs (by simp [hs])
    (rfl : a ++ (b ++ [x, x, x]) ++ [] = _) (by simp)
  rw [put_put, put_put, put_congr _ (b' := [x] ++ b) _ _ (show _ = a by simp) rfl,
    put_congr _ (b' := [x]) (b := [x] ++ []) _ _ (show _ = a ++ b by simp) rfl] at e
  rw [vert, ← Category.assoc, ← F.map_comp, e, F.map_comp, Category.assoc]
  exact (congrArg (F.map _ ≫ ·) (F.crossing_left_absorb x (s := a ++ (b ++ [x, x, x]) ++ [])
    (t := a ++ b) (by simp) (by simp))).trans (Linear.comp_smul ..)

/-- A vertex takes three neighbouring strands after a crossing of the last two of them. -/
theorem crossing_right_vert (x : Bool) (hs : s = a ++ [x, x, x] ++ b) (ht : t = a ++ b)
    (h : s = a ++ [x] ++ [x, x] ++ b) :
    F.map (put (front [x] [x]) (a ++ [x]) b h h) ≫ F.vert x a b hs ht =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • F.vert x a b hs ht := by
  subst ht
  have e := put_front_left (put (front [x] [x]) [x] [] (rfl : [x, x, x] = _) (rfl : [x, x, x] = _))
    b (a := a) (b' := b) (b := []) hs hs (by simp [hs])
    (rfl : a ++ (b ++ [x, x, x]) ++ [] = _) (by simp)
  rw [put_put, put_put, put_congr _ (b' := b) (b := [] ++ b) (a' := a ++ [x]) _ _ rfl rfl] at e
  rw [vert, ← Category.assoc, ← F.map_comp, e, F.map_comp, Category.assoc]
  exact (congrArg (F.map _ ≫ ·) (F.crossing_right_absorb x (s := a ++ (b ++ [x, x, x]) ++ [])
    (t := a ++ b) (by simp) (by simp))).trans (Linear.comp_smul ..)

end WebFunctor

end FurtherTheorems.SLnInjective
