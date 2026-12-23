/-
Layers of a web at distant places commute.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves

/-!
# Layers at distant places

The morphisms of two layers of a web, whose arcs or vertices take different strands, commute.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.absorb_absorb`: two vertices take the last strands in either
  order.
* `FurtherTheorems.SLnInjective.WebFunctor.lay_exchange`: layers at distant places commute.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' a₁ b b' b₁ c c' d d' e m r r' s s' t u v w : List Bool}

/-- The words between three framed tangles may be written in any way. -/
theorem put_mid_mid (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d') (k : FT.of u ⟶ FT.of v)
    (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) (ht' : t = a' ++ c' ++ b')
    (hr : r = a' ++ d' ++ b') (hr' : r = a₁ ++ u ++ b₁) (he : e = a₁ ++ v ++ b₁)
    (hm : m = a ++ d ++ b) (hm' : m = a' ++ c' ++ b') (hw : w = a' ++ d' ++ b')
    (hw' : w = a₁ ++ u ++ b₁) :
    put f a b hs ht ≫ put g a' b' ht' hr ≫ put k a₁ b₁ hr' he =
      put f a b hs hm ≫ put g a' b' hm' hw ≫ put k a₁ b₁ hw' he := by
  obtain rfl : t = m := ht.trans hm.symm
  obtain rfl : r = w := hr.trans hw.symm
  rfl

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A vertex that takes the last strands of a tangle, created first. -/
theorem map_comp_absorb (x : Bool) (g : FT.of s ⟶ FT.of t) (h : t = r ++ [x, x, x]) :
    F.map g ≫ F.absorb x h = F.create (!x) (rfl : s ++ [!x, !x, !x] = _) ≫
      F.map (put g [] [!x, !x, !x] rfl rfl ≫ put (threeCaps x) r [] (by simp [h]) (by simp)) := by
  rw [absorb, ← Category.assoc, F.create_natural (!x) rfl rfl, Category.assoc, F.map_comp]

/-- Two vertices take the last strands, in either order. -/
theorem absorb_absorb (x y : Bool) (hs : s = s' ++ [y, y, y]) (hs' : s' = t ++ [x, x, x])
    (hr : r = r' ++ [x, x, x]) (hr' : r' = t ++ [y, y, y]) :
    F.map (put (front [x, x, x] [y, y, y]) t [] (by simp [hs, hs']) (by simp [hr, hr'])) ≫
        F.absorb x hr ≫ F.absorb y hr' = F.absorb y hs ≫ F.absorb x hs' := by
  subst hs' hr' hs
  rw [← Category.assoc, map_comp_absorb, Category.assoc, map_comp_absorb]
  conv_rhs => rw [absorb, Category.assoc, map_comp_absorb]
  have h := F.create_create (!x) (!y) (s := t ++ [x, x, x] ++ [y, y, y]) rfl rfl rfl rfl
  rw [← Category.assoc (F.create (!y) _), ← h, Category.assoc, Category.assoc, ← F.map_comp]
  refine congrArg (fun f => F.create (!x) rfl ≫ F.create (!y) rfl ≫ F.map f) ?_
  simp only [put_comp', put_put, Category.assoc]
  exact (put_front_caps (a := t) (b := []) (threeCaps x) (threeCaps y) _ _ _ _ _ _ rfl rfl
    rfl).trans (put_mid_mid ..)

/-- A tangle and a vertex to its right commute. -/
theorem map_comp_vert (f : FT.of c ⟶ FT.of d) (x : Bool) (m : List Bool) {hs : s = a ++ c ++ b}
    {hr : r = a ++ d ++ b} {hr' : r = a' ++ [x, x, x] ++ v} {ht : t = a' ++ v}
    {hs' : s = a₁ ++ [x, x, x] ++ v} {he : e = a₁ ++ v} {he' : e = a ++ c ++ b'}
    {ht' : t = a ++ d ++ b'} (hb : b = m ++ [x, x, x] ++ v) (ha' : a' = a ++ d ++ m)
    (ha₁ : a₁ = a ++ c ++ m) (hb' : b' = m ++ v) :
    F.map (put f a b hs hr) ≫ F.vert x a' v hr' ht =
      F.vert x a₁ v hs' he ≫ F.map (put f a b' he' ht') := by
  rw [vert, vert, ← Category.assoc, ← F.map_comp, Category.assoc, ← absorb_natural F x _
    (s := a₁ ++ (v ++ [x, x, x]) ++ []) (u := a' ++ (v ++ [x, x, x]) ++ []) (by simp [he])
    (by simp [ht]), ← Category.assoc, ← F.map_comp]
  refine congrArg (fun f => F.map f ≫ _) ?_
  rw [put_put]
  exact put_comm f (front [x, x, x] v) m (by simp [hb]) ha' ha₁ (by simp [hb'])

/-- A vertex and a tangle to its right commute. -/
theorem vert_comp_map (x : Bool) (f : FT.of c ⟶ FT.of d) (m : List Bool)
    {hs : s = a ++ [x, x, x] ++ b} {hr : r = a ++ b} {hr' : r = a' ++ c ++ v}
    {ht : t = a' ++ d ++ v} {hs' : s = a₁ ++ c ++ v} {he : e = a₁ ++ d ++ v}
    {he' : e = a ++ [x, x, x] ++ b'} {ht' : t = a ++ b'} (hb : b = m ++ c ++ v) (ha' : a' = a ++ m)
    (ha₁ : a₁ = a ++ [x, x, x] ++ m) (hb' : b' = m ++ d ++ v) :
    F.vert x a b hs hr ≫ F.map (put f a' v hr' ht) =
      F.map (put f a₁ v hs' he) ≫ F.vert x a b' he' ht' := by
  rw [vert, vert, Category.assoc, ← absorb_natural F x _
    (s := a ++ (b ++ [x, x, x]) ++ []) (u := a ++ (b' ++ [x, x, x]) ++ []) (by simp [hr])
    (by simp [ht']), ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]
  refine congrArg (fun f => F.map f ≫ _) ?_
  subst ha' ha₁
  have h : put f (a ++ [x, x, x] ++ m) v hs' he =
      put (put f m v hb hb') (a ++ [x, x, x]) [] (by simp [hs]) (by simp [he']) := by
    rw [put_put]
    exact eq_of_heq (heq_put_put _ _ _ _ _ rfl (by simp))
  rw [put_put, h, put_slide_right (put f m v hb hb') [x, x, x] (b' := [x, x, x]) (m := _)
    (h₅ := by simp [hs]) (h₆ := rfl) (h₇ := by simp) (h₈ := by simp) rfl rfl, put_put]
  rfl

/-- Two vertices take strands at different places. -/
theorem vert_comp_vert (x y : Bool) (m : List Bool) {hs : s = a ++ [x, x, x] ++ b}
    {hr : r = a ++ b} {hr' : r = a' ++ [y, y, y] ++ v} {ht : t = a' ++ v}
    {hs' : s = a₁ ++ [y, y, y] ++ v} {he : e = a₁ ++ v} {he' : e = a ++ [x, x, x] ++ b'}
    {ht' : t = a ++ b'} (hb : b = m ++ [y, y, y] ++ v) (ha' : a' = a ++ m)
    (ha₁ : a₁ = a ++ [x, x, x] ++ m) (hb' : b' = m ++ v) :
    F.vert x a b hs hr ≫ F.vert y a' v hr' ht = F.vert y a₁ v hs' he ≫ F.vert x a b' he' ht' := by
  subst ha' ha₁ hb hb'
  simp only [vert, Category.assoc]
  rw [← Category.assoc (F.absorb x _), ← absorb_natural F x _
    (u := a ++ m ++ (v ++ [y, y, y]) ++ [] ++ [x, x, x]) (by simp [hr]) rfl]
  conv_rhs => rw [← Category.assoc (F.absorb y _), ← absorb_natural F y _
    (u := a ++ (m ++ v ++ [x, x, x]) ++ [] ++ [y, y, y]) (by simp [he]) rfl]
  simp only [Category.assoc]
  rw [← absorb_absorb F x y (r := a ++ m ++ (v ++ [y, y, y]) ++ [] ++ [x, x, x])
    (r' := a ++ m ++ (v ++ [y, y, y]) ++ []) rfl (by simp [ht']) rfl (by simp [ht])]
  simp only [← Category.assoc, ← F.map_comp]
  refine congrArg (fun f => (F.map f ≫ _) ≫ _) ?_
  have h := put_slide_right (a := a) (a' := a ++ [x, x, x]) (b := []) (b' := [x, x, x]) (s := s)
    (t := a ++ [x, x, x] ++ m ++ (v ++ [y, y, y]) ++ [])
    (r := a ++ m ++ (v ++ [y, y, y]) ++ [] ++ [x, x, x])
    (m := a ++ (m ++ [y, y, y] ++ v ++ [x, x, x]) ++ [])
    (put (front [y, y, y] v) m [] (by simp) rfl : FT.of (m ++ [y, y, y] ++ v) ⟶ FT.of _) [x, x, x]
    (h₁ := by simp [hs]) (h₂ := by simp) (h₃ := by simp) (h₄ := by simp) (h₅ := by simp [hs])
    (h₆ := by simp) (h₇ := by simp) (h₈ := by simp) rfl rfl
  have h' := put_front_right_append (a := a) (b := []) (b' := [y, y, y]) [x, x, x] (m ++ v)
    [y, y, y] (s := a ++ [x, x, x] ++ m ++ (v ++ [y, y, y]) ++ [])
    (t := a ++ m ++ (v ++ [y, y, y]) ++ [] ++ [x, x, x])
    (m := a ++ (m ++ v ++ [x, x, x]) ++ [] ++ [y, y, y]) (u := m ++ (v ++ [y, y, y]) ++ [])
    (a' := t) (hs := by simp) (ht := by simp) (hs' := by simp) (hm := by simp)
    (hm' := by simp [ht]) (ht' := by simp [ht]) (by simp) (by simp) (by simp [ht])
  rw [put_put, put_put] at h
  simp only [put_put, Category.assoc]
  exact h.symm.trans (congrArg _ h')

/-- **Layers at distant places commute.** -/
theorem lay_exchange (j k : Kind) (u m v : List Bool) {s r t e : List Bool}
    (hs : s = u ++ j.cod ++ (m ++ k.cod ++ v)) (hs' : s = u ++ j.cod ++ m ++ k.cod ++ v)
    (hr : r = u ++ j.dom ++ (m ++ k.cod ++ v)) (hr' : r = u ++ j.dom ++ m ++ k.cod ++ v)
    (he : e = u ++ j.cod ++ m ++ k.dom ++ v) (he' : e = u ++ j.cod ++ (m ++ k.dom ++ v))
    (ht : t = u ++ j.dom ++ m ++ k.dom ++ v) (ht' : t = u ++ j.dom ++ (m ++ k.dom ++ v)) :
    F.lay j u (m ++ k.cod ++ v) hs hr ≫ F.lay k (u ++ j.dom ++ m) v hr' ht =
      F.lay k (u ++ j.cod ++ m) v hs' he ≫ F.lay j u (m ++ k.dom ++ v) he' ht' := by
  have arcs : ∀ {c d c' d' : List Bool} (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d')
      (hs : s = u ++ c ++ (m ++ c' ++ v)) (hs' : s = u ++ c ++ m ++ c' ++ v)
      (hr : r = u ++ d ++ (m ++ c' ++ v)) (hr' : r = u ++ d ++ m ++ c' ++ v)
      (he : e = u ++ c ++ m ++ d' ++ v) (he' : e = u ++ c ++ (m ++ d' ++ v))
      (ht : t = u ++ d ++ m ++ d' ++ v) (ht' : t = u ++ d ++ (m ++ d' ++ v)),
      F.map (put f u (m ++ c' ++ v) hs hr) ≫ F.map (put g (u ++ d ++ m) v hr' ht) =
        F.map (put g (u ++ c ++ m) v hs' he) ≫ F.map (put f u (m ++ d' ++ v) he' ht') := by
    intros
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg _ (put_comm _ _ m rfl rfl rfl rfl)
  have nil_dom : ∀ {s a b : List Bool} {x : Bool}, s = a ++ (Kind.vert x).dom ++ b → s = a ++ b :=
    fun h => by simpa [Kind.dom] using h
  cases j with
  | cup x =>
    cases k with
    | cup y => exact arcs _ _ hs hs' hr hr' he he' ht ht'
    | cap y => exact arcs _ _ hs hs' hr hr' he he' ht ht'
    | vert y =>
      exact F.map_comp_vert _ y m (hr' := hr') (ht := nil_dom ht) (hs' := hs') (he := nil_dom he)
        rfl rfl rfl (by simp [Kind.dom])
  | cap x =>
    cases k with
    | cup y => exact arcs _ _ hs hs' hr hr' he he' ht ht'
    | cap y => exact arcs _ _ hs hs' hr hr' he he' ht ht'
    | vert y =>
      exact F.map_comp_vert _ y m (hr' := hr') (ht := nil_dom ht) (hs' := hs') (he := nil_dom he)
        rfl rfl rfl (by simp [Kind.dom])
  | vert x =>
    cases k with
    | cup y =>
      exact F.vert_comp_map x _ m (hs := hs) (hr := nil_dom hr) (he' := he') (ht' := nil_dom ht')
        rfl (by simp [Kind.dom]) rfl rfl
    | cap y =>
      exact F.vert_comp_map x _ m (hs := hs) (hr := nil_dom hr) (he' := he') (ht' := nil_dom ht')
        rfl (by simp [Kind.dom]) rfl rfl
    | vert y =>
      exact F.vert_comp_vert x y m (hs := hs) (hr := nil_dom hr) (hr' := hr') (ht := nil_dom ht)
        (hs' := hs') (he := nil_dom he) (he' := he') (ht' := nil_dom ht') rfl (by simp [Kind.dom])
          rfl (by simp [Kind.dom])

end WebFunctor

end FurtherTheorems.SLnInjective
