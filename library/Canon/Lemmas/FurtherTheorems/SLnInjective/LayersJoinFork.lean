/-
The value of a join followed by a fork in a linear category with tangles and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersIso
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSnake

/-!
# A join followed by a fork

In a linear category with framed tangles and vertices, two vertices that are joined by three strands
are a sum of braids. Closing one of the strands gives the value of a join followed by a fork.

## Main results

* `FurtherTheorems.SLnInjective.put_threeCups_turned`: three nested bent strands are straightened.
* `FurtherTheorems.SLnInjective.put_slide_cup`: a cup slides along strands.
* `FurtherTheorems.SLnInjective.WebFunctor.vert_threeCups_vert`: two vertices joined by three strands.
* `FurtherTheorems.SLnInjective.WebFunctor.joinFork_run`: the value of a join followed by a fork.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' b b' m r s t : List Bool}

/-- Three nested cups between strands. -/
theorem put_threeCups_eq (x : Bool) {s₁ s₂ : List Bool} {hs : s = a ++ [] ++ b}
    {ht : t = a ++ ([x, x, x] ++ [!x, !x, !x]) ++ b} {h₁ : s₁ = a ++ [x, !x] ++ b}
    {h₁' : s₁ = a ++ [x] ++ [] ++ ([!x] ++ b)} {h₂ : s₂ = a ++ [x] ++ [x, !x] ++ ([!x] ++ b)}
    {h₂' : s₂ = a ++ [x, x] ++ [] ++ ([!x, !x] ++ b)}
    {h₃ : t = a ++ [x, x] ++ [x, !x] ++ ([!x, !x] ++ b)} :
    put (threeCups x) a b hs ht = put (cupOf x) a b hs h₁ ≫
      put (cupOf x) (a ++ [x]) ([!x] ++ b) h₁' h₂ ≫
        put (cupOf x) (a ++ [x, x]) ([!x, !x] ++ b) h₂' h₃ := by
  have e : threeCups x = cupOf x ≫
      put (cupOf x) [x] [!x] (rfl : [x, !x] = _) (rfl : [x, x, !x, !x] = _) ≫
        put (cupOf x) [x, x] [!x, !x] (rfl : [x, x, !x, !x] = _)
          (rfl : [x, x, x, !x, !x, !x] = _) := rfl
  rw [e, put_comp', put_comp', put_put, put_put]
  exact put_mid_mid ..

/-- Three nested caps between strands. -/
theorem put_threeCaps_eq (x : Bool) {s₁ s₂ : List Bool} {hs : s = a ++ [] ++ b}
    {ht : t = a ++ ([x, x, x] ++ [!x, !x, !x]) ++ b} {h₁ : s₁ = a ++ [x, !x] ++ b}
    {h₁' : s₁ = a ++ [x] ++ [] ++ ([!x] ++ b)} {h₂ : s₂ = a ++ [x] ++ [x, !x] ++ ([!x] ++ b)}
    {h₂' : s₂ = a ++ [x, x] ++ [] ++ ([!x, !x] ++ b)}
    {h₃ : t = a ++ [x, x] ++ [x, !x] ++ ([!x, !x] ++ b)} :
    put (threeCaps x) a b ht hs = put (capOf x) (a ++ [x, x]) ([!x, !x] ++ b) h₃ h₂' ≫
      put (capOf x) (a ++ [x]) ([!x] ++ b) h₂ h₁' ≫ put (capOf x) a b h₁ hs := by
  have e : threeCaps x = put (capOf x) [x, x] [!x, !x] (rfl : [x, x, x, !x, !x, !x] = _)
      (rfl : [x, x, !x, !x] = _) ≫
        put (capOf x) [x] [!x] (rfl : [x, x, !x, !x] = _) (rfl : [x, !x] = _) ≫ capOf x := rfl
  rw [e, put_comp', put_comp', put_put, put_put]
  exact put_mid_mid ..

/-- Three nested strands alone that are bent the other way. -/
theorem threeCups_comp_turned (x : Bool)
    (h : [x, x, x, !x, !x, !x, x, x, x] =
      [x, x, x] ++ ([!x, !x, !x] ++ [!!x, !!x, !!x]) ++ []) :
    put (threeCups (!x)) [x, x, x] [] (rfl : [x, x, x] = _) h ≫
      put (threeCaps x) [] [x, x, x] (rfl : [x, x, x, !x, !x, !x, x, x, x] = _)
        (rfl : [x, x, x] = _) = 𝟙 (FT.of [x, x, x]) := by
  have k₁ := put_comm (capOf x) (cupOf (!x)) [!x] (a := [] ++ [x, x])
    (b := [!x, x, x]) (a' := [x, x, !x]) (b' := [!!x, !!x] ++ [])
    (a₁ := [x, x, x] ++ [!x, !x]) (b₁ := [!x, !x] ++ [x, x, x]) (s := [x, x, x, !x, !x, x, x])
    (t := [x, x, !x, x, x]) (r := [x, x, !x, !x, x, x, x])
    (e := [x, x, x, !x, !x, !x, x, x, x])
    (hs := rfl) (ht := rfl) (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp)
    (he' := rfl) (hr' := rfl) (by simp) rfl rfl (by simp)
  have k₂ := put_comm (capOf x) (cupOf (!x)) [] (a := [] ++ [x, x])
    (b := [x]) (a' := [x, x]) (b' := [!!x] ++ [])
    (a₁ := [x, x, x] ++ [!x]) (b₁ := [!x, x, x]) (s := [x, x, x, !x, x])
    (t := [x, x, x]) (r := [x, x, !x, x, x])
    (e := [x, x, x, !x, !x, x, x])
    (hs := rfl) (ht := rfl) (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp)
    (he' := rfl) (hr' := rfl) (by simp) rfl rfl (by simp)
  have k₃ := put_comm (capOf x) (cupOf (!x)) [] (a := [] ++ [x])
    (b := [x, x]) (a' := [x]) (b' := [!!x, !!x] ++ [])
    (a₁ := [x, x, !x]) (b₁ := [!x] ++ [x, x, x]) (s := [x, x, !x, x, x])
    (t := [x, x, x]) (r := [x, !x, x, x, x])
    (e := [x, x, !x, !x, x, x, x])
    (hs := rfl) (ht := rfl) (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp)
    (he' := rfl) (hr' := rfl) (by simp) rfl rfl (by simp)
  have z₁ := put_cupOf_capOf' x (a := [] ++ [x, x]) (b := []) (a' := [x, x, x]) (b' := [x])
    (s := [x, x, x]) (t := [x, x, x, !x, x]) (r := [x, x, x]) (hs := rfl) (ht := by simp)
    (ht' := rfl) (hr := by simp) rfl (by simp)
  have z₂ := put_cupOf_capOf' x (a := [] ++ [x]) (b := [!!x] ++ []) (a' := [x, x]) (b' := [x, x])
    (s := [x, x, x]) (t := [x, x, !x, x, x]) (r := [x, x, x]) (hs := by simp) (ht := by simp)
    (ht' := rfl) (hr := rfl) rfl (by simp)
  have z₃ := put_cupOf_capOf' x (a := []) (b := [!!x, !!x] ++ []) (a' := [x]) (b' := [x, x, x])
    (s := [x, x, x]) (t := [x, !x, x, x, x]) (r := [x, x, x]) (hs := by simp) (ht := by simp)
    (ht' := rfl) (hr := rfl) rfl (by simp)
  rw [put_threeCups_eq (!x) (s₁ := [x, x, x, !x, x]) (s₂ := [x, x, x, !x, !x, x, x]) (h₁ := by simp)
    (h₁' := by simp) (h₂ := by simp) (h₂' := by simp) (h₃ := by simp),
    put_threeCaps_eq x (s₁ := [x, !x, x, x, x]) (s₂ := [x, x, !x, !x, x, x, x]) (h₁ := rfl)
    (h₁' := rfl) (h₂ := rfl) (h₂' := rfl) (h₃ := rfl)]
  simp only [Category.assoc]
  rw [← reassoc_of% k₁]
  rw [← reassoc_of% k₂]
  rw [reassoc_of% z₁, eqToHom_refl, Category.id_comp]
  rw [← reassoc_of% k₃]
  rw [reassoc_of% z₂, eqToHom_refl, Category.id_comp, z₃]
  rfl

/-- Three nested strands that are bent the other way are straightened. -/
theorem put_threeCups_turned (x : Bool) {hs : s = a' ++ [] ++ b}
    {ht : t = a' ++ ([!x, !x, !x] ++ [!!x, !!x, !!x]) ++ b}
    {ht' : t = a ++ ([x, x, x] ++ [!x, !x, !x]) ++ b'} {hr : r = a ++ [] ++ b'}
    (ha : a' = a ++ [x, x, x]) (hb : b' = [x, x, x] ++ b) :
    put (threeCups (!x)) a' b hs ht ≫ put (threeCaps x) a b' ht' hr =
      eqToHom (congrArg FT.of (by simp [hs, hr, ha, hb])) := by
  subst ha hb
  have h := congrArg (fun f => put f a b (s := s) (t := r) (by simp [hs]) (by simp [hr]))
    (threeCups_comp_turned x (by simp))
  rw [put_comp', put_put, put_put] at h
  refine (Eq.trans ?_ h).trans (put_id a b _ _)
  exact comp_eq_comp _ _ _ _ (by simp [ht]) (heq_put_put _ _ _ _ _ rfl (by simp))
    (heq_put_put _ _ _ _ _ (by simp) rfl)

/-- A cup slides along strands: its right end passes in front of them to the right, or its left end
passes in front of them to the left. -/
theorem put_slide_cup {d e v a₁ b₁ : List Bool} (f : FT.of [] ⟶ FT.of (d ++ e))
    {hs : s = a ++ [] ++ b₁} {ht : t = a ++ (d ++ e) ++ b₁} {ht' : t = a₁ ++ (e ++ v) ++ b}
    {hr : r = a₁ ++ (v ++ e) ++ b} {hs' : s = a' ++ [] ++ b} {hm : m = a' ++ (d ++ e) ++ b}
    {hm' : m = a ++ (v ++ d) ++ b'} {hr' : r = a ++ (d ++ v) ++ b'}
    (ha : a' = a ++ v) (hb : b' = e ++ b) (ha₁ : a₁ = a ++ d) (hb₁ : b₁ = v ++ b) :
    put f a b₁ hs ht ≫ put (front e v) a₁ b ht' hr =
      put f a' b hs' hm ≫ put (back d v) a b' hm' hr' := by
  have h := put_slide_left f v (a := a) (a' := a') (b := b) (b' := b₁) (s := s) (t := t) (r := m)
    (m := s) (h₁ := hs) (h₂ := ht) (h₃ := by simp [ht, hb₁]) (h₄ := by simp [hm, ha])
    (h₅ := by simp [hs, hb₁]) (h₆ := by simp [hs, hb₁]) (h₇ := hs') (h₈ := hm) hb₁ ha
  rw [nil_front v (by simp), put_of_eq (by simp), eqToHom_refl, Category.id_comp,
    put_front_left_append d e v (hs' := ht') (hm := hr) (hm' := hr') (ht' := hm') rfl ha₁ hb] at h
  rw [← h, Category.assoc, Category.assoc, put_front_back, eqToHom_refl, Category.comp_id]

/-- A join followed by a fork as two vertices that are joined by three strands, one of which goes
around. -/
theorem join_fork_iso (x : Bool) : Iso [x, x] (join 0 x ++ fork 0 x)
    [(0, .cup (!x)), (4, .vert (!x)), (3, .cap x), (2, .cap x), (1, .cap x), (1, .vert x),
      (0, .cap (!x))] := by
  have h₁ : Iso [x, x] (join 0 x ++ fork 0 x) (join 0 x ++ [(1, .vert x), (0, .cap (!x))]) :=
    (fork_iso x).append_left (by cases x <;> rfl)
  have h₂ : Iso [x, x] (join 0 x ++ [(1, .vert x), (0, .cap (!x))])
      (join 0 x ++ [(0, .cup (!x)), (1, .cap x)] ++ [(1, .vert x), (0, .cap (!x))]) := by
    cases x
    · exact (Iso.move (join 0 false) [(1, .vert false), (0, .cap true)] (m := [true]) rfl
        (Move.zigRight [] [] true)).symm
    · exact (Iso.move (join 0 true) [(1, .vert true), (0, .cap false)] (m := [false]) rfl
        (Move.zigRight [] [] false)).symm
  have h₃ : Iso [x, x] (join 0 x ++ [(0, .cup (!x))]) ([(0, .cup (!x))] ++ join 2 x) := by
    cases x
    · exact (Iso.exchange_list (u := []) (v := [false, false]) (a := [(0, .cup true)])
        (b := join 0 false) (u' := [true, false]) (v' := [true]) rfl rfl).symm
    · exact (Iso.exchange_list (u := []) (v := [true, true]) (a := [(0, .cup false)])
        (b := join 0 true) (u' := [false, true]) (v' := [false]) rfl rfl).symm
  have h₄ : Iso [!x, x, x, x] (join 2 x) [(4, .vert (!x)), (3, .cap x), (2, .cap x)] := by
    cases x
    · exact ((fork_iso true).shift [true, false, false] []).append_right [(2, .cap false)]
    · exact ((fork_iso false).shift [false, true, true] []).append_right [(2, .cap true)]
  exact h₁.trans (h₂.trans (((h₃.trans (h₄.append_left (by cases x <;> rfl))).append_right
    [(1, .cap x), (1, .vert x), (0, .cap (!x))])))

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A new vertex, with the direction of its strands written in any way. -/
theorem create_congr {x y : Bool} (hxy : x = y) (h : t = s ++ [x, x, x]) :
    F.create x h = F.create y (by rw [h, hxy]) := by
  subst hxy
  rfl

/-- **A vertex that takes three strands next to a new one is a sum of braids.** -/
theorem absorb_create (x : Bool) (h : s = t ++ [x, x, x]) (h₁ : s = t ++ [x, x] ++ [x])
    (h₂ : s = t ++ [x] ++ [x, x] ++ []) :
    F.absorb x h ≫ F.create x h = (-((p ^ 9 : Rˣ) : R)) •
      ((𝟙 (F.obj s) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (front [x] [x]) t [x] h₁ h₁) +
        (((p ^ 4)⁻¹ : Rˣ) : R) • (F.map (put (front [x] [x]) (t ++ [x]) [] h₂ h₂) ≫
          F.map (put (front [x] [x]) t [x] h₁ h₁))) ≫
        (𝟙 (F.obj s) +
          (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (front [x] [x]) (t ++ [x]) [] h₂ h₂))) := by
  have e := F.create_create_not (!x) (s := s) (t := s ++ [!x, !x, !x])
    (r := s ++ [!x, !x, !x] ++ [x, x, x]) rfl (by simp) (by simp) (by simp)
  rw [F.create_congr (Bool.not_not x)] at e
  have hd : F.map (put (threeCups (!x)) s [] (by simp)
        (by simp : s ++ [!x, !x, !x] ++ [x, x, x] = _)) ≫
      F.map (put (threeCaps x) ([] ++ t) ([] ++ [x, x, x]) (by simp [h]) (by simp [h])) =
        𝟙 (F.obj s) := by
    rw [← F.map_comp, put_threeCups_turned x (by simp [h]) (by simp), eqToHom_refl, F.map_id]
  have y₁ := congrArg F.map (put_comp_congr (a := [] ++ t) (b := [] ++ [x, x, x]) _ _ _ _
    (put_front_threeCaps_right x) (a₂ := t ++ [x]) (b₂ := [!x, !x, !x] ++ [x, x, x])
    (s := s ++ [!x, !x, !x] ++ [x, x, x]) (t := s ++ [!x, !x, !x] ++ [x, x, x]) (r := s)
    (a₂' := s) (b₂' := [!x, !!x, !!x, !!x]) (by simp) (by simp) (by simp [h]) (by simp [h])
    (by simp [h]) (by simp [h]) (by simp [h]) (by simp) (by simp) (by simp))
  have y₂ := congrArg F.map (put_comp_congr (a := [] ++ t) (b := [] ++ [x, x, x]) _ _ _ _
    (put_front_threeCaps_left x) (a₂ := t) (b₂ := [x] ++ [!x, !x, !x] ++ [x, x, x])
    (s := s ++ [!x, !x, !x] ++ [x, x, x]) (t := s ++ [!x, !x, !x] ++ [x, x, x]) (r := s)
    (a₂' := s ++ [!x]) (b₂' := [!!x, !!x, !!x]) (by simp) (by simp) (by simp [h]) (by simp [h])
    (by simp [h]) (by simp [h]) (by simp [h]) (by simp) (by simp) (by simp))
  have t₁ := congrArg F.map (put_comm (front [x] [x]) (threeCups (!x)) [x] (a := t) (b := [x])
    (a' := s) (b' := []) (a₁ := s) (b₁ := [x] ++ [!x, !x, !x] ++ [x, x, x]) (s := s) (t := s)
    (r := s ++ [!x, !x, !x] ++ [x, x, x]) (e := s ++ [!x, !x, !x] ++ [x, x, x]) (hs := h₁)
    (ht := h₁) (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp)
    (he' := by simp [h]) (hr' := by simp [h]) (by simp) (by simp [h]) (by simp [h]) (by simp))
  have t₂ := congrArg F.map (put_comm (front [x] [x]) (threeCups (!x)) [] (a := t ++ [x]) (b := [])
    (a' := s) (b' := []) (a₁ := s) (b₁ := [!x, !x, !x] ++ [x, x, x]) (s := s) (t := s)
    (r := s ++ [!x, !x, !x] ++ [x, x, x]) (e := s ++ [!x, !x, !x] ++ [x, x, x]) (hs := h₂)
    (ht := h₂) (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp)
    (he' := by simp [h]) (hr' := by simp [h]) (by simp) (by simp [h]) (by simp [h]) (by simp))
  have q₁₁ := congrArg F.map (put_comm (front [x] [x]) (front [!x] [!x]) [x] (a := t)
    (b := [x] ++ [!x, !x, !x] ++ [x, x, x]) (a' := s) (b' := [!x, !!x, !!x, !!x]) (a₁ := s)
    (b₁ := [x] ++ [!x, !x, !x] ++ [x, x, x]) (s := s ++ [!x, !x, !x] ++ [x, x, x])
    (t := s ++ [!x, !x, !x] ++ [x, x, x]) (r := s ++ [!x, !x, !x] ++ [x, x, x])
    (e := s ++ [!x, !x, !x] ++ [x, x, x]) (hs := by simp [h]) (ht := by simp [h])
    (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp) (he' := by simp [h])
    (hr' := by simp [h]) (by simp) (by simp [h]) (by simp [h]) (by simp))
  have q₂₂ := congrArg F.map (put_comm (front [x] [x]) (front [!x] [!x]) [!x] (a := t ++ [x])
    (b := [!x, !x, !x] ++ [x, x, x]) (a' := s ++ [!x]) (b' := [!!x, !!x, !!x])
    (a₁ := s ++ [!x]) (b₁ := [!x, !x, !x] ++ [x, x, x])
    (s := s ++ [!x, !x, !x] ++ [x, x, x])
    (t := s ++ [!x, !x, !x] ++ [x, x, x]) (r := s ++ [!x, !x, !x] ++ [x, x, x])
    (e := s ++ [!x, !x, !x] ++ [x, x, x]) (hs := by simp [h]) (ht := by simp [h])
    (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp) (he' := by simp [h])
    (hr' := by simp [h]) (by simp) (by simp [h]) (by simp [h]) (by simp))
  have q₂₁ := congrArg F.map (put_comm (front [x] [x]) (front [!x] [!x]) [] (a := t ++ [x])
    (b := [!x, !x, !x] ++ [x, x, x]) (a' := s) (b' := [!x, !!x, !!x, !!x]) (a₁ := s)
    (b₁ := [!x, !x, !x] ++ [x, x, x]) (s := s ++ [!x, !x, !x] ++ [x, x, x])
    (t := s ++ [!x, !x, !x] ++ [x, x, x]) (r := s ++ [!x, !x, !x] ++ [x, x, x])
    (e := s ++ [!x, !x, !x] ++ [x, x, x]) (hs := by simp [h]) (ht := by simp [h])
    (ht' := by simp) (hr := by simp) (hs' := by simp) (he := by simp) (he' := by simp [h])
    (hr' := by simp [h]) (by simp) (by simp [h]) (by simp [h]) (by simp))
  simp only [F.map_comp] at y₁ y₂ t₁ t₂ q₁₁ q₂₁ q₂₂
  rw [absorb, Category.assoc, F.create_natural x (rfl : s ++ [!x, !x, !x] ++ [x, x, x] = _) h,
    ← Category.assoc, e, put_put]
  clear e
  generalize F.map (put (threeCups (!x)) s [] _ _) = T at *
  generalize F.map (put (threeCaps x) ([] ++ t) ([] ++ [x, x, x]) _ _) = D at *
  generalize F.map (put (front [!x] [!x]) s [!x, !!x, !!x, !!x] _ _) = Y₁ at *
  generalize F.map (put (front [!x] [!x]) (s ++ [!x]) [!!x, !!x, !!x] _ _) = Y₂ at *
  generalize F.map (put (front [x] [x]) t ([x] ++ [!x, !x, !x] ++ [x, x, x]) _ _) = Z₁ at *
  generalize F.map (put (front [x] [x]) (t ++ [x]) ([!x, !x, !x] ++ [x, x, x]) _ _) = Z₂ at *
  generalize F.map (put (front [x] [x]) t [x] _ _) = X₁ at *
  generalize F.map (put (front [x] [x]) (t ++ [x]) [] _ _) = X₂ at *
  have w₁ : T ≫ Y₁ ≫ D = X₂ := by rw [← y₁, ← reassoc_of% t₂, hd, Category.comp_id]
  have w₂ : T ≫ Y₂ ≫ D = X₁ := by rw [← y₂, ← reassoc_of% t₁, hd, Category.comp_id]
  have w₃ : T ≫ Y₂ ≫ Y₁ ≫ D = X₂ ≫ X₁ := by
    rw [← y₁, ← reassoc_of% q₂₂, ← reassoc_of% t₂, w₂]
  have w₄ : T ≫ Y₁ ≫ Y₂ ≫ D = X₁ ≫ X₂ := by
    rw [← y₂, ← reassoc_of% q₁₁, ← reassoc_of% t₁, w₁]
  have w₅ : T ≫ Y₁ ≫ Y₂ ≫ Y₁ ≫ D = X₂ ≫ X₁ ≫ X₂ := by
    rw [← y₁, ← reassoc_of% q₂₂, ← reassoc_of% q₂₁, ← reassoc_of% t₂, w₄]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, Category.id_comp, Category.comp_id, hd, w₁, w₂, w₃, w₄, w₅]
  module

/-- **Two vertices that are joined by three strands, between strands, are a sum of braids.** -/
theorem vert_threeCups_vert (x : Bool) (a b : List Bool) (hs : s = a ++ [x, x, x] ++ b)
    (ht : t = a ++ b) (ht' : t = a ++ [] ++ b)
    (hr : r = a ++ ([x, x, x] ++ [!x, !x, !x]) ++ b)
    (hr' : r = a ++ [x, x, x] ++ [!x, !x, !x] ++ b) (h₁ : s = a ++ [x, x] ++ ([x] ++ b))
    (h₂ : s = a ++ [x] ++ [x, x] ++ b) :
    F.vert x a b hs ht ≫ F.map (put (threeCups x) a b ht' hr) ≫
        F.vert (!x) (a ++ [x, x, x]) b hr' hs = (-((p ^ 9 : Rˣ) : R)) •
      ((𝟙 (F.obj s) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (front [x] [x]) a ([x] ++ b) h₁ h₁) +
        (((p ^ 4)⁻¹ : Rˣ) : R) • (F.map (put (front [x] [x]) (a ++ [x]) b h₂ h₂) ≫
          F.map (put (front [x] [x]) a ([x] ++ b) h₁ h₁))) ≫
        (𝟙 (F.obj s) +
          (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (front [x] [x]) (a ++ [x]) b h₂ h₂))) := by
  subst ht
  have e₁ := congrArg F.map (put_slide_cup (threeCups x) (v := b) (a := a) (b := []) (b₁ := b)
    (a' := a ++ b) (b' := [!x, !x, !x]) (a₁ := a ++ [x, x, x]) (s := a ++ b) (hs := ht') (ht := hr)
    (ht' := by simp [hr]) (r := a ++ [x, x, x] ++ (b ++ [!x, !x, !x]) ++ []) (hr := rfl)
    (m := a ++ b ++ ([x, x, x] ++ [!x, !x, !x]) ++ []) (hs' := by simp) (hm := rfl)
    (hm' := by simp) (hr' := by simp) rfl (by simp) rfl (by simp))
  have e₂ := F.absorb_natural (!x) (put (back [x, x, x] b) a [] (s := a ++ (b ++ [x, x, x]) ++ [])
    (t := s) (by simp) (by simp [hs])) (s := a ++ b ++ ([x, x, x] ++ [!x, !x, !x]) ++ [])
    (u := a ++ [x, x, x] ++ (b ++ [!x, !x, !x]) ++ []) (by simp) (by simp [hs])
  have e₃ := F.threeCups_comp_absorb x (s := a ++ b) (t := a ++ (b ++ [x, x, x]) ++ [])
    (m := a ++ b ++ ([x, x, x] ++ [!x, !x, !x]) ++ []) (by simp) (by simp)
  rw [put_put] at e₂
  simp only [List.nil_append] at e₂
  simp only [F.map_comp] at e₁
  rw [vert, vert, Category.assoc, reassoc_of% e₁]
  have e₄ := F.absorb_create x (s := a ++ (b ++ [x, x, x]) ++ []) (t := a ++ b) (by simp) (by simp)
    (by simp)
  have e₅ := congrArg F.map (put_slide_left (put (front [x] [x]) [] [x] (rfl : [x, x, x] = _)
    (rfl : [x, x, x] = _)) b (a := a) (b' := b) (b := []) (a' := a ++ b) (s := s) (t := s)
    (m := a ++ (b ++ [x, x, x]) ++ []) (r := a ++ (b ++ [x, x, x]) ++ []) (h₁ := hs) (h₂ := hs)
    (h₃ := by simp [hs]) (h₄ := rfl) (h₅ := by simp [hs]) (h₆ := rfl) (h₇ := by simp)
    (h₈ := by simp) (by simp) rfl)
  have e₆ := congrArg F.map (put_slide_left (put (front [x] [x]) [x] [] (rfl : [x, x, x] = _)
    (rfl : [x, x, x] = _)) b (a := a) (b' := b) (b := []) (a' := a ++ b) (s := s) (t := s)
    (m := a ++ (b ++ [x, x, x]) ++ []) (r := a ++ (b ++ [x, x, x]) ++ []) (h₁ := hs) (h₂ := hs)
    (h₃ := by simp [hs]) (h₄ := rfl) (h₅ := by simp [hs]) (h₆ := rfl) (h₇ := by simp)
    (h₈ := by simp) (by simp) rfl)
  rw [put_put, put_put] at e₅ e₆
  simp only [F.map_comp, List.append_nil, List.nil_append] at e₅ e₆
  have e₇ : F.map (put (front [x, x, x] b) a [] (by simp [hs]) rfl :
      FT.of s ⟶ FT.of (a ++ (b ++ [x, x, x]) ++ [])) ≫
      F.map (put (back [x, x, x] b) a [] (by simp) (by simp [hs])) = 𝟙 (F.obj s) := by
    rw [← F.map_comp, put_front_back, eqToHom_refl, F.map_id]
  rw [e₂, reassoc_of% e₃, reassoc_of% e₄]
  clear e₁ e₂ e₃ e₄
  generalize F.map (put (front [x, x, x] b) a [] _ _) = G at *
  generalize F.map (put (back [x, x, x] b) a [] _ _) = B at *
  generalize F.map (put (front [x] [x]) (a ++ b) [x] _ _) = X₁ at *
  generalize F.map (put (front [x] [x]) (a ++ b ++ [x]) [] _ _) = X₂ at *
  generalize F.map (put (front [x] [x]) a ([x] ++ b) _ _) = Z₁ at *
  generalize F.map (put (front [x] [x]) (a ++ [x]) b _ _) = Z₂ at *
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, Category.id_comp, Category.comp_id, ← reassoc_of% e₅, ← reassoc_of% e₆, e₇]

/-- **The value of a join followed by a fork.** -/
theorem joinFork_run (u v : List Bool) (x : Bool) (h : s = u ++ [x, x] ++ v) :
    F.run (join u.length x ++ fork u.length x) s s = (-((p ^ 3 : Rˣ) : R)) •
      (𝟙 (F.obj s) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (front [x] [x]) u v h h)) := by
  subst h
  have h₁ := (join_fork_iso x).shift u v
  have e₁ : shift u.length (join 0 x ++ fork 0 x) = join u.length x ++ fork u.length x := by
    simp [shift, join, fork]
  have e₂ : exec (u ++ [x, x] ++ v) (shift u.length (join 0 x ++ fork 0 x)) =
      some (u ++ [x, x] ++ v) :=
    exec_shift (by cases x <;> rfl) u v
  rw [← e₁, F.iso_run h₁ e₂]
  have e₃ : F.run (shift u.length [(0, .cup (!x)), (4, .vert (!x)), (3, .cap x), (2, .cap x),
      (1, .cap x), (1, .vert x), (0, .cap (!x))]) (u ++ [x, x] ++ v) (u ++ [x, x] ++ v) =
      ((((((F.map (put (cupOf (!x)) u ([x, x] ++ v) (by simp) (by simp)) ≫
        F.vert x (u ++ [!x]) v (s := u ++ [!x, x, x, x] ++ v) (by simp) (t := u ++ [!x] ++ v) rfl) ≫
        F.map (put (cupOf x) (u ++ [!x]) v (by simp)
          (by simp : u ++ [!x, x, !x] ++ v = _))) ≫
        F.map (put (cupOf x) (u ++ [!x] ++ [x]) ([!x] ++ v) (by simp)
          (by simp : u ++ [!x, x, x, !x, !x] ++ v = _))) ≫
        F.map (put (cupOf x) (u ++ [!x] ++ [x, x]) ([!x, !x] ++ v) (by simp)
          (by simp : u ++ [!x, x, x, x, !x, !x, !x] ++ v = _))) ≫
        F.vert (!x) (u ++ [!x] ++ [x, x, x]) v (by simp) (t := u ++ [!x, x, x, x] ++ v)
          (by simp)) ≫
        F.map (put (capOf (!x)) u ([x, x] ++ v) (by simp) (by simp))) := by
    simp only [shift, List.map_cons, List.map_nil, Nat.add_zero]
    rw [F.cons_eq_run (a := u) (b := [x, x] ++ v) (m := u ++ [!x, x, x, x] ++ v) _ _ rfl
        (by simp [Kind.cod]) (by simp [Kind.dom]),
      F.cons_eq_run (a := u ++ [!x] ++ [x, x, x]) (b := v)
        (m := u ++ [!x, x, x, x, !x, !x, !x] ++ v) _ _ (by simp) (by simp [Kind.cod])
        (by simp [Kind.dom]),
      F.cons_eq_run (a := u ++ [!x] ++ [x, x]) (b := [!x, !x] ++ v)
        (m := u ++ [!x, x, x, !x, !x] ++ v) _ _ (by simp) (by simp [Kind.cod])
        (by simp [Kind.dom]),
      F.cons_eq_run (a := u ++ [!x] ++ [x]) (b := [!x] ++ v)
        (m := u ++ [!x, x, !x] ++ v) _ _ (by simp) (by simp [Kind.cod]) (by simp [Kind.dom]),
      F.cons_eq_run (a := u ++ [!x]) (b := v) (m := u ++ [!x] ++ v) _ _ (by simp)
        (by simp [Kind.cod]) (by simp [Kind.dom]),
      F.cons_eq_run (a := u ++ [!x]) (b := v) (m := u ++ [!x, x, x, x] ++ v) _ _ (by simp)
        (by simp [Kind.cod]) (by simp [Kind.dom]),
      F.single_run (a := u) (b := [x, x] ++ v) _ rfl (by simp [Kind.cod]) (by simp [Kind.dom])]
    rfl
  have e₄ := F.vert_threeCups_vert x (u ++ [!x]) v (s := u ++ [!x, x, x, x] ++ v)
    (t := u ++ [!x] ++ v) (r := u ++ [!x, x, x, x, !x, !x, !x] ++ v) (by simp) rfl (by simp)
    (by simp) (by simp) (by simp) (by simp)
  rw [put_threeCups_eq x (s₁ := u ++ [!x, x, !x] ++ v) (s₂ := u ++ [!x, x, x, !x, !x] ++ v)
    (h₁ := by simp) (h₁' := by simp) (h₂ := by simp) (h₂' := by simp) (h₃ := by simp), F.map_comp,
    F.map_comp] at e₄
  simp only [Category.assoc] at e₄
  rw [e₃]
  simp only [Category.assoc]
  rw [reassoc_of% e₄]
  clear h₁ e₁ e₂ e₃ e₄
  have hc : F.map (put (cupOf (!x)) u ([x, x] ++ v) (by simp : u ++ [x, x] ++ v = _)
      (by simp : u ++ [!x, x, x, x] ++ v = _)) ≫
        F.map (put (capOf (!x)) u ([x, x] ++ v) (by simp : u ++ [!x, x, x, x] ++ v = _)
          (by simp : u ++ [x, x] ++ v = _)) =
      (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • 𝟙 _ := by
    rw [← F.map_comp, put_comp]
    exact F.circle (!x) (by simp)
  have hk : F.map (put (cupOf (!x)) u ([x, x] ++ v) (by simp : u ++ [x, x] ++ v = _)
      (by simp : u ++ [!x, x, x, x] ++ v = _)) ≫
        F.map (put (front [x] [x]) (u ++ [!x]) ([x] ++ v) (by simp : u ++ [!x, x, x, x] ++ v = _)
          (by simp : u ++ [!x, x, x, x] ++ v = _)) ≫
        F.map (put (capOf (!x)) u ([x, x] ++ v) (by simp : u ++ [!x, x, x, x] ++ v = _)
          (by simp : u ++ [x, x] ++ v = _)) = ((p ^ 8 : Rˣ) : R) • 𝟙 _ := by
    have e : curl x = put (cupOf (!x)) [] [x] rfl (by simp : [!x, x, x] = _) ≫
      put (front [x] [x]) [!x] [] (rfl : [!x, x, x] = _) (rfl : [!x, x, x] = _) ≫
        put (capOf (!x)) [] [x] (by simp) rfl := rfl
    rw [← F.map_comp, ← F.map_comp, ← F.kink x (a := u) (b := [x] ++ v) (by simp), e, put_comp',
      put_comp', put_put, put_put, put_put]
    simp only [List.append_nil, List.nil_append]
    exact congrArg F.map (put_mid_mid ..)
  have hx : F.map (put (front [x] [x]) u v (rfl : u ++ [x, x] ++ v = _)
        (rfl : u ++ [x, x] ++ v = _)) ≫ F.map (put (back [x] [x]) u v (rfl : u ++ [x, x] ++ v = _)
          (rfl : u ++ [x, x] ++ v = _)) = 𝟙 _ := by
    rw [← F.map_comp, put_front_back, eqToHom_refl, F.map_id]
  have hX := congrArg (fun f => ((p⁻¹ : Rˣ) : R) •
    (F.map (put (front [x] [x]) u v (rfl : u ++ [x, x] ++ v = _) (rfl : u ++ [x, x] ++ v = _)) ≫ f))
      (F.crossing x (s := u ++ [x, x] ++ v) (a := u) (b := v) rfl)
  simp only [Preadditive.comp_sub, Linear.comp_smul, hx, smul_sub, smul_smul, Category.comp_id,
    Units.inv_mul, one_smul, sub_eq_iff_eq_add] at hX
  have q₁ := congrArg F.map (put_comm (cupOf (!x)) (front [x] [x]) [] (a := u) (b := [x, x] ++ v)
    (a' := u ++ [!x] ++ [x]) (b' := v) (a₁ := u) (b₁ := [x, x] ++ v) (s := u ++ [x, x] ++ v)
    (t := u ++ [!x, x, x, x] ++ v) (r := u ++ [!x, x, x, x] ++ v) (e := u ++ [x, x] ++ v)
    (hs := by simp) (ht := by simp) (ht' := by simp) (hr := by simp) (hs' := rfl) (he := rfl)
    (he' := by simp) (hr' := by simp) rfl (by simp) (by simp) rfl)
  have q₂ := congrArg F.map (put_comm (capOf (!x)) (front [x] [x]) [] (a := u) (b := [x, x] ++ v)
    (a' := u) (b' := v) (a₁ := u ++ [!x] ++ [x]) (b₁ := [x, x] ++ v) (t := u ++ [x, x] ++ v)
    (s := u ++ [!x, x, x, x] ++ v) (e := u ++ [!x, x, x, x] ++ v) (r := u ++ [x, x] ++ v)
    (hs := by simp) (ht := by simp) (ht' := rfl) (hr := rfl) (hs' := by simp) (he := by simp)
    (he' := by simp) (hr' := by simp) rfl (by simp) (by simp) rfl)
  simp only [F.map_comp] at q₁ q₂
  generalize F.map (put (cupOf (!x)) u ([x, x] ++ v) _ _) = C at *
  generalize F.map (put (capOf (!x)) u ([x, x] ++ v) _ _) = D at *
  generalize F.map (put (front [x] [x]) (u ++ [!x]) ([x] ++ v) _ _) = Z₁ at *
  generalize F.map (put (front [x] [x]) (u ++ [!x] ++ [x]) v _ _) = Z₂ at *
  generalize F.map (put (front [x] [x]) u v _ _) = X at *
  have w₁ : C ≫ Z₂ ≫ D = (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • X := by
    rw [reassoc_of% q₁, hc, Linear.comp_smul, Category.comp_id]
  have w₂ : C ≫ Z₂ ≫ Z₁ ≫ D = ((p ^ 8 : Rˣ) : R) • X := by
    rw [reassoc_of% q₁, hk, Linear.comp_smul, Category.comp_id]
  have w₃ : C ≫ Z₁ ≫ Z₂ ≫ D = ((p ^ 8 : Rˣ) : R) • X := by
    rw [← q₂, reassoc_of% hk, Linear.smul_comp, Category.id_comp]
  have w₄ : C ≫ Z₂ ≫ Z₁ ≫ Z₂ ≫ D = ((p ^ 8 : Rˣ) : R) • (X ≫ X) := by
    rw [reassoc_of% q₁, w₃, Linear.comp_smul]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, Category.id_comp, Category.comp_id, hc, hk, w₁, w₂, w₃, w₄, hX]
  have hp (k : ℕ) : (p : R) ^ k * ((p⁻¹ : Rˣ) : R) ^ k = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  match_scalars
  · linear_combination (p : R) ^ 15 * hp 2 + (p : R) ^ 9 * hp 8 - (p : R) ^ 3 * hp 6
  · linear_combination ((p : R) ^ 13 + (p : R) ^ 7 - (p : R)) * hp 2 - 2 * (p : R) ^ 13 * hp 4 +
      (p : R) ^ 13 * hp 7 + (p : R) * hp 8 - (p : R) ^ 7 * hp 10

end WebFunctor

end FurtherTheorems.SLnInjective
