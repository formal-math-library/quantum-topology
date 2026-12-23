/-
Functors on the shifted dotted Temperley–Lieb category with the ranks of the polynomial
representation.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.GeneratorSpan
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandNests
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.UnknotRanks
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines

/-!
# The polynomial representation is determined by its ranks and its dots

On the polynomial representation of the shifted dotted Temperley–Lieb category the vectors that all
dots kill are those of the top degree, a line for each number of strands.  Dotted cups identify
these lines, and the coordinates of a vector are its images in them after dots on some strands.
Caps, cups and dots act on these coordinates by the relations of the category alone.  So a functor
with the same ranks, on which all dots kill the top degree only, is isomorphic to it
(Hogancamp–Rose–Wedrich, Example eval is pol).

## Main definitions

* `FurtherNotions.DotFunctor.dotOn`, `cupOn`, `capOn`: the maps of the generators.
* `FurtherNotions.DotFunctor.IsTopCount`: forms on the top degree that dotted cups keep.
* `FurtherNotions.DotFunctor.counts`: the coordinates of a vector.
* `FurtherNotions.DotFunctor.IsUnlinkLike`: the ranks of an unlink, with dots that kill the top degree
  only.

## Main results

* `FurtherNotions.DotFunctor.counts_map`: morphisms keep equality of coordinates.
* `FurtherNotions.DotFunctor.IsUnlinkLike.nonempty_iso`: two such functors are isomorphic.
-/

noncomputable section

open CategoryTheory

namespace FurtherNotions.DotFunctor

open FoamCat FoamCat.ShiftedDottedTL

variable {k : Type} [Field k] (G : ShiftedDottedTL k ⥤ ModuleCat.{0} k) {t : ℤ} {m m' a b : ℕ}

/-- A dot lowers the shift by two. -/
theorem degree_dot (t : ℤ) : DottedTLGen.dot.degree = t - (t - 2) := (sub_sub_cancel t 2).symm

/-- The dot on the strand `a` of `m`, zero if there is none. -/
def dotOn (t : ℤ) (m a : ℕ) : G.obj (obj k t m) →ₗ[k] G.obj (obj k (t - 2) m) :=
  if h : a < m then
    (G.map (gen .dot a (m - 1 - a) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_dot t))).hom
  else 0

/-- A cup with `a` strands on its left and `b` on its right. -/
def cupOn (t : ℤ) (hm : a + b = m) (hm' : a + 2 + b = m') :
    G.obj (obj k t m) →ₗ[k] G.obj (obj k t m') :=
  (G.map (gen .cup a b hm hm' (degree_cup t))).hom

/-- A cap with `a` strands on its left and `b` on its right. -/
def capOn (t : ℤ) (hm : a + b = m) (hm' : a + 2 + b = m') :
    G.obj (obj k t m') →ₗ[k] G.obj (obj k t m) :=
  (G.map (gen .cap a b hm' hm (degree_cap t))).hom

variable {G}

/-- The dot with `a` strands on its left and `b` on its right. -/
theorem dotOn_eq (h : a + 1 + b = m) :
    dotOn G t m a = (G.map (gen .dot a b h h (degree_dot t))).hom := by
  obtain rfl : b = m - 1 - a := by omega
  exact dif_pos (by omega)

/-- There is no dot to the right of the last strand. -/
theorem dotOn_eq_zero (h : m ≤ a) : dotOn G t m a = 0 := dif_neg (by omega)

/-- Equal composites of two morphisms act alike. -/
theorem map_map_eq {X Y Y' Z : ShiftedDottedTL k} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') (v : G.obj X) :
    (G.map g).hom ((G.map f).hom v) = (G.map g').hom ((G.map f').hom v) := by
  have := congrArg (fun x => (G.map x).hom v) h
  rwa [G.map_comp, G.map_comp] at this

/-- Dots commute. -/
theorem dotOn_comm (v : G.obj (obj k t m)) (x y : ℕ) :
    dotOn G (t - 2) m x (dotOn G t m y v) = dotOn G (t - 2) m y (dotOn G t m x v) := by
  wlog hxy : x < y generalizing x y
  · rcases eq_or_lt_of_not_gt hxy with rfl | h
    · rfl
    · exact (this y x h).symm
  by_cases hy : y < m
  · simp only [dotOn, dif_pos hy, dif_pos (hxy.trans hy)]
    exact (map_map_eq (gen_exchange .dot .dot hxy rfl rfl) v).symm
  · simp [dotOn_eq_zero (not_lt.1 hy)]

/-- Two dots on one strand vanish in each degree. -/
theorem gen_dot_dot {s u : ℤ} {h₁ h₁' : a + DottedTLGen.dot.dom + b = m}
    {h₂ h₂' : a + DottedTLGen.dot.cod + b = m} {e₁ : DottedTLGen.dot.degree = t - s}
    {e₂ : DottedTLGen.dot.degree = s - u} :
    gen (k := k) .dot a b h₁ h₂ e₁ ≫ gen .dot a b h₁' h₂' e₂ = 0 :=
  Subtype.ext (DottedTL.dot_dot_self h₁ h₂)

/-- Two dots on one strand vanish. -/
theorem dotOn_dotOn [G.Additive] (v : G.obj (obj k t m)) (x : ℕ) :
    dotOn G (t - 2) m x (dotOn G t m x v) = 0 := by
  by_cases hx : x < m
  · have := congrArg (fun x => (G.map x).hom v) (gen_dot_dot (k := k) (t := t) (s := t - 2)
      (u := t - 2 - 2) (a := x) (b := m - 1 - x) (m := m)
      (h₁ := by simp only [DottedTLGen.dom]; omega) (h₁' := by simp only [DottedTLGen.dom]; omega)
      (h₂ := by simp only [DottedTLGen.cod]; omega) (h₂' := by simp only [DottedTLGen.cod]; omega)
      (e₁ := degree_dot t) (e₂ := degree_dot (t - 2)))
    rw [G.map_comp, G.map_zero] at this
    simp only [dotOn, dif_pos hx]
    exact this
  · simp [dotOn_eq_zero (not_lt.1 hx)]

/-- A cup and the cap that straightens it, in each degree. -/
theorem gen_cup_cap {h₁ : a + 1 + DottedTLGen.cup.dom + b = m}
    {h₂ : a + 1 + DottedTLGen.cup.cod + b = m'} {h₃ : a + DottedTLGen.cap.dom + (b + 1) = m'}
    {h₄ : a + DottedTLGen.cap.cod + (b + 1) = m} :
    gen (k := k) .cup (a + 1) b h₁ h₂ (degree_cup t) ≫ gen .cap a (b + 1) h₃ h₄ (degree_cap t) =
      𝟙 _ :=
  Subtype.ext (DottedTL.cup_cap_right rfl rfl h₁ h₂ h₃ h₄)

/-- A cup and the cap that straightens it. -/
theorem capOn_cupOn_succ (h : a + 1 + b = m) (h' : a + 1 + 2 + b = m') (v : G.obj (obj k t m)) :
    capOn G t (a := a) (b := b + 1) (by omega) (by omega) (cupOn G t h h' v) = v := by
  have := congrArg (fun x => (G.map x).hom v) (gen_cup_cap (k := k) (t := t) (a := a) (b := b)
    (m := m) (m' := m') (h₁ := h) (h₂ := h') (h₃ := by simp only [DottedTLGen.dom]; omega)
    (h₄ := by simp only [DottedTLGen.cod]; omega))
  rwa [G.map_comp, G.map_id] at this

section Turns

variable (hm : a + b = m) (hm' : a + 2 + b = m')

/-- A dot on the left of a cup. -/
theorem dotOn_cupOn_of_lt (v : G.obj (obj k t m)) {x : ℕ} (hx : x < a) :
    dotOn G t m' x (cupOn G t hm hm' v) = cupOn G (t - 2) hm hm' (dotOn G t m x v) := by
  rw [dotOn, dif_pos (by omega), dotOn, dif_pos (by omega)]
  exact (map_map_eq (gen_exchange .dot .cup hx rfl rfl) v).symm

/-- A dot on the right of a cup. -/
theorem dotOn_cupOn_of_le (v : G.obj (obj k t m)) {x : ℕ} (hx : a ≤ x) :
    dotOn G t m' (x + 2) (cupOn G t hm hm' v) = cupOn G (t - 2) hm hm' (dotOn G t m x v) := by
  by_cases hxm : x < m
  · rw [dotOn, dif_pos (by omega), dotOn, dif_pos hxm]
    exact map_map_eq (gen_exchange .cup .dot hx rfl (by omega)) v
  · rw [dotOn_eq_zero (by omega), dotOn_eq_zero (by omega), LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- A dot slides along a cup in each degree. -/
theorem gen_cup_dot {s u : ℤ} {h₁ : a + DottedTLGen.dot.dom + (b + 1) = m'}
    {h₂ : a + DottedTLGen.dot.cod + (b + 1) = m'} {h₃ : a + 1 + DottedTLGen.dot.dom + b = m'}
    {h₄ : a + 1 + DottedTLGen.dot.cod + b = m'} {h₅ : a + DottedTLGen.cup.dom + b = m}
    {h₆ : a + DottedTLGen.cup.cod + b = m'} {e₁ : DottedTLGen.cup.degree = t - s}
    {e₂ : DottedTLGen.dot.degree = s - u} :
    gen (k := k) .cup a b h₅ h₆ e₁ ≫ gen .dot (a + 1) b h₃ h₄ e₂ =
      gen .cup a b h₅ h₆ e₁ ≫ gen .dot a (b + 1) h₁ h₂ e₂ :=
  Subtype.ext (DottedTL.dot_slide_cup rfl rfl rfl rfl h₁ h₂ h₃ h₄ h₅ h₆).symm

/-- A dot slides along a cup. -/
theorem dotOn_succ_cupOn (v : G.obj (obj k t m)) :
    dotOn G t m' (a + 1) (cupOn G t hm hm' v) = dotOn G t m' a (cupOn G t hm hm' v) := by
  rw [dotOn_eq (b := b) (by omega), dotOn_eq (b := b + 1) (by omega)]
  exact map_map_eq gen_cup_dot v

/-- A dot on the left of a cap. -/
theorem dotOn_capOn_of_lt (w : G.obj (obj k t m')) {x : ℕ} (hx : x < a) :
    dotOn G t m x (capOn G t hm hm' w) = capOn G (t - 2) hm hm' (dotOn G t m' x w) := by
  rw [dotOn, dif_pos (by omega), dotOn, dif_pos (by omega)]
  exact (map_map_eq (gen_exchange .dot .cap hx rfl rfl) w).symm

/-- A dot on the right of a cap. -/
theorem dotOn_capOn_of_le (w : G.obj (obj k t m')) {x : ℕ} (hx : a ≤ x) :
    dotOn G t m x (capOn G t hm hm' w) = capOn G (t - 2) hm hm' (dotOn G t m' (x + 2) w) := by
  by_cases hxm : x < m
  · rw [dotOn, dif_pos hxm, dotOn, dif_pos (by omega)]
    exact map_map_eq (gen_exchange .cap .dot (by simp only [DottedTLGen.dom]; omega) rfl
      (by omega)) w
  · rw [dotOn_eq_zero (by omega), dotOn_eq_zero (by omega), LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

/-- The neck relation in each degree. -/
theorem gen_neck {s : ℤ} {h₁ : a + DottedTLGen.dot.dom + (b + 1) = m'}
    {h₂ : a + DottedTLGen.dot.cod + (b + 1) = m'} {h₃ : a + 1 + DottedTLGen.dot.dom + b = m'}
    {h₄ : a + 1 + DottedTLGen.dot.cod + b = m'} {h₅ : a + DottedTLGen.cap.dom + b = m'}
    {h₆ : a + DottedTLGen.cap.cod + b = m} {h₇ : a + DottedTLGen.cup.dom + b = m}
    {h₈ : a + DottedTLGen.cup.cod + b = m'} {e : DottedTLGen.dot.degree = t - s} :
    gen (k := k) .dot a (b + 1) h₁ h₂ e + gen .dot (a + 1) b h₃ h₄ e =
      gen .dot a (b + 1) h₁ h₂ e ≫ gen .cap a b h₅ h₆ (degree_cap s) ≫
          gen .cup a b h₇ h₈ (degree_cup s) +
        gen .cap a b h₅ h₆ (degree_cap t) ≫ gen .cup a b h₇ h₈ (degree_cup t) ≫
          gen .dot a (b + 1) h₁ h₂ e :=
  Subtype.ext (DottedTL.neck_cut rfl rfl rfl rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)

/-- The neck relation. -/
theorem dotOn_add_dotOn_succ [G.Additive] (w : G.obj (obj k t m')) :
    dotOn G t m' a w + dotOn G t m' (a + 1) w =
      cupOn G (t - 2) hm hm' (capOn G (t - 2) hm hm' (dotOn G t m' a w)) +
        dotOn G t m' a (cupOn G t hm hm' (capOn G t hm hm' w)) := by
  have := congrArg (fun x => (G.map x).hom w) (gen_neck (k := k) (t := t) (s := t - 2) (a := a)
    (b := b) (m := m) (m' := m') (h₁ := by simp only [DottedTLGen.dom]; omega)
    (h₂ := by simp only [DottedTLGen.cod]; omega) (h₃ := by simp only [DottedTLGen.dom]; omega)
    (h₄ := by simp only [DottedTLGen.cod]; omega) (h₅ := hm') (h₆ := hm) (h₇ := hm) (h₈ := hm')
    (e := degree_dot t))
  simp only [G.map_add, G.map_comp] at this
  rw [dotOn_eq (a := a) (b := b + 1) (by omega), dotOn_eq (b := b) (by omega)]
  exact this

/-- A circle is two, in each degree. -/
theorem gen_cup_cap_self {h₁ : a + DottedTLGen.cup.dom + b = m}
    {h₂ : a + DottedTLGen.cup.cod + b = m'} {h₃ : a + DottedTLGen.cap.dom + b = m'}
    {h₄ : a + DottedTLGen.cap.cod + b = m} :
    gen (k := k) .cup a b h₁ h₂ (degree_cup t) ≫ gen .cap a b h₃ h₄ (degree_cap t) =
      (2 : k) • 𝟙 _ :=
  Subtype.ext (DottedTL.cup_cap_self rfl rfl h₁ h₂ h₃ h₄)

/-- A circle is two. -/
theorem capOn_cupOn [G.Additive] [Functor.Linear k G] (v : G.obj (obj k t m)) :
    capOn G t hm hm' (cupOn G t hm hm' v) = (2 : k) • v := by
  have := congrArg (fun x => (G.map x).hom v) (gen_cup_cap_self (k := k) (t := t) (a := a) (b := b)
    (m := m) (m' := m') (h₁ := hm) (h₂ := hm') (h₃ := hm') (h₄ := hm))
  rwa [G.map_comp, Functor.map_smul, G.map_id] at this

end Turns

/-- **Counts of the vectors of the top degree** `d`: linear forms that vanish off this degree and on
cups and that dotted cups keep. -/
structure IsTopCount (G : ShiftedDottedTL k ⥤ ModuleCat.{0} k)
    (τ : ∀ (t : ℤ) (m : ℕ), G.obj (obj k t m) →ₗ[k] k) : Prop where
  /-- Cups have no vectors of the top degree. -/
  cup : ∀ {t : ℤ} {m m' a b : ℕ} (hm : a + b = m) (hm' : a + 2 + b = m') (v : G.obj (obj k t m)),
    τ t m' (cupOn G t hm hm' v) = 0
  /-- Dotted cups keep the count. -/
  dotCup : ∀ {t : ℤ} {m m' a b : ℕ} (hm : a + b = m) (hm' : a + 2 + b = m')
    (v : G.obj (obj k t m)), τ (t - 2) m' (dotOn G t m' a (cupOn G t hm hm' v)) = τ t m v

/-- The counts of a vector after the dots on the strands of a list. -/
def counts (τ : ∀ (t : ℤ) (m : ℕ), G.obj (obj k t m) →ₗ[k] k) :
    List ℕ → ∀ (t : ℤ) (m : ℕ), G.obj (obj k t m) →ₗ[k] k
  | [], t, m => τ t m
  | a :: l, t, m => counts τ l (t - 2) m ∘ₗ dotOn G t m a

section Related

variable {G' : ShiftedDottedTL k ⥤ ModuleCat.{0} k} [G.Additive] [G'.Additive]
  {τ : ∀ (t : ℤ) (m : ℕ), G.obj (obj k t m) →ₗ[k] k}
  {τ' : ∀ (t : ℤ) (m : ℕ), G'.obj (obj k t m) →ₗ[k] k} (hτ : IsTopCount G τ)
  (hτ' : IsTopCount G' τ')

include hτ in
/-- The count of a cap. -/
theorem IsTopCount.cap (hm : a + b = m) (hm' : a + 2 + b = m') (w : G.obj (obj k t m')) :
    τ t m (capOn G t hm hm' w) =
      τ (t - 2) m' (dotOn G t m' a w) + τ (t - 2) m' (dotOn G t m' (a + 1) w) := by
  rw [← map_add, dotOn_add_dotOn_succ hm hm', map_add, hτ.cup, hτ.dotCup, zero_add]

include hτ hτ' in
/-- Vectors with equal counts have cups with equal counts. -/
theorem counts_cupOn (hm : a + b = m) (hm' : a + 2 + b = m') (l : List ℕ) :
    ∀ (t : ℤ) (v : G.obj (obj k t m)) (v' : G'.obj (obj k t m)),
      (∀ l, counts τ l t m v = counts τ' l t m v') →
      counts τ l t m' (cupOn G t hm hm' v) = counts τ' l t m' (cupOn G' t hm hm' v') ∧
      counts τ l (t - 2) m' (dotOn G t m' a (cupOn G t hm hm' v)) =
        counts τ' l (t - 2) m' (dotOn G' t m' a (cupOn G' t hm hm' v')) := by
  induction l with
  | nil =>
    intro t v v' h
    exact ⟨(hτ.cup hm hm' v).trans (hτ'.cup hm hm' v').symm,
      (hτ.dotCup hm hm' v).trans ((h []).trans (hτ'.dotCup hm hm' v').symm)⟩
  | cons x l ih =>
    intro t v v' h
    have hx : ∀ y, ∀ l, counts τ l (t - 2) m (dotOn G t m y v) =
      counts τ' l (t - 2) m (dotOn G' t m y v') := fun y l => h (y :: l)
    simp only [counts, LinearMap.comp_apply]
    rcases lt_or_ge x a with hxa | hxa
    · rw [dotOn_comm _ x a, dotOn_comm _ x a, dotOn_cupOn_of_lt hm hm' v hxa,
        dotOn_cupOn_of_lt hm hm' v' hxa]
      exact ih _ _ _ (hx x)
    rcases hxa.eq_or_lt with rfl | hxa
    · refine ⟨(ih _ _ _ h).2, ?_⟩
      rw [dotOn_dotOn, dotOn_dotOn, map_zero, map_zero]
    rcases (Nat.succ_le_of_lt hxa).eq_or_lt with rfl | hxa
    · rw [dotOn_comm _ (a + 1) a, dotOn_comm _ (a + 1) a, dotOn_succ_cupOn hm hm' v,
        dotOn_succ_cupOn hm hm' v', dotOn_dotOn, dotOn_dotOn, map_zero, map_zero]
      exact ⟨(ih _ _ _ h).2, rfl⟩
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
      rw [dotOn_comm _ (y + 2) a, dotOn_comm _ (y + 2) a, dotOn_cupOn_of_le hm hm' v (by omega),
        dotOn_cupOn_of_le hm hm' v' (by omega)]
      exact ih _ _ _ (hx y)

include hτ hτ' in
/-- Vectors with equal counts have caps with equal counts. -/
theorem counts_capOn (hm : a + b = m) (hm' : a + 2 + b = m') (l : List ℕ) :
    ∀ (t : ℤ) (w : G.obj (obj k t m')) (w' : G'.obj (obj k t m')),
      (∀ l, counts τ l t m' w = counts τ' l t m' w') →
      counts τ l t m (capOn G t hm hm' w) = counts τ' l t m (capOn G' t hm hm' w') := by
  induction l with
  | nil =>
    intro t w w' h
    exact (hτ.cap hm hm' w).trans ((congrArg₂ (· + ·) (h [a]) (h [a + 1])).trans
      (hτ'.cap hm hm' w').symm)
  | cons x l ih =>
    intro t w w' h
    simp only [counts, LinearMap.comp_apply]
    rcases lt_or_ge x a with hxa | hxa
    · rw [dotOn_capOn_of_lt hm hm' w hxa, dotOn_capOn_of_lt hm hm' w' hxa]
      exact ih _ _ _ fun l => h (x :: l)
    · rw [dotOn_capOn_of_le hm hm' w hxa, dotOn_capOn_of_le hm hm' w' hxa]
      exact ih _ _ _ fun l => h ((x + 2) :: l)

include hτ hτ' in
/-- **Morphisms keep equality of counts.** -/
theorem counts_map [Functor.Linear k G] [Functor.Linear k G'] {s : ℤ}
    (f : obj k t m ⟶ obj k s m') (v : G.obj (obj k t m)) (v' : G'.obj (obj k t m))
    (h : ∀ l, counts τ l t m v = counts τ' l t m v') (l : List ℕ) :
    counts τ l s m' ((G.map f).hom v) = counts τ' l s m' ((G'.map f).hom v') := by
  induction f using hom_induction generalizing l with
  | id t n => simpa using h l
  | zero t s n m => simp [G.map_zero, G'.map_zero]
  | add t s n m f g hf hg => simp [G.map_add, G'.map_add, hf v v' h, hg v v' h]
  | smul t s n m c f hf => simp [Functor.map_smul, hf v v' h]
  | gen t u s n n' m g a b hn hn' hd f hf =>
    rw [G.map_comp, G'.map_comp]
    refine hf _ _ (fun l => ?_) l
    rcases g with ⟨⟩ | (_ | _)
    · obtain rfl : n' = n := hn'.symm.trans hn
      obtain rfl : u = t - 2 := by simp only [DottedTLGen.degree] at hd; omega
      have e := h (a :: l)
      simp only [counts, LinearMap.comp_apply] at e
      rwa [dotOn_eq hn, dotOn_eq hn] at e
    · obtain rfl : u = t := by simp only [DottedTLGen.degree] at hd; omega
      exact (counts_cupOn hτ hτ' hn hn' l _ _ _ h).1
    · obtain rfl : u = t := by simp only [DottedTLGen.degree] at hd; omega
      exact counts_capOn hτ hτ' hn' hn l _ _ _ h

end Related

/-- **The ranks of an unlink in the quantum degree `d`**, with the top degree as the only vectors
that all dots kill: those of the polynomial representation. -/
structure IsUnlinkLike (G : ShiftedDottedTL k ⥤ ModuleCat.{0} k) (d : ℤ) : Prop where
  /-- The dimensions are finite. -/
  finite : ∀ t m, Module.Finite k (G.obj (obj k t m))
  /-- The dimensions are the numbers of the monomials of this degree. -/
  finrank_eq : ∀ t m, Module.finrank k (G.obj (obj k t m)) =
    Fintype.card {x : Fin m → Bool // KirbyColour.monomialDegree t x = d}
  /-- Below the top degree no vector is killed by all dots. -/
  eq_zero : ∀ t m (v : G.obj (obj k t m)), d < t + m → (∀ a, dotOn G t m a v = 0) → v = 0

namespace IsUnlinkLike

variable {d : ℤ} (hG : IsUnlinkLike G d)
include hG

/-- Above the top degree there is nothing. -/
theorem eq_zero_of_lt (h : t + m < d) (v : G.obj (obj k t m)) : v = 0 := by
  have := hG.finite t m
  have : Subsingleton (G.obj (obj k t m)) := Module.finrank_zero_iff.1 <| by
    rw [hG.finrank_eq, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have := KirbyColour.weight_le x
    simp only [KirbyColour.monomialDegree] at hx
    omega
  exact Subsingleton.elim _ _

/-- The vectors of the top degree are a line. -/
theorem finrank_top (h : t + m = d) : Module.finrank k (G.obj (obj k t m)) = 1 := by
  rw [hG.finrank_eq, Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => true, ?_⟩, fun ⟨x, hx⟩ => Subtype.ext (funext fun j => ?_)⟩
  · simp only [KirbyColour.monomialDegree, Kirby.Pol.weight, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · by_contra hj
    have : Kirby.Pol.weight x < m := by
      refine (Finset.sum_lt_sum (g := fun _ => 1) (fun l _ => ?_)
        ⟨j, Finset.mem_univ j, ?_⟩).trans_eq (by simp)
      · split_ifs <;> simp
      · simp [hj]
    simp only [KirbyColour.monomialDegree] at hx
    omega

/-- On the top degree a dotted cup may be moved. -/
theorem dotOn_cupOn_succ [G.Additive] (h : t + m = d) (hm : a + 1 + b = m)
    (hm' : a + 1 + 2 + b = m') (v : G.obj (obj k t m)) : dotOn G t m' (a + 1) (cupOn G t hm hm' v) =
      dotOn G t m' a (cupOn G t (a := a) (b := b + 1) (by omega) (by omega) v) := by
  have := dotOn_add_dotOn_succ (G := G) (a := a) (b := b + 1) (m := m) (by omega) (by omega)
    (cupOn G t hm hm' v)
  rwa [capOn_cupOn_succ hm hm' v, hG.eq_zero_of_lt (by omega) (capOn G _ _ _ _), map_zero, zero_add,
    dotOn_cupOn_of_lt hm hm' v (Nat.lt_succ_self a), hG.eq_zero_of_lt (by omega) (dotOn G t m a v),
    map_zero, zero_add] at this

/-- On the top degree all dotted cups agree. -/
theorem dotOn_cupOn_eq [G.Additive] (h : t + m = d) (hm' : m + 2 = m') (v : G.obj (obj k t m)) :
    ∀ (a b : ℕ) (hm : a + b = m), dotOn G t m' a (cupOn G t hm (by omega) v) =
      dotOn G t m' 0 (cupOn G t (a := 0) (b := m) (by omega) (by omega) v)
  | 0, b, hm => by
    obtain rfl : b = m := by omega
    rfl
  | a + 1, b, hm => (hG.dotOn_cupOn_succ h hm (by omega) v).trans
      (dotOn_cupOn_eq h hm' v a (b + 1) (by omega))

/-- On the top degree a dotted cup is injective. -/
theorem eq_zero_of_dotOn_cupOn [G.Additive] [Functor.Linear k G] [CharZero k] (h : t + m = d)
    (hm' : 0 + 2 + m = m') (v : G.obj (obj k t m))
    (hv : dotOn G t m' 0 (cupOn G t (a := 0) (b := m) (by omega) hm' v) = 0) : v = 0 := by
  have hz : ∀ x, dotOn G t m x v = 0 := fun x => hG.eq_zero_of_lt (by omega) _
  have hcup : cupOn G t (a := 0) (b := m) (by omega) hm' v = 0 := by
    refine hG.eq_zero t m' _ (by omega) fun x => ?_
    rcases x with _ | _ | x
    · exact hv
    · rw [dotOn_succ_cupOn _ hm' v, hv]
    · rw [dotOn_cupOn_of_le _ hm' v (Nat.zero_le x), hz, map_zero]
  have := capOn_cupOn (a := 0) (b := m) (m := m) (by omega) hm' v
  rw [hcup, map_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

variable [G.Additive] [Functor.Linear k G] [CharZero k]

/-- The dotted cup between the lines of the top degree. -/
def topStep (t s : ℤ) (m : ℕ) (h : t + m = d) (hs : t = s + 2) :
    G.obj (obj k t m) ≃ₗ[k] G.obj (obj k s (m + 2)) :=
  have := hG.finite t m
  have := hG.finite s (m + 2)
  LinearEquiv.ofInjectiveOfFinrankEq
    ((G.map (gen .dot 0 (m + 1) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hs]))).hom ∘ₗ
        cupOn G t (a := 0) (b := m) (m' := m + 2) (by omega) (by omega))
    (by
      obtain rfl : s = t - 2 := by omega
      refine (injective_iff_map_eq_zero _).2 fun v hv =>
        hG.eq_zero_of_dotOn_cupOn h (m' := m + 2) (by omega) v ?_
      rwa [dotOn_eq (b := m + 1) (by omega)])
    (by rw [hG.finrank_top h, hG.finrank_top (by push_cast; omega)])

/-- Coordinates on the lines of the top degree that dotted cups keep. -/
def topForm : ∀ (m : ℕ) (t : ℤ), t + m = d → (G.obj (obj k t m) ≃ₗ[k] k)
  | 0, t, h =>
    have := hG.finite t 0
    LinearEquiv.ofFinrankEq _ _ ((hG.finrank_top h).trans (Module.finrank_self k).symm)
  | 1, t, h =>
    have := hG.finite t 1
    LinearEquiv.ofFinrankEq _ _ ((hG.finrank_top h).trans (Module.finrank_self k).symm)
  | m + 2, t, h => (hG.topStep (t + 2) t m (by push_cast at h; omega) rfl).symm.trans
      (topForm m (t + 2) (by push_cast at h; omega))

/-- Dotted cups keep the coordinates. -/
theorem topForm_topStep {s : ℤ} (h : t + m = d) (hs : t = s + 2) (h' : s + (m + 2 : ℕ) = d)
    (v : G.obj (obj k t m)) :
    hG.topForm (m + 2) s h' (hG.topStep t s m h hs v) = hG.topForm m t h v := by
  subst hs
  rw [topForm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

open Classical in
/-- The coordinate on the vectors of the top degree, zero in the other degrees. -/
def top (t : ℤ) (m : ℕ) : G.obj (obj k t m) →ₗ[k] k :=
  if h : t + m = d then (hG.topForm m t h).toLinearMap else 0

/-- **The coordinates of the top degree are counts.** -/
theorem isTopCount : IsTopCount G hG.top where
  cup {t m m' a b} hm hm' v := by
    rw [top]
    split_ifs with h
    · rw [hG.eq_zero_of_lt (by omega) v, map_zero, map_zero]
    · rfl
  dotCup {t m m' a b} hm hm' v := by
    obtain rfl : m' = m + 2 := by omega
    rw [top, top]
    by_cases h : t + m = d
    · rw [dif_pos h, dif_pos (by push_cast; omega), hG.dotOn_cupOn_eq h rfl v a b hm]
      refine Eq.trans (congrArg _ ?_) (hG.topForm_topStep h (s := t - 2) (by omega)
        (by push_cast; omega) v)
      rw [dotOn_eq (b := m + 1) (by omega)]
      rfl
    · rw [dif_neg h, dif_neg (by push_cast; omega)]
      rfl

/-- A vector without counts is zero. -/
theorem eq_zero_of_counts (n : ℕ) : ∀ (t : ℤ) (v : G.obj (obj k t m)), t + m ≤ d + n →
    (∀ l, counts hG.top l t m v = 0) → v = 0 := by
  induction n with
  | zero =>
    intro t v ht hv
    rcases ht.lt_or_eq with h | h
    · exact hG.eq_zero_of_lt (by simpa using h) v
    · have := hv []
      rw [counts, top, dif_pos (by simpa using h)] at this
      exact (LinearEquiv.map_eq_zero_iff _).1 this
  | succ n ih =>
    intro t v ht hv
    by_cases h : t + m ≤ d + n
    · exact ih t v h hv
    · exact hG.eq_zero t m v (by omega) fun a =>
        ih _ _ (by push_cast at ht; omega) fun l => hv (a :: l)

/-- Counts vanish off the degree that the dots move to the top. -/
theorem counts_eq_zero_of_ne (l : List ℕ) : ∀ (t : ℤ) (v : G.obj (obj k t m)),
    t - 2 * l.length + m ≠ d → counts hG.top l t m v = 0 := by
  induction l with
  | nil =>
    intro t v h
    rw [counts, top, dif_neg (by simpa using h)]
    rfl
  | cons a l ih =>
    intro t v h
    refine ih (t - 2) _ fun h' => h ?_
    rw [← h']
    push_cast [List.length_cons]
    ring

end IsUnlinkLike

section Lists

variable {τ : ∀ (t : ℤ) (m : ℕ), G.obj (obj k t m) →ₗ[k] k}

/-- Counts do not see the order of the dots. -/
theorem counts_perm {l l' : List ℕ} (h : l.Perm l') :
    ∀ (t : ℤ) (v : G.obj (obj k t m)), counts τ l t m v = counts τ l' t m v := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons x _ ih => exact fun t v => ih _ _
  | swap x y l =>
    intro t v
    simp only [counts, LinearMap.comp_apply]
    rw [dotOn_comm]
  | trans _ _ ih ih' => exact fun t v => (ih t v).trans (ih' t v)

/-- Counts with a dot on no strand vanish. -/
theorem counts_eq_zero_of_mem {l : List ℕ} (ha : a ∈ l) (h : m ≤ a) (v : G.obj (obj k t m)) :
    counts τ l t m v = 0 := by
  rw [counts_perm (List.perm_cons_erase ha), counts, LinearMap.comp_apply, dotOn_eq_zero h,
    LinearMap.zero_apply, map_zero]

/-- Counts with two dots on a strand vanish. -/
theorem counts_eq_zero_of_not_nodup [G.Additive] {l : List ℕ} (hl : ¬ l.Nodup) :
    ∀ (t : ℤ) (v : G.obj (obj k t m)), counts τ l t m v = 0 := by
  induction l with
  | nil => exact absurd List.nodup_nil hl
  | cons a l ih =>
    intro t v
    by_cases ha : a ∈ l
    · rw [counts, LinearMap.comp_apply, counts_perm (List.perm_cons_erase ha), counts,
        LinearMap.comp_apply, dotOn_dotOn, map_zero]
    · exact ih (fun h => hl (List.nodup_cons.2 ⟨ha, h⟩)) _ _

/-- The strands off a set, which dots fill. -/
def strandsOff (x : Fin m → Bool) : List ℕ :=
  (Finset.univ.filter fun a => x a = false).toList.map Fin.val

/-- The strands off a set are those at which the value is `false`. -/
theorem mem_strandsOff {x : Fin m → Bool} {b : ℕ} :
    b ∈ strandsOff x ↔ ∃ h : b < m, x ⟨b, h⟩ = false := by
  simp only [strandsOff, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨a, ha, hb⟩ => hb ▸ ⟨a.2, ha⟩, fun ⟨h, hx⟩ => ⟨⟨b, h⟩, hx, rfl⟩⟩

/-- No strand is listed twice. -/
theorem nodup_strandsOff (x : Fin m → Bool) : (strandsOff x).Nodup :=
  (Finset.nodup_toList _).map Fin.val_injective

/-- The strands of a set and those off it are all strands. -/
theorem weight_add_length (x : Fin m → Bool) :
    Kirby.Pol.weight x + (strandsOff x).length = m := by
  rw [strandsOff, List.length_map, Finset.length_toList, Finset.card_filter, Kirby.Pol.weight,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (Fin.sum_const m 1 |>.trans (by simp))
  cases x a <;> rfl

end Lists

namespace IsUnlinkLike

variable {d : ℤ} (hG : IsUnlinkLike G d) [G.Additive] [Functor.Linear k G] [CharZero k]

/-- The counts of a vector, one for each monomial of the degree `d`. -/
def countVector (t : ℤ) (m : ℕ) : G.obj (obj k t m) →ₗ[k]
    ({x : Fin m → Bool // KirbyColour.monomialDegree t x = d} → k) :=
  LinearMap.pi fun x => counts hG.top (strandsOff x.1) t m

section Pairs

variable {G' : ShiftedDottedTL k ⥤ ModuleCat.{0} k} (hG' : IsUnlinkLike G' d) [G'.Additive]
  [Functor.Linear k G']

/-- The counts for the monomials of the degree give all counts. -/
theorem counts_eq_of_countVector {v : G.obj (obj k t m)} {v' : G'.obj (obj k t m)}
    (hv : hG.countVector t m v = hG'.countVector t m v') (l : List ℕ) :
    counts hG.top l t m v = counts hG'.top l t m v' := by
  by_cases hl : l.Nodup
  swap
  · rw [counts_eq_zero_of_not_nodup hl, counts_eq_zero_of_not_nodup hl]
  by_cases hm : ∀ a ∈ l, a < m
  swap
  · push Not at hm
    obtain ⟨a, ha, h⟩ := hm
    rw [counts_eq_zero_of_mem ha h, counts_eq_zero_of_mem ha h]
  by_cases hd : t - 2 * l.length + m = d
  swap
  · rw [hG.counts_eq_zero_of_ne l t v hd, hG'.counts_eq_zero_of_ne l t v' hd]
  let x : Fin m → Bool := fun a => decide (a.val ∉ l)
  have hp : l.Perm (strandsOff x) := (List.perm_ext_iff_of_nodup hl (nodup_strandsOff x)).2
    fun b => by
      rw [mem_strandsOff]
      simp only [x, decide_eq_false_iff_not, not_not]
      exact ⟨fun h => ⟨hm b h, h⟩, fun ⟨_, h⟩ => h⟩
  rw [counts_perm hp, counts_perm hp]
  refine congrFun hv ⟨x, ?_⟩
  have := weight_add_length x
  rw [← hp.length_eq] at this
  simp only [KirbyColour.monomialDegree]
  omega

/-- **The counts are coordinates.** -/
def countEquiv (t : ℤ) (m : ℕ) : G.obj (obj k t m) ≃ₗ[k]
    ({x : Fin m → Bool // KirbyColour.monomialDegree t x = d} → k) :=
  have := hG.finite t m
  LinearEquiv.ofInjectiveOfFinrankEq (hG.countVector t m)
    ((injective_iff_map_eq_zero _).2 fun v hv =>
      hG.eq_zero_of_counts (t + m - d).toNat t v (by omega) fun l =>
        (hG.counts_eq_of_countVector hG (hv.trans (map_zero _).symm) l).trans (map_zero _))
    ((hG.finrank_eq t m).trans (Module.finrank_fintype_fun_eq_card k).symm)

include hG hG' in
/-- **A functor with the ranks of an unlink and no classes killed by all dots below the top degree
is determined up to isomorphism.** -/
theorem nonempty_iso : Nonempty (G ≅ G') := by
  have key : ∀ X : ShiftedDottedTL k, ∃ e : G.obj X ≅ G'.obj X, ∀ t m (h : X = obj k t m) l
      (v : G.obj X), counts hG'.top l t m ((G'.map (eqToHom h)).hom (e.hom.hom v)) =
        counts hG.top l t m ((G.map (eqToHom h)).hom v) := by
    intro X
    obtain ⟨t, m, rfl⟩ := KirbyColour.exists_obj_eq X
    refine ⟨((hG.countEquiv t m).trans (hG'.countEquiv t m).symm).toModuleIso,
      fun t' m' h l v => ?_⟩
    obtain ⟨rfl, rfl⟩ := obj_inj h
    rw [eqToHom_refl, G.map_id, G'.map_id]
    exact hG'.counts_eq_of_countVector hG
      ((hG'.countEquiv t m).apply_symm_apply (hG.countEquiv t m v)) l
  choose e he using key
  refine ⟨NatIso.ofComponents e fun {X Y} f => ?_⟩
  obtain ⟨t, m, rfl⟩ := KirbyColour.exists_obj_eq X
  obtain ⟨s, n, rfl⟩ := KirbyColour.exists_obj_eq Y
  refine ModuleCat.hom_ext (LinearMap.ext fun v => sub_eq_zero.1 <|
    hG'.eq_zero_of_counts (s + n - d).toNat s _ (by omega) fun l => ?_)
  have h₁ := he _ t m rfl
  have h₂ := he _ s n rfl l ((G.map f).hom v)
  simp only [eqToHom_refl, G.map_id, G'.map_id, ModuleCat.hom_id, LinearMap.id_apply] at h₁ h₂
  rw [map_sub, sub_eq_zero]
  exact h₂.trans (counts_map hG.isTopCount hG'.isTopCount f v _ (fun l => (h₁ l v).symm) l)

end Pairs

end IsUnlinkLike

end FurtherNotions.DotFunctor

end
