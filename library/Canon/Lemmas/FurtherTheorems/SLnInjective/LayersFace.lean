/-
The functions of the tangle over one face form modules on which tangles and vertices act.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRow
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSkein
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Functions of the tangle over one face

A function of the tangle over one face that satisfies the relations for trivalent vertices gives
further functions: the tangle is put on top of a given one with vertices below. These functions form
modules, one for every word, on which framed tangles and new vertices act, and the relations hold
for the actions.

## Main definitions

* `FurtherTheorems.SLnInjective.FaceTangle.extend`: a tangle on top of another one with vertices.
* `FurtherTheorems.SLnInjective.faceFamilies`: the modules of functions.
* `FurtherTheorems.SLnInjective.faceFunctor`: the actions.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceFunctional.exists_webFunctor`: a function with the relations is
  an evaluation of a functor with vertices.
-/

open CategoryTheory MonoidalCategory TangleB

universe u w

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' b b' d d' e e' m m' r s t : List Bool}

/-! ### Nested cups -/

/-- Three nested cups in two forms. -/
theorem nestedCups_three_eq_threeCups (x : Bool) : nestedCups x 3 = threeCups x := by
  have h (e : List Bool) (f : FT.of [] ⟶ FT.of e) : FT.of [x] ◁ (f ▷ FT.of [!x]) =
      put f [x] [!x] (rfl : [x, !x] = _) (by simp : [x] ++ (e ++ [!x]) = _) :=
    eq_of_heq ((putRight_putLeft f [x] [!x]).symm.trans (heq_put ..).symm)
  have h₁ : nestedCups x 3 = cupOf x ≫ put (cupOf x ≫ put (cupOf x) [x] [!x] rfl rfl) [x] [!x]
      rfl rfl :=
    (nestedCups_three x).trans (congrArg (cupOf x ≫ ·) ((h _ _).trans (congrArg
      (fun f => put (cupOf x ≫ f) [x] [!x] rfl rfl) (h _ _))))
  rw [h₁, put_comp', put_put]
  rfl

/-! ### Tangles on top of tangles with vertices -/

namespace FaceTangle

/-- The tangle `T` on top of a tangle `g`, with the row `r` of vertices below `g`. -/
def extend (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (T : FaceTangle 3 t) : FaceTangle 3 s :=
  ⟨r ++ T.1, put g [] (fans 3 T.1) (by simp [h, fans]) rfl ≫ T.2⟩

/-- A tangle with another name for its row of vertices. -/
theorem mk_congr {v v' : List Bool} (h : v = v') (f : FT.of (s ++ fans 3 v) ⟶ FT.of []) :
    (⟨v, f⟩ : FaceTangle 3 s) =
      ⟨v', eqToHom (congrArg (fun v => FT.of (s ++ fans 3 v)) h.symm) ≫ f⟩ := by
  subst h
  exact congrArg (Sigma.mk v) (Category.id_comp _).symm

/-- Two tangles below a third one. -/
theorem extend_extend (r r' : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (h' : m' = t ++ fans 3 r') (g' : FT.of m' ⟶ FT.of e) (T : FaceTangle 3 e) :
    extend r h g (extend r' h' g' T) = extend (r ++ r') (m := m ++ fans 3 r') (by simp [h, fans])
      (put g [] (fans 3 r') rfl h' ≫ g') T := by
  subst h h'
  rw [extend, extend, extend, mk_congr (List.append_assoc r r' T.1).symm]
  refine congrArg (Sigma.mk _) ?_
  simp only [put_comp', ← Category.assoc]
  rw [eqToHom_put, put_put]
  exact congrArg (· ≫ T.2) (comp_eq_comp _ _ _ _ (by simp [fans])
    (heq_put_put _ _ _ _ _ rfl (by simp [fans])) (heq_put_put _ _ _ _ _ rfl rfl))

/-- Vertical strands below a tangle. -/
theorem extend_id (h : s = s ++ fans 3 []) (T : FaceTangle 3 s) :
    extend [] h (𝟙 (FT.of s)) T = T := by
  rw [extend, put_id]
  exact congrArg (Sigma.mk T.1) (Category.id_comp _)

/-- Composites of tangles below a tangle. -/
theorem extend_comp (h : s = s ++ fans 3 []) (h' : t = t ++ fans 3 []) (f : FT.of s ⟶ FT.of t)
    (g : FT.of t ⟶ FT.of r) (T : FaceTangle 3 r) :
    extend [] h (f ≫ g) T = extend [] h f (extend [] h' g T) := by
  rw [extend, put_comp', Category.assoc]
  rfl

/-- A tangle between strands and another tangle below a tangle. -/
theorem extend_extend_put (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (k : FT.of d ⟶ FT.of e) (ht : t = a ++ d ++ b) (hr : m' = a ++ e ++ b)
    (T : FaceTangle 3 m') :
    extend r h g (extend [] (by simp [fans]) (put k a b ht hr) T) =
      ⟨r ++ T.1, put g [] (fans 3 T.1) (by simp [h, fans]) rfl ≫
        put k a (b ++ fans 3 T.1) (by simp [ht]) (by simp [hr]) ≫ T.2⟩ :=
  congrArg (fun f => (⟨r ++ T.1, put g [] (fans 3 T.1) _ rfl ≫ f ≫ T.2⟩ : FaceTangle 3 s))
    (put_put k ht hr [] (fans 3 T.1) rfl rfl)

/-- A new vertex and a tangle below a tangle. -/
theorem extend_extend_id (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (x : Bool) (ht : e = t ++ [x, x, x]) (T : FaceTangle 3 e) :
    extend r h g (extend [x] ht (𝟙 (FT.of e)) T) = ⟨r ++ x :: T.1,
      put g [] ([x, x, x] ++ fans 3 T.1) (by simp [h, fans]) (by simp [ht]) ≫ T.2⟩ := by
  refine congrArg (Sigma.mk _) ((congrArg (_ ≫ ·) (congrArg (· ≫ T.2)
    (put_id [] (fans 3 T.1) _ rfl))).trans ?_)
  rw [← Category.assoc]
  exact congrArg (· ≫ T.2) (put_comp_eqToHom g _ _ _)

/-- A new vertex and two tangles below a tangle. -/
theorem extend_extend_id_put (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (x : Bool) (ht : e = t ++ [x, x, x]) (k : FT.of d ⟶ FT.of d') (he : e = a ++ d ++ b)
    (he' : e' = a ++ d' ++ b) (T : FaceTangle 3 e') :
    extend r h g (extend [x] ht (𝟙 (FT.of e)) (extend [] (by simp [fans]) (put k a b he he') T)) =
      ⟨r ++ x :: T.1, put g [] ([x, x, x] ++ fans 3 T.1) (by simp [h, fans])
        (by simp [ht] : e ++ fans 3 T.1 = _) ≫
          put k a (b ++ fans 3 T.1) (by simp [he]) (by simp [he']) ≫ T.2⟩ := by
  refine (extend_extend_id r h g x ht (extend [] (by simp [fans]) (put k a b he he') T)).trans
    (congrArg (Sigma.mk (r ++ x :: T.1)) ?_)
  exact congrArg (_ ≫ ·) (congrArg (· ≫ T.2) (put_put k he he' [] (fans 3 T.1) rfl rfl))

/-- Two new vertices and a tangle below a tangle. -/
theorem extend_extend_id_id (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (x y : Bool) (ht : e = t ++ [x, x, x]) (he : e' = e ++ [y, y, y]) (T : FaceTangle 3 e') :
    extend r h g (extend [x] ht (𝟙 (FT.of e)) (extend [y] he (𝟙 (FT.of e')) T)) =
      ⟨r ++ x :: y :: T.1, put g [] ([x, x, x] ++ ([y, y, y] ++ fans 3 T.1)) (by simp [h, fans])
        (by simp [ht, he]) ≫ T.2⟩ := by
  refine (extend_extend_id r h g x ht (extend [y] he (𝟙 (FT.of e')) T)).trans
    (congrArg (Sigma.mk (r ++ x :: y :: T.1)) ((congrArg (_ ≫ ·) (congrArg (· ≫ T.2)
      (put_id [] (fans 3 T.1) _ rfl))).trans ?_))
  rw [← Category.assoc]
  exact congrArg (· ≫ T.2) (put_comp_eqToHom g _ _ _)

/-- Two new vertices and two tangles below a tangle. -/
theorem extend_extend_id_id_put (r : List Bool) (h : m = s ++ fans 3 r) (g : FT.of m ⟶ FT.of t)
    (x y : Bool) (ht : m' = t ++ [x, x, x]) (hm : e = m' ++ [y, y, y]) (k : FT.of d ⟶ FT.of d')
    (he : e = a ++ d ++ b) (he' : e' = a ++ d' ++ b) (T : FaceTangle 3 e') :
    extend r h g (extend [x] ht (𝟙 (FT.of m')) (extend [y] hm (𝟙 (FT.of e))
      (extend [] (by simp [fans]) (put k a b he he') T))) =
        ⟨r ++ x :: y :: T.1, put g [] ([x, x, x] ++ ([y, y, y] ++ fans 3 T.1)) (by simp [h, fans])
          (by simp [ht, hm] : e ++ fans 3 T.1 = _) ≫
            put k a (b ++ fans 3 T.1) (by simp [he]) (by simp [he']) ≫ T.2⟩ := by
  refine (extend_extend_id_id r h g x y ht hm (extend [] (by simp [fans])
    (put k a b he he') T)).trans (congrArg (Sigma.mk (r ++ x :: y :: T.1)) ?_)
  exact congrArg (_ ≫ ·) (congrArg (· ≫ T.2) (put_put k he he' [] (fans 3 T.1) rfl rfl))

/-- A tangle beside a new vertex. -/
theorem extend_id_extend_put (g : FT.of s ⟶ FT.of t) (x : Bool) (h : e = s ++ [x, x, x])
    (h' : e' = t ++ [x, x, x]) (T : FaceTangle 3 e') :
    extend [x] h (𝟙 (FT.of e)) (extend [] (by simp [fans]) (put g [] [x, x, x] h h') T) =
        extend [] (by simp [fans]) g (extend [x] h' (𝟙 (FT.of e')) T) := by
  have h₁ : put (𝟙 (FT.of e)) [] (fans 3 T.1) (by simp [h, fans] : s ++ fans 3 (x :: T.1) = _)
      rfl ≫ put (put g [] [x, x, x] h h') [] (fans 3 T.1) rfl rfl ≫ T.2 =
        put g [] ([x, x, x] ++ fans 3 T.1) (by simp [fans]) (by simp [h']) ≫ T.2 := by
    rw [put_id, put_put, ← Category.assoc, eqToHom_put]
    rfl
  exact (congrArg (Sigma.mk (x :: T.1)) h₁).trans (extend_extend_id [] _ g x h' T).symm

/-- Three tangles below a tangle. -/
theorem extend_extend_put_put {d₁ e₁ a₁ b₁ m₁ : List Bool} (r : List Bool) (h : m = s ++ fans 3 r)
    (g : FT.of m ⟶ FT.of t) (k : FT.of d ⟶ FT.of e) (ht : t = a ++ d ++ b)
    (hm : m' = a ++ e ++ b) (k' : FT.of d₁ ⟶ FT.of e₁) (hm' : m' = a₁ ++ d₁ ++ b₁)
    (hm₁ : m₁ = a₁ ++ e₁ ++ b₁) (T : FaceTangle 3 m₁) :
    extend r h g (extend [] (by simp [fans]) (put k a b ht hm)
      (extend [] (by simp [fans]) (put k' a₁ b₁ hm' hm₁) T)) =
        ⟨r ++ T.1, put g [] (fans 3 T.1) (by simp [h, fans]) rfl ≫
          put k a (b ++ fans 3 T.1) (by simp [ht]) (by simp [hm] : m' ++ fans 3 T.1 = _) ≫
            put k' a₁ (b₁ ++ fans 3 T.1) (by simp [hm']) (by simp [hm₁]) ≫ T.2⟩ := by
  refine (extend_extend_put r h g k ht hm (extend [] (by simp [fans])
    (put k' a₁ b₁ hm' hm₁) T)).trans (congrArg (Sigma.mk (r ++ T.1)) ?_)
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ T.2)
    (put_put k' hm' hm₁ [] (fans 3 T.1) rfl rfl)))

end FaceTangle

variable {R : Type u} {Q : Type w} [CommRing R] [AddCommGroup Q] [Module R Q]

/-! ### The skein relations between vertical strands -/

attribute [local instance] FT.strandPairing FT.strandPairing'

variable {p : Rˣ} {c : Fin 3 → List Bool}

namespace IsFaceFunctional

variable {L : FaceTangle 3 (portWord c) → Q} (hL : IsFaceFunctional p c L)

include hL

/-- The crossing relation between vertical strands. -/
theorem crossing_put (v : List Bool) (x : Bool) (k : FT.of (portWord c ++ fans 3 v) ⟶ FT.of m)
    (h : m = a ++ [x, x] ++ b) (f : FT.of m ⟶ FT.of []) :
    (p : R) • L ⟨v, k ≫ put (front [x] [x]) a b h h ≫ f⟩ -
      ((p⁻¹ : Rˣ) : R) • L ⟨v, k ≫ put (back [x] [x]) a b h h ≫ f⟩ =
        (((p ^ 3 : Rˣ) : R) - (((p ^ 3)⁻¹ : Rˣ) : R)) • L ⟨v, k ≫ f⟩ :=
  (hL.skein v x).crossing_put k h f

/-- The value of a kink between vertical strands. -/
theorem kink_put (v : List Bool) (x : Bool) (k : FT.of (portWord c ++ fans 3 v) ⟶ FT.of m)
    (h : m = a ++ [x] ++ b) (f : FT.of m ⟶ FT.of []) :
    L ⟨v, k ≫ put (curl x) a b h h ≫ f⟩ = ((p ^ 8 : Rˣ) : R) • L ⟨v, k ≫ f⟩ := by
  simpa using (hL.skein v x).curl_put k h f

/-- The value of a circle between vertical strands. -/
theorem circle_put (v : List Bool) (x : Bool) (k : FT.of (portWord c ++ fans 3 v) ⟶ FT.of m)
    (h : m = a ++ [] ++ b) (f : FT.of m ⟶ FT.of []) :
    L ⟨v, k ≫ put ((FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) ≫
      (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])) a b h h ≫ f⟩ =
        (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • L ⟨v, k ≫ f⟩ := by
  have h₁ : (-1) ^ (3 - 1) * ∑ k ∈ Finset.range 3,
      (((p ^ 3) ^ (((3 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) : Rˣ) : R) =
        ((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R) := by
    have h₂ : (p ^ 3) ^ (2 : ℤ) = p ^ 6 := by rw [zpow_ofNat, ← pow_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show ((3 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = 2 by norm_num,
      show ((3 : ℕ) : ℤ) - 1 - 2 * ((1 : ℕ) : ℤ) = 0 by norm_num,
      show ((3 : ℕ) : ℤ) - 1 - 2 * ((2 : ℕ) : ℤ) = -2 by norm_num, zpow_neg, h₂, zpow_zero,
      Units.val_one]
    norm_num
  rw [← h₁]
  refine (congrArg (fun t => L ⟨v, k ≫ t ≫ f⟩) (put_comp' (cupOf x) (capOf x) a b h h)).trans ?_
  rw [Category.assoc]
  exact (hL.skein v x).circle_put k h rfl f

/-- A crossing of the strands of a vertex, on top of another tangle. -/
theorem legs_put (v v' : List Bool) (x : Bool) {i j : ℕ} (hij : i + j = 1)
    (k : FT.of m ⟶ FT.of s) (hm : m = portWord c ++ fans 3 v) (ha : a = s ++ List.replicate i x)
    (hb : b = List.replicate j x ++ fans 3 v') (h : t = a ++ [x, x] ++ b)
    (h' : t = [] ++ s ++ ([x, x, x] ++ fans 3 v')) (f : FT.of t ⟶ FT.of []) :
    L ⟨v ++ x :: v', put k [] ([x, x, x] ++ fans 3 v') (by simp [hm, fans]) h' ≫
      put (front [x] [x]) a b h h ≫ f⟩ =
        (-(((p ^ 4)⁻¹ : Rˣ) : R)) • L ⟨v ++ x :: v',
          put k [] ([x, x, x] ++ fans 3 v') (by simp [hm, fans]) h' ≫ f⟩ := by
  subst hm ha hb
  have hx : [x, x, x] ++ fans 3 v' =
      List.replicate i x ++ [x, x] ++ (List.replicate j x ++ fans 3 v') := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · rfl
    · rfl
  have hv : portWord c ++ fans 3 (v ++ x :: v') = portWord c ++ fans 3 v ++ List.replicate i x ++
      [x, x] ++ (List.replicate j x ++ fans 3 v') := by
    have : fans 3 (v ++ x :: v') = fans 3 v ++ ([x, x, x] ++ fans 3 v') := by simp [fans]
    rw [this, hx]
    simp only [List.append_assoc]
  have h₁ := hL.legs v v' x i j hv
    (put k [] ([x, x, x] ++ fans 3 v') (by simp [fans]) h' ≫ f)
  refine .trans ?_ h₁
  refine congrArg (fun f => L ⟨v ++ x :: v', f⟩) ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f) ?_
  exact put_comm k (front [x] [x]) (List.replicate i x) hx rfl rfl hx

/-- A vertex that passes in front of its neighbour, on top of another tangle. -/
theorem exchange_put (v v' : List Bool) (x y : Bool) (k : FT.of m ⟶ FT.of s)
    (hm : m = portWord c ++ fans 3 v) (h : e = s ++ ([x, x, x] ++ [y, y, y]) ++ fans 3 v')
    (h' : t = s ++ ([y, y, y] ++ [x, x, x]) ++ fans 3 v') (f : FT.of t ⟶ FT.of []) :
    L ⟨v ++ x :: y :: v', put k [] ([x, x, x] ++ ([y, y, y] ++ fans 3 v')) (by simp [hm, fans])
      (by simp [h]) ≫ put (front [x, x, x] [y, y, y]) s (fans 3 v') h h' ≫ f⟩ =
        L ⟨v ++ y :: x :: v', put k [] ([y, y, y] ++ ([x, x, x] ++ fans 3 v'))
          (by simp [hm, fans]) (by simp [h']) ≫ f⟩ := by
  subst hm
  refine .trans ?_ (hL.exchange v v' x y (put k [] ([y, y, y] ++ ([x, x, x] ++ fans 3 v'))
    (by simp [fans]) (by simp [h']) ≫ f))
  refine congrArg (fun f => L ⟨v ++ x :: y :: v', f⟩) ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f) ?_
  exact put_comm k (front [x, x, x] [y, y, y]) [] (by simp) (by simp) (by simp [fans])
    (by simp)

/-- A sink next to a source, on top of another tangle. -/
theorem sinkSource_put (v v' : List Bool) (x : Bool) (k : FT.of m ⟶ FT.of s)
    (hm : m = portWord c ++ fans 3 v)
    (h : t = s ++ ([x, x, x] ++ [!x, !x, !x]) ++ fans 3 v')
    (h' : t = s ++ [x, x, x] ++ ([!x, !x, !x] ++ fans 3 v')) (f : FT.of t ⟶ FT.of []) :
    L ⟨v ++ x :: (!x) :: v', put k [] ([x, x, x] ++ ([!x, !x, !x] ++ fans 3 v'))
      (by simp [hm, fans]) (by simp [h]) ≫ f⟩ = braidSum (T := FT.of [x, x, x]) (p : R)
        (put (front [x] [x]) [] [x] rfl rfl) (put (front [x] [x]) [x] [] rfl rfl) fun g =>
          L ⟨v ++ v', put k [] (fans 3 v') (by simp [hm, fans]) (rfl : s ++ fans 3 v' = _) ≫
            put (threeCups x) s (fans 3 v') (by simp) h ≫
              put g s ([!x, !x, !x] ++ fans 3 v') h' h' ≫ f⟩ := by
  subst hm
  have h₁ : put (front [x] [x]) [] [x] (rfl : [x, x, x] = _) rfl = fanCrossing x ▷ FT.of [x] :=
    put_nil_left _ _ rfl rfl
  have h₂ : put (front [x] [x]) [x] [] (rfl : [x, x, x] = _) rfl = FT.of [x] ◁ fanCrossing x :=
    put_nil_right _ _ rfl rfl
  rw [h₁, h₂, ← sum_permBraid_three]
  refine (hL.sinkSource v v' x _).trans (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  refine congrArg (fun f => L ⟨v ++ v', f⟩) ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ f) ?_
  rw [nestedCups_three_eq_threeCups, Category.assoc]
  refine (put_comm k (threeCups x ≫ putRight (permBraid x σ) (List.replicate 3 !x)) []
    (a := []) (a' := s) (b := fans 3 v') (hs := by simp [fans]) (ht := rfl) (ht' := by simp)
      (hr := h) (by simp) (by simp) (by simp) (by simp)).symm.trans (congrArg (_ ≫ ·) ?_)
  refine (put_comp' _ _ s (fans 3 v') (by simp) h).trans ?_
  have h₁ : (putRight (permBraid x σ) (List.replicate 3 !x) :
      FT.of ([x, x, x] ++ [!x, !x, !x]) ⟶ FT.of ([x, x, x] ++ [!x, !x, !x])) =
        put (permBraid x σ) [] [!x, !x, !x] rfl rfl := (put_nil_left _ _ rfl rfl).symm
  refine comp_eq_comp _ _ _ _ h.symm (heq_put_put _ _ _ _ _ rfl rfl) ?_
  rw [h₁, put_put]
  exact heq_put_put _ _ _ _ _ (by simp) rfl

end IsFaceFunctional

/-! ### The functor -/

variable (R) in
/-- The functions of the tangle over one face that come from `L` by tangles and vertices below. -/
def faceFamilies (L : FaceTangle 3 a → Q) (t : List Bool) : Submodule R (FaceTangle 3 t → Q) :=
  Submodule.span R {φ | ∃ (r m : List Bool) (h : m = a ++ fans 3 r) (g : FT.of m ⟶ FT.of t),
    φ = fun T => L (.extend r h g T)}

/-- One more tangle with vertices below. -/
theorem faceFamilies_le_comap (L : FaceTangle 3 a → Q) (r : List Bool) (h : m = s ++ fans 3 r)
    (g : FT.of m ⟶ FT.of t) : faceFamilies R L s ≤
      (faceFamilies R L t).comap (LinearMap.funLeft R Q (FaceTangle.extend r h g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r', m', h', g', rfl⟩
  exact Submodule.subset_span ⟨r' ++ r, m' ++ fans 3 r, by simp [h', fans], _,
    funext fun T => congrArg L (FaceTangle.extend_extend r' r h' g' h g T)⟩

variable (R) in
/-- Functions after one more tangle with vertices below. -/
def faceMap (L : FaceTangle 3 a → Q) (r : List Bool) (h : m = s ++ fans 3 r)
    (g : FT.of m ⟶ FT.of t) : faceFamilies R L s →ₗ[R] faceFamilies R L t :=
  (LinearMap.funLeft R Q (FaceTangle.extend r h g)).restrict
    fun _ hφ => faceFamilies_le_comap L r h g hφ

/-- Linear maps between the functions agree if they agree on the functions that come from `L`. -/
theorem faceMap_ext {L : FaceTangle 3 a → Q}
    {A B : ModuleCat.of R (faceFamilies R L s) ⟶ ModuleCat.of R (faceFamilies R L t)}
    (h : ∀ φ : faceFamilies R L s, (∃ (r m : List Bool) (h : m = a ++ fans 3 r)
      (g : FT.of m ⟶ FT.of s), ∀ T, φ.1 T = L (.extend r h g T)) →
        ∀ T, (A.hom φ).1 T = (B.hom φ).1 T) : A = B := by
  refine ModuleCat.hom_ext (LinearMap.ext_on (Submodule.span_span_coe_preimage (R := R)) ?_)
  rintro φ ⟨r, m, h', g, hφ⟩
  exact Subtype.ext (funext (h φ ⟨r, m, h', g, congrFun hφ⟩))

/-- Framed tangles and new vertices act on the functions of the tangle over one face. -/
def faceFunctor {L : FaceTangle 3 (portWord c) → Q} (hL : IsFaceFunctional p c L) :
    WebFunctor p (ModuleCat.{w} R) where
  obj t := ModuleCat.of R (faceFamilies R L t)
  map {s t} g := ModuleCat.ofHom (faceMap R L [] (by simp [fans]) g)
  create {s t} x h := ModuleCat.ofHom (faceMap R L [x] h (𝟙 (FT.of t)))
  map_id s := faceMap_ext fun φ _ T => congrArg φ.1 (FaceTangle.extend_id _ T)
  map_comp f g := faceMap_ext fun φ _ T => congrArg φ.1 (FaceTangle.extend_comp _ _ f g T)
  create_natural {s s' t t'} x h h' g := by
    exact faceMap_ext fun φ _ T => congrArg φ.1 (FaceTangle.extend_id_extend_put g x h h' T).symm
  crossing {s a b} x h := by
    refine faceMap_ext ?_
    rintro φ ⟨r, m, h', g, hφ⟩ T
    change (p : R) • φ.1 (.extend [] (by simp [fans]) (put (front [x] [x]) a b h h) T) -
      ((p⁻¹ : Rˣ) : R) • φ.1 (.extend [] (by simp [fans]) (put (back [x] [x]) a b h h) T) =
        (((p ^ 3 : Rˣ) : R) - (((p ^ 3)⁻¹ : Rˣ) : R)) • φ.1 T
    rw [hφ, hφ, hφ, FaceTangle.extend_extend_put, FaceTangle.extend_extend_put]
    exact hL.crossing_put (r ++ T.1) x (put g [] (fans 3 T.1) (by simp [h', fans]) rfl) _ T.2
  kink {s a b} x h := by
    refine faceMap_ext ?_
    rintro φ ⟨r, m, h', g, hφ⟩ T
    change φ.1 (.extend [] (by simp [fans]) (put (curl x) a b h h) T) =
      ((p ^ 8 : Rˣ) : R) • φ.1 T
    rw [hφ, hφ, FaceTangle.extend_extend_put]
    exact hL.kink_put (r ++ T.1) x (put g [] (fans 3 T.1) (by simp [h', fans]) rfl) _ T.2
  circle {s a b} x h := by
    refine faceMap_ext ?_
    rintro φ ⟨r, m, h', g, hφ⟩ T
    change φ.1 (.extend [] (by simp [fans]) (put _ a b h h) T) =
      (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • φ.1 T
    rw [hφ, hφ, FaceTangle.extend_extend_put]
    exact hL.circle_put (r ++ T.1) x (put g [] (fans 3 T.1) (by simp [h', fans]) rfl) _ T.2
  create_crossing_left {s t} x h := by
    refine faceMap_ext ?_
    rintro φ ⟨r, m, h', g, hφ⟩ T
    change φ.1 (.extend [x] h (𝟙 (FT.of t)) (.extend [] (by simp [fans]) (put (front [x] [x]) s [x]
      (by simp [h]) (by simp [h])) T)) =
        (-(((p ^ 4)⁻¹ : Rˣ) : R)) • φ.1 (.extend [x] h (𝟙 (FT.of t)) T)
    rw [hφ, hφ, FaceTangle.extend_extend_id_put, FaceTangle.extend_extend_id]
    exact hL.legs_put r T.1 x (i := 0) (j := 1) rfl g h' (by simp) rfl _ _ T.2
  create_crossing_right {s t} x h := by
    refine faceMap_ext ?_
    rintro φ ⟨r, m, h', g, hφ⟩ T
    change φ.1 (.extend [x] h (𝟙 (FT.of t)) (.extend [] (by simp [fans])
      (put (front [x] [x]) (s ++ [x]) [] (by simp [h]) (by simp [h])) T)) =
        (-(((p ^ 4)⁻¹ : Rˣ) : R)) • φ.1 (.extend [x] h (𝟙 (FT.of t)) T)
    rw [hφ, hφ, FaceTangle.extend_extend_id_put, FaceTangle.extend_extend_id]
    exact hL.legs_put r T.1 x (i := 1) (j := 0) rfl g h' rfl rfl _ _ T.2
  create_create {s t r e m} x y h h₁ h' h₂ := by
    refine faceMap_ext ?_
    rintro φ ⟨r₀, m₀, h₀, g, hφ⟩ T
    have h₃ : e = s ++ ([x, x, x] ++ [y, y, y]) ++ [] := by simp [h, h₁]
    have h₄ : m = s ++ ([y, y, y] ++ [x, x, x]) ++ [] := by simp [h', h₂]
    change φ.1 (.extend [x] h (𝟙 (FT.of t)) (.extend [y] h₁ (𝟙 (FT.of e)) (.extend []
      (by simp [fans]) (put (front [x, x, x] [y, y, y]) s [] h₃ h₄) T))) =
        φ.1 (.extend [y] h' (𝟙 (FT.of r)) (.extend [x] h₂ (𝟙 (FT.of m)) T))
    rw [hφ, hφ, FaceTangle.extend_extend_id_id_put, FaceTangle.extend_extend_id_id]
    exact hL.exchange_put r₀ T.1 x y g h₀ _ _ T.2
  create_create_not {s t r} x h h' h₁ h₂ := by
    refine faceMap_ext ?_
    rintro φ ⟨r₀, m₀, h₀, g, hφ⟩ T
    have h₃ : r = s ++ ([x, x, x] ++ [!x, !x, !x]) ++ [] := by simp [h₁]
    have h₄ : r = s ++ [x, x, x] ++ [!x, !x, !x] := by simp [h₁]
    let K (T : FaceTangle 3 r) : FaceTangle 3 s :=
      .extend (m := s) [] (by simp [fans]) (put (threeCups x) s [] (by simp) h₃) T
    let Y (f : FT.of r ⟶ FT.of r) (T : FaceTangle 3 r) : FaceTangle 3 r :=
      .extend [] (by simp [fans]) f T
    let X₁ : FT.of r ⟶ FT.of r := put (front [x] [x]) s _ h₁ h₁
    let X₂ : FT.of r ⟶ FT.of r := put (front [x] [x]) (s ++ [x]) _ h₂ h₂
    change φ.1 (.extend [x] h (𝟙 (FT.of t)) (.extend [!x] h' (𝟙 (FT.of r)) T)) =
      (-((p ^ 9 : Rˣ) : R)) • ((φ.1 (K T) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • φ.1 (K (Y X₁ T))) +
        (-(((p ^ 2)⁻¹ : Rˣ) : R)) • (φ.1 (K (Y X₂ T)) +
          (-(((p ^ 2)⁻¹ : Rˣ) : R)) • φ.1 (K (Y X₁ (Y X₂ T)))) +
        (((p ^ 4)⁻¹ : Rˣ) : R) • (φ.1 (K (Y X₂ (Y X₁ T))) +
          (-(((p ^ 2)⁻¹ : Rˣ) : R)) • φ.1 (K (Y X₁ (Y X₂ (Y X₁ T))))))
    have hY (f f' : FT.of r ⟶ FT.of r) (T : FaceTangle 3 r) : Y f (Y f' T) = Y (f ≫ f') T :=
      (FaceTangle.extend_comp _ _ f f' T).symm
    have hm (f : FT.of [x, x, x] ⟶ FT.of [x, x, x]) :
        φ.1 (K (Y (put f s [!x, !x, !x] h₄ h₄) T)) = L ⟨r₀ ++ T.1,
          put g [] (fans 3 T.1) (by simp [h₀, fans]) (rfl : s ++ fans 3 T.1 = _) ≫
            put (threeCups x) s (fans 3 T.1) (by simp) (by simp [h₃] : r ++ fans 3 T.1 = _) ≫
              put f s ([!x, !x, !x] ++ fans 3 T.1) (by simp [h₄]) (by simp [h₄]) ≫ T.2⟩ :=
      (hφ _).trans (congrArg L (FaceTangle.extend_extend_put_put ..))
    have hX₁ : X₁ = put (put (front [x] [x]) [] [x] (rfl : [x, x, x] = _) rfl) s [!x, !x, !x] h₄
        h₄ := by
      rw [put_put]
      exact eq_of_heq (heq_put_put _ _ _ _ _ (by simp) rfl)
    have hX₂ : X₂ = put (put (front [x] [x]) [x] [] (rfl : [x, x, x] = _) rfl) s [!x, !x, !x] h₄
        h₄ := by
      rw [put_put]
      rfl
    have hT : Y (put (𝟙 (FT.of [x, x, x])) s [!x, !x, !x] h₄ h₄) T = T := by
      rw [put_id, eqToHom_refl]
      exact FaceTangle.extend_id _ T
    have h₅ := (hφ _).trans ((congrArg L (FaceTangle.extend_extend_id_id r₀ h₀ g x (!x) h h'
      T)).trans (hL.sinkSource_put r₀ T.1 x g h₀ (t := r ++ fans 3 T.1) (by simp [h₁])
        (by simp [h₁]) T.2))
    simp only [← hm] at h₅
    rw [h₅, braidSum, hT, hX₁, hX₂]
    simp only [hY, put_comp]
    have hp (k : ℕ) : (p : R) ^ k * ((p⁻¹ : Rˣ) : R) ^ k = 1 := by
      rw [← mul_pow, p.mul_inv, one_pow]
    match_scalars
    · rfl
    · linear_combination -(p : R) ^ 7 * hp 2
    · linear_combination -(p : R) ^ 7 * hp 2
    · linear_combination (p : R) ^ 5 * hp 4
    · linear_combination (p : R) ^ 5 * hp 4
    · linear_combination -(p : R) ^ 3 * hp 6

/-- The vertices of a row below a tangle. -/
theorem faceFunctor_row {L : FaceTangle 3 (portWord c) → Q} (hL : IsFaceFunctional p c L)
    (r : List Bool) (h : t = s ++ fans 3 r) (φ : faceFamilies R L s) (T : FaceTangle 3 t) :
    (((faceFunctor hL).row r s t h).hom φ).1 T = φ.1 ⟨r ++ T.1,
      eqToHom (congrArg FT.of (by simp [h, fans])) ≫ T.2⟩ := by
  induction r generalizing s with
  | nil =>
    refine congrArg φ.1 (congrArg (Sigma.mk T.1) (congrArg (· ≫ T.2) ?_))
    exact put_of_eq (by simp [h, fans]) _ _ _ _
  | cons x r ih =>
    refine (ih (s := s ++ [x, x, x]) (by simp [h, fans]) _).trans (congrArg φ.1 ?_)
    refine congrArg (Sigma.mk (x :: r ++ T.1)) ?_
    refine (congrArg (· ≫ _) (put_id [] (fans 3 (r ++ T.1)) _ _)).trans ?_
    rw [← Category.assoc, eqToHom_trans]

/-- **The functions of the tangle over one face** come from a functor with vertices. -/
theorem IsFaceFunctional.exists_webFunctor {L : FaceTangle 3 (portWord c) → Q}
    (hL : IsFaceFunctional p c L) :
    ∃ (F : WebFunctor p (ModuleCat.{w} R)) (φ : F.obj (portWord c)) (e : F.obj [] →ₗ[R] Q),
      (∀ r f, e ((F.row r _ _ rfl ≫ F.map f).hom φ) = L ⟨r, f⟩) ∧
      ∀ (t : List Bool) (ψ : F.obj t), (∀ r (f : FT.of (t ++ fans 3 r) ⟶ FT.of []),
        e ((F.row r _ _ rfl ≫ F.map f).hom ψ) = 0) → ψ = 0 := by
  let e : faceFamilies R L [] →ₗ[R] Q :=
    (LinearMap.proj (⟨[], 𝟙 (FT.of [])⟩ : FaceTangle 3 [])).comp (faceFamilies R L []).subtype
  have he (t r : List Bool) (f : FT.of (t ++ fans 3 r) ⟶ FT.of []) (ψ : faceFamilies R L t) :
      e (((faceFunctor hL).row r _ _ rfl ≫ (faceFunctor hL).map f).hom ψ) = ψ.1 ⟨r, f⟩ := by
    refine (faceFunctor_row hL r rfl ψ (.extend [] (by simp [fans]) f ⟨[], 𝟙 (FT.of [])⟩)).trans
      (congrArg ψ.1 ((FaceTangle.mk_congr (List.append_nil r) _).trans
        (congrArg (Sigma.mk r) ?_)))
    have h₁ {w m : List Bool} (h : FT.of (t ++ fans 3 r) = FT.of w) (h' : FT.of w = FT.of m)
        (hm : m = [] ++ (t ++ fans 3 r) ++ []) :
        eqToHom h ≫ eqToHom h' ≫ put f [] [] hm (rfl : [] = _) ≫ 𝟙 (FT.of []) = f := by
      rw [Category.comp_id, ← Category.assoc, eqToHom_trans, eqToHom_put]
      exact put_nil_nil f (by simp) rfl
    exact h₁ _ _ rfl
  refine ⟨faceFunctor hL, ⟨L, ?_⟩, e, fun r f => he _ r f _, fun t ψ h => ?_⟩
  · exact Submodule.subset_span ⟨[], portWord c, by simp [fans], 𝟙 _,
      funext fun T => (congrArg L (FaceTangle.extend_id _ T)).symm⟩
  · exact Subtype.ext (funext fun T => (he t T.1 T.2 ψ).symm.trans (h T.1 T.2))

end FurtherTheorems.SLnInjective
