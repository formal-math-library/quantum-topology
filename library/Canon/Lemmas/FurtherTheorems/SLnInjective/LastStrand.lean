/-
The last strand of a framed tangle passes in front of the others.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcMoves
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersKinks

/-!
# The last strand of a framed tangle

The last strand passes in front of other strands to the left.  Tangles on the other strands slide
along it, and it may be joined there with a cup, a cap or a crossing.

## Main definitions

* `FurtherTheorems.SLnInjective.toLeft`: the last strand passes to the left.

## Main results

* `FurtherTheorems.SLnInjective.put_toLeft_of_left`, `FurtherTheorems.SLnInjective.put_toLeft_of_right`:
  tangles beside the last strand or behind it.
* `FurtherTheorems.SLnInjective.put_cup_arc`, `FurtherTheorems.SLnInjective.put_cup_arc'`,
  `FurtherTheorems.SLnInjective.toLeft_comp_capOf`: the last strand is joined with a cup or a cap.
* `FurtherTheorems.SLnInjective.put_front_dual`, `FurtherTheorems.SLnInjective.put_back_dual`: crossings
  of a strand with a dual strand are turned crossings of parallel strands.
-/

open CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b c d e m r s t u u' v v' w : List Bool}

/-- The last strand passes in front of the strands `v` to the left. -/
def toLeft (x : Bool) (u v : List Bool) (hs : s = u ++ v ++ [x]) (ht : t = u ++ [x] ++ v) :
    FT.of s ⟶ FT.of t :=
  put (back [x] v) u [] (by simp [hs]) (by simp [ht])

/-- The last strand passes to the left, beside a tangle to its left. -/
theorem put_toLeft_of_left (k : FT.of c ⟶ FT.of d) (x : Bool) {b' : List Bool}
    {hs : s = a ++ c ++ b'} {ht : t = a ++ d ++ b'} {ht' : t = u' ++ v ++ [x]}
    {hr : r = u' ++ [x] ++ v} {hs' : s = u ++ v ++ [x]} {hm : m = u ++ [x] ++ v}
    {hm' : m = a ++ c ++ b} {hr' : r = a ++ d ++ b} (w : List Bool) (hb : b' = w ++ v ++ [x])
    (hb' : b = w ++ [x] ++ v) (hu : u = a ++ c ++ w) (hu' : u' = a ++ d ++ w) :
    put k a b' hs ht ≫ toLeft x u' v ht' hr = toLeft x u v hs' hm ≫ put k a b hm' hr' :=
  put_comm k (back [x] v) w (by simp [hb]) hu' hu (by simp [hb'])

/-- The last strand passes to the left, in front of a tangle. -/
theorem put_toLeft_of_right (k : FT.of c ⟶ FT.of d) (x : Bool) {a' b' : List Bool}
    {hs : s = a ++ c ++ b'} {ht : t = a ++ d ++ b'} {ht' : t = u ++ v' ++ [x]}
    {hr : r = u ++ [x] ++ v'} {hs' : s = u ++ v ++ [x]} {hm : m = u ++ [x] ++ v}
    {hm' : m = a' ++ c ++ b} {hr' : r = a' ++ d ++ b} (w : List Bool) (ha : a = u ++ w)
    (ha' : a' = u ++ [x] ++ w) (hb : b' = b ++ [x]) (hv : v = w ++ c ++ b)
    (hv' : v' = w ++ d ++ b) :
    put k a b' hs ht ≫ toLeft x u v' ht' hr = toLeft x u v hs' hm ≫ put k a' b hm' hr' := by
  have h := put_slide_back (put k w b hv hv') [x] (a := u) (b := []) (a' := u ++ [x]) (b' := [x])
    (s := s) (t := t) (r := r) (m := m) (h₁ := hs') (h₂ := ht') (h₃ := by simp [ht'])
    (h₄ := by simp [hr]) (h₅ := by simp [hs']) (h₆ := by simp [hm]) (h₇ := by simp [hm])
    (h₈ := by simp [hr]) rfl rfl
  rwa [put_put' k ha hb, put_put' k ha' (List.append_nil b).symm] at h

/-- The last strand passes in front of a strand after others. -/
theorem toLeft_cons (x y : Bool) {hs : s = u ++ v ++ [x]} {ht : t = u ++ [x] ++ v}
    {hs' : s = u' ++ v' ++ [x]} {hm : m = u' ++ [x] ++ v'} {hm' : m = u ++ [y, x] ++ v'}
    {ht' : t = u ++ [x, y] ++ v'} (hv : v = y :: v') (hu' : u' = u ++ [y]) :
    toLeft x u v hs ht = toLeft x u' v' hs' hm ≫ put (back [x] [y]) u v' hm' ht' :=
  (put_back_append [x] [y] v' hv hu' (by simp)).symm

/-- The last strand passes to the left and is joined with another one by a cap. -/
theorem toLeft_comp_put_capOf (z : Bool) {hs : s = a ++ [z] ++ b ++ [!z]} {ht : t = a ++ b}
    {hs' : s = u ++ b ++ [!z]} {hm : m = u ++ [!z] ++ b} {hm' : m = a ++ [z, !z] ++ b}
    {ht' : t = a ++ [] ++ b} (hu : u = a ++ [z]) :
    toLeft (!z) u b hs' hm ≫ put (capOf z) a b hm' ht' =
      arc (d := [z]) (e := [!z]) (capOf z) a b hs ht := by
  subst hu
  exact put_mid ..

/-- Caps of equal strands. -/
theorem put_capOf_congr {x y : Bool} (h : x = y) (hs : s = a ++ [x, !x] ++ b)
    (ht : t = a ++ [] ++ b) : put (capOf x) a b hs ht = put (capOf y) a b (by rw [hs, h]) ht := by
  subst h
  rfl

/-- An arc that ends at a cup. -/
theorem put_cup_arc (z : Bool) {b' : List Bool} {hs : s = a ++ [] ++ b'}
    {ht : t = a ++ [!z, !!z] ++ b'} {ht' : t = u' ++ [z] ++ v ++ [!z]} {hr : r = u' ++ v}
    {hs' : s = a ++ v ++ [!z]} {hr' : r = a ++ [!z] ++ v} (hb' : b' = v ++ [!z])
    (hu' : u' = a ++ [!z]) :
    put (cupOf (!z)) a b' hs ht ≫ arc (d := [z]) (e := [!z]) (capOf z) u' v ht' hr =
      toLeft (!z) a v hs' hr' := by
  have h₁ := put_toLeft_of_left (cupOf (!z)) (!z) (a := a) (b := [!z] ++ v) (b' := b') (u := a)
    (u' := u' ++ [z]) (v := v) (hs := hs) (ht := ht) (ht' := ht') (hr := rfl) (hs' := hs')
    (hm := hr') (hm' := by simp [hr']) (hr' := by simp [hu']) [] (by simp [hb']) (by simp)
    (by simp) (by simp [hu'])
  have h₂ := put_cupOf_capOf (!z) (a := a) (b := v) (a' := u') (b' := [!z] ++ v) (s := r) (r := r)
    (t := u' ++ [z] ++ [!z] ++ v) (hs := by simp [hr']) (ht := by simp [hu']) (ht' := by simp)
    (hr := by simp [hr]) hu' rfl
  rw [put_capOf_congr (Bool.not_not z), eqToHom_refl] at h₂
  rw [← toLeft_comp_put_capOf z (hs' := ht') (hm := rfl) (hm' := by simp)
    (ht' := by simp [hr]) rfl, ← Category.assoc, h₁, Category.assoc, h₂, Category.comp_id]

/-- An arc that ends at the other end of a cup. -/
theorem put_cup_arc' (z : Bool) {b' : List Bool} {hs : s = a ++ [] ++ b'}
    {ht : t = a ++ [z, !z] ++ b'} {ht' : t = a ++ [z] ++ b ++ [!z]} {hr : r = a ++ b}
    {hs' : s = a ++ v ++ [!z]} {hm : m = a ++ [!z] ++ v} {hm' : m = a ++ [] ++ b}
    {he : e = a ++ [z, !z] ++ b} {he' : e = u ++ [!z, !z] ++ v} {hr' : r = a ++ [] ++ b}
    (hb' : b' = v ++ [!z]) (hb : b = [!z] ++ v) (hu : u = a ++ [z]) :
    put (cupOf z) a b' hs ht ≫ arc (d := [z]) (e := [!z]) (capOf z) a b ht' hr =
      toLeft (!z) a v hs' hm ≫ put (cupOf z) a b hm' he ≫ put (back [!z] [!z]) u v he' he' ≫
        put (capOf z) a b he hr' := by
  subst hu
  have h₁ := put_toLeft_of_left (cupOf z) (!z) (a := a) (b := b) (b' := b') (u := a)
    (u' := a ++ [z] ++ [!z]) (v := v) (r := e) (hs := hs) (ht := ht) (ht' := by simp [ht, hb'])
    (hr := by simp [he']) (hs' := hs') (hm := hm) (hm' := hm') (hr' := he) [] (by simp [hb'])
    (by simp [hb]) (by simp) (by simp)
  have h₂ := toLeft_cons (!z) (!z) (u := a ++ [z]) (v := b) (u' := a ++ [z] ++ [!z]) (v' := v)
    (s := t) (m := e) (hs := ht') (ht := rfl) (hs' := by simp [ht, hb']) (hm := by simp [he'])
    (hm' := he') (ht' := by simp [hb]) hb rfl
  rw [← toLeft_comp_put_capOf z (hs' := ht') (hm := rfl) (hm' := by simp) (ht' := hr') rfl, h₂,
    ← Category.assoc, ← Category.assoc, h₁, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) (put_mid ..)

/-- A cap with a crossing is the cap of the dual strand with a kink. -/
theorem back_comp_capOf {x y : Bool} (hy : y = !x) (h : [x, y] = [] ++ [x, !x] ++ [])
    (h' : [y, x] = [] ++ [y, !y] ++ []) :
    back [x] [y] ≫ put (capOf x) [] [] h rfl =
      put (curl x) [y] [] (rfl : [y, x] = _) rfl ≫ put (capOf y) [] [] h' rfl := by
  subst hy
  have h₁ := front_left (curl x) [!x] rfl rfl rfl rfl
  rw [put_nil_nil, ← front_comp_capOf x (by simp), ← Category.assoc (put (curl x) [] [!x] _ _)]
  refine (congrArg (fun f => back [x] [!x] ≫ f ≫ put (capOf (!x)) [] [] _ rfl) h₁).trans ?_
  rw [Category.assoc, ← Category.assoc, back_front]
  exact Category.id_comp _

/-- The last strand passes to the left to a cap. -/
theorem toLeft_comp_capOf (z : Bool) {hs : s = a ++ v ++ [!z]} {ht : t = a ++ [!z] ++ v}
    {ht' : t = a ++ [!z, !!z] ++ b} {hr : r = a ++ [] ++ b} {hs' : s = u ++ b ++ [!z]}
    {hm : m = u ++ [!z] ++ b} {hm' : m = a ++ [z, !z] ++ b} (hv : v = [z] ++ b)
    (hu : u = a ++ [z]) :
    toLeft (!z) a v hs ht ≫ put (capOf (!z)) a b ht' hr =
      toLeft (!z) u b hs' hm ≫ put (curl (!z)) u b hm hm ≫ put (capOf z) a b hm' hr := by
  have h := congrArg (fun f => put f a b (s := m) (t := r) hm' hr)
    (back_comp_capOf (x := !z) (y := z) (by simp) (by simp) (by simp))
  simp only [put_comp', put_put] at h
  rw [toLeft_cons (!z) z (hs := hs) (ht := ht) (hs' := hs') (hm := hm) (hm' := hm')
    (ht' := by simp [ht, hv]) hv hu, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (h.trans ?_)
  · exact comp_eq_comp _ _ _ _ (by simp [ht, hv]) (heq_put_put _ _ _ _ _ rfl rfl)
      (heq_put_put _ _ _ _ _ (by simp) (by simp))
  · exact comp_eq_comp _ _ _ _ (by simp [hm']) (heq_put_put _ _ _ _ _ (by simp [hu]) (by simp))
      (heq_put_put _ _ _ _ _ (by simp) (by simp))

/-- A kink between vertical strands. -/
theorem put_curl (z : Bool) {b' : List Bool} {hs : s = a ++ [] ++ b'} {hm : m = a ++ [z, !z] ++ b'}
    {hm' : m = u ++ [!z, !z] ++ b} {ht : t = a ++ [] ++ b'} {hs' : s = a ++ [!z] ++ b}
    {ht' : t = a ++ [!z] ++ b} (hb' : b' = [!z] ++ b) (hu : u = a ++ [z]) :
    put (cupOf z) a b' hs hm ≫ put (front [!z] [!z]) u b hm' hm' ≫ put (capOf z) a b' hm ht =
      put (curl (!z)) a b hs' ht' := by
  subst hb' hu
  have h : curl (!z) = put (cupOf z) [] [!z] rfl (rfl : [z, !z, !z] = _) ≫
      put (front [!z] [!z]) [z] [] rfl (rfl : [z, !z, !z] = _) ≫ put (capOf z) [] [!z] rfl rfl := by
    cases z <;> rfl
  have h₁ : m = a ++ [z, !z, !z] ++ b := by simp [hm]
  rw [h, ← put_comp _ _ a b hs' h₁ ht', ← put_comp _ _ a b h₁ h₁ ht',
    put_put' (cupOf z) (hs' := hs) (ht' := hm) (List.append_nil a).symm rfl, put_put,
    put_put' (capOf z) (hs' := hm) (ht' := ht) (List.append_nil a).symm rfl]
  rfl

/-- A crossing of a strand with a dual strand is a turned crossing of parallel strands. -/
theorem put_front_dual (x : Bool) {a₁ b₁ : List Bool} {hs : s = a ++ [x, !x] ++ b}
    {ht : t = a ++ [!x, x] ++ b} {hs' : s = a₁ ++ [!x] ++ [] ++ b}
    {hm : m = a₁ ++ [!x] ++ [!x, !!x] ++ b} {hm' : m = a₁ ++ [!x, !x] ++ b₁}
    {he : m = a ++ [x, !x] ++ ([!x] ++ b₁)} {ht' : t = a ++ [] ++ ([!x] ++ b₁)}
    (ha : a₁ = a ++ [x]) (hb : b₁ = [x] ++ b) :
    put (front [x] [!x]) a b hs ht = put (cupOf (!x)) (a₁ ++ [!x]) b hs' hm ≫
      put (back [!x] [!x]) a₁ b₁ hm' hm' ≫ put (capOf x) a ([!x] ++ b₁) he ht' := by
  subst ha hb
  let w := a ++ [!x, x] ++ [!x, x] ++ b
  have h₁ := put_cupOf_capOf' x (a := a ++ [!x]) (b := b) (a' := a ++ [!x] ++ [x])
    (b' := [x] ++ b) (s := t) (r := t) (t := w) (hs := by simp [ht]) (ht := by simp [w])
    (ht' := by simp [w]) (hr := by simp [ht]) rfl rfl
  have h₂ := put_comm (front [x] [!x]) (cupOf !x) [] (a := a) (b := b) (a' := a ++ [!x] ++ [x])
    (b' := b) (a₁ := a ++ [x] ++ [!x]) (b₁ := [!x, x] ++ b) (s := s) (t := t) (r := w) (e := m)
    (hs := hs) (ht := ht) (ht' := by simp [ht]) (hr := by simp [w]) (hs' := hs') (he := hm)
    (he' := by simp [hm]) (hr' := by simp [w]) rfl (by simp) (by simp) (by simp)
  have h₃ := put_slide_cap (d := [x]) (e := [!x]) (capOf x) [!x] (a := a) (b := [x] ++ b)
    (a' := a ++ [!x]) (b' := [!x, x] ++ b) (a₁ := a ++ [x]) (b₁ := [!x] ++ ([x] ++ b)) (s := m)
    (t := w) (r := t) (m := m) (hs := by simp [hm]) (ht := by simp [w]) (ht' := by simp [w])
    (hr := by simp [ht]) (hs' := hm') (hm := hm') (hm' := he) (hr' := ht') rfl rfl rfl rfl
  rw [eqToHom_refl] at h₁
  rw [← h₃, ← Category.assoc, ← h₂, Category.assoc, h₁, Category.comp_id]

/-- The other crossing of a strand with a dual strand is a turned crossing of parallel strands. -/
theorem put_back_dual (x : Bool) {a₁ b₁ : List Bool} {hs : s = a ++ [!x, x] ++ b}
    {ht : t = a ++ [x, !x] ++ b} {hs' : s = a ++ [] ++ ([!x] ++ b₁)}
    {hm : m = a ++ [x, !x] ++ ([!x] ++ b₁)} {hm' : m = a₁ ++ [!x, !x] ++ b₁}
    {he : m = a₁ ++ [!x] ++ [!x, !!x] ++ b} {ht' : t = a₁ ++ [!x] ++ [] ++ b}
    (ha : a₁ = a ++ [x]) (hb : b₁ = [x] ++ b) :
    put (back [x] [!x]) a b hs ht = put (cupOf x) a ([!x] ++ b₁) hs' hm ≫
      put (front [!x] [!x]) a₁ b₁ hm' hm' ≫ put (capOf (!x)) (a₁ ++ [!x]) b he ht' := by
  subst ha hb
  let w := a ++ [x, !x] ++ [x, !x] ++ b
  have h₁ := put_cupOf_capOf x (a := a) (b := [!x] ++ b) (a' := a ++ [x]) (b' := [x] ++ ([!x] ++ b))
    (s := t) (r := t) (t := w) (hs := by simp [ht]) (ht := by simp [w]) (ht' := by simp [w])
    (hr := by simp [ht]) rfl rfl
  have h₂ := put_comm (cupOf x) (back [x] [!x]) [] (a := a) (b := [!x] ++ ([x] ++ b))
    (a' := a ++ [x, !x]) (b' := b) (a₁ := a) (b₁ := [x] ++ ([!x] ++ b)) (s := s) (t := m) (r := w)
    (e := t) (hs := hs') (ht := hm) (ht' := by simp [hm]) (hr := by simp [w]) (hs' := hs)
    (he := ht) (he' := by simp [ht]) (hr' := by simp [w]) (by simp) (by simp) (by simp) (by simp)
  have h₃ := put_slide_cap (d := [!x]) (e := [!!x]) (capOf !x) [!x] (a := a ++ [x]) (b := b)
    (a' := a ++ [x] ++ [!x]) (b' := [x] ++ b) (a₁ := a ++ [x, !x]) (b₁ := [!x] ++ b) (s := m)
    (t := m) (r := t) (m := w) (hs := hm') (ht := hm') (ht' := he) (hr := ht')
    (hs' := by simp [hm]) (hm := by simp [w]) (hm' := by simp [w]) (hr' := by simp [ht]) rfl
    (by simp) (by simp) rfl
  have h₄ : put (back [!!x] [!x]) (a ++ [x, !x]) b (by simp [hm] : m = _)
      (by simp [w] : w = _) = put (back [x] [!x]) (a ++ [x, !x]) b (by simp [hm])
      (by simp [w]) := by
    cases x <;> rfl
  rw [eqToHom_refl] at h₁
  rw [h₃, h₄, ← Category.assoc, h₂, Category.assoc, h₁, Category.comp_id]

end FurtherTheorems.SLnInjective
