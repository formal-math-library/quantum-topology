/-
Arcs of framed tangles that pass in front of the other strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves

/-!
# Arcs in front of the other strands

The last strands of a word pass in front of other strands to the left and are joined there with the
ends next to them.

## Main definitions

* `FurtherTheorems.SLnInjective.arc`: the arcs.

## Main results

* `FurtherTheorems.SLnInjective.put_arc_right`, `FurtherTheorems.SLnInjective.put_arc_left`: framed
  tangles behind an arc or beside it.
* `FurtherTheorems.SLnInjective.put_front_arc`: the end of an arc moves to the right.
* `FurtherTheorems.SLnInjective.put_back_arc'`: ends of arcs and other ends pass in front of strands.
* `FurtherTheorems.SLnInjective.arc_arc`: two arcs change their order.
* `FurtherTheorems.SLnInjective.arc_comp_arc`: two nested arcs with neighbouring ends.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' b b' b₁ b₂ b₃ c d d' e e' m r s t u v v' : List Bool}

/-- A framed tangle behind strands that pass to the left. -/
theorem put_slide_back (g : FT.of v ⟶ FT.of v') (d : List Bool) {h₁ : s = a ++ v ++ b'}
    {h₂ : t = a ++ v' ++ b'} {h₃ : t = a ++ (v' ++ d) ++ b} {h₄ : r = a ++ (d ++ v') ++ b}
    {h₅ : s = a ++ (v ++ d) ++ b} {h₆ : m = a ++ (d ++ v) ++ b} {h₇ : m = a' ++ v ++ b}
    {h₈ : r = a' ++ v' ++ b} (ha : a' = a ++ d) (hb : b' = d ++ b) :
    put g a b' h₁ h₂ ≫ put (back d v') a b h₃ h₄ =
      put (back d v) a b h₅ h₆ ≫ put g a' b h₇ h₈ := by
  have h := put_slide_right g d (h₁ := h₇) (h₂ := h₈) (h₃ := h₄) (h₄ := h₃) (h₅ := h₆) (h₆ := h₅)
    (h₇ := h₁) (h₈ := h₂) ha hb
  have h₀ := congrArg (fun f => put (back d v) a b h₅ h₆ ≫ f ≫ put (back d v') a b h₃ h₄) h
  simp only [Category.assoc] at h₀
  rw [put_front_back, eqToHom_refl, Category.comp_id, ← Category.assoc (put (back d v) a b h₅ h₆)
    (put (front d v) a b h₆ h₅), put_back_front, eqToHom_refl, Category.id_comp] at h₀
  exact h₀.symm

/-- A tangle whose strands pass to the left in front of others. -/
theorem put_slide_back_left (g : FT.of d ⟶ FT.of d') (v : List Bool) {h₁ : s = a' ++ d ++ b}
    {h₂ : t = a' ++ d' ++ b} {h₃ : t = a ++ (v ++ d') ++ b} {h₄ : r = a ++ (d' ++ v) ++ b}
    {h₅ : s = a ++ (v ++ d) ++ b} {h₆ : m = a ++ (d ++ v) ++ b} {h₇ : m = a ++ d ++ b'}
    {h₈ : r = a ++ d' ++ b'} (hb : b' = v ++ b) (ha : a' = a ++ v) :
    put g a' b h₁ h₂ ≫ put (back d' v) a b h₃ h₄ =
      put (back d v) a b h₅ h₆ ≫ put g a b' h₇ h₈ := by
  have h := put_slide_left g v (h₁ := h₇) (h₂ := h₈) (h₃ := h₄) (h₄ := h₃) (h₅ := h₆) (h₆ := h₅)
    (h₇ := h₁) (h₈ := h₂) hb ha
  have h₀ := congrArg (fun f => put (back d v) a b h₅ h₆ ≫ f ≫ put (back d' v) a b h₃ h₄) h
  simp only [Category.assoc] at h₀
  rw [put_front_back, eqToHom_refl, Category.comp_id, ← Category.assoc (put (back d v) a b h₅ h₆)
    (put (front d v) a b h₆ h₅), put_back_front, eqToHom_refl, Category.id_comp] at h₀
  exact h₀.symm

/-- Nested strands, for any way to write the words. -/
theorem put_put' (f : FT.of c ⟶ FT.of d) {hc : v = a' ++ c ++ b'} {hd : v' = a' ++ d ++ b'}
    {hs : s = a ++ v ++ b} {ht : t = a ++ v' ++ b} {hs' : s = b₁ ++ c ++ b₂}
    {ht' : t = b₁ ++ d ++ b₂} (h₁ : b₁ = a ++ a') (h₂ : b₂ = b' ++ b) :
    put (put f a' b' hc hd) a b hs ht = put f b₁ b₂ hs' ht' := by
  subst h₁ h₂
  exact put_put ..

/-- The last strands `e` pass in front of the strands `b₂` to the left and are joined with the
strands `d` by the caps `k`. -/
def arc (k : FT.of (d ++ e) ⟶ FT.of []) (b₁ b₂ : List Bool) (hs : s = b₁ ++ d ++ b₂ ++ e)
    (ht : t = b₁ ++ b₂) : FT.of s ⟶ FT.of t :=
  put (back e b₂) (b₁ ++ d) [] (by simp [hs]) rfl ≫ put k b₁ b₂ (by simp) (by simp [ht])

/-- Equal strands beside an arc. -/
theorem arc_congr (k : FT.of (d ++ e) ⟶ FT.of []) {b₁' b₂' : List Bool}
    {hs : s = b₁ ++ d ++ b₂ ++ e} {ht : t = b₁ ++ b₂} {hs' : s = b₁' ++ d ++ b₂' ++ e}
    {ht' : t = b₁' ++ b₂'} (h₁ : b₁ = b₁') (h₂ : b₂ = b₂') :
    arc k b₁ b₂ hs ht = arc k b₁' b₂' hs' ht' := by
  subst h₁ h₂
  rfl

variable (k : FT.of (d ++ e) ⟶ FT.of [])

/-- A framed tangle behind an arc. -/
theorem put_arc_right (g : FT.of v ⟶ FT.of v') (a b : List Bool) {a₁ b₂' : List Bool}
    {hs : s = a' ++ v ++ b'} {ht : t = a' ++ v' ++ b'} {ht' : t = b₁ ++ d ++ b₂' ++ e}
    {hr : r = b₁ ++ b₂'} {hs' : s = b₁ ++ d ++ b₂ ++ e} {hm : m = b₁ ++ b₂}
    {hm' : m = a₁ ++ v ++ b} {hr' : r = a₁ ++ v' ++ b} (h₂ : b₂ = a ++ v ++ b)
    (h₂' : b₂' = a ++ v' ++ b) (ha : a' = b₁ ++ d ++ a) (hb : b' = b ++ e) (ha₁ : a₁ = b₁ ++ a) :
    put g a' b' hs ht ≫ arc k b₁ b₂' ht' hr = arc k b₁ b₂ hs' hm ≫ put g a₁ b hm' hr' := by
  have h₁ : put (put g a b h₂ h₂') (b₁ ++ d) e hs' ht' = put g a' b' hs ht := put_put' g ha hb
  have h₃ : put (put g a b h₂ h₂') (b₁ ++ d) e hs' ht' ≫
      put (back e b₂') (b₁ ++ d) [] (by simp [ht']) rfl =
        put (back e b₂) (b₁ ++ d) [] (by simp [hs']) rfl ≫
          put (put g a b h₂ h₂') (b₁ ++ d ++ e) [] (by simp) (by simp) :=
    put_slide_back (put g a b h₂ h₂') e rfl (by simp)
  have h₄ : put (put g a b h₂ h₂') (b₁ ++ d ++ e) [] (by simp) (by simp) ≫
      put k b₁ b₂' (by simp : b₁ ++ d ++ (e ++ b₂') ++ [] = _) (by simp [hr]) =
        put k b₁ b₂ (by simp : b₁ ++ d ++ (e ++ b₂) ++ [] = _) (by simp [hm]) ≫
          put g a₁ b hm' hr' := by
    have h : b₁ ++ d ++ (e ++ b₂) ++ [] = b₁ ++ d ++ e ++ a ++ v ++ b := by simp [h₂]
    have h' : b₁ ++ d ++ (e ++ b₂') ++ [] = b₁ ++ d ++ e ++ a ++ v' ++ b := by simp [h₂']
    rw [put_put' g (b₁ := b₁ ++ d ++ e ++ a) (b₂ := b) (hs' := h) (ht' := h') rfl (by simp)]
    exact (put_comm k g a (by simp [h₂]) (by simp [ha₁]) (by simp) (by simp [h₂'])).symm
  rw [arc, arc, ← h₁, ← Category.assoc, h₃, Category.assoc, h₄, Category.assoc]

/-- A framed tangle to the left of an arc. -/
theorem put_arc_left (g : FT.of v ⟶ FT.of v') (a b : List Bool) {b₁' b₂' : List Bool}
    {hs : s = a ++ v ++ b'} {ht : t = a ++ v' ++ b'} {ht' : t = b₁' ++ d ++ b₂ ++ e}
    {hr : r = b₁' ++ b₂} {hs' : s = b₁ ++ d ++ b₂ ++ e} {hm : m = b₁ ++ b₂}
    {hm' : m = a ++ v ++ b₂'} {hr' : r = a ++ v' ++ b₂'} (h₁ : b₁ = a ++ v ++ b)
    (h₁' : b₁' = a ++ v' ++ b) (hb : b' = b ++ d ++ b₂ ++ e) (hb₂ : b₂' = b ++ b₂) :
    put g a b' hs ht ≫ arc k b₁' b₂ ht' hr = arc k b₁ b₂ hs' hm ≫ put g a b₂' hm' hr' := by
  have h₃ : put g a b' hs ht ≫ put (back e b₂) (b₁' ++ d) [] (by simp [ht']) rfl =
      put (back e b₂) (b₁ ++ d) [] (by simp [hs']) rfl ≫
        put g a (b ++ d ++ (e ++ b₂)) (by simp [h₁]) (by simp [h₁']) :=
    put_comm g (back e b₂) (b ++ d) (by simp [hb]) (by simp [h₁']) (by simp [h₁]) (by simp)
  have h₄ : put g a (b ++ d ++ (e ++ b₂)) (by simp [h₁]) (by simp [h₁']) ≫
      put k b₁' b₂ (by simp : b₁' ++ d ++ (e ++ b₂) ++ [] = _) (by simp [hr]) =
        put k b₁ b₂ (by simp : b₁ ++ d ++ (e ++ b₂) ++ [] = _) (by simp [hm]) ≫
          put g a b₂' hm' hr' :=
    put_comm g k b (by simp) (by simp [h₁']) (by simp [h₁]) (by simp [hb₂])
  rw [arc, arc, ← Category.assoc, h₃, Category.assoc, h₄, Category.assoc]

/-- Strands pass to the left in front of one word and then of another. -/
theorem put_back_append (e v w : List Bool) {hs : s = a ++ (u ++ e) ++ b}
    {ht : t = a ++ (e ++ u) ++ b} {hs' : s = a' ++ (w ++ e) ++ b} {hm : m = a' ++ (e ++ w) ++ b}
    {hm' : m = a ++ (v ++ e) ++ b'} {ht' : t = a ++ (e ++ v) ++ b'} (hu : u = v ++ w)
    (ha : a' = a ++ v) (hb : b' = w ++ b) :
    put (back e w) a' b hs' hm ≫ put (back e v) a b' hm' ht' = put (back e u) a b hs ht := by
  have h := put_front_right_append e v w (hs := ht) (ht := hs) (hs' := ht') (hm := hm')
    (hm' := hm) (ht' := hs') hu hb ha
  have h₀ : (put (back e w) a' b hs' hm ≫ put (back e v) a b' hm' ht') ≫
      put (front e u) a b ht hs = 𝟙 _ := by
    rw [h, Category.assoc, ← Category.assoc (put (back e v) a b' hm' ht'), put_back_front,
      eqToHom_refl, Category.id_comp, put_back_front, eqToHom_refl]
  have h₁ := congrArg (· ≫ put (back e u) a b hs ht) h₀
  simp only [Category.assoc, Category.id_comp] at h₁
  rw [put_front_back, eqToHom_refl, Category.comp_id] at h₁
  exact h₁

/-- The end of an arc passes in front of strands. -/
theorem put_front_arc (v : List Bool) {hs : s = b₁ ++ (d ++ v) ++ b'}
    {hm : m = b₁ ++ (v ++ d) ++ b'} {hm' : m = a ++ d ++ b₂ ++ e} {ht : t = a ++ b₂}
    {hs' : s = b₁ ++ d ++ b ++ e} {ht' : t = b₁ ++ b} (ha : a = b₁ ++ v) (hb : b = v ++ b₂)
    (hb' : b' = b₂ ++ e) :
    put (front d v) b₁ b' hs hm ≫ arc k a b₂ hm' ht = arc k b₁ b hs' ht' := by
  have h₁ : put (front d v) b₁ b' hs hm ≫ put (back e b₂) (a ++ d) [] (by simp [hm']) rfl =
      put (back e b₂) (b₁ ++ d ++ v) [] (by simp [hs, hb']) rfl ≫
        put (front d v) b₁ (e ++ b₂) (by simp) (by simp [ha]) :=
    put_comm (front d v) (back e b₂) [] (by simp [hb']) (by simp [ha]) (by simp) (by simp)
  have h₂ : put (front d v) b₁ (e ++ b₂) (by simp) (by simp [ha]) ≫
      put k a b₂ (t := t) (by simp : a ++ d ++ (e ++ b₂) ++ [] = _) (by simp [ht]) =
        put (back e v) (b₁ ++ d) b₂ (by simp : b₁ ++ d ++ v ++ (e ++ b₂) ++ [] = _) rfl ≫
          put k b₁ b (by simp [hb]) (by simp [ht']) :=
    put_slide_cap k v ha rfl rfl hb
  have h₃ : put (back e b₂) (b₁ ++ d ++ v) [] (s := s) (by simp [hs, hb']) rfl ≫
      put (back e v) (b₁ ++ d) b₂ (by simp : b₁ ++ d ++ v ++ (e ++ b₂) ++ [] = _) rfl =
        put (back e b) (b₁ ++ d) [] (by simp [hs']) (by simp [hb]) :=
    put_back_append e v b₂ hb rfl (by simp)
  rw [arc, arc, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, h₃]
  exact comp_eq_comp _ _ _ _ (by simp [hb]) (heq_put_put _ _ _ _ _ rfl rfl)
    (heq_put_put _ _ _ _ _ rfl rfl)

/-- An arc between strands. -/
theorem put_arc {hs : v = b₁ ++ d ++ b₂ ++ e} {ht : v' = b₁ ++ b₂} {hs' : s = a ++ v ++ b}
    {ht' : t = a ++ v' ++ b} (h₁ : a' = a ++ b₁) (h₂ : b' = b₂ ++ b) :
    put (arc k b₁ b₂ hs ht) a b hs' ht' =
      put (back e b₂) (a' ++ d) b (by simp [hs', hs, h₁]) rfl ≫
        put k a' b' (by simp [h₂]) (by simp [ht', ht, h₁, h₂]) := by
  subst h₁ h₂
  rw [arc, put_comp', put_put, put_put]
  exact comp_eq_comp _ _ _ _ (by simp) (heq_put_put _ _ _ _ _ (by simp) (by simp))
    (heq_put_put _ _ _ _ _ rfl rfl)

/-- An arc to the right of strands. -/
theorem put_arc_nil {hs : v = b₁ ++ d ++ b₂ ++ e} {ht : v' = b₁ ++ b₂} {hs' : s = a ++ v ++ []}
    {ht' : t = a ++ v' ++ []} {hr : s = a' ++ d ++ b₂ ++ e} {hr' : t = a' ++ b₂}
    (h₁ : a' = a ++ b₁) : put (arc k b₁ b₂ hs ht) a [] hs' ht' = arc k a' b₂ hr hr' :=
  put_arc k h₁ (by simp)

/-- Two arcs change their order. -/
theorem arc_arc (k' : FT.of (d' ++ e') ⟶ FT.of []) {b₂' b₃' b₄ : List Bool}
    {hs : s = b₁ ++ d ++ b₂ ++ e} {hm : m = b₁ ++ b₂} {hm' : m = b ++ d' ++ b₃ ++ e'}
    {ht : t = b ++ b₃} {hs' : s = a' ++ (e' ++ e) ++ []} {hr : r = a' ++ (e ++ e') ++ []}
    {hr' : r = b ++ d' ++ b₂' ++ e'} {hu : u = b ++ b₂'} {hu' : u = b₃' ++ d ++ b₄ ++ e}
    {ht' : t = b₃' ++ b₄} (h₁ : b₁ = b ++ d' ++ c) (h₂ : b₂ = b₄ ++ e') (h₃ : b₃ = c ++ b₄)
    (h₄ : b₂' = c ++ d ++ b₄ ++ e) (h₅ : b₃' = b ++ c) (ha : a' = b ++ d' ++ c ++ d ++ b₄) :
    arc k b₁ b₂ hs hm ≫ arc k' b b₃ hm' ht =
      put (back e e') a' [] hs' hr ≫ arc k' b b₂' hr' hu ≫ arc k b₃' b₄ hu' ht' := by
  have hv : r = b ++ d' ++ (c ++ d ++ b₄ ++ e) ++ e' := by simp [hr, ha]
  have hw : m = b ++ d' ++ (c ++ b₄) ++ e' := by simp [hm, h₁, h₂]
  have h₆ : arc k b₁ b₂ hs hm = put (back e e') a' [] hs' hr ≫
      put (arc k c b₄ rfl rfl) (b ++ d') e' hv hw := by
    have h : put (back e e') a' [] hs' hr ≫ put (back e b₄) (b₁ ++ d) e' (by simp [hr, ha, h₁])
        (by simp [h₂] : b₁ ++ d ++ (e ++ b₂) ++ [] = _) =
          put (back e b₂) (b₁ ++ d) [] (by simp [hs]) rfl :=
      put_back_append e b₄ e' h₂ (by simp [ha, h₁]) (by simp)
    rw [arc, ← h, Category.assoc, put_arc k h₁ h₂]
    refine congrArg (put (back e e') a' [] hs' hr ≫ ·) ?_
    exact comp_eq_comp _ _ _ _ (by simp [h₂]) (heq_put_put _ _ _ _ _ rfl rfl)
      (heq_put_put _ _ _ _ _ rfl rfl)
  have h₇ : put (arc k c b₄ rfl rfl) (b ++ d') e' hv hw ≫ arc k' b b₃ hm' ht =
      arc k' b b₂' hr' hu ≫ put (arc k c b₄ rfl rfl) b [] (by simp [hu, h₄]) (by simp [ht, h₃]) :=
    put_arc_right k' (arc k c b₄ rfl rfl) [] [] (by simp [h₄]) (by simp [h₃]) (by simp) (by simp)
      (by simp)
  rw [put_arc_nil k (hr := hu') (hr' := ht') h₅] at h₇
  rw [h₆, Category.assoc, h₇]

/-- One word and then another passes to the left in front of strands. -/
theorem put_append_back (d e v : List Bool) {hs : s = a ++ (v ++ u) ++ b}
    {ht : t = a ++ (u ++ v) ++ b} {hs' : s = a ++ (v ++ d) ++ b'} {hm : m = a ++ (d ++ v) ++ b'}
    {hm' : m = a' ++ (v ++ e) ++ b} {ht' : t = a' ++ (e ++ v) ++ b} (hu : u = d ++ e)
    (ha : a' = a ++ d) (hb : b' = e ++ b) :
    put (back d v) a b' hs' hm ≫ put (back e v) a' b hm' ht' = put (back u v) a b hs ht := by
  have h := put_front_left_append d e v (hs := ht) (ht := hs) (hs' := ht') (hm := hm')
    (hm' := hm) (ht' := hs') hu ha hb
  have h₀ : (put (back d v) a b' hs' hm ≫ put (back e v) a' b hm' ht') ≫
      put (front u v) a b ht hs = 𝟙 _ := by
    rw [h, Category.assoc, ← Category.assoc (put (back e v) a' b hm' ht'), put_back_front,
      eqToHom_refl, Category.id_comp, put_back_front, eqToHom_refl]
  have h₁ := congrArg (· ≫ put (back u v) a b hs ht) h₀
  simp only [Category.assoc, Category.id_comp] at h₁
  rw [put_front_back, eqToHom_refl, Category.comp_id] at h₁
  exact h₁

/-- Two nested arcs with neighbouring ends. -/
theorem arc_comp_arc (k' : FT.of (d' ++ e') ⟶ FT.of [])
    {K : FT.of (d ++ d' ++ (e' ++ e)) ⟶ FT.of []} {hc : d ++ d' ++ (e' ++ e) = d ++ (d' ++ e') ++ e}
    {hd : d ++ e = d ++ [] ++ e} (hK : K = put k' d e hc hd ≫ k) {b₂' : List Bool}
    {hs : s = b₁ ++ d ++ b₂ ++ e} {hm : m = b₁ ++ b₂} {hm' : m = b₁ ++ d' ++ b₂' ++ e'}
    {ht : t = b₁ ++ b₂'} {hs' : s = b₁ ++ (d ++ d') ++ b₂' ++ (e' ++ e)}
    (h₂ : b₂ = d' ++ b₂' ++ e') :
    arc k b₁ b₂ hs hm ≫ arc k' b₁ b₂' hm' ht = arc K b₁ b₂' hs' ht := by
  have h₃ : put (arc k' [] b₂' rfl rfl : FT.of ([] ++ d' ++ b₂' ++ e') ⟶ FT.of ([] ++ b₂'))
      (b₁ ++ d) e (by simp [hs, h₂]) rfl ≫ arc k b₁ b₂' (by simp) ht =
        arc k b₁ b₂ hs hm ≫ put (arc k' [] b₂' rfl rfl) b₁ [] (by simp [hm, h₂])
          (by simp [ht]) :=
    put_arc_right k (arc k' [] b₂' rfl rfl) [] [] (by simp [h₂]) (by simp) (by simp) (by simp)
      (by simp)
  rw [put_arc_nil k' (a' := b₁) (hr := hm') (hr' := ht) (by simp)] at h₃
  have h₄ : put k' (b₁ ++ d) (b₂' ++ e) (by simp : b₁ ++ d ++ d' ++ (e' ++ b₂') ++ e = _)
      (by simp : b₁ ++ d ++ ([] ++ b₂') ++ e = _) ≫
      put (back e b₂') (b₁ ++ d) [] (by simp) rfl =
        put (back e b₂') (b₁ ++ d ++ (d' ++ e')) [] (by simp) rfl ≫
          put k' (b₁ ++ d) (e ++ b₂') (by simp) (by simp) :=
    put_comm k' (back e b₂') [] (by simp) (by simp) (by simp) (by simp)
  have h₅ : put (back e' b₂') (b₁ ++ d ++ d') e (s := s) (by simp [hs, h₂]) rfl ≫
      put (back e b₂') (b₁ ++ d ++ (d' ++ e')) [] (by simp) rfl =
        put (back (e' ++ e) b₂') (b₁ ++ d ++ d') [] (by simp [hs']) (by simp) :=
    put_append_back e' e b₂' rfl (by simp) (by simp)
  have h₆ : put k' (b₁ ++ d) (e ++ b₂') (by simp : b₁ ++ d ++ (d' ++ e') ++ (e ++ b₂') ++ [] = _)
      (by simp) ≫
      put k b₁ b₂' (t := t) (by simp : b₁ ++ d ++ (e ++ b₂') ++ [] = _) (by simp [ht]) =
        put K b₁ b₂' (by simp) (by simp [ht]) := by
    rw [hK, put_comp', put_put]
    exact comp_eq_comp _ _ _ _ (by simp) (heq_put_put _ _ _ _ _ rfl rfl)
      (heq_put_put _ _ _ _ _ rfl rfl)
  rw [← h₃, put_arc k' (a' := b₁ ++ d) (b' := b₂' ++ e) (by simp) (by simp), arc, arc,
    Category.assoc, ← Category.assoc (put k' _ _ _ _), h₄, Category.assoc, ← Category.assoc, h₅,
    h₆]
  exact comp_eq_comp _ _ _ _ (by simp) (heq_put_put _ _ _ _ _ (by simp) rfl)
    (heq_put_put _ _ _ _ _ rfl rfl)

/-- The end of an arc that passed to the left passes back. -/
theorem put_back_arc (v : List Bool) {hs : s = b₁ ++ (v ++ d) ++ b'}
    {hm : m = b₁ ++ (d ++ v) ++ b'} {hm' : m = b₁ ++ d ++ b ++ e} {ht : t = b₁ ++ b}
    {hs' : s = a ++ d ++ b₂ ++ e} {ht' : t = a ++ b₂} (ha : a = b₁ ++ v) (hb : b = v ++ b₂)
    (hb' : b' = b₂ ++ e) :
    put (back d v) b₁ b' hs hm ≫ arc k b₁ b hm' ht = arc k a b₂ hs' ht' := by
  rw [← put_front_arc k v (hs := hm) (hm := hs) (hm' := hs') (ht := ht') ha hb hb',
    ← Category.assoc, put_back_front, eqToHom_refl, Category.id_comp]

/-- Strands of which some are the ends of an arc pass in front of other strands. -/
theorem put_back_arc' (v D₁ D₂ : List Bool) {D D' : List Bool}
    {hs : s = a ++ (v ++ D) ++ b'} {hm : m = a ++ (D ++ v) ++ b'} {hm' : m = b₁ ++ d ++ b₂ ++ e}
    {ht : t = b₁ ++ b₂} {hs' : s = b₃ ++ d ++ c ++ e} {hr : r = b₃ ++ c}
    {hr' : r = a ++ (v ++ D') ++ b} {ht' : t = a ++ (D' ++ v) ++ b} (hD : D = D₁ ++ d ++ D₂)
    (hD' : D' = D₁ ++ D₂) (hb' : b' = b ++ e) (h₁ : b₁ = a ++ D₁) (h₂ : b₂ = D₂ ++ v ++ b)
    (h₃ : b₃ = a ++ v ++ D₁) (hc : c = D₂ ++ b) :
    put (back D v) a b' hs hm ≫ arc k b₁ b₂ hm' ht =
      arc k b₃ c hs' hr ≫ put (back D' v) a b hr' ht' := by
  subst hD hD' hb' h₁ h₂ h₃ hc
  have e₁ : put (back (D₁ ++ d) v) a (D₂ ++ (b ++ e)) (by simp [hs]) (by simp) ≫
      put (back D₂ v) (a ++ (D₁ ++ d)) (b ++ e) rfl (by simp [hm]) =
        put (back (D₁ ++ d ++ D₂) v) a (b ++ e) hs hm :=
    put_append_back (D₁ ++ d) D₂ v rfl rfl rfl
  have e₂ : put (back D₁ v) a (d ++ (D₂ ++ (b ++ e))) (s := s) (by simp [hs]) (by simp) ≫
      put (back d v) (a ++ D₁) (D₂ ++ (b ++ e)) rfl
        (by simp : a ++ (D₁ ++ d) ++ (v ++ D₂) ++ (b ++ e) = _) =
          put (back (D₁ ++ d) v) a (D₂ ++ (b ++ e)) (by simp [hs]) (by simp) :=
    put_append_back D₁ d v rfl rfl rfl
  have e₃ : put (back D₂ v) (a ++ (D₁ ++ d)) (b ++ e) rfl (by simp [hm]) ≫
      arc k (a ++ D₁) (D₂ ++ v ++ b) hm' ht =
        arc k (a ++ D₁) (v ++ D₂ ++ b) (by simp) rfl ≫
          put (back D₂ v) (a ++ D₁) b (by simp) (by simp [ht]) :=
    put_arc_right k (back D₂ v) [] b (by simp) (by simp) (by simp) rfl (by simp)
  have e₄ : put (back d v) (a ++ D₁) (D₂ ++ (b ++ e)) rfl
        (by simp : a ++ (D₁ ++ d) ++ (v ++ D₂) ++ (b ++ e) = _) ≫
      arc k (a ++ D₁) (v ++ D₂ ++ b) (by simp) rfl =
        arc k (a ++ D₁ ++ v) (D₂ ++ b) (by simp) (by simp) :=
    put_back_arc k v rfl (by simp) (by simp)
  have e₅ : put (back D₁ v) a (d ++ (D₂ ++ (b ++ e))) (s := s) (by simp [hs])
        (by simp : a ++ D₁ ++ (v ++ d) ++ (D₂ ++ (b ++ e)) = _) ≫
      arc k (a ++ D₁ ++ v) (D₂ ++ b) (by simp) (by simp : a ++ D₁ ++ (v ++ D₂ ++ b) = _) =
        arc k (a ++ v ++ D₁) (D₂ ++ b) hs' hr ≫
          put (back D₁ v) a (D₂ ++ b) (by simp [hr]) (by simp) :=
    put_arc_left k (back D₁ v) a [] (by simp) (by simp) (by simp) (by simp)
  have e₆ : put (back D₁ v) a (D₂ ++ b) (s := r) (by simp [hr])
        (by simp : a ++ D₁ ++ (v ++ D₂ ++ b) = _) ≫
      put (back D₂ v) (a ++ D₁) b (by simp) (by simp [ht]) =
        put (back (D₁ ++ D₂) v) a b hr' ht' :=
    put_append_back D₁ D₂ v rfl rfl rfl
  rw [← e₁, ← e₂, Category.assoc, Category.assoc, e₃, ← Category.assoc (put (back d v) _ _ _ _), e₄,
    ← Category.assoc, e₅, Category.assoc, e₆]

end FurtherTheorems.SLnInjective
