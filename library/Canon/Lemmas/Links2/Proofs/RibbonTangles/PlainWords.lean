/-
Sliced diagrams without coupons among sliced diagrams with coupons.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn

/-!
# Sliced diagrams without coupons

The moves of sliced diagrams neither create nor remove coupons, and they do not see the names of the
colours.  So two diagrams without coupons are isotopic as soon as they are isotopic among the
diagrams with coupons, or with other colours in place of the given ones, one for each.

## Main results

* `Published2.Links.RibbonTangles.equivalent_of_lift`: coupons do not help.
* `Published2.Links.RibbonTangles.equivalent_of_mapColours`: neither do other colours.
-/

universe w' w v

namespace Published2.Links.RibbonTangles

open Canon Canon.SlicedTangle

section Lift

variable {κ : Type w} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- A slice without coupon is determined by the slice that it is among those with coupons. -/
theorem liftNoCoupon_injective :
    Function.Injective (Slice.liftNoCoupon (κ := κ) (Coupon := K)) := by
  rintro ⟨l, g, r⟩ ⟨l', g', r'⟩ h
  cases g <;> cases g' <;> simp_all [Generator.liftNoCoupon] <;> contradiction

/-- The lower ends of an elementary tangle do not change when coupons are allowed. -/
theorem src_liftGenerator : ∀ g : Generator κ (NoCoupon κ),
    (g.liftNoCoupon : Generator κ K).src = g.src
  | .crossing _ _ _ | .cup _ | .cap _ => rfl

/-- The upper ends of an elementary tangle do not change when coupons are allowed. -/
theorem tgt_liftGenerator : ∀ g : Generator κ (NoCoupon κ),
    (g.liftNoCoupon : Generator κ K).tgt = g.tgt
  | .crossing _ _ _ | .cup _ | .cap _ => rfl

/-- A word without coupons joins the same ends when coupons are allowed. -/
theorem isPath_lift_iff : ∀ {w : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)},
    IsPath s (w.map (Slice.liftNoCoupon (Coupon := K))) t ↔ IsPath s w t
  | [], _, _ => Iff.rfl
  | x :: w, s, t => by
    rw [List.map_cons, IsPath, IsPath, ← isPath_lift_iff (w := w)]
    simp only [Slice.src, Slice.tgt, src_liftGenerator, tgt_liftGenerator]

/-- If one side of a Turaev move has no coupon, it is a move of words without coupons. -/
theorem exists_move {w w' : List (Slice κ K)} (h : Move w w')
    (h' : (∃ v : List (Slice κ (NoCoupon κ)), v.map Slice.liftNoCoupon = w) ∨
      ∃ v' : List (Slice κ (NoCoupon κ)), v'.map Slice.liftNoCoupon = w') :
    ∃ v v' : List (Slice κ (NoCoupon κ)), v.map Slice.liftNoCoupon = w ∧
      v'.map Slice.liftNoCoupon = w' ∧ Move v v' := by
  cases h with
  | interchange g k m =>
    obtain ⟨g', k', rfl, rfl⟩ : ∃ g' k' : Generator κ (NoCoupon κ),
        g'.liftNoCoupon = g ∧ k'.liftNoCoupon = k := by
      rcases h' with ⟨v, hv⟩ | ⟨v, hv⟩
      · obtain ⟨x, v, rfl, hx, hv⟩ := List.map_eq_cons_iff.1 hv
        obtain ⟨y, v, rfl, hy, hv⟩ := List.map_eq_cons_iff.1 hv
        exact ⟨x.gen, y.gen, congrArg Slice.gen hx, congrArg Slice.gen hy⟩
      · obtain ⟨y, v, rfl, hy, hv⟩ := List.map_eq_cons_iff.1 hv
        obtain ⟨x, v, rfl, hx, hv⟩ := List.map_eq_cons_iff.1 hv
        exact ⟨x.gen, y.gen, congrArg Slice.gen hx, congrArg Slice.gen hy⟩
    exact ⟨_, _, by simp [src_liftGenerator, tgt_liftGenerator],
      by simp [src_liftGenerator, tgt_liftGenerator], .interchange g' k' m⟩
  | curl a o => exact ⟨_, _, rfl, rfl, .curl a o⟩
  | crossingPair a b o => exact ⟨_, _, rfl, rfl, .crossingPair a b o⟩
  | triangle a b c => exact ⟨_, _, rfl, rfl, .triangle a b c⟩
  | zigzagLeft a => exact ⟨_, _, rfl, rfl, .zigzagLeft a⟩
  | zigzagRight a => exact ⟨_, _, rfl, rfl, .zigzagRight a⟩
  | slideCup x a o => exact ⟨_, _, rfl, rfl, .slideCup x a o⟩
  | slideCap x a o => exact ⟨_, _, rfl, rfl, .slideCap x a o⟩

/-- A word without coupons is no side of a move of coupons. -/
theorem not_couponRule {w w' : List (Slice κ K)} (h : CouponRule w w')
    (v : List (Slice κ (NoCoupon κ))) :
    v.map Slice.liftNoCoupon ≠ w ∧ v.map Slice.liftNoCoupon ≠ w' := by
  have key : ∀ {s t : List (TangleEnd κ)} (box : K s t) (l r : List (TangleEnd κ)),
      (⟨l, .coupon box, r⟩ : Slice κ K) ∉ v.map Slice.liftNoCoupon := by
    intro s t box l r hx
    obtain ⟨⟨l', g, r'⟩, -, hg⟩ := List.mem_map.1 hx
    cases g with
    | coupon b => exact b.elim
    | _ => exact nomatch congrArg Slice.gen hg
  obtain ⟨s, t, box, x, o, rfl, rfl⟩ | ⟨s, t, box, rfl, rfl⟩ := h
  · exact ⟨fun e => key box _ _ (e ▸ List.mem_cons_self),
      fun e => key box _ _ (e ▸ List.mem_append_right _ List.mem_cons_self)⟩
  · exact ⟨fun e => key box _ _ (e ▸ List.mem_append_right _ List.mem_cons_self),
      fun e => key box _ _ (e ▸ List.mem_append_right _ List.mem_cons_self)⟩

/-- A word without coupons that is a word between parallel strands is one without coupons. -/
theorem exists_of_lift_eq_whisker (l r : List (TangleEnd κ)) :
    ∀ {w : List (Slice κ K)} {v : List (Slice κ (NoCoupon κ))},
      v.map Slice.liftNoCoupon = w.map (Slice.whisker · l r) →
        ∃ u : List (Slice κ (NoCoupon κ)), u.map Slice.liftNoCoupon = w ∧
          u.map (Slice.whisker · l r) = v
  | [], v, h => ⟨[], rfl, (List.map_eq_nil_iff.1 h).symm⟩
  | x :: w, v, h => by
    obtain ⟨y, v, rfl, hy, hv⟩ := List.map_eq_cons_iff.1 h
    obtain ⟨u, rfl, rfl⟩ := exists_of_lift_eq_whisker l r hv
    have hg := congrArg Slice.gen hy
    refine ⟨⟨x.left, y.gen, x.right⟩ :: u, ?_, ?_⟩
    · exact congrArg (· :: _) (Slice.ext rfl hg rfl)
    · exact congrArg (· :: _) (Slice.ext (congrArg Slice.left hy).symm rfl
        (congrArg Slice.right hy).symm)

/-- A diagram isotopic to one without coupons has none, and the moves can be made without them. -/
theorem exists_equivalent_of_lift {s t : List (TangleEnd κ)} {d d' : SlicedTangle κ K s t}
    (h : Equivalent d d') :
    (∀ e : SlicedTangle κ (NoCoupon κ) s t, e.slices.map Slice.liftNoCoupon = d.slices →
      ∃ e' : SlicedTangle κ (NoCoupon κ) s t, e'.slices.map Slice.liftNoCoupon = d'.slices ∧
        e.Equivalent e') ∧
    ∀ e : SlicedTangle κ (NoCoupon κ) s t, e.slices.map Slice.liftNoCoupon = d'.slices →
      ∃ e' : SlicedTangle κ (NoCoupon κ) s t, e'.slices.map Slice.liftNoCoupon = d.slices ∧
        e.Equivalent e' := by
  induction h with
  | rel d d' h =>
    obtain ⟨b, a, w, w', l, r, hw, hd, hd'⟩ := h
    have main : ∀ {w w' : List (Slice κ K)} {d d' : SlicedTangle κ K s t},
        d.slices = b ++ (w.map (Slice.whisker · l r) ++ a) →
        d'.slices = b ++ (w'.map (Slice.whisker · l r) ++ a) →
        (∀ v : List (Slice κ (NoCoupon κ)), v.map Slice.liftNoCoupon = w →
          ∃ v' : List (Slice κ (NoCoupon κ)), v'.map Slice.liftNoCoupon = w' ∧
            ∀ e e' : SlicedTangle κ (NoCoupon κ) s t, (∃ b a,
              e.slices = b ++ (v.map (Slice.whisker · l r) ++ a) ∧
              e'.slices = b ++ (v'.map (Slice.whisker · l r) ++ a)) → e.Equivalent e') →
        ∀ e : SlicedTangle κ (NoCoupon κ) s t, e.slices.map Slice.liftNoCoupon = d.slices →
          ∃ e' : SlicedTangle κ (NoCoupon κ) s t, e'.slices.map Slice.liftNoCoupon = d'.slices ∧
            e.Equivalent e' := by
      intro w w' d d' hd hd' hv e he
      obtain ⟨b₀, x, hx, rfl, hx'⟩ := List.map_eq_append_iff.1 (he.trans hd)
      obtain ⟨w₀, a₀, rfl, hw₀, rfl⟩ := List.map_eq_append_iff.1 hx'
      obtain ⟨v, hv', rfl⟩ := exists_of_lift_eq_whisker l r hw₀
      obtain ⟨v', rfl, hE⟩ := hv v hv'
      have hs : (b₀ ++ (v'.map (Slice.whisker · l r) ++ a₀)).map Slice.liftNoCoupon =
          d'.slices := by
        rw [hd', List.map_append, List.map_append, map_liftNoCoupon_whisker]
      exact ⟨⟨b₀ ++ (v'.map (Slice.whisker · l r) ++ a₀), isPath_lift_iff.1 (hs ▸ d'.isPath)⟩, hs,
        hE _ _ ⟨b₀, a₀, hx, rfl⟩⟩
    rcases hw with hw | hw
    · refine ⟨main hd hd' fun v hv => ?_, main hd' hd fun v hv => ?_⟩
      · obtain ⟨u, u', hu, hu', hm⟩ := exists_move hw (.inl ⟨v, hv⟩)
        obtain rfl := List.map_injective_iff.2 liftNoCoupon_injective (hu.trans hv.symm)
        exact ⟨u', hu', fun e e' ⟨b, a, he, he'⟩ => .rel _ _ ⟨b, a, u, u', l, r, .inl hm, he, he'⟩⟩
      · obtain ⟨u, u', hu, hu', hm⟩ := exists_move hw (.inr ⟨v, hv⟩)
        obtain rfl := List.map_injective_iff.2 liftNoCoupon_injective (hu'.trans hv.symm)
        exact ⟨u, hu, fun e e' ⟨b, a, he, he'⟩ =>
          .symm _ _ (.rel _ _ ⟨b, a, u, u', l, r, .inl hm, he', he⟩)⟩
    · exact ⟨main hd hd' fun v hv => ((not_couponRule hw v).1 hv).elim,
        main hd' hd fun v hv => ((not_couponRule hw v).2 hv).elim⟩
  | refl d => exact ⟨fun e he => ⟨e, he, .refl _⟩, fun e he => ⟨e, he, .refl _⟩⟩
  | symm d d' _ ih => exact ⟨ih.2, ih.1⟩
  | trans d d' d'' _ _ ih ih' =>
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨e', he', h⟩ := ih.1 e he
      obtain ⟨e'', he'', h'⟩ := ih'.1 e' he'
      exact ⟨e'', he'', h.trans _ _ _ h'⟩
    · obtain ⟨e', he', h⟩ := ih'.2 e he
      obtain ⟨e'', he'', h'⟩ := ih.2 e' he'
      exact ⟨e'', he'', h.trans _ _ _ h'⟩

/-- Diagrams without coupons that are isotopic among the diagrams with coupons are isotopic. -/
theorem equivalent_of_lift {s t : List (TangleEnd κ)} {e e' : SlicedTangle κ (NoCoupon κ) s t}
    {d d' : SlicedTangle κ K s t} (h : d.Equivalent d')
    (he : e.slices.map Slice.liftNoCoupon = d.slices)
    (he' : e'.slices.map Slice.liftNoCoupon = d'.slices) : e.Equivalent e' := by
  obtain ⟨e'', h'', h⟩ := (exists_equivalent_of_lift h).1 e he
  obtain rfl : e'' = e' := SlicedTangle.ext
    (List.map_injective_iff.2 liftNoCoupon_injective (h''.trans he'.symm))
  exact h

end Lift

section Colours

variable {κ : Type w} {κ' : Type w'} {F : κ → κ'}

/-- A diagram without coupons needs no coupons in other colours. -/
abbrev noBox {K : List (TangleEnd κ') → List (TangleEnd κ') → Type v} {s t : List (TangleEnd κ)}
    (box : NoCoupon κ s t) : K (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)) :=
  box.elim

/-- Isotopy of diagrams depends only on their words. -/
theorem equivalent_congr {K : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {s s' t t' : List (TangleEnd κ)} (hs : s = s') (ht : t = t') {d d' : SlicedTangle κ K s t}
    {e e' : SlicedTangle κ K s' t'} (hd : d.slices = e.slices) (hd' : d'.slices = e'.slices)
    (h : d.Equivalent d') : e.Equivalent e' := by
  subst hs ht
  rwa [SlicedTangle.ext hd, SlicedTangle.ext hd'] at h

/-- Diagrams without coupons are isotopic if they are so in other colours, one for each. -/
theorem equivalent_of_mapColours (hF : Function.Injective F) {s t : List (TangleEnd κ)}
    {T T' : SlicedTangle κ (NoCoupon κ) s t}
    (h : (T.mapColours F noBox : SlicedTangle κ' (NoCoupon κ') _ _).Equivalent
      (T'.mapColours F noBox)) : T.Equivalent T' := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have key : ∀ w : List (Slice κ (NoCoupon κ)), w = []
      | [] => rfl
      | ⟨_, .crossing a _ _, _⟩ :: _ => hκ.elim a.1
      | ⟨_, .cup a, _⟩ :: _ => hκ.elim a.1
      | ⟨_, .cap a, _⟩ :: _ => hκ.elim a.1
    rw [show T = T' from SlicedTangle.ext ((key _).trans (key _).symm)]
    exact .refl _
  · obtain ⟨L, hL⟩ := hF.hasLeftInverse
    have hs : ∀ s : List (TangleEnd κ),
        (s.map (Prod.map F _root_.id)).map (Prod.map L _root_.id) = s := fun s => by
      simp [List.map_map, Function.comp_def, Prod.map, hL _]
    have hw : ∀ w : List (Slice κ (NoCoupon κ)),
        (w.map (Slice.mapColours F (Coupon' := NoCoupon κ') noBox)).map
          (Slice.mapColours L (Coupon' := NoCoupon κ) noBox) = w := fun w => by
      rw [List.map_map]
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
      obtain ⟨l, g, r⟩ := x
      cases g with
      | coupon box => exact box.elim
      | _ => simp [Slice.mapColours, Generator.mapColours, hs, Prod.map, hL _]
    exact equivalent_congr (hs s) (hs t) (hw _) (hw _) (h.mapColours L noBox)

end Colours

end Published2.Links.RibbonTangles
