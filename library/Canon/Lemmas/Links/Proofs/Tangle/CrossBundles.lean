import Canon.Lemmas.Links.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Bundles

/-!
# One bundle of strands carried across another

`Canon.ChainMail.crossBundles o s t` is the sliced diagram that carries the strands `s` from the
left of the strands `t` to their right, over them or under them. The braiding
`TangleB.FT.braidedCategory` of the category of framed tangles consists of the framed tangles in
which the strands of one sign word pass over those of another. The two agree: the diagram
`crossBundles true s t` draws the braiding of `s` and `t`, the diagram `crossBundles false s t`
draws the inverse of the braiding of `t` and `s`, and up to isotopy they are the only diagrams that
do so, whatever the colours of the strands.

## Main results

* `Published.Links.CrossBundles.exists_lift_equivalent`: isotopies of diagrams lift along a change
  of colours.
* `Published.Links.CrossBundles.equivalent_crossBundles_iff`: crossings of bundles and the braiding.
* `Published.Links.CrossBundles.slices_crossBundles`: coupons play no part in them.
-/

universe u u' v

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle
open Canon.ChainMail (crossBundles)
open Published.Links.SlicedTangle
open TangleB (FT)

namespace Published.Links.CrossBundles

variable {κ : Type u} {s t : List (TangleEnd κ)}

/-! ### Changes of colours -/

section Colours

variable {κ' : Type u'} {f : κ → κ'}

/-- A move that removes all slices removes two of them. -/
theorem length_eq_two_of_move_nil {W W' : List (Slice κ' (NoCoupon κ'))} (m : Move W W')
    (h : W' = []) : W.length = 2 := by
  cases m <;> simp at h ⊢

/-- A lift of a Turaev move along a change of colours is a Turaev move. -/
theorem move_of_plainMove {W W' : List (Slice κ' (NoCoupon κ'))} (m : Move W W')
    {V V' : List (Slice κ (NoCoupon κ))} (hV : recolour f V = W) (hV' : recolour f V' = W')
    (h : PlainMove V V') : Move V V' := by
  cases h with
  | turaev h => exact h
  | uncurl a o =>
    have := length_eq_two_of_move_nil m hV'.symm
    rw [← hV] at this
    simp at this

/-- A Turaev move between vertical strands lifts along a change of colours, in both directions. -/
theorem exists_lift_move {W W' : List (Slice κ' (NoCoupon κ'))} (m : Move W W')
    {l r : List (TangleEnd κ')} {S T : List (TangleEnd κ)} {V : List (Slice κ (NoCoupon κ))}
    (hV : IsPath S V T)
    (hW : IsPath (S.map (Prod.map f id)) (W.map (Slice.whisker · l r)) (T.map (Prod.map f id)))
    (hW' : IsPath (S.map (Prod.map f id)) (W'.map (Slice.whisker · l r))
      (T.map (Prod.map f id))) :
    (recolour f V = W.map (Slice.whisker · l r) →
      ∃ V', recolour f V' = W'.map (Slice.whisker · l r) ∧ WordIsotopic S T V V') ∧
    (recolour f V = W'.map (Slice.whisker · l r) →
      ∃ V', recolour f V' = W.map (Slice.whisker · l r) ∧ WordIsotopic S T V V') := by
  obtain ⟨s', t', hp, hp', hS, -⟩ := plainMove_window (.turaev m) hW hW'
  obtain ⟨l₁, R, rfl, rfl, hR⟩ := List.map_eq_append_iff.1 hS
  obtain ⟨s₁, r₁, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hR
  have key : ∀ U : List (Slice κ (NoCoupon κ)), recolour f (U.map (Slice.whisker · l₁ r₁)) =
      (recolour f U).map (Slice.whisker · (l₁.map (Prod.map f id)) (r₁.map (Prod.map f id))) :=
    fun U => by simp [recolour, Function.comp_def, Slice.colourStrands_whisker]
  constructor <;> intro e
  · obtain ⟨V₁, t₁, hV₁, e₁, rfl, rfl⟩ := exists_lift_whisker hp _ _ hV e rfl rfl rfl rfl
    obtain ⟨V₂, e₂, hV₂, h⟩ := (exists_lift_plainMove (.turaev m) hp hp' rfl hV₁).1 e₁
    exact ⟨V₂.map (Slice.whisker · l₁ r₁), by rw [key, e₂], (WordIsotopic.of_move
      (Or.inl (move_of_plainMove m e₁ e₂ h)) hV₁ hV₂).whisker l₁ r₁⟩
  · obtain ⟨V₁, t₁, hV₁, e₁, rfl, rfl⟩ := exists_lift_whisker hp' _ _ hV e rfl rfl rfl rfl
    obtain ⟨V₂, e₂, hV₂, h⟩ := (exists_lift_plainMove (.turaev m) hp hp' rfl hV₁).2 e₁
    exact ⟨V₂.map (Slice.whisker · l₁ r₁), by rw [key, e₂], (WordIsotopic.of_move
      (Or.inl (move_of_plainMove m e₂ e₁ h)) hV₂ hV₁).symm.whisker l₁ r₁⟩

/-- The bottom line of a word is determined by its top line. -/
theorem src_unique {S S' T : List (TangleEnd κ)} {W : List (Slice κ (NoCoupon κ))}
    (h : IsPath S W T) (h' : IsPath S' W T) : S = S' := by
  cases W with
  | nil => exact h.trans h'.symm
  | cons x W => exact h.1.symm.trans h'.1

/-- The replacement of a part of a diagram lifts along a change of colours if the replacement of
the word does. -/
theorem exists_lift_of_word {x y : SlicedTangle κ' (NoCoupon κ') (s.map (Prod.map f id))
      (t.map (Prod.map f id))} {b a W W' : List (Slice κ' (NoCoupon κ'))}
    (hx : x.slices = b ++ (W ++ a)) (hy : y.slices = b ++ (W' ++ a))
    (h : ∀ {S T : List (TangleEnd κ)} {V : List (Slice κ (NoCoupon κ))}, IsPath S V T →
      IsPath (S.map (Prod.map f id)) W (T.map (Prod.map f id)) →
      IsPath (S.map (Prod.map f id)) W' (T.map (Prod.map f id)) → recolour f V = W →
        ∃ V', recolour f V' = W' ∧ WordIsotopic S T V V')
    (d : SlicedTangle κ (NoCoupon κ) s t) (hd : d.colourStrands f = x) :
    ∃ e : SlicedTangle κ (NoCoupon κ) s t, e.colourStrands f = y ∧ Equivalent d e := by
  obtain ⟨D, hD⟩ := d
  have e : recolour f D = b ++ (W ++ a) := (congrArg SlicedTangle.slices hd).trans hx
  obtain ⟨b₁, q, rfl, rfl, hq⟩ := List.map_eq_append_iff.1 e
  obtain ⟨V, a₁, rfl, hV, rfl⟩ := List.map_eq_append_iff.1 hq
  obtain ⟨S, hb, h₁⟩ := isPath_append_iff.1 hD
  obtain ⟨T, hVp, ha⟩ := isPath_append_iff.1 h₁
  obtain ⟨S', hb', h₂⟩ := isPath_append_iff.1 (hy ▸ y.isPath)
  obtain ⟨T', hW', ha'⟩ := isPath_append_iff.1 h₂
  obtain rfl := hb'.tgt_unique (hb.colourStrands f)
  obtain rfl := src_unique ha' (ha.colourStrands f)
  obtain ⟨V', e', i⟩ := h hVp (hV ▸ hVp.colourStrands f) hW' hV
  have i' := (i.appendRight ha).appendLeft hb
  refine ⟨⟨_, i'.isPath_right⟩, SlicedTangle.ext ?_, i'.2.2⟩
  rw [hy, ← e']
  simp [SlicedTangle.colourStrands, recolour]

/-- Isotopies of diagrams lift along a change of colours: when a diagram with new colours is
isotopic to another one, the diagram with the old colours is isotopic to one that becomes the other
one with the new colours. -/
theorem exists_lift_equivalent {x y : SlicedTangle κ' (NoCoupon κ') (s.map (Prod.map f id))
      (t.map (Prod.map f id))} (h : Equivalent x y) :
    (∀ d : SlicedTangle κ (NoCoupon κ) s t, d.colourStrands f = x →
      ∃ e : SlicedTangle κ (NoCoupon κ) s t, e.colourStrands f = y ∧ Equivalent d e) ∧
    (∀ d : SlicedTangle κ (NoCoupon κ) s t, d.colourStrands f = y →
      ∃ e : SlicedTangle κ (NoCoupon κ) s t, e.colourStrands f = x ∧ Equivalent d e) := by
  induction h with
  | rel x y h =>
    obtain ⟨b, a, W, W', l, r, m | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩, hx, hy⟩ := h
    · exact ⟨exists_lift_of_word hx hy fun hV hW hW' => (exists_lift_move m hV hW hW').1,
        exists_lift_of_word hy hx fun hV hW' hW => (exists_lift_move m hV hW hW').2⟩
    · exact e.elim
    · exact e.elim
  | refl x => exact ⟨fun d hd => ⟨d, hd, .refl d⟩, fun d hd => ⟨d, hd, .refl d⟩⟩
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' =>
    constructor
    · intro d hd
      obtain ⟨e, he, i⟩ := ih.1 d hd
      obtain ⟨e', he', i'⟩ := ih'.1 e he
      exact ⟨e', he', i.trans _ _ _ i'⟩
    · intro d hd
      obtain ⟨e, he, i⟩ := ih'.2 d hd
      obtain ⟨e', he', i'⟩ := ih.2 e he
      exact ⟨e', he', i.trans _ _ _ i'⟩

theorem signs_map (f : κ → κ') (s : List (TangleEnd κ)) :
    signs (s.map (Prod.map f id)) = signs s := by
  simp [signs]

theorem toSlab_colourStrands (f : κ → κ') (x : Slice κ (NoCoupon κ)) :
    toSlab (x.colourStrands f) = toSlab x := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon e => exact e.elim
  | _ => simp [toSlab, Slice.colourStrands, signs_map, toGen, Generator.colourStrands]

/-- The framed tangle that a diagram draws does not depend on the colours. -/
theorem framedTangle_colourStrands (f : κ → κ') (d : SlicedTangle κ (NoCoupon κ) s t)
    {v w : List Bool} (hv : signs s = v) (hw : signs t = w) :
    framedTangle (d.colourStrands f) ((signs_map f s).trans hv) ((signs_map f t).trans hw) =
      framedTangle d hv hw :=
  congrArg FT.classFunctor.map (TangleB.RibbonCat.ofWord_congr (by
    simp [SlicedTangle.colourStrands, toSlab_colourStrands]) _ _)

/-- Words of crossings on the same row of ends are equal when they agree up to the colours. -/
theorem eq_of_recolour_eq {W W' : List (Slice κ (NoCoupon κ))} {t' : List (TangleEnd κ)}
    (hc : ∀ x ∈ W, ∃ a b o, x.gen = .crossing a b o) (h : IsPath s W t) (h' : IsPath s W' t')
    (e : recolour f W' = recolour f W) : W' = W := by
  induction W generalizing s W' with
  | nil => exact List.map_eq_nil_iff.1 e
  | cons x W ih =>
    obtain ⟨x', V, rfl, ex, eV⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨l, g, r⟩ := x
    obtain ⟨a, b, o, rfl⟩ := hc _ List.mem_cons_self
    obtain ⟨l', a', b', r', rfl, hl, -, -, -⟩ := exists_of_colourStrands_eq_crossing ex
    have e₁ : l' ++ ([a', b'] ++ r') = l ++ ([a, b] ++ r) := h'.1.trans h.1.symm
    obtain ⟨rfl, e₂⟩ := List.append_inj e₁ (by simpa using congrArg List.length hl)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e₂
    obtain ⟨rfl, rfl, rfl⟩ := e₂
    rw [ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h.2 h'.2 eV]

end Colours

/-! ### The crossing of two bundles -/

theorem framedTangle_crossBundles_true (s t : List (TangleEnd κ)) :
    framedTangle (crossBundles true s t) (signs_append s t) (signs_append t s) =
      (β_ (FT.of (signs s)) (FT.of (signs t))).hom :=
  (congrArg FT.classFunctor.map
    (TangleB.RibbonCat.ofWord_congr (toSlab_braidWord s t) _ _)).trans
      (FT.classFunctor_map_braiding_hom (signs s) (signs t))

theorem framedTangle_crossBundles_false (s t : List (TangleEnd κ)) :
    framedTangle (crossBundles false s t) (signs_append s t) (signs_append t s) =
      (β_ (FT.of (signs t)) (FT.of (signs s))).inv := by
  rw [← Iso.comp_hom_eq_id, ← framedTangle_crossBundles_true, ← framedTangle_comp]
  exact (framedTangle_eq_of_equivalent (d' := SlicedTangle.id _)
    (wordIsotopic_braidWord_back false s t).2.2 _ _).trans (framedTangle_id _)

theorem exists_crossing_of_mem_passRight (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    ∀ y ∈ passRight (Coupon := NoCoupon κ) x o s, ∃ a b o', y.gen = .crossing a b o' := by
  induction s with
  | nil => simp [passRight]
  | cons a s ih =>
    simp only [passRight, List.mem_cons, List.mem_map, forall_eq_or_imp]
    refine ⟨⟨x, a, o, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ih y hy

theorem exists_crossing_of_mem_braidWord (o : Bool) (s t : List (TangleEnd κ)) :
    ∀ y ∈ braidWord (Coupon := NoCoupon κ) o s t, ∃ a b o', y.gen = .crossing a b o' := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [braidWord, List.mem_append, List.mem_map]
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ih y hy
    · exact exists_crossing_of_mem_passRight a o t y hy

/-- A diagram that draws the same framed tangle as the crossing of two bundles is isotopic to it. -/
theorem equivalent_of_framedTangle_eq_crossBundles {o : Bool}
    {d : SlicedTangle κ (NoCoupon κ) (s ++ t) (t ++ s)}
    (h : framedTangle d (signs_append s t) (signs_append t s) =
      framedTangle (crossBundles o s t) (signs_append s t) (signs_append t s)) :
    Equivalent d (crossBundles o s t) := by
  rw [← framedTangle_colourStrands (fun _ => ()) d,
    ← framedTangle_colourStrands (fun _ => ()) (crossBundles o s t)] at h
  obtain ⟨e, he, i⟩ := (exists_lift_equivalent (equivalent_of_framedTangle_eq h)).1 d rfl
  have e' : e = crossBundles o s t := SlicedTangle.ext
    (eq_of_recolour_eq (exists_crossing_of_mem_braidWord o s t) (isPath_braidWord o s t) e.isPath
      (congrArg SlicedTangle.slices he))
  exact e' ▸ i

/-- **The crossing of two bundles of strands is the braiding of the category of framed tangles.**
Let `s` and `t` be two rows of ends, with any colours. A sliced diagram without coupons from
`s ++ t` to `t ++ s` is isotopic to `Canon.ChainMail.crossBundles true s t` exactly when the framed
tangle that it draws is the braiding of the sign words of `s` and `t` in
`TangleB.FT.braidedCategory`, and it is isotopic to `Canon.ChainMail.crossBundles false s t` exactly
when the framed tangle is the inverse of the braiding of the sign words of `t` and `s`. -/
theorem equivalent_crossBundles_iff (d : SlicedTangle κ (NoCoupon κ) (s ++ t) (t ++ s)) :
    (Equivalent d (crossBundles true s t) ↔
      framedTangle d (signs_append s t) (signs_append t s) =
        (β_ (FT.of (signs s)) (FT.of (signs t))).hom) ∧
    (Equivalent d (crossBundles false s t) ↔
      framedTangle d (signs_append s t) (signs_append t s) =
        (β_ (FT.of (signs t)) (FT.of (signs s))).inv) := by
  rw [← framedTangle_crossBundles_true, ← framedTangle_crossBundles_false]
  exact ⟨⟨fun h => framedTangle_eq_of_equivalent h _ _, equivalent_of_framedTangle_eq_crossBundles⟩,
    ⟨fun h => framedTangle_eq_of_equivalent h _ _, equivalent_of_framedTangle_eq_crossBundles⟩⟩

/-! ### Coupons -/

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

theorem colourStrands_id_whisker (W : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (W.map (Slice.whisker · l r)).map (Slice.colourStrands (Coupon := Coupon) id) =
      (W.map (Slice.colourStrands id)).map (Slice.whisker · l r) := by
  simp [Function.comp_def, Slice.colourStrands_whisker]

theorem colourStrands_id_passRight (x : TangleEnd κ) (o : Bool) (s : List (TangleEnd κ)) :
    (passRight x o s).map (Slice.colourStrands (Coupon := Coupon) id) = passRight x o s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [passRight, List.map_cons, colourStrands_id_whisker, ih]
    simp [passRight, Slice.colourStrands, Generator.colourStrands]

/-- Coupons play no part in the crossing of two bundles: among the diagrams with coupons it is the
same word of crossings as among those without coupons. -/
theorem slices_crossBundles (o : Bool) (s t : List (TangleEnd κ)) :
    (crossBundles (Coupon := Coupon) o s t).slices =
      (crossBundles (Coupon := NoCoupon κ) o s t).slices.map (Slice.colourStrands id) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change braidWord o s t = (braidWord o s t).map _ at ih
    change braidWord o (a :: s) t = (braidWord o (a :: s) t).map _
    rw [braidWord, braidWord, List.map_append, colourStrands_id_whisker, colourStrands_id_whisker,
      ← ih, colourStrands_id_passRight]

end Published.Links.CrossBundles
