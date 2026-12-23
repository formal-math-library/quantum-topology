/-
Isotopic words stay isotopic when strands of chosen colours are reversed.
-/
import Canon.Bridge.Proofs.Manifold3.TorusBundle.WordLevels
import Canon.Bridge.Proofs.SpinModular.LineTensor
import Canon.Lemmas.Links3.Proofs.Braid.PairTwists

/-!
# Words with new colours and directions

Isotopic words of slices stay isotopic when their strands get new colours and the strands of chosen
colours are reversed.

## Main results

* `Canon.SlicedTangle.WordIsotopic.redirect`, `Canon.SlicedTangle.PlainIsotopic.redirect`
-/

namespace Canon.SlicedTangle

variable {κ κ' : Type} (g : κ → κ') (σ : κ → Bool)

theorem Generator.src_redirect (x : Generator κ (NoCoupon κ)) :
    (x.redirect g σ).src = x.src.map (redirectEnd g σ) := by
  simpa [Slice.src, Slice.redirect] using Slice.src_redirect g σ ⟨[], x, []⟩

theorem Generator.tgt_redirect (x : Generator κ (NoCoupon κ)) :
    (x.redirect g σ).tgt = x.tgt.map (redirectEnd g σ) := by
  simpa [Slice.tgt, Slice.redirect] using Slice.tgt_redirect g σ ⟨[], x, []⟩

theorem redirectEnd_redirectEnd {κ'' : Type} (g' : κ' → κ'') (σ' : κ' → Bool) (a : TangleEnd κ) :
    redirectEnd g' σ' (redirectEnd g σ a) = redirectEnd (g' ∘ g) (fun k => σ' (g k) ^^ σ k) a := by
  simp [redirectEnd]

theorem Slice.redirect_redirect {κ'' : Type} (g' : κ' → κ'') (σ' : κ' → Bool)
    (x : Slice κ (NoCoupon κ)) :
    (x.redirect g σ).redirect g' σ' = x.redirect (g' ∘ g) fun k => σ' (g k) ^^ σ k := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Generator.redirect, redirectEnd_redirectEnd]

theorem Move.redirect {w w' : List (Slice κ (NoCoupon κ))} (m : Move w w') :
    Move (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  cases m with
  | interchange x y k =>
    simpa [Slice.redirect, Generator.src_redirect, Generator.tgt_redirect] using
      Move.interchange (x.redirect g σ) (y.redirect g σ) (k.map (redirectEnd g σ))
  | curl a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.curl (redirectEnd g σ a) o
  | crossingPair a b o =>
    simpa [Slice.redirect, Generator.redirect] using
      Move.crossingPair (redirectEnd g σ a) (redirectEnd g σ b) o
  | triangle a b c =>
    simpa [Slice.redirect, Generator.redirect] using
      Move.triangle (redirectEnd g σ a) (redirectEnd g σ b) (redirectEnd g σ c)
  | zigzagLeft a =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.zigzagLeft (redirectEnd g σ a)
  | zigzagRight a =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.zigzagRight (redirectEnd g σ a)
  | slideCup x a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.slideCup (redirectEnd g σ x) (redirectEnd g σ a) o
  | slideCap x a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.slideCap (redirectEnd g σ x) (redirectEnd g σ a) o

variable {s t : List (TangleEnd κ)} {w w' : List (Slice κ (NoCoupon κ))}

/-- Classes of diagrams for local moves go to classes of diagrams when moves go to moves. -/
private theorem locallyEquivalent_redirect
    {R : List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) → Prop}
    {R' : List (Slice κ' (NoCoupon κ')) → List (Slice κ' (NoCoupon κ')) → Prop}
    (hR : ∀ w w', R w w' → R' (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)))
    {d d' : SlicedTangle κ (NoCoupon κ) s t} (h : LocallyEquivalent R d d') :
    LocallyEquivalent R' ⟨d.slices.map (Slice.redirect g σ), d.isPath.redirect g σ⟩
      ⟨d'.slices.map (Slice.redirect g σ), d'.isPath.redirect g σ⟩ := by
  refine Quot.eqvGen_exact (congrArg (Quot.map (fun x : SlicedTangle κ (NoCoupon κ) s t =>
    (⟨x.slices.map (Slice.redirect g σ), x.isPath.redirect g σ⟩ : SlicedTangle κ' _ _ _)) ?_)
      (Quot.eqvGen_sound h))
  rintro x y ⟨below, above, v, v', l, r, hv, hx, hy⟩
  have hmap (u : List (Slice κ (NoCoupon κ))) :
      (below ++ (u.map (Slice.whisker · l r) ++ above)).map (Slice.redirect g σ) =
        below.map (Slice.redirect g σ) ++ ((u.map (Slice.redirect g σ)).map
          (Slice.whisker · (l.map (redirectEnd g σ)) (r.map (redirectEnd g σ))) ++
            above.map (Slice.redirect g σ)) := by
    simp [Function.comp_def, Slice.redirect_whisker]
  exact ⟨_, _, _, _, _, _, hR v v' hv, (congrArg _ hx).trans (hmap v),
    (congrArg _ hy).trans (hmap v')⟩

/-- Isotopic words stay isotopic with new colours and strands reversed. -/
theorem WordIsotopic.redirect (h : WordIsotopic s t w w') :
    WordIsotopic (s.map (redirectEnd g σ)) (t.map (redirectEnd g σ))
      (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  obtain ⟨hp, hp', e⟩ := h
  refine ⟨hp.redirect g σ, hp'.redirect g σ, locallyEquivalent_redirect g σ (fun v v' m => ?_) e⟩
  obtain m | ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := m
  · exact .inl (m.redirect g σ)
  · exact box.elim
  · exact box.elim

/-- Words of one unframed isotopy class stay so with new colours and strands reversed. -/
theorem PlainIsotopic.redirect (h : PlainIsotopic s t w w') :
    PlainIsotopic (s.map (redirectEnd g σ)) (t.map (redirectEnd g σ))
      (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  obtain ⟨hp, hp', e⟩ := h
  refine ⟨hp.redirect g σ, hp'.redirect g σ, locallyEquivalent_redirect g σ (fun v v' m => ?_) e⟩
  cases m with
  | turaev m => exact .turaev (m.redirect g σ)
  | uncurl a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      PlainMove.uncurl (redirectEnd g σ a) o

theorem map_redirect_natSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (natSlices L v).map (Slice.redirect g σ) = natSlices (L.map (redirectEnd g σ)) v
  | _, [] => rfl
  | L, (j, o) :: v => by
    rw [natSlices, natSlices, ← List.map_drop]
    split
    · next a b r h =>
      simp only [h, List.map_cons, map_redirect_natSlices]
      simp [Slice.redirect, Generator.redirect]
    · next h =>
      rw [map_redirect_natSlices]
      split
      · next a b r h' =>
        obtain ⟨a', _, h₁, rfl, h₂⟩ := List.map_eq_cons_iff.1 h'
        obtain ⟨b', r', rfl, -, -⟩ := List.map_eq_cons_iff.1 h₂
        exact absurd h₁ (h a' b' r')
      · rfl

theorem map_redirect_rightClosure (L : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    (rightClosure L w).map (Slice.redirect g σ) =
      rightClosure (L.map (redirectEnd g σ)) (w.map (Slice.redirect g σ)) := by
  have h : (dualEnds L).map (redirectEnd g σ) = dualEnds (L.map (redirectEnd g σ)) := by
    simp [dualEnds, Function.comp_def, redirectEnd_flip]
  simp [rightClosure, map_redirect_cupsWord, map_redirect_capsWord, Slice.redirect_whisker,
    Function.comp_def, h]

section SelfWrithe

variable [DecidableEq κ] [DecidableEq κ'] {g}

omit [DecidableEq κ] [DecidableEq κ'] in
/-- A crossing of a strand with itself counts for its new colour as it did for the old one, with the
same sign. -/
theorem Slice.selfFactor_redirect {G : Type*} [CommGroup G] (hg : Function.Injective g)
    (θ : κ' → G) (x : Slice κ (NoCoupon κ)) :
    (x.redirect g σ).selfFactor θ = x.selfFactor (θ ∘ g) := by
  rcases x with ⟨l, ⟨a, b, o⟩ | _ | _ | box, r⟩
  · have he (y : TangleEnd κ) : (redirectEnd g σ y).1 = g y.1 := rfl
    by_cases h : a.1 = b.1 <;> simp [selfFactor, redirect, Generator.redirect,
      crossingIsPositive_redirect, he, hg.eq_iff, h]
  · rfl
  · rfl
  · exact nomatch box

/-- New colours that do not identify two of the old ones keep the self-writhes, and so does the
reversal of all strands of a colour. -/
theorem selfWrithe_redirect (hg : Function.Injective g) (k : κ) (w : List (Slice κ (NoCoupon κ))) :
    selfWrithe (g k) (w.map (Slice.redirect g σ)) = selfWrithe k w := by
  have hk : colourWeight (g k) ∘ g = colourWeight k := by
    funext x
    simp [colourWeight, hg.eq_iff]
  simp only [selfWrithe, selfWeight, List.map_map, Function.comp_def,
    Slice.selfFactor_redirect σ hg, ← hk]

omit [DecidableEq κ] in
/-- A colour that does not occur has self-writhe zero. -/
theorem selfWrithe_redirect_of_ne {c : κ'} (h : ∀ k, g k ≠ c) (w : List (Slice κ (NoCoupon κ))) :
    selfWrithe c (w.map (Slice.redirect g σ)) = 0 := by
  refine toAdd_eq_zero.2 (List.prod_eq_one fun z hz => ?_)
  simp only [List.map_map, List.mem_map] at hz
  obtain ⟨⟨l, x, r⟩, -, rfl⟩ := hz
  cases x with
  | coupon box => exact nomatch box
  | crossing a b o =>
    have hc : colourWeight c (redirectEnd g σ a).1 = 1 := if_neg (h a.1)
    simp [Slice.selfFactor, Slice.redirect, Generator.redirect, hc]
  | _ => rfl

end SelfWrithe

/-- A recolouring with a left inverse keeps a word colour-connected. -/
theorem ColourConnected.recolour_of_leftInverse (h : ColourConnected w) {g' : κ' → κ}
    (hg : Function.LeftInverse g' g) : ColourConnected (recolour g w) :=
  fun _ f v hv hrec x hx a ha y hy b hb hab => by
  refine h (g' ∘ f) v hv ?_ x hx a ha y hy b hb (congrArg g' hab)
  have h₁ := congrArg (recolour g') hrec
  rw [recolour, recolour, recolour, recolour, List.map_map, List.map_map] at h₁
  refine ((List.map_congr_left fun z _ => ?_).trans h₁).trans
    ((List.map_congr_left fun z _ => ?_).trans (List.map_id _))
  · simp [← Slice.redirect_false, Slice.redirect_redirect, Function.comp_def]
  · have e : (redirectEnd g' fun _ => false) ∘ (redirectEnd g fun _ => false) = _root_.id :=
      funext fun a => by simp [redirectEnd, hg _]
    obtain ⟨l, z, r⟩ := z
    cases z with
    | coupon box => exact nomatch box
    | _ => simp [← Slice.redirect_false, Slice.redirect, Generator.redirect, redirectEnd, hg _, e]

end Canon.SlicedTangle
