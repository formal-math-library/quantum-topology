/-
The shape of a flat piece as seen through the charts at its two ends.
-/
import Canon.Lemmas.FloerLinks.FlatMap.FlatUnique
import Canon.Lemmas.FloerLinks.FlatMap.FlatLevels
import Canon.Lemmas.Jordan.Arc

/-!
# Shapes of flat pieces

A piece over a disc has the shape of a set of points of the plane and time when its points go
homeomorphically onto that set, through the two charts at the planes and the first on the rim, no
other point going to the rim.  Flat maps of pieces of one shape are equal, shapes are carried on
by homeomorphisms that fix the rim, and stacks of pieces have the stacks of the shapes.

## Main definitions

* `FloerLinks.FlatMap.endMap`: what the two charts do on the rim.
* `FloerLinks.FlatMap.IsShaped`: a piece has the shape of a set.

## Main results

* `FloerLinks.FlatMap.IsShaped.relHomeomorph`: pieces of one shape are homeomorphic.
* `FloerLinks.FlatMap.IsShaped.toFun_eq`: **flat maps of one shape are equal**.
* `FloerLinks.FlatMap.IsShaped.congr`: shapes go along homeomorphisms fixing the rim.
* `FloerLinks.FlatMap.IsShaped.stack`: shapes stack.
* `FloerLinks.FlatMap.isShaped_of_levels`: pieces whose levels a family of charts moves.
-/

noncomputable section

open GlFoam FoamCat Set Function

namespace FloerLinks.FlatMap

variable {D D' : DrawnDiagram} {U Z : Set (ℝ × ℝ)} {N : ℕ} {d d' : ℤ} {T T' R : LocalTerm N}
  {h₀ h₁ h₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S S' : Set Trace.Space}

/-- The first chart on the plane below and at the sides, the second on the plane above. -/
def endMap (h₀ h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : Trace.Space) : Trace.Space :=
  if x.2 = 1 then (h₁ x.1, 1) else (h₀ x.1, x.2)

/-- The height is kept. -/
theorem endMap_snd (x : Trace.Space) : (endMap h₀ h₁ x).2 = x.2 := by
  unfold endMap
  split_ifs with h
  exacts [h.symm, rfl]

/-- It is injective. -/
theorem endMap_injective : Injective (endMap h₀ h₁) := fun x y e => by
  have hh : x.2 = y.2 := by simpa [endMap_snd] using congrArg Prod.snd e
  unfold endMap at e
  rw [← hh] at e
  split_ifs at e
  exacts [Prod.ext (h₁.injective (congrArg Prod.fst e)) hh,
    Prod.ext (h₀.injective (congrArg Prod.fst e)) hh]

/-- Where the charts agree on `Z`, the rim goes to the rim. -/
theorem endMap_mem_pieceRim {x : Trace.Space} (heq : EqOn h₀ h₁ Z) (hx : x ∈ pieceRim Z) :
    endMap h₀ h₁ x ∈ pieceRim (h₀ '' Z) := by
  rcases hx with hx | hx | hx
  · refine Or.inl ⟨x.1, hx, ?_⟩
    unfold endMap
    split_ifs with h
    exacts [heq hx, rfl]
  · exact Or.inr (Or.inl (by rw [endMap_snd, hx]))
  · exact Or.inr (Or.inr (by rw [endMap_snd, hx]))

/-- The piece has the shape of `S`: a continuous bijection onto it is the map of the two charts
on the rim and takes only rim points to rim points. -/
def IsShaped (h₀ h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Z : Set (ℝ × ℝ)) (T : LocalTerm N)
    (S : Set Trace.Space) : Prop :=
  ∃ a : Trace.Space → Trace.Space, ContinuousOn a T.support ∧ InjOn a T.support ∧
    a '' T.support = S ∧ EqOn a (endMap h₀ h₁) (T.support ∩ pieceRim Z) ∧
    ∀ x ∈ T.support, a x ∈ pieceRim (h₀ '' Z) → x ∈ pieceRim Z

namespace IsShaped

/-- **Pieces of one shape are homeomorphic**, fixing the rim. -/
theorem relHomeomorph (h : IsShaped h₀ h₁ Z T S) (h' : IsShaped h₀ h₁ Z T' S)
    (heq : EqOn h₀ h₁ Z) (hc : IsCompact T.support) (hc' : IsCompact T'.support) :
    ∃ f g, IsRelHomeomorph (pieceRim Z) T.support T'.support f g := by
  obtain ⟨a, ha, hai, haS, har, hab⟩ := h
  obtain ⟨b, hb, hbi, hbS, hbr, hbb⟩ := h'
  have fwd : MapsTo a T.support (b '' T'.support) := fun x hx =>
    hbS ▸ haS ▸ mem_image_of_mem a hx
  have bwd : MapsTo b T'.support (a '' T.support) := fun x hx =>
    haS ▸ hbS ▸ mem_image_of_mem b hx
  have hfix : ∀ {A B : Trace.Space → Trace.Space} {P Q : Set Trace.Space},
      EqOn A (endMap h₀ h₁) (P ∩ pieceRim Z) → EqOn B (endMap h₀ h₁) (Q ∩ pieceRim Z) →
      (∀ y ∈ Q, B y ∈ pieceRim (h₀ '' Z) → y ∈ pieceRim Z) → InjOn B Q →
      MapsTo A P (B '' Q) → EqOn (fun x => invFunOn B Q (A x)) id (P ∩ pieceRim Z) := by
    intro A B P Q hA hB hBr hBi hAB x hx
    obtain ⟨y, hy, hyx⟩ := hAB hx.1
    have hrim : y ∈ pieceRim Z := hBr y hy (by
      rw [hyx, hA hx]
      exact endMap_mem_pieceRim heq hx.2)
    obtain rfl : y = x := endMap_injective (by rw [← hB ⟨hy, hrim⟩, hyx, hA hx])
    show invFunOn B Q (A y) = y
    rw [← hyx]
    exact hBi.leftInvOn_invFunOn hy
  refine ⟨fun x => invFunOn b T'.support (a x), fun y => invFunOn a T.support (b y),
    (Jordan.continuousOn_invFunOn hc' hb hbi).comp ha fwd,
    (Jordan.continuousOn_invFunOn hc ha hai).comp hb bwd,
    fun x hx => invFunOn_mem (fwd hx), fun x hx => invFunOn_mem (bwd hx), fun x hx => ?_,
    fun x hx => ?_, hfix har hbr hbb hbi fwd, hfix hbr har hab hai bwd⟩
  · show invFunOn a T.support (b (invFunOn b T'.support (a x))) = x
    rw [invFunOn_eq (fwd hx)]
    exact hai.leftInvOn_invFunOn hx
  · show invFunOn b T'.support (a (invFunOn a T.support (b x))) = x
    rw [invFunOn_eq (bwd hx)]
    exact hbi.leftInvOn_invFunOn hx

/-- **Flat maps of one shape are equal**, degree by degree. -/
theorem toFun_eq {F : GradedChainMap N D D' d} {G : GradedChainMap N D D' d'}
    (hF : IsFlatMap U T F) (hG : IsFlatMap U T' G) (h : IsShaped h₀ h₁ (rimPoints D U) T S)
    (h' : IsShaped h₀ h₁ (rimPoints D U) T' S) (heq : EqOn h₀ h₁ (interior U)ᶜ) (i : ℤ) :
    F.toFun i = G.toFun i := by
  obtain ⟨f, g, hfg⟩ := relHomeomorph h h' (heq.mono rimPoints_subset)
    (isCompact_support_of_isFlatMap hF).1 (isCompact_support_of_isFlatMap hG).1
  exact toFun_eq_of_relHomeomorph hF hG hfg i

/-- A shape goes along a homeomorphism that fixes the rim. -/
theorem congr (h : IsShaped h₀ h₁ Z T S) (heq : EqOn h₀ h₁ Z) {f g : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim (h₀ '' Z)) S S' f g) : IsShaped h₀ h₁ Z T S' := by
  obtain ⟨a, ha, hai, rfl, har, hab⟩ := h
  have hto : MapsTo a T.support (a '' T.support) := mapsTo_image a _
  refine ⟨f ∘ a, hf.continuousOn.comp ha hto, ?_, ?_, fun x hx => ?_, fun x hx hrim => ?_⟩
  · exact hf.leftInvOn.injOn.comp hai hto
  · rw [image_comp]
    exact subset_antisymm hf.mapsTo.image_subset fun y hy => ⟨g y, hf.mapsTo' hy, hf.rightInvOn hy⟩
  · show f (a x) = _
    rw [hf.fixes ⟨hto hx.1, har hx ▸ endMap_mem_pieceRim heq hx.2⟩, id_eq, har hx]
  · refine hab x hx ?_
    have := hf.fixes' ⟨hf.mapsTo (hto hx), hrim⟩
    rw [hf.leftInvOn (hto hx), id_eq] at this
    exact this ▸ hrim

/-- **Shapes stack**, where the first two charts agree on `Z`. -/
theorem stack (h : IsShaped h₀ h₁ Z T S) (h' : IsShaped h₁ h₂ Z R S') (heq : EqOn h₀ h₁ Z)
    (hc : IsCompact T.support) (hc' : IsCompact R.support)
    (hT : ∀ x ∈ T.support, x.2 ∈ Icc (0 : ℝ) 1) (hR : ∀ x ∈ R.support, x.2 ∈ Icc (0 : ℝ) 1)
    (hS : ∀ x ∈ S, x.2 ∈ Icc (0 : ℝ) 1) (hS' : ∀ x ∈ S', x.2 ∈ Icc (0 : ℝ) 1) :
    IsShaped h₀ h₂ Z (stackTerm T R) (lowerHalf '' S ∪ upperHalf '' S') := by
  classical
  obtain ⟨a, ha, hai, haS, har, hab⟩ := h
  obtain ⟨b, hb, hbi, hbS, hbr, hbb⟩ := h'
  rw [← image_congr heq] at hbb
  let L : Trace.Space → Trace.Space := fun x => (x.1, 2 * x.2)
  let R₁ : Trace.Space → Trace.Space := fun x => (x.1, 2 * x.2 - 1)
  have hL : ∀ u, L (lowerHalf u) = u := fun u => Prod.ext rfl (by simp [L, lowerHalf]; ring)
  have hR₁ : ∀ u, R₁ (upperHalf u) = u := fun u => Prod.ext rfl (by simp [R₁, upperHalf]; ring)
  let A : Trace.Space → Trace.Space := fun x => lowerHalf (a (L x))
  let B : Trace.Space → Trace.Space := fun x => upperHalf (b (R₁ x))
  let c : Trace.Space → Trace.Space := fun x => if x ∈ lowerHalf '' T.support then A x else B x
  -- at the middle both are the middle chart
  have topT : ∀ u ∈ T.support, u.2 = 1 → a u = (h₁ u.1, 1) := fun u hu e => by
    rw [har ⟨hu, Or.inr (Or.inr e)⟩, endMap, if_pos e]
  have botR : ∀ v ∈ R.support, v.2 = 0 → b v = (h₁ v.1, 0) := fun v hv e => by
    rw [hbr ⟨hv, Or.inr (Or.inl e)⟩, endMap, if_neg (by rw [e]; norm_num), e]
  have meet : ∀ u ∈ T.support, ∀ v ∈ R.support, lowerHalf u = upperHalf v →
      lowerHalf (a u) = upperHalf (b v) := fun u hu v hv e => by
    have e₁ : u.1 = v.1 := (congrArg Prod.fst e :)
    have e₂ : u.2 / 2 = (v.2 + 1) / 2 := congrArg Prod.snd e
    rw [topT u hu (by linarith [(hT u hu).2, (hR v hv).1]),
      botR v hv (by linarith [(hT u hu).2, (hR v hv).1]), e₁]
    simp [lowerHalf, upperHalf]
  have cA : ∀ u ∈ T.support, c (lowerHalf u) = lowerHalf (a u) := fun u hu => by
    rw [show c (lowerHalf u) = A (lowerHalf u) from if_pos (mem_image_of_mem _ hu)]
    show lowerHalf (a (L (lowerHalf u))) = _
    rw [hL]
  have cB : ∀ v ∈ R.support, c (upperHalf v) = upperHalf (b v) := fun v hv => by
    by_cases hv' : upperHalf v ∈ lowerHalf '' T.support
    · obtain ⟨u, hu, e⟩ := hv'
      rw [← e, cA u hu, meet u hu v hv e]
    · rw [show c (upperHalf v) = B (upperHalf v) from if_neg hv']
      show upperHalf (b (R₁ (upperHalf v))) = _
      rw [hR₁]
  have aS : ∀ u ∈ T.support, (a u).2 ∈ Icc (0 : ℝ) 1 := fun u hu =>
    hS _ (haS ▸ mem_image_of_mem a hu)
  have bS : ∀ v ∈ R.support, (b v).2 ∈ Icc (0 : ℝ) 1 := fun v hv =>
    hS' _ (hbS ▸ mem_image_of_mem b hv)
  have cross : ∀ u ∈ T.support, ∀ v ∈ R.support, lowerHalf (a u) = upperHalf (b v) →
      lowerHalf u = upperHalf v := fun u hu v hv e => by
    have e₁ : (a u).1 = (b v).1 := (congrArg Prod.fst e :)
    have e₂ : (a u).2 / 2 = ((b v).2 + 1) / 2 := congrArg Prod.snd e
    have h₁' : (a u).2 = 1 := by linarith [(aS u hu).2, (bS v hv).1]
    have h₀' : (b v).2 = 0 := by linarith [(aS u hu).2, (bS v hv).1]
    have hu1 : u.2 = 1 := by
      rw [← endMap_snd (h₀ := h₀) (h₁ := h₁) u, ← har ⟨hu, hab u hu (Or.inr (Or.inr h₁'))⟩, h₁']
    have hv0 : v.2 = 0 := by
      rw [← endMap_snd (h₀ := h₁) (h₁ := h₂) v, ← hbr ⟨hv, hbb v hv (Or.inr (Or.inl h₀'))⟩, h₀']
    rw [topT u hu hu1, botR v hv hv0] at e₁
    exact Prod.ext (h₁.injective e₁) (by simp [lowerHalf, upperHalf, hu1, hv0])
  have hlow : Continuous lowerHalf := continuous_fst.prodMk (continuous_snd.div_const 2)
  have hupp : Continuous upperHalf :=
    continuous_fst.prodMk ((continuous_snd.add continuous_const).div_const 2)
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [support_stackTerm]
  · refine ContinuousOn.union_of_isClosed ?_ ?_ (hc.image hlow).isClosed (hc'.image hupp).isClosed
    · refine ((hlow.comp_continuousOn (ha.comp (f := L) (by fun_prop) ?_))).congr ?_
      · rintro _ ⟨u, hu, rfl⟩
        rwa [hL]
      · rintro _ ⟨u, hu, rfl⟩
        rw [cA u hu]
        show lowerHalf (a u) = lowerHalf (a (L (lowerHalf u)))
        rw [hL]
    · refine ((hupp.comp_continuousOn (hb.comp (f := R₁) (by fun_prop) ?_))).congr ?_
      · rintro _ ⟨v, hv, rfl⟩
        rwa [hR₁]
      · rintro _ ⟨v, hv, rfl⟩
        rw [cB v hv]
        show upperHalf (b v) = upperHalf (b (R₁ (upperHalf v)))
        rw [hR₁]
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) e
    · rw [cA u hu, cA v hv] at e
      rw [hai hu hv (by simpa [hL] using congrArg L e)]
    · rw [cA u hu, cB v hv] at e
      exact cross u hu v hv e
    · rw [cB u hu, cA v hv] at e
      exact (cross v hv u hu e.symm).symm
    · rw [cB u hu, cB v hv] at e
      rw [hbi hu hv (by simpa [hR₁] using congrArg R₁ e)]
  · rw [image_union, ← image_comp, ← image_comp, ← haS, ← hbS, ← image_comp, ← image_comp]
    exact congrArg₂ (· ∪ ·) (image_congr fun u hu => cA u hu) (image_congr fun v hv => cB v hv)
  · rintro x ⟨hx | hx, hrim⟩ <;> obtain ⟨u, hu, rfl⟩ := hx
    · have hne : (lowerHalf u).2 ≠ 1 := by simp [lowerHalf]; linarith [(hT u hu).2]
      have hur : u ∈ pieceRim Z := by
        rcases hrim with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simpa [lowerHalf] using h))
        · exact absurd h hne
      rw [cA u hu, har ⟨hu, hur⟩, endMap, endMap, if_neg hne]
      split_ifs with h1
      · have hout : u.1 ∈ Z := by
          rcases hrim with h | h | h
          · exact h
          · simp [lowerHalf, h1] at h
          · exact absurd h hne
        simp [lowerHalf, h1, heq hout]
      · rfl
    · have hne : (upperHalf u).2 ≠ 0 := by simp [upperHalf]; linarith [(hR u hu).1]
      have hur : u ∈ pieceRim Z := by
        rcases hrim with h | h | h
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr (Or.inr (by simp [upperHalf] at h; linarith))
      rw [cB u hu, hbr ⟨hu, hur⟩, endMap, endMap]
      by_cases h1 : u.2 = 1
      · rw [if_pos h1, if_pos (by simp [upperHalf, h1])]
        simp [upperHalf]
      · have hout : u.1 ∈ Z := by
          rcases hrim with h | h | h
          · exact h
          · exact absurd h hne
          · exact absurd (by simp [upperHalf] at h; linarith) h1
        rw [if_neg h1, if_neg (by simp [upperHalf]; intro h; exact h1 (by linarith))]
        simp [upperHalf, heq hout]
  · rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) hcx
    · rw [cA u hu] at hcx
      rcases hcx with h | h | h
      · rcases hab u hu (Or.inl h) with g | g | g
        · exact Or.inl g
        · exact Or.inr (Or.inl (by simp [lowerHalf, g]))
        · refine Or.inl ?_
          obtain ⟨z, hz, e⟩ : (a u).1 ∈ h₀ '' Z := h
          rw [topT u hu g, heq hz] at e
          exact h₁.injective e ▸ hz
      · have h' : (a u).2 = 0 := by simpa [lowerHalf] using h
        have hu0 := (endMap_snd (h₀ := h₀) (h₁ := h₁) u).symm.trans
          ((congrArg Prod.snd (har ⟨hu, hab u hu (Or.inr (Or.inl h'))⟩)).symm.trans h')
        exact Or.inr (Or.inl (by simp [lowerHalf, hu0]))
      · simp [lowerHalf] at h
        linarith [(aS u hu).2]
    · rw [cB u hu] at hcx
      rcases hcx with h | h | h
      · rcases hbb u hu (Or.inl h) with g | g | g
        · exact Or.inl g
        · refine Or.inl ?_
          obtain ⟨z, hz, e⟩ : (b u).1 ∈ h₀ '' Z := h
          rw [botR u hu g, heq hz] at e
          exact h₁.injective e ▸ hz
        · exact Or.inr (Or.inr (by simp [upperHalf, g]))
      · simp [upperHalf] at h
        linarith [(bS u hu).1]
      · have h' : (b u).2 = 1 := by simp [upperHalf] at h; linarith
        have hu1 := (endMap_snd (h₀ := h₁) (h₁ := h₂) u).symm.trans
          ((congrArg Prod.snd (hbr ⟨hu, hbb u hu (Or.inr (Or.inr h'))⟩)).symm.trans h')
        exact Or.inr (Or.inr (by simp [upperHalf, hu1]))

end IsShaped

/-- **A piece homeomorphic to a set, fixing the rim, has the shape of the moved levels** of the
set, where the family of charts is that of the ends at the planes and that of the first end on
`Z`. -/
theorem isShaped_moved {A : Set Trace.Space} {f g : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim Z) T.support A f g) {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) h₀ Z)
    (hA : ∀ x ∈ A, x.2 ∈ Icc (0 : ℝ) 1)
    (hbot : ∀ x ∈ A, x.2 = 0 → H 0 x.1 = h₀ x.1)
    (htop : ∀ x ∈ A, x.2 = 1 → H 1 x.1 = h₁ x.1) :
    IsShaped h₀ h₁ Z T (movedPoint H '' A) := by
  have himg : f '' T.support = A := subset_antisymm hf.mapsTo.image_subset fun y hy =>
    ⟨g y, hf.mapsTo' hy, hf.rightInvOn hy⟩
  refine ⟨movedPoint H ∘ f, (((hH.comp (continuous_snd.prodMk continuous_fst)).prodMk
      continuous_snd).continuousOn.comp hf.continuousOn hf.mapsTo),
    (fun x hx y hy e => ?_), by rw [image_comp, himg], fun x hx => ?_, fun x hx hr => ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [e₂] at e₁
    exact hf.leftInvOn.injOn hx hy (Prod.ext ((H (f y).2).injective e₁) e₂)
  · show movedPoint H (f x) = endMap h₀ h₁ x
    have hxA : x ∈ A := by simpa [hf.fixes hx] using hf.mapsTo hx.1
    rw [hf.fixes hx, id_eq]
    unfold endMap
    split_ifs with h
    · show (H x.2 x.1, x.2) = _
      rw [h, htop x hxA h]
    · show (H x.2 x.1, x.2) = _
      rcases hx.2 with e | e | e
      · rw [hoff _ (hA x hxA) e]
      · rw [e, hbot x hxA e]
      · exact absurd e h
  · have hrim : f x ∈ pieceRim Z := hr.imp (fun e => by
      obtain ⟨z, hz, e⟩ := e
      rw [← hoff _ (hA _ (hf.mapsTo hx)) hz] at e
      exact (H (f x).2).injective e ▸ hz) id
    have := hf.fixes' ⟨hf.mapsTo hx, hrim⟩
    rw [hf.leftInvOn hx, id_eq] at this
    exact this ▸ hrim

/-- **A piece whose levels a family of charts moves** has the shape of the moved levels, where the
family is that of the ends at the planes and that of the first end on `Z`. -/
theorem isShaped_of_levels {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) h₀ Z)
    (hT : ∀ x ∈ T.support, x.2 ∈ Icc (0 : ℝ) 1)
    (hbot : ∀ x ∈ T.support, x.2 = 0 → H 0 x.1 = h₀ x.1)
    (htop : ∀ x ∈ T.support, x.2 = 1 → H 1 x.1 = h₁ x.1) :
    IsShaped h₀ h₁ Z T (movedPoint H '' T.support) :=
  isShaped_moved (f := id) (g := id) ⟨continuousOn_id, continuousOn_id, mapsTo_id _, mapsTo_id _,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hH hoff hT hbot htop

end FloerLinks.FlatMap
