/-
A saddle out of a band, a ring closed and born beside it, and the saddle back.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingFingerWords
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteFingers

/-!
# Fingers of rings at the levels of a band

The saddle out of a band at a level, the ring at the free parallel next to the band closed and
born again, and the saddle back are a unit times the sum of two dots on the band of one more: at
the free parallel, and at the outer parallel beside it on the side of the turnback, which is the
bottom where the component runs upwards at the mark and the top where it runs downwards.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_ringDots`: at a site.
* `FoamCat.TangleMarking.IsBandSite.exists_bandCap_cup`,
  `FoamCat.TangleMarking.IsBandSite.exists_levelGen_cap_cup`: at a level.
-/

open CategoryTheory BarNatan Diagram.Layered
open FoamCat.ShiftedDottedTL (degree_cup degree_cap)

noncomputable section

namespace FoamCat.TangleMarking.IsBandSite

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ w : ℕ}
  (h : M.IsBandSite m i a P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  {q q' : ℕ → ℤ}

include h hw

/-- The words of the ring next to a band, as words of the site. -/
theorem exists_ringFingerWords {j : ℕ} (hjw : j < w) (hjm : j ≤ m i)
    (ha : a = M.ringPlace i P₀ j 0 (m i - j)) :
    let m₂ := Function.update m i (m i + 2)
    let β := M.levelBand i P₀ (m i) w j
    let β' := M.ringWord m i a P₀ β
    let o₂ := M.siteOffset m₂ i P₀
    ∃ (β'' : List PlanarPiece) (E : Diagram (M.siteStrands m i) (M.siteStrands m i))
      (D' D'' Dt : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i))
      (z : Fin (M.siteStrands m₂ i) ⊕ Fin (M.siteStrands m₂ i)) (y : Fin (M.siteStrands m₂ i)),
      IsApartPair k h.siteWidth h.siteWidth' β' β'' (-1) ∧
      HasSmoothing k _ (β.map (move (M.siteOffset m i P₀))) E 0 ∧
      HasSmoothing k _ ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) E 1 ∧
      HasSmoothing k _ ((M.startWord m i a P₀ β'').map (move (M.siteOffset m i P₀))) E 0 ∧
      HasSmoothing k _ ((M.endWord m i a P₀ β').map (move o₂)) D' 0 ∧
      HasSmoothing k _ ((M.endWord m i a P₀ β'').map (move o₂)) D'' 0 ∧
      HasSmoothing k _ ((M.levelBand i P₀ (m i + 2) w (j + 1)).map (move o₂)) Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = (if M.runsUp (M.point i) then Sum.inl else Sum.inr)
        (o₂ + M.besideStrand i P₀ (m i + 2) w j) ∧
      (D''.1 z = Sum.inl y ∨ D''.1 z = Dt.1 (Sum.inl y)) ∧
      (y : ℕ) = o₂ + M.freeStrand i P₀ (m i + 2) w (j + 1) := by
  intro m₂ β β' o₂
  obtain ⟨eo, en⟩ := h.bundles_colour hw (m i)
  obtain ⟨-, ep⟩ := h.ringPlace_spec hw (j := j) (a := 0) (b := m i - j)
  rw [show 0 + (m i - j) + j = m i by omega, Function.update_eq_self, ← ha, Nat.add_zero] at ep
  rw [Function.update_eq_self] at eo en
  obtain ⟨nw, e₁, e₂, -, hnw⟩ := h.exists_siteWidth
  rw [en] at hnw
  subst hnw
  have hn := h.offset_add_le hw (m i)
  rw [Function.update_eq_self] at hn
  obtain ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_fingerWords k (M.runsUp (M.point i)) (decide ((M.point i).2 = P₀)) hjm hjw hn
      (h.offset_add_le hw (m i + 2))
  simp only [decide_eq_true_eq] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₁₁ h₁₃
  have eb : β = bandWord (if (M.point i).2 = P₀ then m i - j else w - j) j := by
    simp [β, levelBand, bandStart, hjm, hjw.le]
  have et : M.levelBand i P₀ (m i + 2) w (j + 1) =
      bandWord (if (M.point i).2 = P₀ then m i + 1 - j else w - j - 1) (j + 1) := by
    rw [levelBand, if_pos ⟨by omega, hjw⟩, bandStart]
    congr 1
    split_ifs <;> omega
  have eB : β' = if M.runsUp (M.point i) then β ++ [PlanarPiece.cup
      (if (M.point i).2 = P₀ then m i - j else w + j)]
      else PlanarPiece.cap (if (M.point i).2 = P₀ then m i - j else w + j) :: β := by
    rw [← ep]
    cases hu : M.runsUp (M.point i) <;> simp [β', ringWord, hu]
  have eS : ∀ x, M.startWord m i a P₀ x = if M.runsUp (M.point i) then x ++ [PlanarPiece.cap
      (if (M.point i).2 = P₀ then m i - j else w + j)]
      else PlanarPiece.cup (if (M.point i).2 = P₀ then m i - j else w + j) :: x := by
    intro x
    rw [← ep]
    cases hu : M.runsUp (M.point i) <;> simp [startWord, hu]
  have eE : ∀ x, M.endWord m i a P₀ x = if M.runsUp (M.point i) then PlanarPiece.cap
      (if (M.point i).2 = P₀ then m i - j else w + j) :: x
      else x ++ [PlanarPiece.cup (if (M.point i).2 = P₀ then m i - j else w + j)] := by
    intro x
    rw [← ep]
    cases hu : M.runsUp (M.point i) <;> simp [endWord, hu]
  rw [← eb] at h₁ h₂ h₃ h₅
  rw [← eB] at h₁ h₃ h₅
  refine ⟨β'', E, D', D'', Dt, z, y, e₁ ▸ e₂ ▸ h₁, h₂, eS β' ▸ h₃, eS β'' ▸ h₄, eE β' ▸ h₅,
    eE β'' ▸ h₆, et ▸ h₇, h₈, h₉, h₁₀, ?_, h₁₂, ?_⟩
  · rw [h₁₁, besideStrand, show (if (M.point i).2 = P₀ then m i + 2 + j else w - j - 1) =
      if (M.point i).2 = P₀ then m i + 2 + j else w - 1 - j by split_ifs <;> omega]
  · rw [h₁₃, freeStrand]
    simp only [o₂, m₂]
    split_ifs <;> omega

/-- **Out of a band, the ring next to it closed and born, and back**: the dots at the free
parallel and at the end of the outer parallel beside it on the side of the turnback. -/
theorem exists_ringDots {j : ℕ} (hjw : j < w) (hjm : j ≤ m i)
    (ha : a = M.ringPlace i P₀ j 0 (m i - j)) {m₂ : Fin r → ℕ} {a₂ : ℕ}
    (h₂ : M.IsBandSite m₂ i a₂ P₀) (hm₂ : m₂ = Function.update m i (m i + 2))
    {β Bp Bt : List PlanarPiece} {hβ : M.IsSiteWord m i P₀ β}
    {hβ' : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ β)}
    (eβ : β = M.levelBand i P₀ (m i) w j) {hBp : M.IsSiteWord m₂ i P₀ Bp}
    {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    (eBp : Bp = M.levelBand i P₀ (m i + 2) w j) {hBt : M.IsSiteWord m₂ i P₀ Bt}
    (eBt : Bt = M.levelBand i P₀ (m i + 2) w (j + 1)) {g g₁ g₂ : ℤ} (hg : g - g₁ = -1)
    (hg₁ : g₁ - g₂ = -1) {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h₂.siteArrow k q q' g hBt ⟶ h₂.siteArrow k q q' g₁ hBp} (hV : V ≠ 0)
    (hR : IsLift (2 * (M.point i).1 + 1) V R) {V' : siteStage k g₁ hBp ⟶ siteStage k g₂ hBt}
    {R' : h₂.siteArrow k q q' g₁ hBp ⟶ h₂.siteArrow k q q' g₂ hBt} (hV' : V' ≠ 0)
    (hR' : IsLift (2 * (M.point i).1 + 1) V' R')
    {fd : h.update.siteArrow k q q' g₁ hW ⟶ h.siteArrow k q q' g₁ hβ}
    (hfd : h.IsRingDeath hβ hβ' hW fd)
    {fb : h.siteArrow k q q' g₁ hβ ⟶ h.update.siteArrow k q q' g₁ hW}
    (hfb : h.IsRingBirth hβ hβ' hW fb)
    (e : h₂.siteArrow k q q' g₁ hBp = h.update.siteArrow k q q' g₁ hW)
    (e' : h.update.siteArrow k q q' g₁ hW = h₂.siteArrow k q q' g₁ hBp) :
    ∃ (c : kˣ) (x : Fin (M.siteStrands m₂ i))
      (z : Fin (M.siteStrands m₂ i) ⊕ Fin (M.siteStrands m₂ i))
      (A A' : h₂.siteArrow k q q' g hBt ⟶ h₂.siteArrow k q q' (g + 2) hBt),
      (x : ℕ) = M.siteOffset m₂ i P₀ + M.freeStrand i P₀ (m i + 2) w (j + 1) ∧
      Sum.map Fin.val Fin.val z = (if M.runsUp (M.point i) then Sum.inl else Sum.inr)
        (M.siteOffset m₂ i P₀ + M.besideStrand i P₀ (m i + 2) w j) ∧
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g
        (Bt.map (move (M.siteOffset m₂ i P₀))) hBt.after (boundaryEquiv _ _ (Sum.inl x))) A ∧
      IsLift (2 * (M.point i).1 + 1) (stageDot (k := k) 0 g
        (Bt.map (move (M.siteOffset m₂ i P₀))) hBt.after (boundaryEquiv _ _ z)) A' ∧
      R ≫ eqToHom e ≫ fd ≫ fb ≫ eqToHom e' ≫ R' =
        (c : k) • ((A + A') ≫ eqToHom (by rw [show g + 2 = g₂ by omega])) := by
  subst hm₂ eβ eBp eBt
  obtain ⟨β'', E, D', D'', Dt, z, y, hp, hE, hE', hE'', hD', hD'', hDt, hne, hap, hz, hzv, hzy,
    hy⟩ := h.exists_ringFingerWords hw (k := k) hjw hjm ha
  obtain ⟨Dp, hDp, -⟩ := h.exists_hasSmoothing_levelBand hw (k := k)
    (N := m i + 2) (j := j) ⟨by omega, hjw.le⟩
  obtain rfl : g = g₁ - 1 := by omega
  obtain rfl : g₂ = g₁ + 1 := by omega
  obtain ⟨C, D, hC, hD, rfl⟩ := hfd
  obtain ⟨B, C', hB, hC', rfl⟩ := hfb
  obtain ⟨c, A, A', hA, hA', key⟩ := h.exists_fingerDots
    (φ := h.wayFamily k q q') (fun g β hβ => inferInstance) (h.isNaturalPass_wayFamily k q q') hp
    (hβ := hβ) (hBp := hBp) (hBt := hBt) hE hE' hE'' hD' hD'' hDp hDt hne hap hz hg hg₁ hV hR hC
    (P := inv (h.wayFamily k q q' (g₁ + 1) _ hp.planar)) (IsIso.hom_inv_id _) hD hB hC' hV' hR'
  have ey : stageDot (k := k) 0 (g₁ - 1) _ hBt.after (boundaryEquiv _ _ (D''.1 z)) =
      stageDot 0 (g₁ - 1) _ hBt.after (boundaryEquiv _ _ (Sum.inl y)) := by
    rcases hzy with e₀ | e₀
    · rw [e₀]
    · rw [e₀, ← stageDot_eq_of_arc hBt hDt 0 (g₁ - 1) (Sum.inl y)]
  refine ⟨c, y, z, A', A, hy, hzv, ?_, hA, ?_⟩
  · rw [← ey]
    exact hA'
  · simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [add_comm A' A]
    exact key

/-- The round trip of a ring at the place next to a band, with any numbers of parallels equal to
`N + 2` at the two bands. -/
theorem exists_bandCap_cup {j N Np Nt : ℕ} (hjw : j < w) (hjN : j ≤ N) (et : Nt = Np)
    (ep : Np = N + 2) (ha : M.ringPlace i P₀ j 0 (N - j) ≤ N) {g g₁ g₂ : ℤ} (hg : g - g₁ = -1)
    (hg₁ : g₁ - g₂ = -1)
    {hβ' : IsPlanarWord (h.colourAt N _ ha).siteWidth (h.colourAt N _ ha).siteWidth'
      (M.ringWord (Function.update m i N) i (M.ringPlace i P₀ j 0 (N - j)) P₀
        (M.levelBand i P₀ N w j))}
    {hW : M.IsSiteWord (Function.update (Function.update m i N) i
      (Function.update m i N i + 2)) i P₀ (M.levelBand i P₀ Np w j)}
    {fd : (h.colourAt N _ ha).update.siteArrow k q q' g₁ hW ⟶ h.bandArrow hw k q q' N j g₁}
    (hfd : (h.colourAt N _ ha).IsRingDeath (h.isSiteWord_levelBand hw N j) hβ' hW fd)
    {fb : h.bandArrow hw k q q' N j g₁ ⟶ (h.colourAt N _ ha).update.siteArrow k q q' g₁ hW}
    (hfb : (h.colourAt N _ ha).IsRingBirth (h.isSiteWord_levelBand hw N j) hβ' hW fb)
    (e : h.bandArrow hw k q q' Np j g₁ = (h.colourAt N _ ha).update.siteArrow k q q' g₁ hW)
    (e' : (h.colourAt N _ ha).update.siteArrow k q q' g₁ hW = h.bandArrow hw k q q' Np j g₁) :
    ∃ c : kˣ, h.bandSaddle hw k q q' et (j + 1) j g g₁ ≫ (eqToHom e ≫ fd) ≫ (fb ≫ eqToHom e') ≫
        h.bandSaddle hw k q q' et.symm j (j + 1) g₁ g₂ =
      (c : k) • (h.bandDotAt hw k q q' Nt (j + 1) g g₂ (M.freeStrand i P₀ Nt w (j + 1)) +
        h.bandDotAt hw k q q' Nt (j + 1) g g₂ (M.besideStrand i P₀ Nt w j)
          (!M.runsUp (M.point i))) := by
  subst et ep
  obtain rfl : g₂ = g + 2 := by omega
  have hN : Function.update m i N i = N := Function.update_self i N m
  have hw₀ : (M.siteLevel (Function.update m i N) i)[M.besidePlace i P₀]? = some w := by
    obtain ⟨z, hz, hzw⟩ : ∃ z, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? =
        some z ∧ cableBase m z.1 = w := by
      simpa [siteLevel] using hw
    have hne : z.1 ≠ some i := by
      refine h.off _ _ ?_ ?_ hz
      · rw [besidePlace]
        split_ifs <;> omega
      · rw [besidePlace]
        rcases h.mark with e | e <;> split_ifs <;> omega
    simp only [siteLevel, List.getElem?_map, hz, Option.map_some, ← hzw, Option.some.injEq]
    match hc : z.1 with
    | none => rfl
    | some c => simp [cableBase, show c ≠ i from fun e => hne (by rw [hc, e])]
  have ht := h.isTopPair_levelBand hw (k := k) (show j + 1 ≤ N + 2 ∧ j + 1 ≤ w by omega)
    (show j ≤ N + 2 ∧ j ≤ w by omega) (g := g) (g' := g₁) (by omega)
  have ht' := h.isTopPair_levelBand hw (k := k) (show j ≤ N + 2 ∧ j ≤ w by omega)
    (show j + 1 ≤ N + 2 ∧ j + 1 ≤ w by omega) (g := g₁) (g' := g + 2) (by omega)
  obtain ⟨c, x, z, A, A', hx, hz, hA, hA', key⟩ := (h.colourAt N _ ha).exists_ringDots hw₀
    (q := q) (q' := q') hjw (by rw [hN]; exact hjN) (by rw [hN]) (h.colour (N + 2))
    (by rw [Function.update_idem, hN]) (by rw [hN]) (by rw [hN]) (by rw [hN]) hg hg₁
    (topClass_ne_zero 0 ht) (h.isLift_bandSaddle hw ht) (topClass_ne_zero 0 ht')
    (h.isLift_bandSaddle hw ht') hfd hfb e e'
  simp only [hN] at hx hz
  refine ⟨c, ?_⟩
  simp only [Category.assoc]
  rw [key, eqToHom_refl, Category.comp_id]
  obtain ⟨xv, hxv⟩ := x
  obtain rfl : xv = _ := hx
  rw [hA.eq (h.isLift_bandDotAt hw hxv)]
  refine congrArg (fun f => (c : k) • (_ + f)) ?_
  cases hu : M.runsUp (M.point i) <;> rcases z with ⟨zv, hzv⟩ | ⟨zv, hzv⟩ <;>
    simp [hu] at hz <;> subst hz
  · exact hA'.eq (h.isLift_bandDotAt hw hzv true)
  · exact hA'.eq (h.isLift_bandDotAt hw hzv)

variable (g₀ : ℤ)

/-- **The saddle out, the cap and the cup next to the band and the saddle back** are a unit times
the dot at that parallel and a multiple of the dot beside it. -/
theorem exists_levelGen_cap_cup {j : ℕ} (hj : j < w) {t t₁ t₂ : ℤ} {n n₁ l : ℕ}
    (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1) (hn : n + 1 = n₁)
    (hc₁ : 0 + DottedTLGen.cap.dom + l = n₁) (hc₂ : 0 + DottedTLGen.cap.cod + l = l)
    (hu₁ : 0 + DottedTLGen.cup.dom + l = l) (hu₂ : 0 + DottedTLGen.cup.cod + l = n₁)
    (hd₁ : 0 + DottedTLGen.dot.dom + l = n) (hd₂ : 0 + DottedTLGen.dot.cod + l = n)
    (hd : DottedTLGen.dot.degree = t - t₂) :
    ∃ (c : kˣ) (e : k), h.levelDown hw k q q' g₀ j h₁ hn ≫
        h.levelGen hw k q q' g₀ j .cap 0 l hc₁ hc₂ (degree_cap t₁) ≫
        h.levelGen hw k q q' g₀ j .cup 0 l hu₁ hu₂ (degree_cup t₁) ≫
        h.levelBack hw k q q' g₀ j h₂ hn =
      (c : k) • h.levelGen hw k q q' g₀ (j + 1) .dot 0 l hd₁ hd₂ hd +
        e • h.levelDot hw k q q' g₀ (j + 1) j hd := by
  obtain ⟨ha, hl, hβ', hW, ec, fd, hfd, efd⟩ :=
    h.isLevelCap_levelGen_cap hw (k := k) (q := q) (q' := q') hj.le hc₁ hc₂ (degree_cap t₁)
      (g₀ := g₀)
  obtain ⟨_, _, _, _, eu, fb, hfb, efb⟩ :=
    h.isLevelCup_levelGen_cup hw (k := k) (q := q) (q' := q') hj.le hu₁ hu₂ (degree_cup t₁)
      (g₀ := g₀)
  rw [efd, efb]
  have ea : M.ringPlace i P₀ j 0 l = M.ringPlace i P₀ j 0 (l + j - j) := by
    rw [Nat.add_sub_cancel]
  have key : ∀ {a' : ℕ} (_ : a' = M.ringPlace i P₀ j 0 (l + j - j)) (ha : a' ≤ l + j)
      {hβ' : IsPlanarWord (h.colourAt (l + j) a' ha).siteWidth (h.colourAt (l + j) a' ha).siteWidth'
        (M.ringWord (Function.update m i (l + j)) i a' P₀ (M.levelBand i P₀ (l + j) w j))}
      {hW : M.IsSiteWord (Function.update (Function.update m i (l + j)) i
        (Function.update m i (l + j) i + 2)) i P₀ (M.levelBand i P₀ (n₁ + j) w j)}
      {fd : (h.colourAt (l + j) a' ha).update.siteArrow k q q' (g₀ - t₁) hW ⟶ _}
      (_ : (h.colourAt (l + j) a' ha).IsRingDeath (h.isSiteWord_levelBand hw (l + j) j) hβ' hW fd)
      {fb : h.bandArrow hw k q q' (l + j) j (g₀ - t₁) ⟶
        (h.colourAt (l + j) a' ha).update.siteArrow k q q' (g₀ - t₁) hW}
      (_ : (h.colourAt (l + j) a' ha).IsRingBirth (h.isSiteWord_levelBand hw (l + j) j) hβ' hW fb)
      (e : h.bandArrow hw k q q' (n₁ + j) j (g₀ - t₁) = _)
      (e' : _ = h.bandArrow hw k q q' (n₁ + j) j (g₀ - t₁)),
      ∃ c : kˣ, h.levelDown hw k q q' g₀ j h₁ hn ≫ (eqToHom e ≫ fd) ≫ (fb ≫ eqToHom e') ≫
          h.levelBack hw k q q' g₀ j h₂ hn =
        (c : k) • (h.bandDotAt hw k q q' (n + (j + 1)) (j + 1) (g₀ - t) (g₀ - t₂)
            (M.freeStrand i P₀ (n + (j + 1)) w (j + 1)) +
          h.levelDot hw k q q' g₀ (j + 1) j hd) := by
    rintro _ rfl ha _ _ fd hfd fb hfb e e'
    exact h.exists_bandCap_cup hw hj (by omega) _ (by omega) ha (by omega) (by omega) hfd hfb e e'
  obtain ⟨c, hc⟩ := key ea ha hfd hfb ec eu
  refine ⟨c, c, hc.trans ?_⟩
  rw [smul_add]
  congr 2

end FoamCat.TangleMarking.IsBandSite

end
