/-
Top cuts of a band sum and of the band in the reversed diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedItems
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedTurns
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherWindows

/-!
# The top cut in the reversed diagrams

The cable of a band sum and that of the band read in the reversed diagrams differ by the shifts
of the mark moved along the column across the band, a change of the two layers of the band.  So
their top cuts differ by it up to a unit, and an annulus of another component at the top cuts of
the reversed band gives that at those of the band.

## Main results

* `FoamCat.TangleMarking.bandTower_reverseComponent`: the towers of the levels are the same.
* `FoamCat.TangleMarking.IsBandSite.hasFreeWindow_band`: the band of all caps is a free window.
* `FoamCat.BandFrame.eqUpToUnit_topCut_reverse`: **the top cuts**.
* `FoamCat.BandFrame.eqUpToUnit_reverseFrame`: **the annuli at the top cuts**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool}

/-- A refinement under other names of its towers. -/
theorem IsRefinement.conj_eqToHom {n b : ℕ} {s : TowerStage} {pre : List TowerStage}
    {R : List RefinedItem} {S S' T T' : List TowerStage} {hS : towerAfter n S = b}
    {hT : towerAfter n T = b} {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    (h : IsRefinement n s pre R θ) (eS : S' = S) (eT : T = T') (hS' : towerAfter n S' = b)
    (hT' : towerAfter n T' = b) :
    IsRefinement n s pre R (eqToHom (towerArrow_congr eS hS' hS) ≫ θ ≫
      eqToHom (towerArrow_congr eT hT hT')) := by
  subst eS eT
  simpa using h

/-- A common factor on the left that is an isomorphism is left out. -/
theorem EqUpToUnit.cancel_left {C : Type*} [Category C] [Preadditive C] [Linear k C] {X Y Z : C}
    (x : X ⟶ Y) [IsIso x] {f g : Y ⟶ Z} (h : EqUpToUnit k (x ≫ f) (x ≫ g)) :
    EqUpToUnit k f g := by
  obtain ⟨c, e⟩ := h
  exact ⟨c, by rw [← cancel_epi x, Linear.comp_smul]; exact e⟩

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T)

theorem levelBand_reverseComponent (i : Fin r) (P₀ N w j : ℕ) :
    (M.reverseComponent i).levelBand i P₀ N w j = M.levelBand i P₀ N w j := by
  simp [levelBand, bandStart, point_reverseComponent]

/-- **The towers of the levels of a band are the same in the reversed diagram.** -/
theorem bandTower_reverseComponent (m : Fin r → ℕ) (i : Fin r) (P₀ N w j : ℕ) (q q' : ℕ → ℤ)
    (g : ℤ) :
    (M.reverseComponent i).siteTower (Function.update m i N) i P₀ q q' g
        ((M.reverseComponent i).levelBand i P₀ N w j) =
      M.siteTower (Function.update m i N) i P₀ q q' g (M.levelBand i P₀ N w j) := by
  rw [levelBand_reverseComponent, siteTower_reverseComponent]

/-- A tower of a site sees the shifts up to the level below and from it on above. -/
theorem siteTower_congr_shift (m : Fin r → ℕ) (i : Fin r) (P₀ : ℕ) {q q' s s' : ℕ → ℤ} (g : ℤ)
    (β : List PlanarPiece) (hle : (M.point i).1 ≤ T.layers.length)
    (hq : ∀ l ≤ (M.point i).1, q l = s l)
    (hq' : ∀ l, (M.point i).1 ≤ l → l ≤ T.layers.length → q' l = s' l) :
    M.siteTower m i P₀ q q' g β = M.siteTower m i P₀ s s' g β := by
  simp only [siteTower, middleTower]
  congr 1
  · exact take_stateTower_congr hle (fun _ _ => rfl) hq fun _ _ _ => rfl
  · congr 1
    rw [drop_stateTower hle, drop_stateTower hle]
    refine List.flatMap_congr fun l hl => stateLevel_congr rfl ?_ fun _ => rfl
    obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
    exact hq' l h₁ (by omega)

variable {M}

/-- **The band of all caps is a free window.** -/
theorem IsBandSite.hasFreeWindow_band {m : Fin r → ℕ} {i : Fin r} {a P₀ w N : ℕ}
    (h : M.IsBandSite m i a P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
    (hwN : w ≤ N) (q q' : ℕ → ℤ) (g : ℤ) :
    HasFreeWindow k u.length (2 * (M.point i).1) 3
      (M.siteTower (Function.update m i N) i P₀ q q' g (M.levelBand i P₀ N w w)) := by
  obtain ⟨y, hy, hyi, -⟩ := M.exists_markStrand i
  obtain ⟨z, hz, hzw⟩ :
      ∃ z, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? = some z ∧
        cableBase m z.1 = w := by
    simpa [siteLevel] using hw
  have bP : M.besidePlace i P₀ = P₀ ∨ M.besidePlace i P₀ = P₀ + 1 := by
    rw [besidePlace]
    split_ifs <;> omega
  have bne : M.besidePlace i P₀ ≠ (M.point i).2 := by
    rw [besidePlace]
    rcases h.mark with e | e <;> split_ifs <;> omega
  have ez : cableBase (Function.update m i N) z.1 = w := by
    have hne : z.1 ≠ some i := h.off _ _ bP bne hz
    rw [← hzw]
    match hzc : z.1 with
    | none => rfl
    | some l => simp [cableBase, show l ≠ i from fun e => hne (by rw [hzc, e])]
  have ey : cableBase (Function.update m i N) y.1 = N := by simp [cableBase, hyi]
  obtain ⟨y₁, y₂, h₁, h₂, hn⟩ : ∃ y₁ y₂, (levelWord u T.layers (M.point i).1)[P₀]? = some y₁ ∧
      (levelWord u T.layers (M.point i).1)[P₀ + 1]? = some y₂ ∧
      cableBase (Function.update m i N) y₁.1 + cableBase (Function.update m i N) y₂.1 = N + w := by
    rcases h.mark with e | e <;> rw [e] at hy
    · rw [besidePlace, if_pos e] at hz
      exact ⟨y, z, hy, hz, by rw [ey, ez]⟩
    · rw [besidePlace, if_neg (by omega)] at hz
      exact ⟨z, y, hz, hy, by rw [ey, ez, Nat.add_comm]⟩
  have H := M.isOffSite_straight (Function.update m i N) h.pos h.lt h₁ h₂
  rw [M.siteTower_eq_offSiteTower (m := Function.update m i N) h.pos h.lt q q' g _]
  refine H.hasFreeWindow false _ _ _ (planar_levelBand hn w) ?_
  rw [levelBand, if_pos ⟨hwN, le_rfl⟩]
  refine isCapsCups_bandWord ?_
  rw [bandStart]
  split_ifs <;> omega

end TangleMarking

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hi' : (M.reverseComponent i).point i = (j₀, posW))
  (hJ' : ∀ c, J = some c → (M.reverseComponent i).point c = (j₀, posZ))

include F hi hJ hi' hJ'

/-- **The top cuts**: that of the band is, up to a unit, the two turns followed by that of the band
in the reversed diagrams. -/
theorem eqUpToUnit_topCut_reverse {m : Fin r → ℕ} {a a' W n : ℕ}
    {h : M.IsBandSite m i a (min posZ posW)}
    {h' : (M.reverseComponent i).IsBandSite m i a' (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
    {hw' : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i
      (min posZ posW)]? = some W}
    {τ : Fin r → ℤ} {p p' : ℕ → ℤ} {g : ℤ}
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g} [IsIso θ]
    {θ' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ
        (Function.update m i n) ⟶ h'.bandArrow hw' k p p' (n + W) W g}
    (hθ : F.IsTopCut M hi hJ h hw τ n θ)
    (hθ' : F.reverseComponent.IsTopCut (M.reverseComponent i) hi' hJ' h' hw' τ n θ')
    {N : TangleMarking (T'.reverseComponent i)} {p₁ p₂ : ℕ}
    (hp₁ : p₁ = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      p₁ = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1)
    (hp₂ : p₂ = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      p₂ = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1)
    {E₁ : ((F.pushedMarking M hi hJ).reverseComponent i).colourArrow k τ (Function.update m i n) ⟶
      N.colourArrow k τ (Function.update m i n)}
    {E₂ : N.colourArrow k τ (Function.update m i n) ⟶
      (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ
        (Function.update m i n)}
    (hE₁ : IsWindowIso (2 * p₁) 3 3 E₁) (hE₂ : IsWindowIso (2 * p₂) 3 3 E₂) :
    EqUpToUnit k θ
      (eqToHom (towerArrow_congr (TangleMarking.colourTower_reverseComponent i _ τ _).symm
          ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
          (((F.pushedMarking M hi hJ).reverseComponent i).towerAfter_colourTower _ _)) ≫
        E₁ ≫ E₂ ≫ θ' ≫
        eqToHom (towerArrow_congr (M.bandTower_reverseComponent m i _ (n + W) W W p p' g)
          ((h'.colour (n + W)).towerAfter_siteTower p p' g
            (h'.isSiteWord_levelBand hw' (n + W) W))
          ((h.colour (n + W)).towerAfter_siteTower p p' g
            (h.isSiteWord_levelBand hw (n + W) W)))) := by
  obtain rfl := F.width_eq M hi hw
  obtain ⟨mid, Ml, Mu, hs, θA, Φ, hmid, hA, hΦ, eθ⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', θA', Φ', hmid', hA', hΦ', eθ'⟩ := hθ'
  let q : ℕ → ℤ := fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
    (blockBottom (pushOffStrands i J side flip) T.layers l)
  let q' : ℕ → ℤ := fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
    (blockBottom (pushOffStrands i J side flip) T.layers l + 2)
  let s : ℕ → ℤ := fun l => (F.reverseComponent.pushedMarking (M.reverseComponent i) hi'
    hJ').levelShift (fun c => -τ c)
      (blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers l)
  let s' : ℕ → ℤ := fun l => (F.reverseComponent.pushedMarking (M.reverseComponent i) hi'
    hJ').levelShift (fun c => -τ c)
      (blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers l + 2)
  let q₁ : ℕ → ℤ := fun l => if l = j₀ then q l else s l
  let q₁' : ℕ → ℤ := fun l => if l = j₀ then q' l else s' l
  have eshift : (M.reverseComponent i).levelShift (fun c => -τ c) =
      M.levelShift fun c => -τ c := M.levelShift_reverseComponent i _
  have hq₁ : ∀ l ≤ j₀, q₁ l = q l := fun l hl => by
    by_cases e : l = j₀
    · exact if_pos e
    · simp only [q₁, if_neg e, s, q]
      rw [F.reverseComponent.levelShift_pushedMarking_lower _ hi' hJ' _ (by omega),
        F.levelShift_pushedMarking_lower M hi hJ _ (by omega), eshift]
  have hq₁' : ∀ l, j₀ ≤ l → l ≤ T.layers.length → q₁' l = q' l := fun l hl _ => by
    by_cases e : l = j₀
    · exact if_pos e
    · simp only [q₁', if_neg e, s', q']
      rw [F.reverseComponent.levelShift_pushedMarking_upper _ hi' hJ' _ (by omega),
        F.levelShift_pushedMarking_upper M hi hJ _ (by omega), eshift]
  obtain ⟨hγ, hd⟩ := F.isStageBlock_topStage M hi hJ hs
  obtain ⟨hγ', hd'⟩ := F.reverseComponent.isStageBlock_topStage (M.reverseComponent i) hi' hJ' hs'
  let γ : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J)
    (cableBase m J)).map (PlanarPiece.move
      (M.siteOffset (Function.update m i (n + cableBase m J)) i (min posZ posW))))
  have eγ : ((0, 0, ((M.reverseComponent i).levelBand i (min posZ posW) (n + cableBase m J)
      (cableBase m J) (cableBase m J)).map (PlanarPiece.move
        ((M.reverseComponent i).siteOffset (Function.update m i (n + cableBase m J)) i
          (min posZ posW)))) : TowerStage) = γ := by
    rw [TangleMarking.levelBand_reverseComponent, TangleMarking.siteOffset_reverseComponent]
  rw [eγ] at hγ' hd' hA'
  obtain ⟨mid₁, Ml₁, Mu₁, hs₁, hmid₁, e₀, eI, em, eL, eU⟩ :=
    F.exists_reversedState M hi hJ hmid hs hq₁ hq₁' γ
  obtain rfl : mid' = mid₁ :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs₁.layers) rfl).1)
      (hmid'.trans hmid₁.symm)).2
  have hγ₁ := hγ
  have hd₁ := hd
  rw [← em, ← eL, ← eU] at hγ₁
  rw [← em] at hd₁
  -- the refinement read in the reversed diagrams
  have eS : (M.reverseComponent i).siteTower (Function.update m i (n + cableBase m J)) i
      (min posZ posW) q₁ q₁' 0
      ((M.reverseComponent i).levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J)
        (cableBase m J)) =
      M.siteTower (Function.update m i (n + cableBase m J)) i (min posZ posW) q q' 0
        (M.levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J) (cableBase m J)) := by
    rw [M.bandTower_reverseComponent]
    obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
    exact M.siteTower_congr_shift _ _ _ _ _ (by rw [hi]; exact hlt.le)
      (fun l hl => hq₁ l (by rw [hi] at hl; exact hl))
      fun l hl hlT => hq₁' l (by rw [hi] at hl; exact hl) hlT
  have hS₁ := (h'.colour (n + cableBase m J)).towerAfter_siteTower q₁ q₁' 0
    (h'.isSiteWord_levelBand hw' (n + cableBase m J) (cableBase m J))
  have eR : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i n) =
      ((F.pushedMarking M hi hJ).reverseComponent i).colourTower τ (Function.update m i n) :=
    (TangleMarking.colourTower_reverseComponent i _ τ _).symm
  have hR₁ := ((F.pushedMarking M hi hJ).reverseComponent i).towerAfter_colourTower τ
    (Function.update m i n)
  have hA₁ := hA.conj_eqToHom eS eR hS₁ hR₁
  rw [← e₀, ← eI] at hA₁
  -- the change of the stage over the band
  obtain ⟨Ψ, hΨ⟩ := (h'.colour (n + cableBase m J)).exists_isSiteShare (k := k) (q := q₁)
    (q' := q₁') (p := s) (p' := s') (g := 0) (g' := 0)
    (hβ := h'.isSiteWord_levelBand hw' (n + cableBase m J) (cableBase m J))
    (fun l hl => by rw [hi'] at hl; exact if_neg hl.ne)
    (fun l hl => by rw [hi'] at hl; exact if_neg hl.ne')
    (by
      have e₁ := F.levelShift_pushedMarking_cut M hi hJ fun c => -τ c
      have e₂ := F.reverseComponent.levelShift_pushedMarking_cut (M.reverseComponent i) hi' hJ'
        fun c => -τ c
      rw [eshift] at e₂
      rw [hi']
      simp only [q₁, q₁', if_true, q, q', s, s'] at *
      omega)
  have hfree : IsFreeLift (2 * j₀) 3 Ψ := by
    have := hΨ.isWindowIso
    have free := h'.hasFreeWindow_band (k := k) hw' (N := n + cableBase m J)
      (Nat.le_add_left _ _) q₁ q₁' 0
    rw [hi'] at this free
    exact free.isFreeLift this
  -- the turns are moves in the two layers of the band
  let S : ℕ → List TowerStage := fun
    | 0 => ((F.pushedMarking M hi hJ).reverseComponent i).colourTower τ (Function.update m i n)
    | 1 => N.colourTower τ (Function.update m i n)
    | _ + 2 => (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourTower τ
        (Function.update m i n)
  have hS : ∀ x, towerAfter u.length (S x) = v.length := fun
    | 0 => ((F.pushedMarking M hi hJ).reverseComponent i).towerAfter_colourTower τ
        (Function.update m i n)
    | 1 => N.towerAfter_colourTower τ (Function.update m i n)
    | _ + 2 => (F.reverseComponent.pushedMarking (M.reverseComponent i) hi'
        hJ').towerAfter_colourTower τ (Function.update m i n)
  let G : ∀ x, towerArrow k u.length (S x) (hS x) ⟶
      towerArrow k u.length (S (x + 1)) (hS (x + 1)) :=
    fun
    | 0 => E₁
    | 1 => E₂
    | _ + 2 => 𝟙 _
  have hB : blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers j₀ =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ :=
    blockBottom_pushOff_reverse F.slid_ne T.layers j₀
  obtain ⟨c, hc, hne⟩ := hs₁.exists_eq_smul_cut hs' (P := S) (hP := hS) (F := G) (t := 2)
    (θ := eqToHom (towerArrow_congr eS hS₁ _) ≫ θA ≫
      eqToHom (towerArrow_congr eR _ hR₁))
    (θ' := θA') (pos := fun x => if x = 0 then 2 * p₁ else 2 * p₂) (Q := fun _ => True)
    hγ₁ hγ' (hd₁.trans hd'.symm) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun l hl => if_neg hl) (fun l hl => if_neg hl) hA₁ hA' hfree fun x hx => by
      rw [hB, hmid₁]
      have key : ∀ {p₀ : ℕ} {A A' : List TowerStage} {hA₀ : towerAfter u.length A = v.length}
          {hA₀' : towerAfter u.length A' = v.length}
          {E : towerArrow k u.length A hA₀ ⟶ towerArrow k u.length A' hA₀'},
          IsWindowIso p₀ 3 3 E →
          ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ)
            (hl : towerAfter l₀ [x₁, x₂, x₃] = l') (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
            (E₀ : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
            IsLift p₀ E₀ E ∧ (True → IsIso E₀) := by
        rintro p₀ A A' hA₀ hA₀' E ⟨l₀, l', C, C', hC, hC', E₀, lC, lC', hiso, hl⟩
        obtain ⟨x₁, x₂, x₃, rfl⟩ := List.length_eq_three.1 lC
        obtain ⟨y₁, y₂, y₃, rfl⟩ := List.length_eq_three.1 lC'
        exact ⟨_, _, _, _, _, _, _, _, hC, hC', E₀, hl, fun _ => hiso⟩
      rcases x with _ | _ | x
      · exact ⟨by simp; omega, by simp; omega, by simpa [G] using key hE₁⟩
      · exact ⟨by simp; omega, by simp; omega, by simpa [G] using key hE₂⟩
      · omega
  have hc0 : c ≠ 0 := hne fun _ _ => trivial
  simp only [seqComp, Category.id_comp, G] at hc
  -- the two sharings agree up to a unit
  have free : HasFreeWindow k u.length (2 * (M.point i).1) 3
      (M.siteTower (Function.update m i (n + cableBase m J)) i (min posZ posW) p p' g
        (M.levelBand i (min posZ posW) (n + cableBase m J) (cableBase m J) (cableBase m J))) :=
    h.hasFreeWindow_band hw (Nat.le_add_left _ _) p p' g
  have hX : IsWindowIso (2 * (M.point i).1) 3 3 (eqToHom (towerArrow_congr eS hS₁ _) ≫ Φ) := by
    simpa using hΦ.isWindowIso.conj_eqToHom eS rfl hS₁
      ((h.colour (n + cableBase m J)).towerAfter_siteTower p p' g
        (h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J)))
  have hY : IsWindowIso (2 * (M.point i).1) 3 3 ((Ψ ≫ Φ') ≫
      eqToHom (towerArrow_congr (M.bandTower_reverseComponent m i _ _ _ _ p p' g) _
        ((h.colour (n + cableBase m J)).towerAfter_siteTower p p' g
          (h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J))))) := by
    have := hΨ.isWindowIso.comp hΦ'.isWindowIso
    rw [M.point_reverseComponent] at this
    simpa using IsWindowIso.conj_eqToHom this rfl
      (M.bandTower_reverseComponent m i _ _ _ _ p p' g) _ _
  have hcut := (free.eqUpToUnit hX hY)
  have := hΦ.isIso
  have : IsIso (θA ≫ θ) := eθ ▸ this
  have : IsIso θA := IsIso.of_isIso_comp_right θA θ
  refine EqUpToUnit.cancel_left (eqToHom (towerArrow_congr eS hS₁
    ((h.colour (n + cableBase m J)).towerAfter_siteTower q q' 0
      (h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J)))) ≫ θA) ?_
  rw [Category.assoc, Category.assoc, eθ]
  refine hcut.trans ⟨(Units.mk0 c hc0)⁻¹, ?_⟩
  have key := congrArg (fun f => f ≫ θ' ≫ eqToHom
    (towerArrow_congr (M.bandTower_reverseComponent m i _ _ _ _ p p' g) _
      ((h.colour (n + cableBase m J)).towerAfter_siteTower p p' g
        (h.isSiteWord_levelBand hw (n + cableBase m J) (cableBase m J))))) hc
  simp only [Category.assoc, Linear.smul_comp] at key
  rw [← Category.assoc θA', eθ'] at key
  rw [key, smul_smul, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hc0, one_smul,
    Category.assoc]

/-- **An annulus of another component at the top cuts** of the band in the reversed diagrams
gives that at the top cuts of the band. -/
theorem eqUpToUnit_reverseFrame {c : Fin r} (hc : c ≠ i) {gn : DottedTLGen} (hg : gn ≠ .dot)
    {b b₁ l : ℕ} {τ τ' : Fin r → ℤ} {m m₂ : Fin r → ℕ}
    (hn : b + gn.dom + b₁ = Function.update m i l c)
    (hm : b + gn.cod + b₁ = Function.update m₂ i l c) (hd : gn.degree = τ c - τ' c)
    (ho : ∀ e, e ≠ c → τ e = τ' e ∧ Function.update m i l e = Function.update m₂ i l e)
    {a a' a₂ a₂' W W₂ : ℕ} {h : M.IsBandSite m i a (min posZ posW)}
    {h' : (M.reverseComponent i).IsBandSite m i a' (min posZ posW)}
    {h₂ : M.IsBandSite m₂ i a₂ (min posZ posW)}
    {h₂' : (M.reverseComponent i).IsBandSite m₂ i a₂' (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
    {hw' : ((M.reverseComponent i).siteLevel m i)[(M.reverseComponent i).besidePlace i
      (min posZ posW)]? = some W}
    {hw₂ : (M.siteLevel m₂ i)[M.besidePlace i (min posZ posW)]? = some W₂}
    {hw₂' : ((M.reverseComponent i).siteLevel m₂ i)[(M.reverseComponent i).besidePlace i
      (min posZ posW)]? = some W₂}
    {p p' p₂ p₂' : ℕ → ℤ} {g g₂ : ℤ}
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      h.bandArrow hw k p p' (l + W) W g} [IsIso θ]
    {θ' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ
        (Function.update m i l) ⟶ h'.bandArrow hw' k p p' (l + W) W g}
    {θ₂ : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m₂ i l) ⟶
      h₂.bandArrow hw₂ k p₂ p₂' (l + W₂) W₂ g₂} [IsIso θ₂]
    {θ₂' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ'
        (Function.update m₂ i l) ⟶ h₂'.bandArrow hw₂' k p₂ p₂' (l + W₂) W₂ g₂}
    (hθ : F.IsTopCut M hi hJ h hw τ l θ)
    (hθ' : F.reverseComponent.IsTopCut (M.reverseComponent i) hi' hJ' h' hw' τ l θ')
    (hθ₂ : F.IsTopCut M hi hJ h₂ hw₂ τ' l θ₂)
    (hθ₂' : F.reverseComponent.IsTopCut (M.reverseComponent i) hi' hJ' h₂' hw₂' τ' l θ₂')
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m₂ i l)}
    {f' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ
        (Function.update m i l) ⟶
      (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').colourArrow k τ'
        (Function.update m₂ i l)}
    (hf : (F.pushedMarking M hi hJ).IsGenMap gn c b τ τ' (Function.update m i l)
      (Function.update m₂ i l) f)
    (hf' : (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ').IsGenMap gn c b τ τ'
      (Function.update m i l) (Function.update m₂ i l) f')
    {Z : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
    {S : h₂'.bandArrow hw₂' k p₂ p₂' (l + W₂) W₂ g₂ ⟶ Z}
    {G : h'.bandArrow hw' k p p' (l + W) W g ⟶ Z}
    (hsq : EqUpToUnit k (f' ≫ θ₂' ≫ S) (θ' ≫ G)) :
    EqUpToUnit k
      (f ≫ θ₂ ≫ eqToHom (towerArrow_congr
        (M.bandTower_reverseComponent m₂ i _ (l + W₂) W₂ W₂ p₂ p₂' g₂).symm
        ((h₂.colour (l + W₂)).towerAfter_siteTower p₂ p₂' g₂
          (h₂.isSiteWord_levelBand hw₂ (l + W₂) W₂))
        ((h₂'.colour (l + W₂)).towerAfter_siteTower p₂ p₂' g₂
          (h₂'.isSiteWord_levelBand hw₂' (l + W₂) W₂))) ≫ S)
      (θ ≫ eqToHom (towerArrow_congr
        (M.bandTower_reverseComponent m i _ (l + W) W W p p' g).symm
        ((h.colour (l + W)).towerAfter_siteTower p p' g
          (h.isSiteWord_levelBand hw (l + W) W))
        ((h'.colour (l + W)).towerAfter_siteTower p p' g
          (h'.isSiteWord_levelBand hw' (l + W) W))) ≫ G) := by
  obtain ⟨N, hN, hN', hp₁, hp₂⟩ := F.exists_twoTurns M hi hJ hi' hJ'
  have turn : ∀ {A A' : TangleMarking (T'.reverseComponent i)}, A.IsMarkTurn A' i →
      ∀ (t : Fin r → ℤ) (μ : Fin r → ℕ), ∃ E : A.colourArrow k t μ ⟶ A'.colourArrow k t μ,
        IsWindowIso (2 * A.stepLevel i 0) 3 3 E := fun hA t μ =>
    let ⟨_, e, he, _⟩ := hA.exists_shiftIso (k := k) μ
    ⟨(e t).hom, he t⟩
  obtain ⟨E₁, hE₁⟩ := turn hN τ (Function.update m i l)
  obtain ⟨E₂, hE₂⟩ := turn hN' τ (Function.update m i l)
  obtain ⟨E₁', hE₁'⟩ := turn hN τ' (Function.update m₂ i l)
  obtain ⟨E₂', hE₂'⟩ := turn hN' τ' (Function.update m₂ i l)
  have cut := F.eqUpToUnit_topCut_reverse M hi hJ hi' hJ' hθ hθ' hp₁ hp₂ hE₁ hE₂
  have cut₂ := F.eqUpToUnit_topCut_reverse M hi hJ hi' hJ' hθ₂ hθ₂' hp₁ hp₂ hE₁' hE₂'
  have eX : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) =
      ((F.pushedMarking M hi hJ).reverseComponent i).colourArrow k τ (Function.update m i l) :=
    towerArrow_congr (TangleMarking.colourTower_reverseComponent i _ τ _).symm _ _
  have eY : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m₂ i l) =
      ((F.pushedMarking M hi hJ).reverseComponent i).colourArrow k τ' (Function.update m₂ i l) :=
    towerArrow_congr (TangleMarking.colourTower_reverseComponent i _ τ' _).symm _ _
  obtain ⟨f'', ef, hf''⟩ : ∃ f'' :
      ((F.pushedMarking M hi hJ).reverseComponent i).colourArrow k τ (Function.update m i l) ⟶
      ((F.pushedMarking M hi hJ).reverseComponent i).colourArrow k τ' (Function.update m₂ i l),
      f'' = eqToHom eX.symm ≫ f ≫ eqToHom eY ∧
      ((F.pushedMarking M hi hJ).reverseComponent i).IsGenMap gn c b τ τ'
        (Function.update m i l) (Function.update m₂ i l) f'' :=
    ⟨_, rfl, hf.reverseComponent hc hg⟩
  have away := (hN.eqUpToUnit_away_twice hN' hc hg hn hm hd ho hE₁ hE₁' hE₂ hE₂'
    hf'' hf').comp_right (θ₂' ≫ S)
  rw [ef] at away
  have right := cut.comp_right (eqToHom (towerArrow_congr
    (M.bandTower_reverseComponent m i _ (l + W) W W p p' g).symm
    ((h.colour (l + W)).towerAfter_siteTower p p' g (h.isSiteWord_levelBand hw (l + W) W))
    ((h'.colour (l + W)).towerAfter_siteTower p p' g
      (h'.isSiteWord_levelBand hw' (l + W) W))) ≫ G)
  have left := (cut₂.comp_right (eqToHom (towerArrow_congr
    (M.bandTower_reverseComponent m₂ i _ (l + W₂) W₂ W₂ p₂ p₂' g₂).symm
    ((h₂.colour (l + W₂)).towerAfter_siteTower p₂ p₂' g₂
      (h₂.isSiteWord_levelBand hw₂ (l + W₂) W₂))
    ((h₂'.colour (l + W₂)).towerAfter_siteTower p₂ p₂' g₂
      (h₂'.isSiteWord_levelBand hw₂' (l + W₂) W₂))) ≫ S)).comp_left f
  have mid := away.comp_left (eqToHom eX)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at right left mid
  refine left.trans (mid.trans (((hsq.comp_left _).comp_left _).comp_left _) |>.trans ?_)
  exact right.symm

end BandFrame

end FoamCat

end
