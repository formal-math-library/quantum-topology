/-
The movie of an annulus dying through a band sum, read at the straddled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBridges
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedMovies
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ShiftedWays
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraightItems
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayEnds

/-!
# Deaths through a band sum

An annulus dies through a band sum by the moves of its birth backwards.  Between the states after
the first and before the last piece of the way these are isomorphisms, so read at the straddled
states they are the chain of the birth backwards, up to a unit.

## Main results

* `FoamCat.BandFrame.mark_level`: the mark of the band sum lies at the band.
* `FoamCat.BandFrame.exists_deathMiddle`: **the middle of a death**.
* `FoamCat.BandFrame.eqUpToUnit_annulusDeath`: **an annulus dying is a cap at the top level**.
* `FoamCat.TangleMarking.IsBandSite.exists_levelDeath`: a cap as the chain backwards.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A shift of one component more at the level of its mark. -/
theorem TangleMarking.levelShift_add_at {T : FramedTangle r u v} (M : TangleMarking T)
    (f : Fin r → ℤ) (i : Fin r) (δ : ℤ) (l : ℕ) :
    M.levelShift (fun c => f c + if c = i then δ else 0) l =
      M.levelShift f l + if (M.point i).1 = l then δ else 0 := by
  simp only [TangleMarking.levelShift, ite_add_zero, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i] <;> simp +contextual

/-- A free lift before a renaming of towers. -/
theorem IsFreeLift.eqToHom_comp {k : Type} [Field k] {n b pos l : ℕ}
    {S₀ S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : IsFreeLift pos l f)
    (e : S₀ = S) (h₀ : towerAfter n S₀ = b) :
    IsFreeLift pos l (eqToHom (towerArrow_congr e h₀ hS) ≫ f) := by
  subst e
  simpa using hf

/-- A free lift after a renaming of towers. -/
theorem IsFreeLift.comp_eqToHom {k : Type} [Field k] {n b pos l : ℕ}
    {S S' U : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : IsFreeLift pos l f)
    (e : S' = U) (hU : towerAfter n U = b) :
    IsFreeLift pos l (f ≫ eqToHom (towerArrow_congr e hS' hU)) := by
  subst e
  simpa using hf

/-- An isomorphism of windows before a renaming of towers. -/
theorem IsWindowIso.eqToHom_comp {k : Type} [Field k] {n b pos l l' : ℕ}
    {S₀ S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : IsWindowIso pos l l' f)
    (e : S₀ = S) (h₀ : towerAfter n S₀ = b) :
    IsWindowIso pos l l' (eqToHom (towerArrow_congr e h₀ hS) ≫ f) := by
  subst e
  simpa using hf

/-- A refinement before a renaming of the refined tower. -/
theorem IsRefinement.comp_eqToHom {k : Type} [Field k] {n b : ℕ} {s : TowerStage}
    {pre : List TowerStage} {L : List RefinedItem} {S S' U : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {θ : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hθ : IsRefinement n s pre L θ)
    (e : S' = U) (hU : towerAfter n U = b) :
    IsRefinement n s pre L (θ ≫ eqToHom (towerArrow_congr e hS' hU)) := by
  subst e
  simpa using hθ

namespace TangleMarking.IsBandSite

/-- The middle stage after the first segment is that of the start. -/
theorem middle_passRows_one {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ}
    {i : Fin r} {a P₀ : ℕ} (h : M.IsBandSite m i a P₀) (β : List PlanarPiece) :
    (M.passRows m i a P₀ 1 false).middle β =
      β.map (PlanarPiece.move (M.siteOffset m i P₀)) := by
  rw [(middle_slide (x := 0) (Nat.lt_of_succ_lt (M.one_lt_length_path i)) β).2.2.2 h]
  exact h.middle_offset h.passStart (fun P hP => by
    have : P ≠ (M.point i).2 := by rcases h.mark with e | e <;> omega
    simp [midBelow, siteLevel, midMultiplicity, this]) β

/-- The level of a site into which shifts are shared is a free window. -/
theorem hasFreeWindow_share {k : Type} [Field k] {T : FramedTangle r u v} {M : TangleMarking T}
    {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ} {h : M.IsBandSite m i a P₀} {q q' p p' : ℕ → ℤ}
    {g g' : ℤ} {β : List PlanarPiece} {hβ : M.IsSiteWord m i P₀ β}
    {Φ : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g' hβ} (hΦ : h.IsSiteShare Φ)
    {E : TemperleyLiebB.Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hE : HasSmoothing k _ (β.map (PlanarPiece.move (M.siteOffset m i P₀))) E 0) :
    HasFreeWindow k u.length (2 * (M.point i).1) 3 (M.siteTower m i P₀ p p' g' β) := by
  obtain ⟨e, hl⟩ := hΦ
  obtain ⟨pre, post, hpre, -, -, eS', hlen, -⟩ := id hl
  refine ⟨pre, _, post, _, M.siteStrands m i, ?_, eS', hlen, rfl, hpre,
    hasFreeHom_planarWindow (E := E) _ ?_ ?_⟩
  · rw [← wordAfter_stagesWord]
    simpa [stagesWord, TowerStage.word] using (hβ : IsPlanarWord _ _ _).after
  · simpa [TowerStage.word] using (hβ : IsPlanarWord _ _ _)
  · simpa [TowerStage.word] using hE

/-- **A cap at the level of all caps as the chain backwards**, at any shifts of its states that
agree with those of the level off it and sum up to one more. -/
theorem exists_levelDeath {k : Type} [Field k] {T : FramedTangle r u v} {M : TangleMarking T}
    {m : Fin r → ℕ} {i : Fin r} {a₀ P₀ W : ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some W)
    {x' N a' : ℕ} (hx : x' ≤ N) (ha' : a' = bif M.isMirrored i P₀ then x' else W + x')
    (ha : a' ≤ N + W) {β : List PlanarPiece} (eβ : β = M.levelBand i P₀ (N + W) W W)
    (hβ : IsPlanarWord (M.siteOffset (Function.update m i (N + W)) i (P₀ + 2) -
        M.siteOffset (Function.update m i (N + W)) i P₀)
      (M.siteOffset (Function.update m i (N + W)) i (P₀ + 2) -
        M.siteOffset (Function.update m i (N + W)) i P₀) β)
    {p p' : ℕ → ℤ} {g₀ t : ℤ}
    {R : h.bandLevel hw k p p' g₀ W t (N + 2) ⟶ h.bandLevel hw k p p' g₀ W t N}
    (hR : h.IsLevelCap hw k p p' g₀ W a' R) {s s' q₀ q₀' : ℕ → ℤ}
    (hs : ∀ l < (M.point i).1, s l = p l) (hs' : ∀ l, (M.point i).1 < l → s' l = p' l)
    (hd : s (M.point i).1 + s' (M.point i).1 =
      p (M.point i).1 + (g₀ - t) + p' (M.point i).1 + 1)
    (hq₀ : ∀ l ≤ (M.point i).1,
      q₀ l = startShift (!M.runsUp (M.point i)) (M.point i).1 (-1) s l)
    (hq₀' : ∀ l, (M.point i).1 ≤ l →
      q₀' l = startShift (M.runsUp (M.point i)) (M.point i).1 (-1) s' l)
    {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false} :
    let j := (M.point i).1
    let h' := h.colourAt (N + W) a' ha
    ∃ (e : h.bandLevel hw k p p' g₀ W t (N + 2) ⟶ h'.straddledArrow k hsL s s' 0 hβ)
      (χ : h'.straddledArrow k hst s s' 0 hβ ⟶ h'.straddledArrow k hsL s s' 0 hβ)
      (_ : IsIso χ)
      (d : h'.straddledArrow k hst s s' 0 hβ ⟶ h.bandArrow hw k q₀ q₀' (N + W) W 0)
      (σ : h.bandArrow hw k q₀ q₀' (N + W) W 0 ⟶ h.bandLevel hw k p p' g₀ W t N),
      IsFreeLift (2 * j) 3 e ∧ h'.IsStraddledChain k hβ (M.path i).length χ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 d ∧
      IsWindowIso (2 * j) 3 3 σ ∧ EqUpToUnit k R (e ≫ inv χ ≫ d ≫ σ) := by
  intro j h'
  subst eβ
  obtain ⟨_, _, hβ', hW, e₁, f₀, hr, rfl⟩ := hR
  obtain ⟨a, b, hab, hplace⟩ : ∃ a b, a + b = N ∧ a' = M.ringPlace i P₀ W a b := by
    refine ⟨bif M.isMirrored i P₀ then N - x' else x',
      bif M.isMirrored i P₀ then x' else N - x', ?_, ?_⟩ <;>
      cases hm : M.isMirrored i P₀ <;> simp [ha', ringPlace, hm] <;> omega
  subst hab hplace
  obtain ⟨-, E, D', Dw, hE, hE', hDw, hD', -⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) le_rfl
  rw [show a + b + W + 2 = a + b + 2 + W by omega] at hDw
  have hc : IsCapsCups h'.siteWidth (M.ringWord (Function.update m i (a + b + W)) i
      (M.ringPlace i P₀ W a b) P₀ (M.levelBand i P₀ (a + b + W) W W)) := by
    obtain ⟨hp, he⟩ := h.ringPlace_spec hw (j := W) (a := a) (b := b)
    obtain ⟨-, hwid⟩ := h.bundles_colour hw (a + b + W)
    obtain ⟨n, hn, -, -, hn'⟩ := h'.exists_siteWidth
    rw [hn, hn', hwid]
    simp only [ringWord, levelBand, le_refl, and_true, show W ≤ a + b + W by omega, if_true]
    cases hu : M.runsUp (M.point i) <;> simp only [hu, if_true, if_false, Bool.false_eq_true,
      Function.update_self, Nat.add_zero] at he ⊢
    · exact (isCapsCups_cap_bandWord (by simp only [bandStart]; split_ifs <;> omega)
        (by split_ifs at he <;> omega)).2
    · exact isCapsCups_bandWord_cup (by simp only [bandStart]; split_ifs <;> omega)
        (by split_ifs at he <;> omega)
  obtain ⟨e, χ, hχi, d, σ, he, hχ, hd', hσ, hf⟩ := h'.exists_reshiftedDeath (hβ := hβ)
    (g₁ := (0 : ℤ)) (hst := hst) (hsL := hsL) hc ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDw⟩ ⟨_, _, hD'⟩
    hs hs' (by simpa using hd) hr
  have eT : M.siteTower (Function.update m i (a + b + W)) i P₀
      (startShift (!M.runsUp (M.point i)) j (-1) s) (startShift (M.runsUp (M.point i)) j (-1) s') 0
        (M.levelBand i P₀ (a + b + W) W W) =
      M.siteTower (Function.update m i (a + b + W)) i P₀ q₀ q₀' 0
        (M.levelBand i P₀ (a + b + W) W W) := by
    simp only [siteTower, middleTower]
    rw [take_stateTower_congr h.lt.le (fun _ _ => rfl) (fun l hl => (hq₀ l hl).symm)
        fun _ _ _ => rfl,
      drop_stateTower_congr h.lt.le (fun _ _ => rfl) (fun l hl => (hq₀' l hl).symm)
        fun _ _ _ => rfl]
  refine ⟨eqToHom e₁ ≫ e, χ, hχi,
    d ≫ eqToHom (towerArrow_congr eT _ _), eqToHom (towerArrow_congr eT.symm _ _) ≫ σ,
    ?_, hχ, hd'.comp_eqToHom eT _, hσ.eqToHom_comp eT.symm _, ?_⟩
  · refine he.eqToHom_comp ?_ _
    rw [Function.update_self, Function.update_idem,
      show a + b + W + 2 = a + b + 2 + W by omega]
  · simpa using hf.comp_left (eqToHom e₁)

end TangleMarking.IsBandSite

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

omit hJ in
/-- **The bridge at the end of the way**: after the last chain the way still crosses the band. -/
theorem laneReach_last :
    laneReach M i J side flip j₀ d path (M.path i).length false <
        (pushedWay M i J side flip j₀ d path z w i).length ∧
      ∀ p, laneReach M i J side flip j₀ d path (M.path i).length false ≤ p →
        p < (pushedWay M i J side flip j₀ d path z w i).length →
        ∃ b, (b = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
          b = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) ∧
          (((pushedWay M i J side flip j₀ d path z w i)[p]?).getD (0, 0)).1 = b := by
  set way := pushedWay M i J side flip j₀ d path z w i with hway
  obtain ⟨L, hL⟩ : ∃ L, (M.path i).length = L + 1 :=
    ⟨_, (Nat.sub_add_cancel (Nat.le_of_lt (M.one_lt_length_path i))).symm⟩
  have hlt : L < (M.path i).length := by omega
  obtain ⟨-, ⟨-, eb⟩, -⟩ := take_laneReach (J := J) (side := side) (flip := flip) (j₀ := j₀)
    (d := d) (path := path) (z := z) (w := w) (i := i) M hlt
  have hend : laneReach M i J side flip j₀ d path (L + 1) true = way.length := by
    simp [laneReach, lanePieceStart, way, pushedWay, ← hL,
      show ¬ some i = J from fun e => F.slid_ne e.symm]
  rw [← hway, hend, List.take_length] at eb
  -- the last segment ends at the mark
  obtain ⟨σ, hσ, hc, -, hh⟩ := M.exists_pathSegment i hlt
  rw [← hL, M.pathPoint_length, M.pathPoint_zero, hi] at hh
  have hne : posW ≠ posZ := by rcases F.positions with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  obtain ⟨n₁, n₂⟩ := F.lanePlace_ne (a := originalLane i side i) (c₀ := some i) (c := some i)
    (f := false) (fun x hx => by
      simpa [originalLane] using pushOff_original (c := J) (side := side) (flip := flip) hx)
    (F.w_eq ▸ F.w_at : (levelWord u T.layers j₀)[posW]? = some (some i, w.2))
    (fun e => hne e.1) fun e => by cases side <;> simp [originalLane] at e
  have hlen : (laneBridge T.layers j₀ (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d
      (originalLane i side i)) (M.path i)[L]).length = 2 := by
    simp only [laneBridge, hσ, Option.elim_some, hh, if_true, bandColumn]
    rw [if_neg (not_or.2 ⟨n₁, n₂⟩)]
    split <;> simp
  have hlt' := congrArg List.length eb
  simp only [List.length_append, List.length_take, hlen] at hlt'
  rw [hL]
  refine ⟨by omega, fun p h₁ h₂ => ?_⟩
  have e := List.getElem?_eq_getElem h₂
  have hmem : way[p] ∈ way.drop (laneReach M i J side flip j₀ d path (L + 1) false) := by
    rw [List.mem_drop_iff_getElem]
    exact ⟨p - laneReach M i J side flip j₀ d path (L + 1) false, by omega, by
      simp [Nat.add_sub_cancel' h₁]⟩
  rw [List.append_cancel_left ((List.take_append_drop _ way).trans eb)] at hmem
  obtain ⟨τ, -, -, hcol⟩ := mem_laneBridge hmem
  exact ⟨_, (mem_bandColumn hcol).2.2.1, by rw [e]; rfl⟩

/-- **The mark of a component marked at the band**: at the band, on the side of its first
segment. -/
theorem mark_level {l : Fin r} (hl : (M.point l).1 = j₀) :
    ((F.pushedMarking M hi hJ).point l).1 =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ +
        if M.runsUp (M.point l) then 2 else 0 := by
  obtain ⟨σ, -, -, -, hup, hdn⟩ := M.mark_side l
  have h0 : 0 < (M.path l).length := Nat.lt_of_succ_lt (M.one_lt_length_path l)
  rw [F.point_pushedMarking M hi hJ l, lanePoint, ← M.stepLevel_eq h0, hl]
  cases hu : M.runsUp (M.point l)
  · simp [show M.stepLevel l 0 < j₀ by have := hdn hu; omega]
  · simp [show ¬ M.stepLevel l 0 < j₀ by have := hup hu; omega]

/-- **The shifts of the states on the way**: none inside the blocks and in the band. -/
theorem levelShift_inside (f : Fin r → ℤ) :
    (∀ l L, T.layers[l]? = some L → ∀ x, 0 < x →
        x < (laneBlock (pushOffStrands i J side flip) L).length →
        (F.pushedMarking M hi hJ).levelShift f
          (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + x) = 0) ∧
      (F.pushedMarking M hi hJ).levelShift f
        (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0 := by
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  refine ⟨fun l L hL x hx₀ hx => F.levelShift_pushedMarking_zero M hi hJ _ fun l' hl' => ?_,
    F.levelShift_pushedMarking_zero M hi hJ _ fun l hl => ?_⟩
  · have hb := blockBottom_succ (D := pushOffStrands i J side flip) hL
    have hl : l < T.layers.length := (List.getElem?_eq_some_iff.1 hL).1
    have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hlt.le
    rcases Nat.lt_or_ge l l' with g | g
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers (show l + 1 ≤ l' from g)
      constructor <;> intro <;> simp only [pushedBottom] <;> split <;> omega
    · have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g
      constructor <;> intro <;> simp only [pushedBottom] <;> split <;> omega
  · constructor <;> intro g <;>
      have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g <;> omega

variable {k : Type} [Field k] {m m' m₂ : Fin r → ℕ} {a a' : ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  (ha : a ≤ m' i) (ha' : a' = (bif side then cableBase m' J else 0) + a)
  (h : M.IsBandSite m i a' (min posZ posW))
  {hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))}
  (τ : Fin r → ℤ)

include hcol ha ha'

/-- **The middle of a death**: between the states before the last and after the first piece of
the way the moves are the chain backwards, up to a unit. -/
theorem exists_deathMiddle (hm₂ : m₂ = Function.update m' i (m' i + 2))
    {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false}
    {qf : ℕ → ℤ}
    (hqf : qf = (F.pushedMarking M hi hJ).levelShift fun c => -τ c + if c = i then 1 else 0)
    {χ : h.straddledArrow k hst
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      h.straddledArrow k hsL (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ}
    (hχ : h.IsStraddledChain k hβ (M.path i).length χ)
    {D : ℕ → List TowerStage}
    (hD : D = (F.pushedMarking M hi hJ).deathTower τ τ m₂ m' i a)
    {hDt : ∀ p, towerAfter u.length (D p) = v.length}
    {G : ∀ p, towerArrow k u.length (D p) (hDt p) ⟶ towerArrow k u.length (D (p + 1)) (hDt (p + 1))}
    (hG : ∀ p < ((F.pushedMarking M hi hJ).path i).length, IsStageMove
      (junctionPosition ((((F.pushedMarking M hi hJ).path i)[
        ((F.pushedMarking M hi hJ).path i).length - 1 - p]?).getD (0, 0)).1)
      _ _ (hDt p) (hDt (p + 1)) (G p))
    {q n : ℕ} (hq : 0 < q)
    (hqL : q + laneReach M i J side flip j₀ d path (M.path i).length false =
      ((F.pushedMarking M hi hJ).path i).length)
    (hn : n + laneReach M i J side flip j₀ d path 1 false =
      laneReach M i J side flip j₀ d path (M.path i).length false)
    {θL : h.straddledArrow k hsL
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      towerArrow k u.length (D q) (hDt q)}
    {θ₁ : h.straddledArrow k hst
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      towerArrow k u.length (D (q + n)) (hDt (q + n))}
    [IsIso θ₁] (hθ₁ : F.IsWayCut M qf m' a 1 false h hst θ₁)
    (hθL : F.IsWayCut M qf m' a (M.path i).length false h hsL θL) :
    have := TangleMarking.IsBandSite.IsStraddledChain.isIso h hχ
    EqUpToUnit k
      (θL ≫ seqComp (X := fun p => towerArrow k u.length (D (q + p)) (hDt (q + p)))
        (fun p => G (q + p)) n) (inv χ ≫ θ₁) := by
  have := TangleMarking.IsBandSite.IsStraddledChain.isIso h hχ
  obtain ⟨hin, hB⟩ := F.levelShift_inside M hi hJ fun c => -τ c + if c = i then 1 else 0
  rw [← hqf] at hin hB
  subst hD
  set way := (F.pushedMarking M hi hJ).path i
  set r₁ := laneReach M i J side flip j₀ d path 1 false
  set rL := laneReach M i J side flip j₀ d path (M.path i).length false
  have hr₁ : 0 < r₁ := by
    have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
    obtain ⟨A, C, B, σ, e, hA, hC, -, -, -, hrun⟩ := F.exists_chain M hi hJ (k := i) h0
    obtain ⟨s, q, σ', hC', -⟩ := hrun.exists_head
    have hlen : 0 < (path (M.path i)[0] (originalLane i side i)).length := by
      rw [← hC, hC']
      simp
    simp [r₁, laneReach, List.getElem?_eq_getElem h0]
    omega
  obtain ⟨Gb, hGb, hinv⟩ := exists_seqComp_reverse (k := k)
    (hS := fun p => hDt (q + p))
    (F := fun p => G (q + p))
    (pos := fun p => junctionPosition ((way[way.length - 1 - (q + p)]?).getD (0, 0)).1) (N := n)
    (fun p hp => (F.pushedMarking M hi hJ).exists_inv_deathStep i ha (by simp [hm₂]) rfl
      (fun c hc => ⟨rfl, by simp [hm₂, hc]⟩) (by omega)
      (show q + p + 1 < way.length by omega) (hG (q + p) (by omega)))
  have := fun p (hp : p < n) => (hGb p hp).2
  set G' := seqComp (X := fun p => towerArrow k u.length _ (hDt (q + (n - p)))) Gb n
  set F' := seqComp (X := fun p => towerArrow k u.length _ (hDt (q + p))) (fun p => G (q + p)) n
  -- the last state under the name it has backwards
  have conj : ∀ {S S' : List TowerStage} {hS : towerAfter u.length S = v.length}
      {hS' : towerAfter u.length S' = v.length}
      (e : S = S')
      {θ : h.straddledArrow k hsL
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length S hS},
      F.IsWayCut M qf m' a (M.path i).length false h hsL θ →
      F.IsWayCut M qf m' a (M.path i).length false h hsL
        (θ ≫ eqToHom (towerArrow_congr e hS hS')) := by
    intro S S' hS hS' e θ hθ
    subst e
    simpa using hθ
  have e0 : ∀ j, j = 0 → ∀ (e : towerArrow k u.length _ (hDt (q + 0)) =
      towerArrow k u.length _ (hDt (q + j))),
      seqComp (X := fun p => towerArrow k u.length _ (hDt (q + p))) (fun p => G (q + p)) j =
        eqToHom e := by
    rintro j rfl e
    rfl
  set E : towerArrow k u.length _ (hDt (q + 0)) ⟶ towerArrow k u.length _ (hDt (q + (n - n))) :=
    eqToHom (by rw! [Nat.sub_self]; rfl)
  have hFG : F' ≫ G' = E := (hinv n le_rfl).trans (e0 _ (Nat.sub_self n) _)
  have hiso : IsIso G' := isIso_seqComp _ this
  have hGF : (G' ≫ inv E) ≫ F' = 𝟙 _ := by
    have e : F' ≫ G' ≫ inv E = 𝟙 _ := by rw [← Category.assoc, hFG, IsIso.hom_inv_id]
    rw [← cancel_mono (G' ≫ inv E), Category.assoc, e, Category.comp_id, Category.id_comp]
  obtain ⟨c, hc⟩ := F.exists_eq_smul_way M hi hcol ha ha' hB hχ
    (P := fun p => (F.pushedMarking M hi hJ).deathTower τ τ m₂ m' i a (q + (n - p)))
    (hP := fun p => hDt (q + (n - p))) (G := Gb) (n := n) (by omega)
    (fun p hp => by
      have hp' : ¬ way.length ≤ q + (n - p) := by omega
      have e : way.length - (q + (n - p)) = r₁ + p := by omega
      simp only [way] at hp' e
      simp only [TangleMarking.deathTower, if_neg (show q + (n - p) ≠ 0 by omega), if_neg hp',
        TangleMarking.turnbackTower_eq, hqf, e]
      rfl)
    (fun p hp => by
      have e := (hGb p hp).1
      rw [show way.length - 1 - (q + (n - (p + 1))) = r₁ + p by omega] at e
      exact e)
    (θ := θ₁) (θ' := θL ≫ E) hθ₁ (conj (congrArg _ (by omega)) hθL)
  refine eqUpToUnit_reverse hGF (c := c) ?_
  rw [← Category.assoc, hc, Linear.smul_comp]
  simp

end BandFrame

namespace BandFrame

variable {k : Type} [Field k] [CharZero k] {T T' : FramedTangle r u v} {i : Fin r}
  {J : Option (Fin r)} {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

/-- **An annulus dying through a band sum is the cap at the level of all caps**, read through
the identifications of the top cuts, up to a unit. -/
theorem eqUpToUnit_annulusDeath {m : Fin r → ℕ} {a₀ W N x' : ℕ}
    (h : M.IsBandSite m i a₀ (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
    (hx : x' ≤ N) {τ : Fin r → ℤ} {p p' : ℕ → ℤ} {g₀ t : ℤ}
    (hcut : M.IsCutShift i τ p p' (g₀ - t))
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i (N + 2)) ⟶
      h.bandLevel hw k p p' g₀ W t (N + 2)} [IsIso θ']
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i N) ⟶
      h.bandLevel hw k p p' g₀ W t N} [IsIso θ]
    (hθ' : F.IsTopCut M hi hJ h hw τ (N + 2) θ') (hθ : F.IsTopCut M hi hJ h hw τ N θ)
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i (N + 2)) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i N)}
    (hf : IsDeathMovie (F.pushedMarking M hi hJ) τ τ (Function.update m i (N + 2))
      (Function.update m i N) i x' ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f)
    {R : h.bandLevel hw k p p' g₀ W t (N + 2) ⟶ h.bandLevel hw k p p' g₀ W t N}
    (hR : h.IsLevelCap hw k p p' g₀ W
      (bif M.isMirrored i (min posZ posW) then x' else W + x') R) :
    EqUpToUnit k (f ≫ θ) (θ' ≫ R) := by
  have hW := F.width_eq M hi hw
  set mC := Function.update m i (N + W) with hmC
  let m' := Function.update m i N
  have hm' : m' = Function.update m i N := rfl
  have hJm : cableBase m' J = W := by
    rcases hJ₀ : J with _ | c
    · simp [← hW, hJ₀, cableBase]
    · simp [← hW, hm', hJ₀, cableBase, show c ≠ i from fun e => F.slid_ne (by rw [hJ₀, e])]
  have hJC : cableBase mC J = W := by
    rcases hJ₀ : J with _ | c
    · simp [← hW, hJ₀, cableBase]
    · simp [← hW, hmC, hJ₀, cableBase, show c ≠ i from fun e => F.slid_ne (by rw [hJ₀, e])]
  have hmi : m' i = N := by simp [hm']
  have hm₂ : Function.update m i (N + 2) = Function.update m' i (m' i + 2) := by simp [hm']
  have hcol : ∀ y : TangleStrand r, cableBase mC y.1 =
      cabledWidth (cableBase m') (pushOffStrands i J side flip y) := by
    rw [hmC, ← hW]
    exact F.cabledWidth_update m N
  obtain ⟨a', ha'⟩ : ∃ a', a' = (bif side then cableBase m' J else 0) + x' := ⟨_, rfl⟩
  have hplace : a' = bif M.isMirrored i (min posZ posW) then x' else W + x' := by
    rw [ha', F.isMirrored_eq M hi, hJm]
    cases side <;> simp
  have haN : a' ≤ N + W := by rw [ha', hJm]; cases side <;> simp <;> omega
  rw [← hplace] at hR
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hD := isDoubling_pushOffStrands i J side flip
  have hj : (M.point i).1 = j₀ := by rw [hi]
  -- the shifts of the states
  set qP : ℕ → ℤ := (F.pushedMarking M hi hJ).levelShift fun c => -τ c with hqP
  set qf : ℕ → ℤ := (F.pushedMarking M hi hJ).levelShift fun c =>
    -τ c + if c = i then 1 else 0 with hqf
  have hmark : ((F.pushedMarking M hi hJ).point i).1 =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ +
      if M.runsUp (M.point i) then 2 else 0 := F.mark_level M hi hJ (by rw [hi])
  have hqe : ∀ y, qf y = qP y +
      if ((F.pushedMarking M hi hJ).point i).1 = y then 1 else 0 := fun y => by
    rw [hqf, (F.pushedMarking M hi hJ).levelShift_add_at]
  have hqg : ∀ y, y ≠ ((F.pushedMarking M hi hJ).point i).1 → qf y = qP y := fun y hy => by
    rw [hqf, (F.pushedMarking M hi hJ).levelShift_add_at, if_neg (Ne.symm hy), add_zero]
  obtain ⟨hin, hB⟩ := F.levelShift_inside M hi hJ fun c => -τ c + if c = i then 1 else 0
  rw [← hqf] at hin hB
  -- the coarse side
  set β := M.levelBand i (min posZ posW) (mC i) (cableBase mC J) (cableBase mC J) with hβdef
  have eβ : β = M.levelBand i (min posZ posW) (N + W) W W := by
    rw [hβdef, hJC, hmC, Function.update_self]
  have hβ : IsPlanarWord (M.siteOffset mC i (min posZ posW + 2) - M.siteOffset mC i (min posZ posW))
      (M.siteOffset mC i (min posZ posW + 2) - M.siteOffset mC i (min posZ posW)) β := by
    rw [eβ, hmC, (h.bundles_colour hw (N + W)).2]
    simp only [TangleMarking.levelBand]
    rw [if_pos ⟨by omega, le_rfl⟩]
    refine isPlanarWord_bandWord ?_
    simp only [TangleMarking.bandStart]
    split_ifs <;> omega
  have hst : IsPassState (M.path i).length 1 false := by
    have := M.one_lt_length_path i
    simp [IsPassState]; omega
  have hsL : IsPassState (M.path i).length (M.path i).length false := by
    have := M.one_lt_length_path i
    simp [IsPassState]; omega
  obtain ⟨e, χ, hχi, dd, σ, he, hχ, hdd, hσ, hRe⟩ := h.exists_levelDeath hw (N := N) (x' := x')
    hx hplace haN eβ hβ hR
    (s := fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
    (s' := fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (q₀ := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
    (q₀' := fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (fun l hl => by
      rw [hcut.1 l hl, hqf, F.levelShift_pushedMarking_lower M hi hJ _ (hj ▸ hl),
        M.levelShift_add_at, if_neg (Nat.ne_of_gt hl), add_zero])
    (fun l hl => by
      rw [hcut.2.1 l hl, hqf, F.levelShift_pushedMarking_upper M hi hJ _ (hj ▸ hl),
        M.levelShift_add_at, if_neg (Nat.ne_of_lt hl), add_zero])
    (by
      rw [hj, hqf, F.levelShift_pushedMarking_cut M hi hJ, M.levelShift_add_at, if_pos hj,
        ← hj, ← hcut.2.2])
    (fun l hl => by
      rw [hj] at hl ⊢
      rcases hl.lt_or_eq with g | rfl
      · have := blockBottom_lt hD T.layers g hlt.le
        have e := hqg (blockBottom (pushOffStrands i J side flip) T.layers l)
          (by rw [hmark]; split <;> omega)
        cases M.runsUp (M.point i) <;> simp [startShift, g.ne, e]
      · simp only [startShift, hqe, hmark]
        cases M.runsUp (M.point i) <;> simp)
    (fun l hl => by
      rw [hj] at hl ⊢
      rcases hl.lt_or_eq with g | rfl
      · have := blockBottom_lt hD T.layers (show j₀ < j₀ + 1 by omega) hlt
        have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers
          (show j₀ + 1 ≤ l from g)
        have e := hqg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)
          (by rw [hmark]; split <;> omega)
        cases M.runsUp (M.point i) <;> simp [startShift, g.ne', e]
      · simp only [startShift, hqe, hmark]
        cases M.runsUp (M.point i) <;> simp)
    (hst := hst) (hsL := hsL)
  -- the identifications of the top cuts
  obtain ⟨mid, Ml, Mu, hsA, θA, Φ, hmid, hθA, hΦ, eΦ⟩ := hθ
  obtain ⟨mid₂, Ml₂, Mu₂, hsC, θC, Φ', hmid₂, hθC, hΦ', eΦ'⟩ := hθ'
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hsA.layers.symm.trans hsC.layers))
  have := hΦ.isIso
  have := hΦ'.isIso
  have hσΦ : EqUpToUnit k σ Φ := by
    obtain ⟨-, E, -, -, hE, -⟩ := h.exists_smoothings_levelRing (k := k) hw (j := W) (a := N)
      (b := 0) le_rfl
    simp only [Nat.add_zero] at hE
    exact (TangleMarking.IsBandSite.hasFreeWindow_share hΦ hE).eqUpToUnit hσ hΦ.isWindowIso
  -- the moves
  have hf' := hf
  obtain ⟨-, -, -, h₀, hL, f', e₀, eL, ⟨hseq, -⟩, hfeq⟩ := hf
  -- the state of the two parallels more, named from `m'`
  set γC : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (N + 2 + W) W W).map
    (PlanarPiece.move (M.siteOffset (Function.update m i (N + 2 + W)) i (min posZ posW))))
  obtain ⟨hsC', hθC', hγC⟩ : ∃ hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i (N + 2 + W))) (cableBase (Function.update m' i (m' i + 2)))
      (grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) []) 0 qP
      (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) []))
      (chainTotal (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) []))
      (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) Ml₂ Mu₂,
      IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (N + 2 + W)))
          hs.lowerBundles
          (fun l => qP (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
        (hs.items γC) θC ∧
      IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
          [γC] hs.middle ∧ blockShift [γC] hs.middle = 0 := by
    rw [← hm₂]
    exact ⟨hsC, hθC, by subst hW; exact F.isStageBlock_topStage M hi hJ hsC⟩
  have hDt := (F.pushedMarking M hi hJ).towerAfter_deathTower τ τ
    (Function.update m i (N + 2)) m' i x'
  obtain ⟨G, hG, rfl⟩ := IsMoveSequence.exists_seqComp hDt hseq
  set D := (F.pushedMarking M hi hJ).deathTower τ τ (Function.update m i (N + 2)) m' i x' with hDdef
  have hway : (F.pushedMarking M hi hJ).path i = pushedWay M i J side flip j₀ d path z w i :=
    F.path_pushedMarking M hi hJ i
  set r₁ := laneReach M i J side flip j₀ d path 1 false
  obtain ⟨hrL, hlast⟩ := F.laneReach_last M hi
  rw [← hway] at hrL hlast
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (laneReach_one_le (J := J) (side := side) (flip := flip)
    (j₀ := j₀) (d := d) (path := path) M (y := (M.path i).length)
    (Nat.le_of_lt (M.one_lt_length_path i)) le_rfl)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt hrL
  have hlen : ((F.pushedMarking M hi hJ).path i).length = (q + 1) + (n + r₁) := by omega
  -- the states
  have h0L : 1 ≤ (M.path i).length := Nat.le_of_lt (M.one_lt_length_path i)
  have hturn : ∀ x, x ≠ 0 → x < ((F.pushedMarking M hi hJ).path i).length → D x =
      levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m'
        ((pushedWay M i J side flip j₀ d path z w i).take
          (((F.pushedMarking M hi hJ).path i).length - x))) x' qf :=
    fun x hx₀ hx₁ => by
      simp only [hDdef, TangleMarking.deathTower, if_neg hx₀, if_neg (Nat.not_le.2 hx₁),
        TangleMarking.turnbackTower_eq, ← hway, hqf]
  have hr₁ : 0 < r₁ := by
    have h0 : 0 < (M.path i).length := h0L
    obtain ⟨A, C, B, σ', e', hA, hC, -, -, -, hrun⟩ := F.exists_chain M hi hJ (k := i) h0
    obtain ⟨s₀, l₀, σ'', hC', -⟩ := hrun.exists_head
    have : 0 < (path (M.path i)[0] (originalLane i side i)).length := by
      rw [← hC, hC']
      simp
    simp [r₁, laneReach, List.getElem?_eq_getElem h0]
    omega
  obtain ⟨θL, -, hθL⟩ := F.exists_isWayCut (k := k) M hi hcol h0L hsL (by omega : x' ≤ m' i) hin hB
    ha' (h.colourAt (N + W) a' haN) hβ (hS := hDt (q + 1)) (by
      rw [hturn _ (by omega) (by omega), reachedPieces]
      congr 3
      omega)
  obtain ⟨θ₁, hθ₁i, hθ₁⟩ := F.exists_isWayCut (k := k) M hi hcol le_rfl hst (by omega : x' ≤ m' i)
    hin hB ha' (h.colourAt (N + W) a' haN) hβ (hS := hDt (q + 1 + n)) (by
      rw [hturn _ (by omega) (by omega), reachedPieces]
      congr 3
      omega)
  have hlv : ∀ y, y ≠ blockBottom (pushOffStrands i J side flip) T.layers j₀ +
      (if (((M.path i)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) → qf y = qP y := fun y hy => by
    refine hqg y ?_
    rw [hmark]
    obtain ⟨σ', -, -, -, hup, hdn⟩ := M.mark_side i
    have h0 : 0 < (M.path i).length := h0L
    rw [List.getElem?_eq_getElem h0, Option.getD_some, ← M.stepLevel_eq h0] at hy
    simp only [hi] at hup hdn ⊢
    cases hu : M.runsUp (j₀, posW)
    · rw [if_pos (by have := hdn hu; omega)] at hy
      simpa using hy
    · rw [if_neg (by have := hup hu; omega)] at hy
      simpa using hy
  -- the first moves: over the band
  obtain ⟨c₁, e₁⟩ := (F.exists_eq_smul_wayEnd (k := k) M hi hJ hcol (by omega : x' ≤ m' i) ha'
    hB hlv
    (h := h.colourAt (N + W) a' haN) (hβ := hβ)
    (base₁ := cableBase (Function.update m i (N + 2 + W)))
    (P := D) (hP := hDt) (G := G) (n := q + 1) (hst := hsL)
    (pos := fun x => junctionPosition ((((F.pushedMarking M hi hJ).path i)[
      ((F.pushedMarking M hi hJ).path i).length - 1 - x]?).getD (0, 0)).1)
    (fun c => by
      rcases c with _ | c
      · simp [cableBase]
      · by_cases hc : c = i
        · subst hc
          simp [cableBase, hmC, Nat.odd_add]
        · simp [cableBase, hmC, hc])
    hsC'
    (fun s σ' hσ' l z₀ hl hz => F.chainMultiplicity_straight _ hσ' rfl hl hz)
    hmid hγC hin
    (fun x hx => ⟨hG x (by omega), by
      obtain ⟨b, hb, e⟩ := hlast (((F.pushedMarking M hi hJ).path i).length - 1 - x) (by omega)
        (by omega)
      exact ⟨b, hb, by rw [e]⟩⟩)).2 hθL
    (hθC'.comp_eqToHom (show _ = D 0 by simp [hDdef, TangleMarking.deathTower]) (hDt 0))
    (he.iso_comp hΦ'.isWindowIso)
  -- the middle
  obtain ⟨c₂, e₂⟩ := F.exists_deathMiddle M hi hJ hcol (by omega : x' ≤ m' i) ha'
    (h.colourAt (N + W) a' haN) τ hm₂ rfl hχ (D := D) rfl hG (Nat.succ_pos q)
    (by omega) (by omega : n + r₁ = _) hθ₁ hθL
  -- the last moves: along the first chain
  have eD : (F.pushedMarking M hi hJ).colourTower τ m' = D (q + 1 + (n + r₁)) := by
    rw [hDdef, TangleMarking.deathTower, if_neg (by omega), if_pos hlen.le]
  obtain ⟨c₃, e₃⟩ := (F.exists_eq_smul_wayStart (k := k) M hi hJ hcol (by omega : x' ≤ m' i) hlv
    (h := h.colourAt (N + W) a' haN) (hβ := hβ)
    (P := fun x => D (q + 1 + (n + x))) (hP := fun x => hDt (q + 1 + (n + x)))
    (G := fun x => G (q + 1 + (n + x))) (n := r₁) (hst := hst)
    (pos := fun x => junctionPosition
      ((((F.pushedMarking M hi hJ).path i)[
        ((F.pushedMarking M hi hJ).path i).length - 1 - (q + 1 + (n + x))]?).getD (0, 0)).1)
    (fun _ => Iff.rfl) hsA
    (fun s σ' hσ' l z₀ hl hz => F.chainMultiplicity_straight _ hσ' rfl hl hz)
    hmid (by
      rw [(h.colourAt (N + W) a' haN).middle_passRows_one]
      subst hW
      convert (F.isStageBlock_topStage M hi hJ hsA).1 using 4
      rw [hJC, show mC i = N + cableBase m J from Function.update_self _ _ _])
    hin
    (fun x hx => ⟨hG _ (by omega), by
      have h0 : 0 < (M.path i).length := h0L
      have etake : ((F.pushedMarking M hi hJ).path i).take r₁ =
          path (M.path i)[0] (originalLane i side i) := by
        rw [hway, (take_laneReach (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
          (path := path) (z := z) (w := w) (i := i) M h0).1.2]
        simp [laneReach, lanePieceStart]
      refine ⟨((F.pushedMarking M hi hJ).path i)[
        ((F.pushedMarking M hi hJ).path i).length - 1 - (q + 1 + (n + x))]'(by omega), ?_, ?_⟩
      · rw [List.getElem?_eq_getElem h0, Option.getD_some, ← etake]
        exact List.mem_take_iff_getElem.2 ⟨_, by omega, rfl⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩)).2
    (θA := θA ≫ eqToHom (towerArrow_congr eD _ (hDt _)))
    (by
      convert hθA.comp_eqToHom eD (hDt _) using 1
      rw [(h.colourAt (N + W) a' haN).middle_passRows_one, hJC,
        show mC i = N + W from Function.update_self _ _ _])
    hθ₁ hdd
  -- assembly
  obtain ⟨cR, hcR⟩ := hRe
  obtain ⟨cσ, hcσ⟩ := hσΦ
  have e0D : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i (N + 2)) = D 0 := by
    simp [hDdef, TangleMarking.deathTower]
  have eLD : D ((F.pushedMarking M hi hJ).path i).length =
      (F.pushedMarking M hi hJ).colourTower τ m' := by
    rw [hlen]
    exact eD.symm
  have hcomp : ∀ K, seqComp (X := fun p => towerObj k u.length (D p) (hDt p)) G K =
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G K := fun K => by
    induction K with
    | zero => rfl
    | succ K ih => exact congrArg (· ≫ G K) ih
  have hfA : f = eqToHom (towerArrow_congr e0D _ (hDt 0)) ≫
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G
        ((F.pushedMarking M hi hJ).path i).length ≫
      eqToHom (towerArrow_congr eLD (hDt _) _) := by
    rw [hfeq]
    exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (hcomp _) rfl)
  subst hfA
  have key : θC ≫ (eqToHom (towerArrow_congr e0D _ (hDt 0)) ≫
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G
      ((F.pushedMarking M hi hJ).path i).length ≫ eqToHom (towerArrow_congr eLD (hDt _) _)) =
      (c₁ * (c₂ : k) * c₃) • ((Φ' ≫ e) ≫ inv χ ≫ dd ≫ θA) := by
    have split : ∀ (L K : ℕ) (eK : L = K),
        seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G L =
          seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G K ≫
            eqToHom (by rw [eK]) := by
      rintro L K rfl
      simp
    rw [split _ (q + 1 + (n + r₁)) hlen,
      seqComp_add (X := fun p => towerArrow k u.length (D p) (hDt p)) G (q + 1),
      seqComp_add (X := fun p => towerArrow k u.length (D (q + 1 + p)) (hDt (q + 1 + p)))
        (fun p => G (q + 1 + p)) n]
    simp only [Category.assoc] at e₁ e₂ e₃ ⊢
    rw [reassoc_of% e₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [reassoc_of% e₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% e₃]
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_assoc]
  have hθCi : IsIso θC := by
    have : IsIso (θC ≫ θ') := by rw [eΦ']; infer_instance
    exact IsIso.of_isIso_comp_right θC θ'
  have hfe : θC ≫ ((eqToHom (towerArrow_congr e0D _ (hDt 0)) ≫
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G
      ((F.pushedMarking M hi hJ).path i).length ≫ eqToHom (towerArrow_congr eLD (hDt _) _)) ≫ θ) =
      θC ≫ ((c₁ * (c₂ : k) * c₃ * ((cR : k) * (cσ : k))⁻¹) • (θ' ≫ R)) := by
    rw [← Category.assoc, key, Linear.smul_comp, Linear.comp_smul, ← Category.assoc θC θ',
      eΦ', hcR, hcσ]
    simp only [Linear.comp_smul, smul_smul, Category.assoc, eΦ]
    congr 1
    field_simp
  rw [cancel_epi] at hfe
  refine eqUpToUnit_of_eq_smul hfe (Or.inr ?_)
  obtain ⟨sec, hsec⟩ := (F.pushedMarking M hi hJ).exists_section_of_isDeathMovie
    (by omega : x' ≤ m' i) ⟨by simp [hm'], fun l hl => by simp [hm', hl]⟩ hf'
  exact ⟨inv θ ≫ sec, by simp [reassoc_of% hsec]⟩

end BandFrame

end FoamCat

end
