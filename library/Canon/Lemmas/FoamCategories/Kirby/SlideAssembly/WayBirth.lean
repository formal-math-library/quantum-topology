/-
An annulus born in a band sum, against a ring born at the level of all caps of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteGen
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransportDeath
import Canon.Lemmas.FoamCategories.Kirby.Windows.Movie

/-!
# Annuli born at the top of a band

Read through the refinements of the states of its way, the movie of an annulus of the component
slid over in the band sum is a free map in the window of the first segment, a chain of slides and
steps across the cut, and a free map at the cut, up to a scalar.  So is a ring born at the level of
all caps, the shifts at the cut shared out as the states of the way ask.  As an annulus born has a
retraction, the scalar is a unit: the top cuts carry births of annuli to rings.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_reshiftedBirth`: **rings born at other shifts**.
* `FoamCat.BandFrame.exists_eq_smul_wayBirth`: **the movie of the birth**.
* `FoamCat.TangleMarking.IsBandSite.exists_levelBirth`: a cup as a chain at other shifts.
* `FoamCat.BandFrame.eqUpToUnit_annulusBirth`: **an annulus born is a cup at the top level**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool}

/-- The refinement of a pushed state is an isomorphism. -/
theorem IsPushedState.isIso_of_isRefinement {D : TangleStrand r → List (TangleStrand r)}
    {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
    {base base' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a : ℕ} {qf : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ}
    {ν : ℕ × ℕ → ℕ} {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hd : blockShift [γ] h.middle = 0) {S S' : List TowerStage}
    {hS : towerAfter u.length S = v.length} {hS' : towerAfter u.length S' = v.length}
    {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ) :
    IsIso θ := by
  obtain ⟨eS, eT⟩ := h.levelTower_eq_items hγ hd
  obtain ⟨fS, fT⟩ := hθ.shape
  simp only [List.nil_append] at fS fT
  have e₁ := eS.trans fS.symm
  have e₂ := eT.trans fT.symm
  obtain ⟨θ₀, hθ₀⟩ := h.exists_isRefinement (k := k) hγ hd (e₁ ▸ hS) (e₂ ▸ hS')
  obtain ⟨θ₁, hi₁, hθ₁⟩ := hθ₀.exists_of_eq (hS' := hS) (hT' := hS') e₁ e₂
  exact hθ.unique hθ₁ ▸ hi₁

/-- A composite with a retraction that is a multiple through isomorphisms is a unit multiple. -/
theorem eqUpToUnit_of_transported {C : Type*} [Category C] [Preadditive C] [Linear k C]
    {A A' D P₀ P Q Q₀ : C} {θA : A ⟶ P₀} {θC : A' ⟶ Q₀} {θ' : Q₀ ⟶ D} {Φ : A' ⟶ D} [IsIso θA]
    [IsIso θC] [IsIso Φ] (eΦ : θC ≫ θ' = Φ) (a : P₀ = P) (b : Q₀ = Q) (b' : Q = Q₀) {F : P ⟶ Q}
    {g : Q₀ ⟶ P₀} (hg : (eqToHom a ≫ F ≫ eqToHom b') ≫ g = 𝟙 P₀) {Y : A ⟶ A'} {c : k}
    (e : (θA ≫ eqToHom a) ≫ F = c • (Y ≫ θC ≫ eqToHom b)) :
    EqUpToUnit k (θA ≫ (eqToHom a ≫ F ≫ eqToHom b') ≫ θ') (Y ≫ Φ) := by
  subst a b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg e ⊢
  refine eqUpToUnit_of_eq_smul (s := c) ?_ (Or.inl ⟨inv Φ ≫ θC ≫ g ≫ inv θA, ?_⟩)
  · rw [← Category.assoc, e, Linear.smul_comp, Category.assoc, eΦ]
  · rw [← IsIso.inv_hom_id_assoc θC θ', eΦ]
    simp [reassoc_of% hg]

namespace TangleMarking.IsBandSite

variable {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}
  (h : M.IsBandSite m i a P₀) {q q' s s' t t' : ℕ → ℤ} {g g₁ : ℤ} {β : List PlanarPiece}
  {hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
    (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β}

include h in
/-- **A ring born, at any shifts of the straddled states**: a change of the shifts at the cut, a
birth in the window of the first segment, a chain, and a map at the cut. -/
theorem exists_reshiftedBirth {hn : M.IsSiteWord m i P₀ β} {W : List PlanarPiece}
    {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}
    (hc : IsCapsCups h.siteWidth (M.ringWord m i a P₀ β))
    (lβ : HasLoops k (M.siteStrands m i) (β.map (PlanarPiece.move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i) ((M.startWord m i a P₀ (M.ringWord m i a P₀ β)).map
      (PlanarPiece.move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ (M.ringWord m i a P₀ β)).map
        (PlanarPiece.move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false}
    (hs : ∀ l < (M.point i).1, s l = q l) (hs' : ∀ l, (M.point i).1 < l → s' l = q' l)
    (ht : ∀ l < (M.point i).1, t l = q l) (ht' : ∀ l, (M.point i).1 < l → t' l = q' l)
    (hu : t (M.point i).1 = s (M.point i).1 + if M.runsUp (M.point i) then 0 else 1)
    (hu' : t' (M.point i).1 = s' (M.point i).1 + if M.runsUp (M.point i) then 1 else 0)
    (hd : s (M.point i).1 + g₁ + s' (M.point i).1 =
      q (M.point i).1 + g + q' (M.point i).1 - 1)
    {f : h.siteArrow k q q' g hn ⟶ h.update.siteArrow k q q' g hW}
    (hf : h.IsRingBirth hn (h.planar_ringWord hβ) hW f) :
    let j := (M.point i).1
    ∃ (σ : h.siteArrow k q q' g hn ⟶ h.siteArrow k t t' g₁ hn)
      (b : h.siteArrow k t t' g₁ hn ⟶ h.straddledArrow k hst s s' g₁ hβ)
      (χ : h.straddledArrow k hst s s' g₁ hβ ⟶ h.straddledArrow k hsL s s' g₁ hβ)
      (e : h.straddledArrow k hsL s s' g₁ hβ ⟶ h.update.siteArrow k q q' g hW),
      IsWindowIso (2 * j) 3 3 σ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 b ∧
      h.IsStraddledChain k hβ (M.path i).length χ ∧ IsFreeLift (2 * j) 3 e ∧
      EqUpToUnit k f (σ ≫ b ≫ χ ≫ e) := by
  dsimp only
  obtain ⟨σ, b, χ, e, hσ, hb, hχ, he, hf'⟩ :=
    h.exists_straddledBirth (hβ := hβ) (hst := hst) (hsL := hsL) hc lβ lβ' lW lW' hf
  obtain ⟨κ₀, hκ₀⟩ := h.exists_straddleIso (k := k) h.passStart s s' g₁ hβ
  obtain ⟨-, χ', -, -, hχ', -, -⟩ := h.exists_straddledChain (hβ := hβ) hc (hst := hst)
    (hst' := hsL) hκ₀ le_rfl (h.isWayChain_wayFamily k s s' g₁ _ (h.planar_ringWord hβ))
  -- the birth at the new shifts
  obtain ⟨pre, post, hl, e₁, e₂⟩ := middleTower_reshift (base := cableBase m)
    (μ := M.reachedMultiplicity m i 1) (P := M.straddleLower m i a 1 false)
    (P' := M.straddleUpper m i a 1 false)
    (0, g - 1, (M.passRows m i a P₀ 1 false).middle β)
    (0, g₁, (M.passRows m i a P₀ 1 false).middle β) h.lt.le hs hs'
  obtain ⟨pre', post', hl', e₁', e₂'⟩ := middleTower_reshift (base := cableBase m)
    (μ := segmentBase T.layers m)
    (P := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (P' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (q := startShift (!M.runsUp (M.point i)) (M.point i).1 1 q)
    (q' := startShift (M.runsUp (M.point i)) (M.point i).1 1 q') (s := t) (s' := t')
    (0, g - 1, β.map (PlanarPiece.move (M.siteOffset m i P₀)))
    (0, g₁, β.map (PlanarPiece.move (M.siteOffset m i P₀))) h.lt.le
    (fun l hl => by cases M.runsUp (M.point i) <;>
      simp [startShift, Function.update_of_ne hl.ne, ht l hl])
    (fun l hl => by cases M.runsUp (M.point i) <;>
      simp [startShift, Function.update_of_ne hl.ne', ht' l hl])
  have eα : t (M.point i).1 - startShift (!M.runsUp (M.point i)) (M.point i).1 1 q (M.point i).1 =
      s (M.point i).1 - q (M.point i).1 := by
    cases hup : M.runsUp (M.point i) <;> simp [startShift, hu, hup]
  have eγ : t' (M.point i).1 - startShift (M.runsUp (M.point i)) (M.point i).1 1 q' (M.point i).1 =
      s' (M.point i).1 - q' (M.point i).1 := by
    cases hup : M.runsUp (M.point i) <;> simp [startShift, hu', hup]
  obtain ⟨S', S, b', hS', hS, hb', eb⟩ := hb.exists_reshift
    (α := s (M.point i).1 - q (M.point i).1)
    (β := g₁ - (g - 1)) (γ := s' (M.point i).1 - q' (M.point i).1)
    (hR := h.towerAfter_siteTower t t' g₁ hn)
    (hR' := h.towerAfter_straddledTower hst hβ s s' g₁)
    (by omega) e₁' e₁ hl' hl
    (e₂'.trans (by rw [eα, eγ]; simp [TowerStage.addShift]))
    (e₂.trans (by simp [TowerStage.addShift]))
    (by split <;> omega)
  have := hS.isIso
  have := hS'.isIso
  obtain ⟨S₁, hS₁, eχ⟩ := IsStraddledChain.exists_reshift h hs hs' (g := g - 1) (g' := g₁)
    (by omega) hS hχ hχ'
  have := hS₁.isIso
  refine ⟨σ ≫ S', b', χ', inv S₁ ≫ e, hσ.comp hS', hb', hχ', he.iso_comp hS₁.inv, ?_⟩
  have key : EqUpToUnit k (σ ≫ b ≫ χ ≫ e) (σ ≫ b ≫ S ≫ χ' ≫ inv S₁ ≫ e) := by
    simpa using ((eχ.comp_right (inv S₁ ≫ e)).comp_left (σ ≫ b))
  refine hf'.trans (key.trans (.of_eq ?_))
  simp [reassoc_of% eb]

omit h in
/-- The word of a ring at the level of all caps is caps followed by cups. -/
theorem isCapsCups_levelRing {W x y : ℕ} (h : M.IsBandSite m i a P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some W)
    (ha : M.ringPlace i P₀ W x y ≤ x + y + W) :
    IsCapsCups (h.colourAt (x + y + W) _ ha).siteWidth
      (M.ringWord (Function.update m i (x + y + W)) i (M.ringPlace i P₀ W x y) P₀
        (M.levelBand i P₀ (x + y + W) W W)) := by
  obtain ⟨hp, he⟩ := h.ringPlace_spec hw (j := W) (a := x) (b := y)
  obtain ⟨-, hwid⟩ := h.bundles_colour hw (x + y + W)
  obtain ⟨n, hn, -, -, hn'⟩ := (h.colourAt (x + y + W) _ ha).exists_siteWidth
  rw [hn, hn', hwid]
  simp only [ringWord, levelBand, le_refl, and_true, show W ≤ x + y + W by omega, if_true]
  cases hu : M.runsUp (M.point i) <;> simp only [hu, if_true, if_false, Bool.false_eq_true,
    Function.update_self, Nat.add_zero] at he ⊢
  · exact (isCapsCups_cap_bandWord (by simp only [bandStart]; split_ifs <;> omega)
      (by split_ifs at he <;> omega)).2
  · exact isCapsCups_bandWord_cup (by simp only [bandStart]; split_ifs <;> omega)
      (by split_ifs at he <;> omega)

omit h in
/-- **A cup at the level of all caps as a chain**, at any shifts of its states that agree with
those of the level off it and sum up to one less. -/
theorem exists_levelBirth {a₀ W : ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some W)
    {x N a' : ℕ} (hx : x ≤ N) (ha' : a' = bif M.isMirrored i P₀ then x else W + x)
    (ha : a' ≤ N + W) {β : List PlanarPiece} (eβ : β = M.levelBand i P₀ (N + W) W W)
    (hβ : IsPlanarWord (M.siteOffset (Function.update m i (N + W)) i (P₀ + 2) -
        M.siteOffset (Function.update m i (N + W)) i P₀)
      (M.siteOffset (Function.update m i (N + W)) i (P₀ + 2) -
        M.siteOffset (Function.update m i (N + W)) i P₀) β)
    {p p' : ℕ → ℤ} {g₀ c : ℤ}
    {R : h.bandLevel hw k p p' g₀ W c N ⟶ h.bandLevel hw k p p' g₀ W c (N + 2)}
    (hR : h.IsLevelCup hw k p p' g₀ W a' R)
    (hs : ∀ l < (M.point i).1, s l = p l) (hs' : ∀ l, (M.point i).1 < l → s' l = p' l)
    (ht : ∀ l < (M.point i).1, t l = p l) (ht' : ∀ l, (M.point i).1 < l → t' l = p' l)
    (hu : t (M.point i).1 = s (M.point i).1 + if M.runsUp (M.point i) then 0 else 1)
    (hu' : t' (M.point i).1 = s' (M.point i).1 + if M.runsUp (M.point i) then 1 else 0)
    (hd : s (M.point i).1 + s' (M.point i).1 =
      p (M.point i).1 + (g₀ - c) + p' (M.point i).1 - 1)
    {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false} :
    let j := (M.point i).1
    let h' := h.colourAt (N + W) a' ha
    ∃ (σ : h.bandLevel hw k p p' g₀ W c N ⟶ h.bandArrow hw k t t' (N + W) W 0)
      (b : h.bandArrow hw k t t' (N + W) W 0 ⟶ h'.straddledArrow k hst s s' 0 hβ)
      (χ : h'.straddledArrow k hst s s' 0 hβ ⟶ h'.straddledArrow k hsL s s' 0 hβ)
      (e : h'.straddledArrow k hsL s s' 0 hβ ⟶ h.bandLevel hw k p p' g₀ W c (N + 2)),
      IsWindowIso (2 * j) 3 3 σ ∧
      IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 b ∧
      h'.IsStraddledChain k hβ (M.path i).length χ ∧ IsFreeLift (2 * j) 3 e ∧
      EqUpToUnit k R (σ ≫ b ≫ χ ≫ e) := by
  intro j h'
  subst eβ
  obtain ⟨_, _, hβ', hW, e₁, f₀, hr, rfl⟩ := hR
  obtain ⟨y, z, hyz, hplace⟩ : ∃ y z, y + z = N ∧ a' = M.ringPlace i P₀ W y z := by
    refine ⟨bif M.isMirrored i P₀ then N - x else x,
      bif M.isMirrored i P₀ then x else N - x, ?_, ?_⟩ <;>
      cases hm : M.isMirrored i P₀ <;> simp [ha', ringPlace, hm] <;> omega
  subst hyz hplace
  obtain ⟨-, E, D', Dw, hE, hE', hDw, hD', -⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := y) (b := z) le_rfl
  rw [show y + z + W + 2 = y + z + 2 + W by omega] at hDw
  obtain ⟨σ, b, χ, e, hσ, hb, hχ, he, hf⟩ := h'.exists_reshiftedBirth (hβ := hβ) (g₁ := (0 : ℤ))
    (hst := hst) (hsL := hsL) (h.isCapsCups_levelRing hw ha) ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDw⟩
    ⟨_, _, hD'⟩ hs hs' ht ht' hu hu' (by simpa using hd) hr
  refine ⟨σ, b, χ, e ≫ eqToHom e₁, hσ, hb, hχ, ?_, by simpa using hf.comp_right (eqToHom e₁)⟩
  refine he.comp_eqToHom ?_ _
  rw [Function.update_self, Function.update_idem,
    show y + z + W + 2 = y + z + 2 + W by omega]

end TangleMarking.IsBandSite

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi

omit hi in
/-- **The beginning of the way**: its first chain, not empty and before the last one. -/
theorem laneReach_first :
    let r₁ := laneReach M i J side flip j₀ d path 1 false
    0 < r₁ ∧ r₁ ≤ laneReach M i J side flip j₀ d path (M.path i).length false ∧
      ∀ p < r₁, (((pushedWay M i J side flip j₀ d path z w i)[p]?).getD (0, 0)) ∈
        path (((M.path i)[0]?).getD (0, 0)) (originalLane i side i) := by
  intro r₁
  have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  obtain ⟨⟨-, e₁⟩, -, -⟩ := take_laneReach (J := J) (side := side) (flip := flip) (j₀ := j₀)
    (d := d) (path := path) (z := z) (w := w) (i := i) M h0
  have hmon := laneReach_one_le (J := J) (side := side) (flip := flip) (j₀ := j₀) (d := d)
    (path := path) (i := i) M (y := (M.path i).length) h0 le_rfl
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment i h0
  obtain ⟨hlt, hlane⟩ := pushOff_original (c := J) (side := side) (flip := flip) hc
  have hchain : path ((M.path i)[0]) (originalLane i side i) ≠ [] := by
    rw [show originalLane i side i = bif side then 1 else 0 by simp [originalLane]]
    exact (F.lanes.joins _ σ hσ _ _ hlt hlane).ne_nil
  have hr : r₁ = (path ((M.path i)[0]) (originalLane i side i)).length := by
    simp [r₁, laneReach, lanePieceStart, List.getElem?_eq_getElem h0]
  have := List.length_pos_of_ne_nil hchain
  refine ⟨by omega, hmon, fun p hp => ?_⟩
  rw [show laneReach M i J side flip j₀ d path 0 true = 0 by simp [laneReach, lanePieceStart],
    List.take_zero, List.nil_append, Nat.zero_add] at e₁
  have e := congrArg (·[p]?) e₁
  simp only [List.getElem?_take, r₁] at hp e ⊢
  simp only [hp, if_true] at e
  simp only [List.getElem?_eq_getElem h0, Option.getD_some]
  rw [e, List.getElem?_eq_getElem (show p < _ by simp only [r₁] at hr; omega), Option.getD_some]
  exact List.getElem_mem _

include hJ

section Movie

variable {m m' m₂ : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  {a a' a₁ a₂ : ℕ} (ha : a ≤ m' i) (ha' : a' = (bif side then cableBase m' J else 0) + a)
  {qf qg : ℕ → ℤ}
  (hB : qg (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
  (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i J side flip) T.layers j₀ +
    (if (((M.path i)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) → qg y = qf y)
  (hinside : ∀ l L, T.layers[l]? = some L → ∀ x, 0 < x →
    x < (laneBlock (pushOffStrands i J side flip) L).length →
    qg (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + x) = 0)
  (hm₂ : m₂ = Function.update m' i (m' i + 2))
  {h : M.IsBandSite m i a' (min posZ posW)}
  {β : List PlanarPiece}
  (hβe : β = M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))
  {hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    β}
  {midA midC : List (TangleLayer r)}
  {baseA baseA' baseC baseC' : Option (Fin r) → ℕ} {fA fC : ℕ × ℕ → ℕ → ℕ}
  {νA νC : ℕ × ℕ → ℕ} {MlA MuA MlC MuC : List (List ℕ)} {γ' : TowerStage}
  (hparA : ∀ c, Odd (baseA c) ↔ Odd (cableBase m c))
  (hparC : ∀ c, Odd (baseC c) ↔ Odd (cableBase m c))

include hcol ha ha' hB hqg hinside hm₂ hparA hparC hβe

/-- **The movie of a birth at the top**: read through the refinements of the two straight states
it is a free map in the first window, a chain, and a free map at the cut, up to a scalar. -/
theorem exists_eq_smul_wayBirth {hst : IsPassState (M.path i).length 1 false}
    {hsL : IsPassState (M.path i).length (M.path i).length false}
    (hA : IsPushedState (pushOffStrands i J side flip) T T' midA j₀ baseA baseA'
      (grownMultiplicity T'.layers m' []) a₁ qf fA νA
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) MlA MuA)
    (hC : IsPushedState (pushOffStrands i J side flip) T T' midC j₀ baseC baseC'
      (grownMultiplicity T'.layers m₂ []) a₂ qf fC νC
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) MlC MuC)
    (hfA : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i J side flip σ.strand).length →
      (pushOffStrands i J side flip σ.strand)[laneIndex
        (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀ →
      fA s l = cableBase m' z₀.1)
    (hfC : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i J side flip σ.strand).length →
      (pushOffStrands i J side flip σ.strand)[laneIndex
        (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀ →
      fC s l = cableBase m₂ z₀.1)
    (hmidA : midA.length = 2) (hmidC : midC.length = 2)
    (hγA : IsStageBlock (sideTops (hA.lowerBundles j₀)).sum (sideBottoms (hA.upperBundles j₀)).sum
      [((0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
        β) : TowerStage)]
      hA.middle)
    (hγC : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ'] hC.middle ∧ blockShift [γ'] hC.middle = 0)
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    (hstates : ∀ p, 0 < p → p < (pushedWay M i J side flip j₀ d path z w i).length →
      P p = levelTower u T'.layers (cableBase m')
        (grownMultiplicity T'.layers m' ((pushedWay M i J side flip j₀ d path z w i).take p)) a qg)
    (hG : ∀ p < (pushedWay M i J side flip j₀ d path z w i).length,
      IsStageMove (2 * (((pushedWay M i J side flip j₀ d path z w i)[p]?).getD (0, 0)).1) _ _
        (hP p) (hP (p + 1)) (G p))
    {S S' : List TowerStage} {hS : towerAfter u.length S = v.length}
    {hS' : towerAfter u.length S' = v.length}
    {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θC : towerArrow k u.length S' hS' ⟶ towerArrow k u.length
      (P (pushedWay M i J side flip j₀ d path z w i).length)
      (hP (pushedWay M i J side flip j₀ d path z w i).length)}
    (hθA : IsRefinement u.length (stateStage T.layers baseA hA.lowerBundles
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
      (hA.items (0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
          β)) θA)
    (hθC : IsRefinement u.length (stateStage T.layers baseC hC.lowerBundles
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
      (hC.items γ') θC)
    {b : towerArrow k u.length S hS ⟶ h.straddledArrow k hst
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ}
    {χ : h.straddledArrow k hst
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      h.straddledArrow k hsL
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ}
    {e : h.straddledArrow k hsL
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      towerArrow k u.length S' hS'}
    (hb : IsFreeLift (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
      else 2 * M.stepLevel i 0 + 2) 3 b)
    (hχ : h.IsStraddledChain k hβ (M.path i).length χ)
    (he : IsFreeLift (2 * (M.point i).1) 3 e) :
    ∃ c : k, θA ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G
        (pushedWay M i J side flip j₀ d path z w i).length = c • (((b ≫ χ) ≫ e) ≫ θC) := by
  subst hm₂ hβe
  obtain ⟨h₀, h₁₂, hfst⟩ := F.laneReach_first M
  obtain ⟨h₂, hlst⟩ := F.laneReach_last M hi
  generalize hW : pushedWay M i J side flip j₀ d path z w i = L at *
  generalize hN : L.length = N at *
  set r₁ := laneReach M i J side flip j₀ d path 1 false with hr₁
  set r₂ := laneReach M i J side flip j₀ d path (M.path i).length false with hr₂
  have hL₁ : 1 ≤ (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le h₁₂
  obtain ⟨n₂, hn₂⟩ := Nat.exists_eq_add_of_le h₂.le
  obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isWayCut (k := k) M hi hcol le_rfl hst ha hinside hB ha' h hβ
    (hS := hP r₁) (by rw [hstates r₁ h₀ (by omega), ← hW])
  obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isWayCut (k := k) M hi hcol hL₁ hsL ha hinside hB ha' h hβ
    (hS := hP (r₁ + n₁)) (by rw [hstates (r₁ + n₁) (by omega) (by omega), ← hW, ← hn₁])
  obtain ⟨c₁, e₁⟩ := (F.exists_eq_smul_wayStart M hi hJ hcol ha hqg hparA (hst := hst) hA hfA hmidA
    hγA hinside (pos := fun p => 2 * ((L[p]?).getD (0, 0)).1) (n := r₁)
    fun p hp => ⟨hG p (by omega), _, hfst p hp, rfl⟩).1 hθA hθ₁ hb
  obtain ⟨c₂, e₂⟩ := F.exists_eq_smul_way M hi hcol ha ha' hB hχ
    (P := fun p => P (r₁ + p)) (hP := fun p => hP (r₁ + p)) (G := fun p => G (r₁ + p)) (n := n₁)
    hn₁.symm (fun p hp => by rw [hW]; exact hstates _ (by omega) (by omega))
    (fun p hp => by rw [hW]; exact hG _ (by omega)) hθ₁ hθ₂
  obtain ⟨d₁, e₁₂⟩ := exists_eq_smul_seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p))
    G e₁ e₂
  obtain rfl : N = r₁ + n₁ + n₂ := by omega
  obtain ⟨c₃, e₃⟩ := (F.exists_eq_smul_wayEnd M hi hJ hcol ha ha' hB hqg hparC (hst := hsL) hC hfC
    hmidC hγC hinside (P := fun p => P (r₁ + n₁ + p)) (hP := fun p => hP (r₁ + n₁ + p))
    (G := fun p => G (r₁ + n₁ + p)) (pos := fun p => 2 * ((L[r₁ + n₁ + p]?).getD (0, 0)).1)
    (n := n₂) fun p hp => ⟨hG _ (by omega), by
      obtain ⟨l, hl, e'⟩ := hlst (r₁ + n₁ + p) (by omega) (by omega)
      exact ⟨l, hl, by rw [e']⟩⟩).1 hθ₂ hθC he
  exact exists_eq_smul_seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G e₁₂ e₃

end Movie

/-- **An annulus born is a cup at the top level**, up to a unit, through the top cuts at its two
tuples. -/
theorem eqUpToUnit_annulusBirth [CharZero k] {m : Fin r → ℕ} {a₀ W N x' : ℕ}
    (h : M.IsBandSite m i a₀ (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
    (hx : x' ≤ N) {τ : Fin r → ℤ} {p p' : ℕ → ℤ} {g₀ t : ℤ}
    (hcut : M.IsCutShift i τ p p' (g₀ - t))
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i N) ⟶
      h.bandLevel hw k p p' g₀ W t N}
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i (N + 2)) ⟶
      h.bandLevel hw k p p' g₀ W t (N + 2)}
    (hθ : F.IsTopCut M hi hJ h hw τ N θ) (hθ' : F.IsTopCut M hi hJ h hw τ (N + 2) θ')
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i N) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i (N + 2))}
    (hf : IsBirthMovie (F.pushedMarking M hi hJ) τ τ (Function.update m i N)
      (Function.update m i (N + 2)) i x' ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f)
    {R : h.bandLevel hw k p p' g₀ W t N ⟶ h.bandLevel hw k p p' g₀ W t (N + 2)}
    (hR : h.IsLevelCup hw k p p' g₀ W
      (bif M.isMirrored i (min posZ posW) then x' else W + x') R) :
    EqUpToUnit k (f ≫ θ') (θ ≫ R) := by
  have hW := F.width_eq M hi hw
  have hJm : cableBase (Function.update m i N) J = W := by
    rcases hJ₀ : J with _ | c
    · simp [← hW, hJ₀, cableBase]
    · simp [← hW, hJ₀, cableBase, show c ≠ i from fun e => F.slid_ne (by rw [hJ₀, e])]
  have hJC : cableBase (Function.update m i (N + W)) J = W := by
    rcases hJ₀ : J with _ | c
    · simp [← hW, hJ₀, cableBase]
    · simp [← hW, hJ₀, cableBase, show c ≠ i from fun e => F.slid_ne (by rw [hJ₀, e])]
  have hcol : ∀ y : TangleStrand r, cableBase (Function.update m i (N + W)) y.1 =
      cabledWidth (cableBase (Function.update m i N)) (pushOffStrands i J side flip y) := by
    rw [← hW]
    exact F.cabledWidth_update m N
  obtain ⟨a', ha'⟩ : ∃ a', a' = (bif side then cableBase (Function.update m i N) J else 0) + x' :=
    ⟨_, rfl⟩
  have hplace : a' = bif M.isMirrored i (min posZ posW) then x' else W + x' := by
    rw [ha', F.isMirrored_eq M hi, hJm]
    cases side <;> simp
  have haN : a' ≤ N + W := by rw [ha', hJm]; cases side <;> simp <;> omega
  rw [← hplace] at hR
  obtain ⟨g, hg⟩ := (F.pushedMarking M hi hJ).exists_retraction_of_isBirthMovie (i := i)
    (a := x') (by simpa using hx) ⟨by simp, fun c hc => by simp [Function.update_of_ne hc]⟩ hf
  -- the shifts of the states
  have hj : (M.point i).1 = j₀ := by rw [hi]
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hD := isDoubling_pushOffStrands i J side flip
  obtain ⟨qg, hqg₀⟩ : ∃ qg, qg = (F.pushedMarking M hi hJ).levelShift fun c =>
      -τ c + if c = i then -1 else 0 := ⟨_, rfl⟩
  obtain ⟨hin, hB⟩ := F.levelShift_inside M hi hJ fun c => -τ c + if c = i then -1 else 0
  rw [← hqg₀] at hin hB
  have hmark := F.mark_level M hi hJ (by rw [hi])
  have hside : (if (((M.path i)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) =
      if M.runsUp (M.point i) then 2 else 0 := by
    obtain ⟨-, -, -, -, hup, hdn⟩ := M.mark_side i
    have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
    rw [List.getElem?_eq_getElem h0, Option.getD_some, ← M.stepLevel_eq h0]
    cases hu : M.runsUp (M.point i)
    · simp [show M.stepLevel i 0 < j₀ by have := hdn hu; omega]
    · simp [show ¬ M.stepLevel i 0 < j₀ by have := hup hu; omega]
  have hqe : ∀ y, qg y = (F.pushedMarking M hi hJ).levelShift (fun c => -τ c) y +
      if ((F.pushedMarking M hi hJ).point i).1 = y then -1 else 0 := fun y => by
    rw [hqg₀, (F.pushedMarking M hi hJ).levelShift_add_at]
  -- the cup through the straddled states
  obtain ⟨β, eβ⟩ : ∃ β, β = M.levelBand i (min posZ posW) (N + W) W W := ⟨_, rfl⟩
  have hβ : IsPlanarWord
      (M.siteOffset (Function.update m i (N + W)) i (min posZ posW + 2) -
        M.siteOffset (Function.update m i (N + W)) i (min posZ posW))
      (M.siteOffset (Function.update m i (N + W)) i (min posZ posW + 2) -
        M.siteOffset (Function.update m i (N + W)) i (min posZ posW)) β := by
    rw [eβ, (h.bundles_colour hw (N + W)).2]
    simp only [TangleMarking.levelBand]
    rw [if_pos ⟨by omega, le_rfl⟩]
    refine isPlanarWord_bandWord ?_
    simp only [TangleMarking.bandStart]
    split_ifs <;> omega
  obtain ⟨hst, hsL⟩ : IsPassState (M.path i).length 1 false ∧
      IsPassState (M.path i).length (M.path i).length false := by
    have := M.one_lt_length_path i
    exact ⟨by simp [IsPassState]; omega, by simp [IsPassState]; omega⟩
  obtain ⟨σ, b, χ, e, hσ, hb, hχ, he, hRe⟩ := h.exists_levelBirth hw hx hplace haN eβ hβ hR
    (s := fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
    (s' := fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (t := fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
      (blockBottom (pushOffStrands i J side flip) T.layers l))
    (t' := fun l => (F.pushedMarking M hi hJ).levelShift (fun c => -τ c)
      (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
    (fun l hl => by
      rw [hcut.1 l hl, hqg₀, F.levelShift_pushedMarking_lower M hi hJ _ (hj ▸ hl),
        M.levelShift_add_at, if_neg (Nat.ne_of_gt hl), add_zero])
    (fun l hl => by
      rw [hcut.2.1 l hl, hqg₀, F.levelShift_pushedMarking_upper M hi hJ _ (hj ▸ hl),
        M.levelShift_add_at, if_neg (Nat.ne_of_lt hl), add_zero])
    (fun l hl => by
      rw [hcut.1 l hl, F.levelShift_pushedMarking_lower M hi hJ _ (hj ▸ hl)])
    (fun l hl => by
      rw [hcut.2.1 l hl, F.levelShift_pushedMarking_upper M hi hJ _ (hj ▸ hl)])
    (by simp only [hj, hqe, hmark]; cases M.runsUp (M.point i) <;> simp)
    (by simp only [hj, hqe, hmark]; cases M.runsUp (M.point i) <;> simp)
    (by
      rw [hj, hqg₀, F.levelShift_pushedMarking_cut M hi hJ, M.levelShift_add_at, if_pos hj,
        ← hj, ← hcut.2.2]
      ring)
    (hst := hst) (hsL := hsL)
  -- the identifications of the top cuts
  obtain ⟨mid, Ml, Mu, hA, θA, Φ, hmid, hθA, hΦ, eΦ⟩ := hθ
  obtain ⟨mid₂, Ml₂, Mu₂, hC, θC, Φ', hmid₂, hθC, hΦ', eΦ'⟩ := hθ'
  have := hΦ.isIso
  have := hΦ'.isIso
  have := hσ.isIso
  obtain ⟨hγA, hdA, hγC⟩ : IsStageBlock (sideTops (hA.lowerBundles j₀)).sum
      (sideBottoms (hA.upperBundles j₀)).sum
        [((0, 0, (M.levelBand i (min posZ posW) (N + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (N + W)) i (min posZ posW)))) : TowerStage)]
          hA.middle ∧
      blockShift [((0, 0, (M.levelBand i (min posZ posW) (N + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (N + W)) i (min posZ posW)))) : TowerStage)]
          hA.middle = 0 ∧
      IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
        [((0, 0, (M.levelBand i (min posZ posW) (N + 2 + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (N + 2 + W)) i (min posZ posW)))) : TowerStage)]
          hC.middle ∧
      blockShift [((0, 0, (M.levelBand i (min posZ posW) (N + 2 + W) W W).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (N + 2 + W)) i (min posZ posW)))) : TowerStage)]
          hC.middle = 0 := by
    subst hW
    exact ⟨(F.isStageBlock_topStage M hi hJ hA).1, (F.isStageBlock_topStage M hi hJ hA).2,
      F.isStageBlock_topStage M hi hJ hC⟩
  have iA : IsIso θA := hA.isIso_of_isRefinement hγA hdA hθA
  have iC : IsIso θC := hC.isIso_of_isRefinement hγC.1 hγC.2 hθC
  have hσΦ : EqUpToUnit k (CategoryTheory.inv σ) Φ := by
    obtain ⟨-, E, -, -, hE, -⟩ := h.exists_smoothings_levelRing (k := k) hw (j := W) (a := N)
      (b := 0) le_rfl
    simp only [Nat.add_zero] at hE
    exact (TangleMarking.IsBandSite.hasFreeWindow_share hΦ hE).eqUpToUnit hσ.inv hΦ.isWindowIso
  -- the movie of the annulus
  obtain ⟨-, -, -, h₀, hL, f', e₀, eL, ⟨hseq, -⟩, hfe⟩ := hf
  have hDt := (F.pushedMarking M hi hJ).towerAfter_birthTower τ τ (Function.update m i N)
    (Function.update m i (N + 2)) i x'
  obtain ⟨G, hG, rfl⟩ := IsMoveSequence.exists_seqComp hDt hseq
  have hway := F.path_pushedMarking M hi hJ i
  obtain ⟨h₁, h₁₂, -⟩ := F.laneReach_first M
  obtain ⟨h₂, -⟩ := F.laneReach_last M hi
  set P := (F.pushedMarking M hi hJ).birthTower τ τ (Function.update m i N)
    (Function.update m i (N + 2)) i x' with hP
  have eP₀ : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i N) = P 0 := by
    simp [hP, TangleMarking.birthTower]
  have eP : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i (N + 2)) =
      P ((F.pushedMarking M hi hJ).path i).length := by
    rw [hP, TangleMarking.birthTower, if_neg (by rw [hway]; omega), if_pos le_rfl]
  have ef : f = eqToHom (towerArrow_congr eP₀
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) h₀) ≫
      seqComp (X := fun q => towerArrow k u.length (P q) (hDt q)) G
        ((F.pushedMarking M hi hJ).path i).length ≫
      eqToHom (towerArrow_congr eP.symm hL
        ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)) :=
    hfe.trans (congrArg₂ (· ≫ ·) (eqToHom_towerObj eP₀ _ _)
      (congrArg₂ (· ≫ ·) (seqComp_towerObj G _) (eqToHom_towerObj eP.symm _ _)))
  subst ef
  obtain ⟨c, hmovie⟩ := F.exists_eq_smul_wayBirth M hi hJ hcol (by simpa using hx : x' ≤ _) ha' hB
    (qf := (F.pushedMarking M hi hJ).levelShift fun c => -τ c)
    (fun y hy => by
      rw [hside, ← hmark] at hy
      rw [hqe, if_neg (Ne.symm hy), add_zero])
    hin (m₂ := Function.update m i (N + 2)) (by simp) (h := h.colourAt (N + W) a' haN)
    (β := β) (by rw [eβ, hJC, Function.update_self]) (hβ := hβ)
    (fun _ => Iff.rfl)
    (fun c => by
      rcases c with _ | c
      · rfl
      · by_cases hc : c = i
        · subst hc
          simp [cableBase, Nat.odd_add', Nat.even_add]
        · simp [cableBase, hc])
    (hst := hst) (hsL := hsL) hA hC
    (fun s σ' hs l z₀ hl hz => F.chainMultiplicity_straight _ hs rfl hl hz)
    (fun s σ' hs l z₀ hl hz => F.chainMultiplicity_straight _ hs rfl hl hz)
    hmid hmid₂
    (by rw [(h.colourAt (N + W) a' haN).middle_passRows_one, eβ]; exact hγA) hγC
    (P := P) (G := G)
    (fun q hq₀ hq => by
      rw [hP, TangleMarking.birthTower, if_neg (by omega), if_neg (by rw [hway]; omega), hqg₀]
      exact (F.pushedMarking M hi hJ).turnbackTower_eq ..)
    hG (θA := θA ≫ eqToHom (towerArrow_congr eP₀ _ (hDt 0)))
    (θC := θC ≫ eqToHom (towerArrow_congr eP _ (hDt _)))
    (by
      rw [(h.colourAt (N + W) a' haN).middle_passRows_one, eβ]
      exact hθA.comp_eqToHom eP₀ _)
    (hθC.comp_eqToHom eP _) hb hχ (he.comp_iso hΦ'.isWindowIso.inv)
  suffices key : EqUpToUnit k (θA ≫ _) (θA ≫ _) by simpa using key.comp_left (inv θA)
  rw [reassoc_of% eΦ]
  have hmv := eqUpToUnit_of_transported eΦ'
    (towerArrow_congr eP₀ ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) h₀)
    (towerArrow_congr eP ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) hL)
    (towerArrow_congr eP.symm hL ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)) hg hmovie
  simp only [Category.assoc] at hmv
  refine hmv.trans (show EqUpToUnit k _ _ from ?_)
  simp only [IsIso.inv_hom_id, Category.comp_id]
  have h₂' : EqUpToUnit k (Φ ≫ σ) (𝟙 _) := by simpa using (hσΦ.comp_right σ).symm
  have h₃ := hRe.comp_left Φ
  have h₄ := h₂'.comp_right (b ≫ χ ≫ e)
  simp only [Category.assoc, Category.id_comp] at h₃ h₄ ⊢
  exact (h₃.trans h₄).symm

end BandFrame

end FoamCat

end
