/-
Two straight stages off the site are none.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteRuns
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Forgetting straight stages off the site

With the straight word the two stages put at the level are isomorphic to none, if their shifts add
up to zero, through isomorphisms that commute with the maps of windows away from the level.

## Main definitions

* `FoamCat.straightPairIso`: two straight stages as none.
* `FoamCat.IsOffSite.IsCollapse`: the isomorphisms forgetting them.

## Main results

* `FoamCat.IsOffSite.exists_collapse`: they exist.
* `FoamCat.IsOffSite.IsCollapse.exists_window`: their windows at the level.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **Two straight stages with the total shift zero are none.** -/
def straightPairIso (k : Type) [CommRing k] (n : ℕ) (g g' : ℤ) (e : g + g' = 0) :
    towerArrow k n [((0 : ℤ), g, ([] : List PlanarPiece)), (0, g', [])] rfl ≅
      towerArrow k n [] rfl :=
  (strandsAddIso n 0 g g' (t := 0) e.symm).symm ≪≫ eqToIso rfl

namespace IsOffSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {base base' base'' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν ν' ν'' : ℕ × ℕ → ℕ}
  {W W' W'' : ℕ × ℕ → List PlanarPiece} (k : Type) [Field k]
  (h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W)

/-- The configuration as an arrow. -/
abbrev stateArrow (q : ℕ → ℤ) : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (stateTower T.layers base ν (configPieces u T.layers base ν W) q)
    (h.config.towerAfter_stateTower T.isPath h.base_none q)

/-- The straight word is planar. -/
theorem planar_nil (n : ℕ) : IsPlanarWord n n ([] : List PlanarPiece) :=
  ⟨trivial, rfl, rfl⟩

variable {k}

/-- **`e` forgets the two straight stages** at the level. -/
def IsCollapse {above : Bool} {q : ℕ → ℤ} {g₀ : ℤ}
    (e : h.offArrow k above q (-g₀) g₀ (planar_nil (n₁ + n₂)) ⟶ h.stateArrow k q) : Prop :=
  ∃ n : ℕ, IsLift (bif above then 2 * j else 2 * j + 1)
    (straightPairIso k n (bif above then g₀ else -g₀) (bif above then -g₀ else g₀)
      (by cases above <;> simp)).hom e

/-- **They exist.** -/
theorem exists_collapse (above : Bool) (q : ℕ → ℤ) (g₀ : ℤ) :
    ∃ e : h.offArrow k above q (-g₀) g₀ (planar_nil (n₁ + n₂)) ⟶ h.stateArrow k q,
      IsIso e ∧ h.IsCollapse e := by
  obtain ⟨pre, post, hl, e₀, e₁, eS, e⟩ := h.exists_window (q := q) above T.isPath
  obtain ⟨s, bL, tL, -⟩ := (h.config j h.lt.le).spec
  have hs := (fits_sideWord (show IsSide (configPieces u T.layers base ν W j) from s)).2
  set St := stateStage T.layers base (configPieces u T.layers base ν W) q j
  obtain ⟨A, R, hlA, hA, hR, eA, eA'⟩ : ∃ A R : List TowerStage,
      A.length = (bif above then 2 * j else 2 * j + 1) ∧
      towerAfter u.length A = (offSiteMid u T.layers base ν j above).sum ∧
      towerAfter (offSiteMid u T.layers base ν j above).sum R = v.length ∧
      offSiteTower u T.layers base j P₀ ν W above q (-g₀) g₀ [] = A ++
        ([((0 : ℤ), bif above then g₀ else -g₀, ([] : List PlanarPiece)),
          (0, bif above then -g₀ else g₀, [])] ++ R) ∧
      stateTower T.layers base ν (configPieces u T.layers base ν W) q = A ++ ([] ++ R) := by
    cases above
    · refine ⟨pre ++ [St], post, by simp [hl], ?_, ?_, ?_, ?_⟩
      · rw [towerAfter_append, e₀]
        exact hs.trans (congrArg List.sum tL)
      · rw [← e₁]
        congr 1
        exact (congrArg List.sum tL).symm
      · simp [e]
      · simp [eS, St]
    · refine ⟨pre, St :: post, by simp [hl], ?_, ?_, ?_, ?_⟩
      · exact e₀.trans (congrArg List.sum bL)
      · rw [← e₁, towerAfter_stage_cons]
        congr 1
        rw [show (offSiteMid u T.layers base ν j true).sum = _ from (congrArg List.sum bL).symm]
        exact hs
      · simp [e, St]
      · simp [eS, St]
  obtain ⟨f, hf⟩ := exists_isLift (straightPairIso k (offSiteMid u T.layers base ν j above).sum
      (bif above then g₀ else -g₀) (bif above then -g₀ else g₀) (by cases above <;> simp)).hom
    (hS := h.towerAfter_offSiteTower above T.isPath (planar_nil (n₁ + n₂)) q (-g₀) g₀)
    (hS' := h.config.towerAfter_stateTower T.isPath h.base_none q) eA eA' hA hR
  exact ⟨f, hf.isIso, _, hlA.subst (motive := fun x => IsLift x _ f) hf⟩

variable {h} {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'}
  {h'' : IsOffSite u T.layers base'' j P₀ n₁ n₂ ν'' W''} {above above' above'' : Bool}
  {q q' q'' : ℕ → ℤ} {g₀ : ℤ}

/-- The width of a collapse is that of the level at the word. -/
theorem IsCollapse.exists_lift
    {e : h.offArrow k above q (-g₀) g₀ (planar_nil (n₁ + n₂)) ⟶ h.stateArrow k q}
    (he : h.IsCollapse e) :
    IsLift (bif above then 2 * j else 2 * j + 1)
      (straightPairIso k (offSiteMid u T.layers base ν j above).sum (bif above then g₀ else -g₀)
        (bif above then -g₀ else g₀) (by cases above <;> simp)).hom e := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨pre, post, hl, e₀, -, eS, -⟩ := h.exists_window (q := q) above T.isPath
  obtain ⟨A, R, hA, -, -, eA', hlA, -⟩ := id hn
  obtain ⟨s, bL, tL, -⟩ := (h.config j h.lt.le).spec
  suffices n = (offSiteMid u T.layers base ν j above).sum by subst this; exact hn
  rw [eS] at eA'
  cases above
  · obtain ⟨rfl, -⟩ := List.append_inj
      (show (pre ++ [_]) ++ post = A ++ R by simpa using eA') (by simp [hl, hlA])
    rw [← hA, towerAfter_append, e₀]
    exact ((fits_sideWord (show IsSide (configPieces u T.layers base ν W j) from s)).2).trans
      (congrArg List.sum tL)
  · obtain ⟨rfl, -⟩ := List.append_inj (show pre ++ _ = A ++ R by simpa using eA')
      (by simp [hl, hlA])
    exact hA.symm.trans (e₀.trans (congrArg List.sum bL))

/-- The window of a collapse at the level. -/
theorem IsCollapse.exists_window {pre post : List TowerStage} {m c : ℕ}
    {e : h.offArrow k above q (-g₀) g₀ (planar_nil (n₁ + n₂)) ⟶ h.stateArrow k q}
    (he : h.IsCollapse e) (hl : pre.length = 2 * j) (hpre : towerAfter u.length pre = m)
    (hw : towerAfter m (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (q j) (-g₀) g₀ []) = c)
    (eS : offSiteTower u T.layers base j P₀ ν W above q (-g₀) g₀ [] = pre ++
      (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (q j) (-g₀) g₀ [] ++ post)) :
    ∃ (hSt : towerAfter m [stateStage T.layers base (configPieces u T.layers base ν W) q j] = c)
      (G : towerArrow k m _ hw ⟶ towerArrow k m _ hSt), IsIso G ∧ IsLift (2 * j) G e := by
  have H := he.exists_lift
  obtain ⟨hR, eL, eU⟩ := h.valid_rows above
  obtain ⟨-, -, em⟩ := h.sum_mid above
  obtain ⟨s, bL, tL, -⟩ := (h.config j h.lt.le).spec
  have hs := (fits_sideWord (show IsSide (configPieces u T.layers base ν W j) from s)).2
  have eI : ∀ l : List ℕ, sideWord (l.map fun n => (n, ([] : List PlanarPiece))) = [] :=
    fun l => sideWord_straight l
  set St := stateStage T.layers base (configPieces u T.layers base ν W) q j
  have congr : ∀ {n₀ c₀ : ℕ} {D D' : List TowerStage} {hD : towerAfter n₀ D = c₀}
      {hD' : towerAfter n₀ D' = c₀} (g : towerArrow k n₀ D hD ⟶ towerArrow k n₀ D' hD'),
      IsIso g → IsLift (2 * j) g e →
      D = rowWindow u T.layers base j P₀ n₁ n₂ ν W above (q j) (-g₀) g₀ [] → D' = [St] →
      ∃ (hSt : towerAfter m [St] = c) (G : towerArrow k m _ hw ⟶ towerArrow k m _ hSt),
        IsIso G ∧ IsLift (2 * j) G e := by
    rintro n₀ c₀ D D' hD hD' g hg hlift rfl rfl
    obtain ⟨A, R, hA, -, eA, -, hlA, -⟩ := id hlift
    obtain ⟨rfl, -⟩ := cut_unique (eA.symm.trans eS) (hlA.trans hl.symm)
    obtain rfl : n₀ = m := hA.symm.trans hpre
    obtain rfl : c₀ = c := hD.symm.trans hw
    exact ⟨hD', g, hg, hlift⟩
  cases above
  · have hP : towerAfter m [St] = (offSiteMid u T.layers base ν j false).sum := by
      obtain ⟨p, _, hl', e₀, -, -, eT⟩ := h.exists_window (q := q) false T.isPath
      obtain ⟨rfl, -⟩ := List.append_inj ((eT (-g₀) g₀ []).symm.trans eS) (hl'.trans hl.symm)
      rw [show m = _ from hpre.symm.trans e₀]
      exact hs.trans (congrArg List.sum tL)
    refine congr _ ?_ (H.to_extendBelow (d := 1) (pre := pre) (post := post) hP ?_ hl rfl hpre)
      ?_ (by simp)
    · unfold extendBelow
      infer_instance
    · rw [eS, rowWindow, eL, eU, em]
      simp [eI, St, stateStage]
    · rw [rowWindow, eL, eU, em]
      simp [eI, St, stateStage]
  · have hU : towerAfter (offSiteMid u T.layers base ν j true).sum [St] =
        (sideTops (configPieces u T.layers base ν W j)).sum := by
      rw [show (offSiteMid u T.layers base ν j true).sum = _ from (congrArg List.sum bL).symm]
      exact hs
    refine congr _ ?_ (H.to_extendAbove (pre := pre) (post := post) hU ?_ hl) ?_ (by simp)
    · unfold extendAbove
      infer_instance
    · rw [eS, rowWindow, eL, eU, em]
      simp [eI, St, stateStage]
    · rw [rowWindow, eL, eU, em]
      simp [eI, St, stateStage]

end IsOffSite

end FoamCat

end
