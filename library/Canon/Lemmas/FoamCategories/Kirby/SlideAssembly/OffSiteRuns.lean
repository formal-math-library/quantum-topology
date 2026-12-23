/-
The maps of configurations off the site commute with the classes there.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSite
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassClasses
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains

/-!
# Maps off the site

Between the two stages put at two straight bundles the maps of two words that are apart are
multiples of one that is not zero, and they lift.  A family of maps between two such towers is
natural if it commutes with these lifts up to units.  A map of a window below the junction of the
level gives, with the word above the junction, a family that commutes exactly, and so does a map
of a window above it with the word below; carrying the word across the junction is natural too.
So births, deaths, slides and dots of the other components are natural.

## Main definitions

* `FoamCat.IsOffSite.IsNatural`: natural families.

## Main results

* `FoamCat.IsOffSite.exists_liftFamily`: maps of windows away from the word.
* `FoamCat.IsOffSite.isNatural_of_windows`, `FoamCat.IsOffSite.exists_transfer`: the word crosses
  the junction.
* `FoamCat.IsOffSite.IsNatural.comp`: composites.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.IsOffSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {base base' base'' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ : ℕ} {ν ν' ν'' : ℕ × ℕ → ℕ}
  {W W' W'' : ℕ × ℕ → List PlanarPiece} (k : Type) [Field k]
  (h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W)

/-- The tower with a word, as an arrow. -/
abbrev offArrow (above : Bool) (q : ℕ → ℤ) (g g₀ : ℤ) {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (offSiteTower u T.layers base j P₀ ν W above q g g₀ β)
    (h.towerAfter_offSiteTower above T.isPath hβ q g g₀)

/-- The stage of the word, as an arrow. -/
abbrev midArrow (above : Bool) (g : ℤ) {β : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) :
    (⟨(offSiteMid u T.layers base ν j above).sum⟩ : TangleBicat k) ⟶
      ⟨(offSiteMid u T.layers base ν j above).sum⟩ :=
  towerArrow k _ [(0, g, β.map (PlanarPiece.move (offSiteShift u T.layers base ν j P₀ above)))]
    (h.planar_middle above hβ).after

/-- A family of maps between two towers, one for every word. -/
abbrev Family (h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W') (above above' : Bool)
    (q q' : ℕ → ℤ) (g₀ g₀' : ℤ) : Type :=
  ∀ (g : ℤ) (β : List PlanarPiece) (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
    h.offArrow k above q g g₀ hβ ⟶ h'.offArrow k above' q' g g₀' hβ

variable {k}

include h in
/-- **The stages inserted at the level.** -/
theorem exists_cut (above : Bool) (q : ℕ → ℤ) (g₀ : ℤ) :
    ∃ pre post : List TowerStage, pre.length = 2 * j + 1 ∧
      towerAfter u.length pre = (offSiteMid u T.layers base ν j above).sum ∧
      towerAfter (offSiteMid u T.layers base ν j above).sum post = v.length ∧
      ∀ g β, offSiteTower u T.layers base j P₀ ν W above q g g₀ β = pre ++
        ([(0, g, β.map (PlanarPiece.move (offSiteShift u T.layers base ν j P₀ above)))] ++
          post) := by
  obtain ⟨pre, post, hl, e₀, e₁, -, e⟩ := h.exists_window (q := q) above T.isPath
  obtain ⟨s, bL, tL, -⟩ := (h.config j h.lt.le).spec
  have hs := (fits_sideWord (show IsSide (configPieces u T.layers base ν W j) from s)).2
  cases above
  · refine ⟨pre ++ [stateStage T.layers base (configPieces u T.layers base ν W) q j],
      (0, g₀, []) :: post, by simp [hl], ?_, ?_, fun g β => by simp [e]⟩
    · rw [towerAfter_append, e₀]
      exact hs.trans (congrArg List.sum tL)
    · rw [towerAfter_stage_cons, ← e₁]
      congr 1
      exact (congrArg List.sum tL).symm
  · refine ⟨pre ++ [(0, g₀, [])],
      stateStage T.layers base (configPieces u T.layers base ν W) q j :: post, by simp [hl],
      ?_, ?_, fun g β => by simp [e]⟩
    · rw [towerAfter_append, e₀]
      exact congrArg List.sum bL
    · rw [← e₁, towerAfter_stage_cons]
      congr 1
      rw [show (offSiteMid u T.layers base ν j true).sum = _ from
        (congrArg List.sum bL).symm]
      exact hs

include h in
/-- **The classes between the stages of two words that are apart** are multiples of one that is
not zero. -/
theorem exists_midClass (above : Bool) {β β₁ : List PlanarPiece} {δ g g₁ : ℤ}
    (hp : IsApartPair k (n₁ + n₂) (n₁ + n₂) β β₁ δ) (hg : g - g₁ = δ) :
    ∃ U : h.midArrow k above g hp.planar ⟶ h.midArrow k above g₁ hp.planar₁, U ≠ 0 ∧
      ∀ U' : h.midArrow k above g hp.planar ⟶ h.midArrow k above g₁ hp.planar₁,
        U' ≠ 0 → EqUpToUnit k U' U := by
  obtain ⟨hR, -, -⟩ := h.valid_rows above
  obtain ⟨e₁, e₂, em⟩ := h.sum_mid above
  obtain ⟨⟨D, hD⟩, -⟩ := PassRows.exists_smoothings (k := k) hR hp.planar hp.capsCups
  obtain ⟨⟨D', hD'⟩, -⟩ := PassRows.exists_smoothings (k := k) hR hp.planar₁ hp.capsCups₁
  have ha := hp.apart_middle hR hD hD'
  have gen : ∀ {p p' : ℕ} {w w₁ : List PlanarPiece},
      (sideTops ((offSiteRows u T.layers base j P₀ ν W above).low n₁ n₂)).sum = p →
      (sideBottoms ((offSiteRows u T.layers base j P₀ ν W above).high n₁ n₂)).sum = p' →
      (offSiteRows u T.layers base j P₀ ν W above).middle β = w →
      (offSiteRows u T.layers base j P₀ ν W above).middle β₁ = w₁ →
      ∀ (hw : IsPlanarWord p p' w) (hw₁ : IsPlanarWord p p' w₁),
      ∃ U : towerArrow k p [((0 : ℤ), g, w)] hw.after ⟶ towerArrow k p [((0 : ℤ), g₁, w₁)]
          hw₁.after,
        U ≠ 0 ∧ ∀ U', U' ≠ 0 → EqUpToUnit k U' U := by
    rintro p p' w w₁ rfl rfl rfl rfl hw hw₁
    have ht := isTopPair_planarObj (hp := hw) (hp' := hw₁) hD hD' ha hg
    exact ⟨_, topClass_ne_zero 0 ht, fun _ hU' => eqUpToUnit_topClass 0 ht hU'⟩
  exact gen e₁ e₂ (em β) (em β₁) (h.planar_middle above hp.planar)
    (h.planar_middle above hp.planar₁)

include h in
/-- **A map of the stage of the word lifts.** -/
theorem exists_midLift (above : Bool) (q : ℕ → ℤ) (g₀ : ℤ) {g g₁ : ℤ} {β β₁ : List PlanarPiece}
    (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β) (hβ₁ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β₁)
    (U : h.midArrow k above g hβ ⟶ h.midArrow k above g₁ hβ₁) :
    ∃ F : h.offArrow k above q g g₀ hβ ⟶ h.offArrow k above q g₁ g₀ hβ₁,
      IsLift (2 * j + 1) U F := by
  obtain ⟨pre, post, hl, hpre, hpost, e⟩ := h.exists_cut above q g₀
  obtain ⟨F, hF⟩ := exists_isLift U (hS := h.towerAfter_offSiteTower above T.isPath hβ q g g₀)
    (hS' := h.towerAfter_offSiteTower above T.isPath hβ₁ q g₁ g₀) (e g β) (e g₁ β₁) hpre hpost
  exact ⟨F, hl ▸ hF⟩

variable {h} {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'}
  {h'' : IsOffSite u T.layers base'' j P₀ n₁ n₂ ν'' W''} {above above' above'' : Bool}
  {q q' q'' : ℕ → ℤ} {g₀ g₀' g₀'' : ℤ}

/-- **The family commutes with the maps of the stages of the words** up to units. -/
def IsNatural (φ : h.Family k h' above above' q q' g₀ g₀') : Prop :=
  ∀ {β β₁ : List PlanarPiece} {δ g g₁ : ℤ} (hp : IsApartPair k (n₁ + n₂) (n₁ + n₂) β β₁ δ),
    g - g₁ = δ →
    ∀ {U : h.midArrow k above g hp.planar ⟶ h.midArrow k above g₁ hp.planar₁}
      {U' : h'.midArrow k above' g hp.planar ⟶ h'.midArrow k above' g₁ hp.planar₁}
      {F : h.offArrow k above q g g₀ hp.planar ⟶ h.offArrow k above q g₁ g₀ hp.planar₁}
      {F' : h'.offArrow k above' q' g g₀' hp.planar ⟶ h'.offArrow k above' q' g₁ g₀' hp.planar₁},
      U ≠ 0 → U' ≠ 0 → IsLift (2 * j + 1) U F → IsLift (2 * j + 1) U' F' →
      EqUpToUnit k (φ g β hp.planar ≫ F') (F ≫ φ g₁ β₁ hp.planar₁)

/-- **Natural families compose.** -/
theorem IsNatural.comp {φ : h.Family k h' above above' q q' g₀ g₀'}
    {ψ : h'.Family k h'' above' above'' q' q'' g₀' g₀''} (hφ : IsNatural φ) (hψ : IsNatural ψ) :
    IsNatural (fun g β hβ => φ g β hβ ≫ ψ g β hβ) := by
  intro β β₁ δ g g₁ hp hg U U'' F F'' hU hU'' hF hF''
  obtain ⟨U', hU', -⟩ := h'.exists_midClass above' hp hg
  obtain ⟨F', hF'⟩ := h'.exists_midLift above' q' g₀' hp.planar hp.planar₁ U'
  have e₁ := (hψ hp hg hU' hU'' hF' hF'').comp_left (φ g β hp.planar)
  have e₂ := (hφ hp hg hU hU' hF hF').comp_right (ψ g₁ β₁ hp.planar₁)
  simp only [Category.assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

variable (h h') (above) in
/-- **A map of a window away from the word** gives maps of the towers with the word that commute
exactly with those of its stage: windows below the junction while the word is above it, windows
above while it is below. -/
theorem exists_liftFamily {q q' : ℕ → ℤ} {pos m c : ℕ} {B B' : List TowerStage}
    {hB : towerAfter m B = c} {hB' : towerAfter m B' = c}
    {G : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {hS : towerAfter u.length
      (stateTower T.layers base ν (configPieces u T.layers base ν W) q) = v.length}
    {hS' : towerAfter u.length
      (stateTower T.layers base' ν' (configPieces u T.layers base' ν' W') q') = v.length}
    {f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS'} (hf : IsLift pos G f)
    (hlen : B.length = B'.length) (hlo : above = false → pos + B.length ≤ 2 * j + 1)
    (hhi : above = true → 2 * j ≤ pos)
    (hmid : offSiteMid u T.layers base' ν' j above = offSiteMid u T.layers base ν j above)
    (g₀ : ℤ) :
    ∃ φ : h.Family k h' above above q q' g₀ g₀,
      (∀ g β hβ, IsLift (bif above then pos + 2 else pos) G (φ g β hβ)) ∧
      (IsIso G → ∀ g β hβ, IsIso (φ g β hβ)) ∧ IsNatural φ := by
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := hf
  have esh : offSiteShift u T.layers base' ν' j P₀ above =
      offSiteShift u T.layers base ν j P₀ above := by rw [offSiteShift, offSiteShift, hmid]
  set pos' := bif above then pos + 2 else pos with hpos'
  -- the windows in the towers with the word
  obtain ⟨pre', post', hl', hpre', hpost', e, e'⟩ : ∃ pre' post' : ℤ → List PlanarPiece →
      List TowerStage, (∀ g β, (pre' g β).length = pos') ∧
      (∀ g β, IsPlanarWord (n₁ + n₂) (n₁ + n₂) β → towerAfter u.length (pre' g β) = m) ∧
      (∀ g β, IsPlanarWord (n₁ + n₂) (n₁ + n₂) β → towerAfter c (post' g β) = v.length) ∧
      (∀ g β, offSiteTower u T.layers base j P₀ ν W above q g g₀ β =
        pre' g β ++ (B ++ post' g β)) ∧
      ∀ g β, offSiteTower u T.layers base' j P₀ ν' W' above q' g g₀ β =
        pre' g β ++ (B' ++ post' g β) := by
    let γ : ℤ → List PlanarPiece → TowerStage := fun g β =>
      (0, g, β.map (PlanarPiece.move (offSiteShift u T.layers base ν j P₀ above)))
    cases above
    · have hlt := hlo rfl
      obtain ⟨d, hd⟩ : ∃ d, 2 * j + 1 = pre.length + B.length + d :=
        ⟨2 * j + 1 - pos - B.length, by omega⟩
      refine ⟨fun _ _ => pre, fun g β => post.take d ++ γ g β :: (0, g₀, []) :: post.drop d,
        fun _ _ => hl, fun _ _ _ => hpre, fun g β hβ => ?_, fun g β => ?_, fun g β => ?_⟩
      rotate_left
      · unfold offSiteTower
        rw [eS]
        simp only [cond_false, γ, hd, List.take_append, List.drop_append, Nat.add_assoc,
          Nat.add_sub_cancel_left]
        simp [List.take_of_length_le, List.drop_of_length_le]
      · unfold offSiteTower
        rw [eS']
        simp only [cond_false, γ, esh, hd, List.take_append, List.drop_append, Nat.add_assoc,
          Nat.add_sub_cancel_left, ← hlen]
        simp [List.take_of_length_le, List.drop_of_length_le, hlen]
      · have ht := h.towerAfter_offSiteTower false T.isPath hβ q g g₀
        have ee : offSiteTower u T.layers base j P₀ ν W false q g g₀ β =
            pre ++ (B ++ (post.take d ++ γ g β :: (0, g₀, []) :: post.drop d)) := by
          unfold offSiteTower
          rw [eS]
          simp only [cond_false, γ, hd, List.take_append, List.drop_append, Nat.add_assoc,
            Nat.add_sub_cancel_left]
          simp [List.take_of_length_le, List.drop_of_length_le]
        rwa [ee, towerAfter_append, hpre, towerAfter_append, hB] at ht
    · have hlt := hhi rfl
      refine ⟨fun g β => pre.take (2 * j) ++ (0, g₀, []) :: γ g β :: pre.drop (2 * j),
        fun _ _ => post, fun g β => ?_, fun g β hβ => ?_, fun _ _ _ => hpost, fun g β => ?_,
        fun g β => ?_⟩
      · simp [hpos', hl]
        omega
      · obtain ⟨pre₀, post₀, hl₀, e₀, -, eT, -⟩ := h.exists_window (q := q) true T.isPath
        obtain ⟨-, bL, -, -⟩ := (h.config j h.lt.le).spec
        have ep : pre.take (2 * j) = pre₀ := by
          have := congrArg (List.take (2 * j)) (eS.symm.trans eT)
          rwa [List.take_append_of_le_length (show 2 * j ≤ pre.length by omega),
            List.take_append_of_le_length (show 2 * j ≤ pre₀.length by omega),
            List.take_of_length_le (show pre₀.length ≤ 2 * j by omega)] at this
        have e₂ : towerAfter u.length (pre.take (2 * j)) =
            (offSiteMid u T.layers base ν j true).sum := by
          rw [ep, e₀]
          exact congrArg List.sum bL
        rw [towerAfter_append, e₂, towerAfter_stage_cons, towerAfter_stage_cons]
        simp only [towerAfter, γ, TowerStage.word, show ∀ n, wordAfter n [] = n from fun _ => rfl]
        rw [(h.planar_middle true hβ).after, ← e₂, ← towerAfter_append, List.take_append_drop,
          hpre]
      · unfold offSiteTower
        rw [eS]
        simp only [cond_true, γ, List.take_append_of_le_length (show 2 * j ≤ pre.length by omega),
          List.drop_append_of_le_length (show 2 * j ≤ pre.length by omega)]
        simp
      · unfold offSiteTower
        rw [eS']
        simp only [cond_true, γ, esh,
          List.take_append_of_le_length (show 2 * j ≤ pre.length by omega),
          List.drop_append_of_le_length (show 2 * j ≤ pre.length by omega)]
        simp
  have step : ∀ g β (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
      ∃ φ : h.offArrow k above q g g₀ hβ ⟶ h'.offArrow k above q' g g₀ hβ, IsLift pos' G φ :=
    fun g β hβ => by
      obtain ⟨φ, hφ⟩ := exists_isLift G (hS := h.towerAfter_offSiteTower above T.isPath hβ q g g₀)
        (hS' := h'.towerAfter_offSiteTower above T.isPath hβ q' g g₀) (e g β) (e' g β)
        (hpre' g β hβ) (hpost' g β hβ)
      exact ⟨φ, hl' g β ▸ hφ⟩
  choose φ hφ using step
  refine ⟨φ, hφ, fun _ g β hβ => (hφ g β hβ).isIso, ?_⟩
  intro β β₁ δ g g₁ hp hg U U' F F' hU hU' hF hF'
  -- the class of the second tower, read in the first
  obtain ⟨V, hV, hV0⟩ := hF'.exists_congr_window
    (D := [((0 : ℤ), g, β.map (PlanarPiece.move (offSiteShift u T.layers base ν j P₀ above)))])
    (D' := [((0 : ℤ), g₁, β₁.map (PlanarPiece.move (offSiteShift u T.layers base ν j P₀ above)))])
    (hD := (h.planar_middle above hp.planar).after)
    (hD' := (h.planar_middle above hp.planar₁).after) (congrArg List.sum hmid)
    (congrArg List.sum hmid) (by rw [esh]) (by rw [esh])
  obtain ⟨U₀, -, huniq⟩ := h.exists_midClass above hp hg
  obtain ⟨F₀, hF₀⟩ := h.exists_midLift above q g₀ hp.planar hp.planar₁ V
  have hFF₀ : EqUpToUnit k F₀ F :=
    hF₀.eqUpToUnit hF ((huniq V (hV0 hU')).trans (huniq U hU).symm)
  cases above
  · have e := (hφ g β hp.planar).comm hV hF₀ (hφ g₁ β₁ hp.planar₁) hlen
      (by simpa [hpos'] using hlo rfl)
    rw [e]
    exact hFF₀.comp_right _
  · have e := hF₀.comm (hφ g₁ β₁ hp.planar₁) (hφ g β hp.planar) hV rfl
      (by have := hhi rfl; simp [hpos']; omega)
    rw [← e]
    exact hFF₀.comp_right _

/-- The window at the level as two rows with a word between them, `s` the shift of the level. -/
abbrev rowWindow (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (j P₀ n₁ n₂ : ℕ) (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (above : Bool) (s g g₀ : ℤ)
    (β : List PlanarPiece) : List TowerStage :=
  [(bif above then 0 else junctionBalance ls base j,
      bif above then g₀ else junctionBalance ls base j + s,
      sideWord ((offSiteRows u ls base j P₀ ν W above).low n₁ n₂)),
    (0, g, (offSiteRows u ls base j P₀ ν W above).middle β),
    (bif above then junctionBalance ls base j else 0,
      bif above then junctionBalance ls base j + s else g₀,
      sideWord ((offSiteRows u ls base j P₀ ν W above).high n₁ n₂))]

include h in
/-- The windows of shifts that agree off the level sit in one place. -/
theorem exists_rowWindows (q q₁ : ℕ → ℤ) (hq : ∀ l, l ≠ j → q l = q₁ l) :
    ∃ (pre post : List TowerStage) (m c : ℕ), pre.length = 2 * j ∧
      towerAfter u.length pre = m ∧ towerAfter c post = v.length ∧
      ∀ (above : Bool) (Q : ℕ → ℤ), Q = q ∨ Q = q₁ → ∀ g₀,
        (sideBottoms ((offSiteRows u T.layers base j P₀ ν W above).low n₁ n₂)).sum = m ∧
        ∀ g β, IsPlanarWord (n₁ + n₂) (n₁ + n₂) β →
          towerAfter m (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (Q j) g g₀ β) = c ∧
          offSiteTower u T.layers base j P₀ ν W above Q g g₀ β = pre ++
            (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (Q j) g g₀ β ++ post) := by
  obtain ⟨pre, post, hl, -, eS, eS₁⟩ := stateTower_surgery_junction (μ := ν) (base := base)
    (P := configPieces u T.layers base ν W) (P' := configPieces u T.layers base ν W) (q := q)
    (q' := q₁) h.lt.le (fun _ _ => rfl) hq
  obtain ⟨p₀, p₁, hl', e₀, e₁, eS', -⟩ := h.exists_window (q := q) false T.isPath
  obtain ⟨rfl, h₂⟩ := List.append_inj (eS.symm.trans eS') (hl.trans hl'.symm)
  obtain rfl : post = p₁ := (List.cons.inj h₂).2
  refine ⟨pre, post, _, _, hl, e₀, e₁, fun above Q hQ g₀ => ?_⟩
  obtain ⟨hR, eL, eU⟩ := h.valid_rows above
  obtain ⟨-, -, em⟩ := h.sum_mid above
  obtain ⟨-, bL, tL, -⟩ := (h.config j h.lt.le).spec
  have eI : ∀ l : List ℕ, sideWord (l.map fun n => (n, ([] : List PlanarPiece))) = [] :=
    fun l => sideWord_straight l
  refine ⟨?_, fun g β hβ => ?_⟩
  · rw [eL]
    cases above
    · rfl
    · simp only [cond_true, sideBottoms, offSiteMid, List.map_map, Function.comp_def,
        List.map_id']
      exact congrArg List.sum bL.symm
  obtain ⟨p₂, p₃, hl₂, -, -, eS₂, e⟩ := h.exists_window (q := Q) above T.isPath
  obtain ⟨rfl, rfl⟩ : p₂ = pre ∧ p₃ = post := by
    rcases hQ with rfl | rfl
    all_goals first
      | (obtain ⟨a, b⟩ := List.append_inj (eS₂.symm.trans eS) (hl₂.trans hl.symm)
         exact ⟨a, (List.cons.inj b).2⟩)
      | (obtain ⟨a, b⟩ := List.append_inj (eS₂.symm.trans eS₁) (hl₂.trans hl.symm)
         exact ⟨a, (List.cons.inj b).2⟩)
  have ew : offSiteTower u T.layers base j P₀ ν W above Q g g₀ β = p₂ ++
      (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (Q j) g g₀ β ++ p₃) := by
    rw [e, rowWindow, eL, eU, em]
    cases above <;> simp [eI, stateStage]
  refine ⟨?_, ew⟩
  have hm := (h.planar_middle above hβ).after
  have hs := (fits_sideWord (show IsSide (configPieces u T.layers base ν W j) from
    (h.config j h.lt.le).spec.1)).2
  have et : (sideTops (configPieces u T.layers base ν W j)).sum =
      (offSiteMid u T.layers base ν j false).sum := congrArg List.sum tL
  have eb : (sideBottoms (configPieces u T.layers base ν W j)).sum =
      (offSiteMid u T.layers base ν j true).sum := congrArg List.sum bL
  rw [rowWindow, eL, eU, em]
  cases above <;> simp only [cond_false, cond_true, eI, towerAfter_three, wordAfter_append,
    show ∀ n, wordAfter n [] = n from fun _ => rfl]
  · rw [hs, et, hm]
  · rw [eb, hm, ← eb, hs]

include h in
/-- The two readings of the level as rows stack to the same. -/
theorem stack_eq (above above' : Bool) :
    stackPieces (offSiteRows u T.layers base j P₀ ν W above).lowLeft
        (offSiteRows u T.layers base j P₀ ν W above).highLeft =
      stackPieces (offSiteRows u T.layers base j P₀ ν W above').lowLeft
        (offSiteRows u T.layers base j P₀ ν W above').highLeft ∧
    stackPieces (offSiteRows u T.layers base j P₀ ν W above).lowRight
        (offSiteRows u T.layers base j P₀ ν W above).highRight =
      stackPieces (offSiteRows u T.layers base j P₀ ν W above').lowRight
        (offSiteRows u T.layers base j P₀ ν W above').highRight := by
  obtain ⟨a, b⟩ := h.stack_rows
  cases above <;> cases above'
  exacts [⟨rfl, rfl⟩, ⟨a, b⟩, ⟨a.symm, b.symm⟩, ⟨rfl, rfl⟩]

/-- **Any isomorphisms of the windows at the level are natural**: there the maps between words
that are apart are multiples of one that is not zero. -/
theorem isNatural_of_windows {q q₁ : ℕ → ℤ} {g₀ g₀₁ : ℤ} (hq : ∀ l, l ≠ j → q l = q₁ l)
    (hj : q j + g₀ = q₁ j + g₀₁) {φ : h.Family k h above above' q q₁ g₀ g₀₁}
    (hφ : ∀ g β hβ, ∃ (m c : ℕ)
      (hb : towerAfter m (rowWindow u T.layers base j P₀ n₁ n₂ ν W above (q j) g g₀ β) = c)
      (hb' : towerAfter m (rowWindow u T.layers base j P₀ n₁ n₂ ν W above' (q₁ j) g g₀₁ β) = c)
      (G : towerArrow k m _ hb ⟶ towerArrow k m _ hb'),
      IsIso G ∧ IsLift (2 * j) G (φ g β hβ)) :
    IsNatural φ := by
  obtain ⟨hR, -, -⟩ := h.valid_rows above
  obtain ⟨hR', -, -⟩ := h.valid_rows above'
  obtain ⟨hl, hr⟩ := h.stack_eq above above'
  obtain ⟨et, et₂, em⟩ := h.sum_mid above
  obtain ⟨et', et₂', em'⟩ := h.sum_mid above'
  obtain ⟨pre, post, m, c, hl₀, hpre, hpost, hw⟩ := h.exists_rowWindows q q₁ hq
  obtain ⟨eb, win⟩ := hw above q (Or.inl rfl) g₀
  obtain ⟨eb', win'⟩ := hw above' q₁ (Or.inr rfl) g₀₁
  set b := junctionBalance T.layers base j
  intro β β₁ δ g g₁ hp hg U U' F F' hU hU' hF hF'
  -- the windows of the family
  obtain ⟨m₁, c₁, hb, hb', G, hG, hGl⟩ := hφ g β hp.planar
  obtain ⟨m₂, c₂, hb₂, hb₂', G₁, hG₁, hG₁l⟩ := hφ g₁ β₁ hp.planar₁
  obtain ⟨rfl, rfl⟩ : m₁ = m ∧ c₁ = c := by
    obtain ⟨p, p', hp₁, -, e, -, hl', -⟩ := id hGl
    obtain ⟨rfl, -⟩ := cut_unique (e.symm.trans (win g β hp.planar).2) (hl'.trans hl₀.symm)
    obtain rfl : m₁ = m := hp₁.symm.trans hpre
    exact ⟨rfl, hb.symm.trans (win g β hp.planar).1⟩
  obtain ⟨rfl, rfl⟩ : m₂ = m₁ ∧ c₂ = c₁ := by
    obtain ⟨p, p', hp₁, -, e, -, hl', -⟩ := id hG₁l
    obtain ⟨rfl, -⟩ := cut_unique (e.symm.trans (win g₁ β₁ hp.planar₁).2) (hl'.trans hl₀.symm)
    obtain rfl : m₂ = m₁ := hp₁.symm.trans hpre
    exact ⟨rfl, hb₂.symm.trans (win g₁ β₁ hp.planar₁).1⟩
  -- the maps of the windows
  obtain ⟨V, hV, hV0⟩ := hF.exists_congr_window
    (D := [((0 : ℤ), g, (offSiteRows u T.layers base j P₀ ν W above).middle β)])
    (D' := [((0 : ℤ), g₁, (offSiteRows u T.layers base j P₀ ν W above).middle β₁)])
    (hD := (hR.planar_middle hp.planar).after) (hD' := (hR.planar_middle hp.planar₁).after)
    et.symm et₂.symm (by rw [em]) (by rw [em])
  obtain ⟨V', hV', hV0'⟩ := hF'.exists_congr_window
    (D := [((0 : ℤ), g, (offSiteRows u T.layers base j P₀ ν W above').middle β)])
    (D' := [((0 : ℤ), g₁, (offSiteRows u T.layers base j P₀ ν W above').middle β₁)])
    (hD := (hR'.planar_middle hp.planar).after) (hD' := (hR'.planar_middle hp.planar₁).after)
    et'.symm et₂'.symm (by rw [em']) (by rw [em'])
  obtain ⟨f, hf, hfl⟩ := PassRows.exists_windowMiddle hR hp hg rfl rfl eb (hV0 hU) hb hb₂
  obtain ⟨f', hf', hfl'⟩ := PassRows.exists_windowMiddle hR' hp hg rfl rfl eb' (hV0' hU') hb' hb₂'
  obtain ⟨Ff, hFf⟩ := exists_isLift f
    (hS := h.towerAfter_offSiteTower above T.isPath hp.planar q g g₀)
    (hS' := h.towerAfter_offSiteTower above T.isPath hp.planar₁ q g₁ g₀)
    (win g β hp.planar).2 (win g₁ β₁ hp.planar₁).2 hpre hpost
  obtain ⟨Ff', hFf'⟩ := exists_isLift f'
    (hS := h.towerAfter_offSiteTower above' T.isPath hp.planar q₁ g g₀₁)
    (hS' := h.towerAfter_offSiteTower above' T.isPath hp.planar₁ q₁ g₁ g₀₁)
    (win' g β hp.planar).2 (win' g₁ β₁ hp.planar₁).2 hpre hpost
  rw [hl₀] at hFf hFf'
  rw [hV.eq (hfl hFf), hV'.eq (hfl' hFf')]
  refine (hGl.comp hFf').eqUpToUnit (hFf.comp hG₁l)
    (PassRows.eqUpToUnit_middle hR hR' hl hr hp hg ?_ ?_ eb eb' hf hf' G G₁)
  · cases above <;> cases above' <;> simp
  · cases above <;> cases above' <;> simp only [cond_false, cond_true] <;> omega

variable (h) in
/-- **The word crosses the junction** and shifts move between the junction and the empty stage:
isomorphisms of three planar stages, naturally. -/
theorem exists_transfer (above above' : Bool) {q q₁ : ℕ → ℤ} {g₀ g₀₁ : ℤ}
    (hq : ∀ l, l ≠ j → q l = q₁ l) (hj : q j + g₀ = q₁ j + g₀₁) :
    ∃ φ : h.Family k h above above' q q₁ g₀ g₀₁,
      (∀ g β hβ, IsWindowIso (2 * j) 3 3 (φ g β hβ)) ∧ IsNatural φ := by
  obtain ⟨hR, -, -⟩ := h.valid_rows above
  obtain ⟨hR', -, -⟩ := h.valid_rows above'
  obtain ⟨hl, hr⟩ := h.stack_eq above above'
  obtain ⟨pre, post, m, c, hl₀, hpre, hpost, hw⟩ := h.exists_rowWindows q q₁ hq
  obtain ⟨eb, win⟩ := hw above q (Or.inl rfl) g₀
  obtain ⟨-, win'⟩ := hw above' q₁ (Or.inr rfl) g₀₁
  set b := junctionBalance T.layers base j
  have eh : ∀ x y : Bool, (bif x then 0 else b) + (0 : ℤ) + (bif x then b else 0) =
      (bif y then 0 else b) + (0 : ℤ) + (bif y then b else 0) := by
    rintro (_ | _) (_ | _) <;> simp
  have esum : ∀ g : ℤ, (bif above then g₀ else b + q j) + g + (bif above then b + q j else g₀) =
      (bif above' then g₀₁ else b + q₁ j) + g + (bif above' then b + q₁ j else g₀₁) := by
    intro g
    cases above <;> cases above' <;> simp only [cond_false, cond_true] <;> omega
  have step : ∀ g β (hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) β),
      ∃ (φ : h.offArrow k above q g g₀ hβ ⟶ h.offArrow k above' q₁ g g₀₁ hβ)
        (G : towerArrow k m _ (win g β hβ).1 ⟶ towerArrow k m _ (win' g β hβ).1),
        IsIso G ∧ IsLift (2 * j) G φ := fun g β hβ => by
    obtain ⟨G, hG⟩ := PassRows.exists_iso (k := k) hR hR' hl hr eb hβ (eh above above') (esum g)
      (win g β hβ).1 (win' g β hβ).1
    obtain ⟨φ, hφ⟩ := exists_isLift G (hS := h.towerAfter_offSiteTower above T.isPath hβ q g g₀)
      (hS' := h.towerAfter_offSiteTower above' T.isPath hβ q₁ g g₀₁)
      (win g β hβ).2 (win' g β hβ).2 hpre hpost
    exact ⟨φ, G, hG, hl₀ ▸ hφ⟩
  choose φ G hG hφ using step
  exact ⟨φ, fun g β hβ => ⟨_, _, _, _, _, _, G g β hβ, rfl, rfl, hG g β hβ, hφ g β hβ⟩,
    isNatural_of_windows hq hj fun g β hβ => ⟨_, _, _, _, G g β hβ, hG g β hβ, hφ g β hβ⟩⟩

end FoamCat.IsOffSite

end
