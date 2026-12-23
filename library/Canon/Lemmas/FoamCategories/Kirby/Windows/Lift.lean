/-
Maps of windows of consecutive stages, lifted to towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple

/-!
# Lifts of maps of windows

A map of some consecutive stages of a tower is lifted to the tower by identities on the stages
below and above.  The lift is determined by the place of the window; it respects composition and
the linear structure, and lifts at windows one above the other commute.

## Main definitions

* `FoamCat.windowMap`: the lift.
* `FoamCat.IsLift`: a map of two towers is the lift of a map of a window at a place.

## Main results

* `FoamCat.IsLift.comp`, `FoamCat.IsLift.eq`, `FoamCat.IsLift.eqUpToUnit`: rules for lifts.
* `FoamCat.IsLift.comm_shift`, `FoamCat.IsLift.comm`: lifts at windows one above the other
  commute.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m c b : ℕ} {B B' B'' : List TowerStage}

/-- The strands above a window and the stages over it. -/
theorem towerAfter_window (hB : towerAfter m B = c) {post : List TowerStage}
    (hpost : towerAfter c post = b) : towerAfter m (B ++ post) = b := by
  rw [towerAfter_append, hB, hpost]

/-- The strands above a tower cut at a window. -/
theorem towerAfter_cut {pre post : List TowerStage} (hpre : towerAfter n pre = m)
    (hB : towerAfter m B = c) (hpost : towerAfter c post = b) :
    towerAfter n (pre ++ (B ++ post)) = b := by
  rw [towerAfter_append, hpre, towerAfter_window hB hpost]

/-- A map of a window, lifted to the tower around it. -/
def windowMap (pre post : List TowerStage) (hpre : towerAfter n pre = m)
    (hpost : towerAfter c post = b) {hB : towerAfter m B = c} {hB' : towerAfter m B' = c}
    (g : towerArrow k m B hB ⟶ towerArrow k m B' hB') :
    towerArrow k n (pre ++ (B ++ post)) (towerAfter_cut hpre hB hpost) ⟶
      towerArrow k n (pre ++ (B' ++ post)) (towerAfter_cut hpre hB' hpost) :=
  extendBelow pre hpre (towerAfter_window hB hpost) (towerAfter_window hB' hpost) _ _
    (extendAbove post hB hB' hpost _ _ g)

variable {hB : towerAfter m B = c} {hB' : towerAfter m B' = c} {hB'' : towerAfter m B'' = c}
  {S S' S'' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {hS'' : towerAfter n S'' = b} {pos : ℕ}

/-- `f` is the lift of the map `g` of the window at the place `pos`. -/
def IsLift (pos : ℕ) (g : towerArrow k m B hB ⟶ towerArrow k m B' hB')
    (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (pre post : List TowerStage) (hpre : towerAfter n pre = m) (hpost : towerAfter c post = b)
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post)),
    pre.length = pos ∧ f = eqToHom (towerArrow_congr eS hS (towerAfter_cut hpre hB hpost)) ≫
      windowMap pre post hpre hpost g ≫
        eqToHom (towerArrow_congr eS'.symm (towerAfter_cut hpre hB' hpost) hS')

variable {g : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
  {g' : towerArrow k m B' hB' ⟶ towerArrow k m B'' hB''}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- Two cuts of a tower at the same place agree. -/
theorem cut_unique {pre pre' post post' : List TowerStage}
    (e : pre ++ (B ++ post) = pre' ++ (B ++ post')) (h : pre.length = pre'.length) :
    pre = pre' ∧ post = post' :=
  let ⟨h₁, h₂⟩ := List.append_inj e h
  ⟨h₁, List.append_cancel_left h₂⟩

/-- Where the two towers are cut, the lift exists. -/
theorem exists_isLift (g : towerArrow k m B hB ⟶ towerArrow k m B' hB')
    {pre post : List TowerStage} (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post))
    (hpre : towerAfter n pre = m) (hpost : towerAfter c post = b) :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS', IsLift pre.length g f :=
  ⟨_, pre, post, hpre, hpost, eS, eS', rfl, rfl⟩

namespace IsLift

/-- A lift is determined by its place. -/
theorem eq (h : IsLift pos g f) {f' : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (h' : IsLift pos g f') : f = f' := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  obtain ⟨pre', post', hpre', hpost', eS, eS', hl', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := cut_unique eS (hl.trans hl'.symm)
  rfl

/-- **Lifts compose.** -/
theorem comp (h : IsLift pos g f) {f' : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''}
    (h' : IsLift pos g' f') : IsLift pos (g ≫ g') (f ≫ f') := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  obtain ⟨pre', post', hpre', hpost', eS, rfl, hl', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := cut_unique eS (hl.trans hl'.symm)
  refine ⟨pre, post, hpre, hpost, rfl, rfl, hl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, windowMap, extendBelow_comp,
    extendAbove_comp]

/-- The lift of an identity. -/
theorem id_lift {pre post : List TowerStage} (eS : S = pre ++ (B ++ post))
    (hpre : towerAfter n pre = m) (hpost : towerAfter c post = b) :
    IsLift pre.length (𝟙 (towerArrow k m B hB)) (𝟙 (towerArrow k n S hS)) := by
  subst eS
  refine ⟨pre, post, hpre, hpost, rfl, rfl, rfl, ?_⟩
  simp [windowMap, extendBelow_id, extendAbove_id]

/-- The lift of a multiple. -/
theorem smul (h : IsLift pos g f) (s : k) : IsLift pos (s • g) (s • f) := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  refine ⟨pre, post, hpre, hpost, rfl, rfl, hl, ?_⟩
  simp [windowMap, extendBelow_smul, extendAbove_smul]

/-- The lift of a sum. -/
theorem add (h : IsLift pos g f) {g₂ : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {f₂ : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h₂ : IsLift pos g₂ f₂) :
    IsLift pos (g + g₂) (f + f₂) := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  obtain ⟨pre', post', hpre', hpost', eS, eS', hl', rfl⟩ := h₂
  obtain ⟨rfl, rfl⟩ := cut_unique eS (hl.trans hl'.symm)
  refine ⟨pre, post, hpre, hpost, rfl, rfl, hl, ?_⟩
  simp [windowMap, extendBelow_add, extendAbove_add]

/-- **Maps of a window that agree up to a unit have such lifts.** -/
theorem eqUpToUnit (h : IsLift pos g f) {g₂ : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    {f₂ : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h₂ : IsLift pos g₂ f₂)
    (hg : EqUpToUnit k g g₂) : EqUpToUnit k f f₂ := by
  obtain ⟨u, rfl⟩ := hg
  exact ⟨u, h.eq (h₂.smul u)⟩

/-- The lift of an isomorphism is one. -/
theorem isIso (h : IsLift pos g f) [IsIso g] : IsIso f := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, windowMap, extendBelow,
    extendAbove]
  infer_instance

/-- **Lifts at windows one above the other commute.**  The lower window may change its number of
stages; the upper one then moves. -/
theorem comm_shift {m' c' pos' pos'' : ℕ} {D D' : List TowerStage} {hD : towerAfter m' D = c'}
    {hD' : towerAfter m' D' = c'} {u : towerArrow k m' D hD ⟶ towerArrow k m' D' hD'}
    {T T' : List TowerStage} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
    {f₁ : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f₂ : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    {e₂ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {e₁ : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
    (h₁ : IsLift pos g f₁) (h₂ : IsLift pos'' u f₂) (k₂ : IsLift pos' u e₂) (k₁ : IsLift pos g e₁)
    (hlen : pos'' + B.length = pos' + B'.length) (hpos : pos + B.length ≤ pos') :
    f₁ ≫ f₂ = e₂ ≫ e₁ := by
  obtain ⟨pre, post, hpre, hpost, rfl, rfl, hl, rfl⟩ := h₁
  obtain ⟨pre₂, post₂, hpre₂, hpost₂, eS, rfl, hl₂, rfl⟩ := h₂
  -- the stages between the windows
  obtain ⟨mid, rfl, rfl⟩ : ∃ mid, pre₂ = pre ++ B' ++ mid ∧ post = mid ++ (D ++ post₂) := by
    rw [← List.append_assoc pre] at eS
    obtain ⟨mid, q₁, q₂⟩ | ⟨mid, q₁, q₂⟩ := List.append_eq_append_iff.1 eS
    · exact ⟨mid, q₁, q₂⟩
    · have := congrArg List.length q₁
      simp only [List.length_append] at this
      obtain rfl : mid = [] := List.length_eq_zero_iff.1 (by omega)
      exact ⟨[], by simpa using q₁.symm, by simpa using q₂.symm⟩
  obtain ⟨preT, postT, hpreT, hpostT, eS₂, rfl, hlT, rfl⟩ := k₂
  obtain ⟨rfl, rfl⟩ : pre ++ B ++ mid = preT ∧ post₂ = postT := by
    refine cut_unique (B := D) (by simpa [List.append_assoc] using eS₂) ?_
    simp only [List.length_append] at hl₂ ⊢
    omega
  obtain ⟨pre₁, post₁, hpre₁, hpost₁, eT, eT', hl₁, rfl⟩ := k₁
  obtain ⟨rfl, rfl⟩ : pre = pre₁ ∧ mid ++ (D' ++ post₂) = post₁ :=
    cut_unique (B := B) (by simpa [List.append_assoc] using eT) (hl.trans hl₁.symm)
  have hmid : towerAfter c mid = m' := by
    have := hpre₂
    rwa [towerAfter_append, towerAfter_append, hpre, hB'] at this
  have hv := towerAfter_window hD hpost₂
  have hv' := towerAfter_window hD' hpost₂
  have hw : towerAfter c (mid ++ (D ++ post₂)) = b := towerAfter_window hmid hv
  have hw' : towerAfter c (mid ++ (D' ++ post₂)) = b := towerAfter_window hmid hv'
  set v := extendAbove post₂ hD hD' hpost₂ hv hv' u
  set w := extendBelow mid hmid hv hv' hw hw' v
  have key := congrArg (extendBelow pre hpre _ _ (towerAfter_cut hpre hB hw)
      (towerAfter_cut hpre hB' hw'))
    (extendAbove_comm hB hB' hw hw' (towerAfter_window hB hw) (towerAfter_window hB' hw)
      (towerAfter_window hB hw') (towerAfter_window hB' hw') g w)
  rw [← extendBelow_comp pre hpre _ _ _ _ (towerAfter_cut hpre hB' hw),
    ← extendBelow_comp pre hpre _ _ _ _ (towerAfter_cut hpre hB hw')] at key
  have nest : ∀ (P : List TowerStage) (hP : towerAfter m P = c)
      (h : towerAfter n (pre ++ P ++ mid) = m'),
      windowMap (pre ++ P ++ mid) post₂ h hpost₂ u =
        eqToHom (towerArrow_congr (by simp [List.append_assoc]) _ (towerAfter_cut hpre hP hw)) ≫
          extendBelow pre hpre (towerAfter_window hP hw) (towerAfter_window hP hw') _ _
            (extendBelow P hP hw hw' (towerAfter_window hP hw) (towerAfter_window hP hw') w) ≫
          eqToHom (towerArrow_congr (by simp [List.append_assoc]) (towerAfter_cut hpre hP hw')
            _) := by
    intro P hP h
    have hP' : towerAfter n (pre ++ P) = c := by rw [towerAfter_append, hpre, hP]
    have j₁ := extendBelow_extendBelow (k := k) (pre ++ P) mid hP' hmid hv hv' h hw hw'
      (towerAfter_window hP' hw) (towerAfter_window hP' hw')
      (towerAfter_window h hv) (towerAfter_window h hv') v
    have j₂ := extendBelow_extendBelow (k := k) pre P hpre hP hw hw' hP'
      (towerAfter_window hP hw) (towerAfter_window hP hw') (towerAfter_cut hpre hP hw)
      (towerAfter_cut hpre hP hw') (towerAfter_window hP' hw) (towerAfter_window hP' hw') w
    rw [eqToHom_comp_iff] at j₂
    replace j₁ := ((comp_eqToHom_iff _ _ _).1 j₁.symm)
    simp only [windowMap]
    refine j₁.trans ?_
    simp [j₂, v, w]
  rw [nest B' hB' hpre₂, nest B hB hpreT]
  simp only [windowMap, Category.assoc] at key ⊢
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_trans_assoc]
  refine Eq.trans ?_ ((reassoc_of% key) _)
  rfl

/-- Lifts commute, where the lower window keeps its number of stages. -/
theorem comm {m' c' pos' : ℕ} {D D' : List TowerStage} {hD : towerAfter m' D = c'}
    {hD' : towerAfter m' D' = c'} {u : towerArrow k m' D hD ⟶ towerArrow k m' D' hD'}
    {T T' : List TowerStage} {hT : towerAfter n T = b} {hT' : towerAfter n T' = b}
    {f₁ : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f₂ : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    {e₂ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {e₁ : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
    (h₁ : IsLift pos g f₁) (h₂ : IsLift pos' u f₂) (k₂ : IsLift pos' u e₂) (k₁ : IsLift pos g e₁)
    (hlen : B.length = B'.length) (hpos : pos + B.length ≤ pos') : f₁ ≫ f₂ = e₂ ≫ e₁ :=
  h₁.comm_shift h₂ k₂ k₁ (by omega) hpos

end IsLift

end FoamCat

end
