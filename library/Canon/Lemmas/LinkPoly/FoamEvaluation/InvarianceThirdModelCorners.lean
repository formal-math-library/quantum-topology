/-
The maps of the local model between the corners of the cubes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSection
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSquares
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairsMatch

/-!
# The model at the corners of the cubes

Over an outer choice the corners of the two cubes are webs of the model, and a chain of steps
gives a map between them.  Such maps compose by joining the chains, are equal when the chains
agree, and those of the steps down, of the pinches and of the sections are the maps of the cubes.

* `GlFoam.DrawnDiagram.IsBraidWord.modelWeb_localState`: the corners.
* `GlFoam.DrawnDiagram.IsBraidWord.modelMap`: the maps of chains, with `modelMap_comp`,
  `modelMap_eq_of_agree`, `modelMap_comp_self` and `outerMap_modelMap`.
* `GlFoam.DrawnDiagram.IsBraidWord.foamMap_eq_modelMap`,
  `GlFoam.DrawnDiagram.IsBraidWord.sectionMap_eq_modelMap`,
  `GlFoam.DrawnDiagram.IsBraidWord.retractMap_eq_modelMap`,
  `GlFoam.DrawnDiagram.IsBraidWord.naturalSection_eq_modelMap`: the maps of the cubes.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

/-- Two identifications in a row are one. -/
theorem webEquiv_webEquiv {N : ℕ} {Γ Γ' Γ'' : PlaneWeb} (e : Γ = Γ') (e' : Γ' = Γ'')
    (x : StateSpace N ℤ Γ) :
    webEquiv (N := N) e' (webEquiv (N := N) e x) = webEquiv (N := N) (e.trans e') x := by
  subst e e'
  rfl

namespace DrawnDiagram

namespace IsBraidWord

variable {p : ℕ} {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c)

section Local

variable {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings} (hc : ∀ i : Fin 4, c i = g (.inr i.castSucc))
  (hD : ∀ x, D.colour x = 1)

include h hD hc in
/-- The local choices at the four crossings are states of the model. -/
theorem modelState_localState (o : Fin p → Fin 2) {s : ℕ} {l : Fin 5 → Fin 2}
    (hl : ∀ A : Fin 5, (l A : ℕ) = if hasBit s A.val then 1 else 0) (h4 : l 4 = 0) :
    D.modelState c (localState hD g o fun _ => 0) s = localState hD g o l := by
  funext d
  refine Fin.ext ?_
  obtain ⟨b | A, rfl⟩ := g.surjective d <;> rw [val_splitState]
  · have hb : ¬∃ i, c i = g (.inl b) := fun ⟨i, hi⟩ =>
      Sum.inr_ne_inl (g.injective ((hc i).symm.trans hi))
    rw [modelState, dif_neg hb, val_splitState]
    rfl
  · simp only [Sum.elim_inr]
    obtain ⟨i, rfl⟩ | rfl := A.eq_castSucc_or_eq_last
    · rw [← hc, h.modelState_apply hD, hl]
      rfl
    · have hb : ¬∃ i, c i = g (.inr (Fin.last 4)) := fun ⟨i, hi⟩ =>
        i.castSucc_ne_last (Sum.inr.inj (g.injective ((hc i).symm.trans hi)))
      rw [modelState, dif_neg hb, val_splitState, show Fin.last 4 = 4 from rfl, h4]
      simp

include hc in
/-- **The corners of the cubes are webs of the model.** -/
theorem modelWeb_localState (o : Fin p → Fin 2) {g' : List ℕ} {s : ℕ} (hs : s < 16)
    (e : g' = stateWeb s) (hg : isWeb g' = true) {l : Fin 5 → Fin 2}
    (hl : ∀ A : Fin 5, (l A : ℕ) = if hasBit s A.val then 1 else 0) (h4 : l 4 = 0) :
    h.modelWeb hD (localState hD g o fun _ => 0) hg = D.resolution (localState hD g o l) := by
  rw [h.modelWeb_stateWeb hD _ hs e hg, h.modelState_localState hc hD o hl h4]

end Local

variable (hD : D.IsUncoloured) {N : ℕ} (r : D.State)

variable (N) in
/-- The map of a chain between the webs at its ends. -/
noncomputable def modelMap (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) {Γ Γ' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ') :
    StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  (webEquiv (N := N) e').toLinearMap ∘ₗ h.chainMap hD r N s P hP ∘ₗ
    (webEquiv (N := N) e).symm.toLinearMap

/-- The value of the map of a chain. -/
theorem modelMap_apply (s : Step) (P : List Step) {g : List ℕ} (hP : chainFits (s :: P) g = true)
    {Γ Γ' : PlaneWeb} (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ')
    (x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))) :
    h.modelMap hD N r s P hP e e' (webEquiv (N := N) e x) =
      webEquiv (N := N) e' (h.chainMap hD r N s P hP x) := by
  subst e e'
  rfl

/-- The web at the end of the second part of a chain. -/
theorem modelWeb_append {P Q : List Step} {g : List ℕ} (hPQ : chainFits (P ++ Q) g = true)
    {Γ : PlaneWeb} (e : h.modelWeb hD r (isWeb_lastWeb hPQ) = Γ) :
    h.modelWeb hD r (isWeb_lastWeb (chainFits_append hPQ).2) = Γ :=
  (h.modelWeb_congr hD r (lastWeb_append P Q g).symm _ _).trans e

/-- **Maps of chains compose by joining them.** -/
theorem modelMap_comp (s : Step) (P : List Step) (t : Step) (Q : List Step) {g : List ℕ}
    (hPQ : chainFits (s :: (P ++ t :: Q)) g = true) {Γ Γ' Γ'' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hPQ) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb (chainFits_append (P := s :: P) hPQ).1) = Γ')
    (e'' : h.modelWeb hD r (isWeb_lastWeb hPQ) = Γ'') :
    h.modelMap hD N r t Q (chainFits_append (P := s :: P) hPQ).2 e'
        (h.modelWeb_append hD r (P := s :: P) hPQ e'') ∘ₗ
        h.modelMap hD N r s P (chainFits_append (P := s :: P) hPQ).1 e e' =
      h.modelMap hD N r s (P ++ t :: Q) hPQ e e'' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (webEquiv (N := N) e).surjective x
  rw [LinearMap.comp_apply, modelMap_apply, modelMap_apply, modelMap_apply, h.chainMap_append hD r,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, webEquiv_webEquiv]

/-- **Chains that agree give one map.** -/
theorem modelMap_eq_of_agree (s : Step) (P : List Step) (s' : Step) (P' : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hP' : chainFits (s' :: P') g = true)
    (hag : agree g (s :: P) (s' :: P') = true) (he : lastWeb (s' :: P') g = lastWeb (s :: P) g)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hb' : ∀ t ∈ s' :: P', ∃ x ∈ t.walk, x.2 = false) {Γ Γ' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ')
    (e'' : h.modelWeb hD r (isWeb_lastWeb hP') = Γ') :
    h.modelMap hD N r s P hP e e' = h.modelMap hD N r s' P' hP' e e'' := by
  subst e e'
  refine LinearMap.ext fun x => ?_
  exact h.chainMap_eq_of_agree hD r s P s' P' hP hP' hag he hb hb' x

/-- **A round trip of the model is an involution.** -/
theorem modelMap_comp_self (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hround : isRoundTrip g (s :: P) = true)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false) {Γ : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ) :
    h.modelMap hD N r s P hP e e' ∘ₗ h.modelMap hD N r s P hP e e' = LinearMap.id := by
  subst e
  have key : ∀ {Γ Γ' : PlaneWeb} (e : Γ' = Γ) (W : SlabFoam Γ Γ') (i : IsDualWeb N Γ)
      (i' : IsDualWeb N Γ') (x : StateSpace N ℤ Γ),
      webEquiv (N := N) e (W.map i i' x) = (e ▸ W).map i i x := by
    intro Γ Γ' e W i i' x
    subst e
    rfl
  have hx : ∀ y, h.modelMap hD N r s P hP rfl e' y =
      (e' ▸ h.modelStack hD r s P hP).map (h.isDualWeb_modelWeb hD r _ N)
        (h.isDualWeb_modelWeb hD r _ N) y := fun y =>
    key e' (h.modelStack hD r s P hP) _ (h.isDualWeb_modelWeb hD r _ N) y
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, hx, hx]
  exact h.map_map_modelStack hD r hP hb hround e' _ x

variable {r} {r' : D.State} {d : Fin D.numCrossings}

/-- **The maps of chains are natural.** -/
theorem outerMap_modelMap (hd : ∀ i, c i ≠ d) (u : D.IsStepAt d r r') (s : Step) (P : List Step)
    {g : List ℕ} (hP : chainFits (s :: P) g = true) (hw : ∀ t ∈ s :: P, t.GoesBothWays)
    {g₁ g₂ : List ℕ} (hg₁ : isWeb g₁ = true) (hg₂ : isWeb g₂ = true) (e₁ : g = g₁)
    (e₂ : lastWeb (s :: P) g = g₂) (x : StateSpace N ℤ (h.modelWeb hD r hg₁)) :
    h.outerMap hD r N hd u hg₂ (h.modelMap hD N r s P hP (h.modelWeb_congr hD r e₁ _ hg₁)
        (h.modelWeb_congr hD r e₂ _ hg₂) x) =
      h.modelMap hD N r' s P hP (h.modelWeb_congr hD r' e₁ _ hg₁)
        (h.modelWeb_congr hD r' e₂ _ hg₂) (h.outerMap hD r N hd u hg₁ x) := by
  subst e₁ e₂
  exact h.outerMap_chainMap hD r hd u s P hP hw x

variable (r) {z z' : D.State}

/-- **A step down at one of the crossings is a chain.** -/
theorem foamMap_eq_modelMap {i : Fin 4} (hpos : D.IsPositive (c i)) {b : Bool}
    (u : D.IsStepAt (c i) z z') {g : List ℕ}
    (hP : chainFits [(⟨squareWalk i, 1, b⟩ : Step)] g = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z') :
    StateSpace.foamMap N ℤ (D.stepFoam u) = h.modelMap hD N r _ [] hP e e' := by
  have := h.neZero_edgeWalk (fits_of_chainFits hP)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (webEquiv (N := N) e).surjective x
  rw [modelMap_apply, chainMap_singleton]
  exact h.webEquiv_stepMap hD r hpos u _ (fits_of_chainFits hP) _ e e' y

section Middle

variable {l : Bool} {t : Fin 3 → Fin D.numCrossings} (ht : D.IsBraidTriangle l t) {i : Fin 4}
  (hw : D.edgeWalk c (digonStep l).walk = D.localWalk t (digonWalk l)) (hi : t 2 = c i)
  (hr : IsMiddleCorner t z') {s : ℕ} (hs : s < 16) (hz : D.modelState c r s = z')
  (hne : ∀ x, x ≠ t 2 → z' x = z x) (hc : (z' (t 2) : ℕ) = z (t 2) + 1)
include hw hs hz

/-- **The pinch is a chain.** -/
theorem pinchMap_eq_modelMap {g : List ℕ} (eg : g = stateWeb s)
    (hP : chainFits [digonStep l, (digonStep l).back] g = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z')
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z') :
    ht.pinchMap N hr hD = h.modelMap hD N r _ _ hP e e' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (webEquiv (N := N) e).surjective x
  rw [modelMap_apply]
  exact (h.webEquiv_chainMap_pinch hD r ht hw hs eg hP hz e e' hr y).symm

include hi

/-- **The retraction is a chain.** -/
theorem retractMap_eq_modelMap {g : List ℕ} (eg : g = stateWeb s) (hpos : D.IsPositive (t 2))
    {b : Bool}
    (hP : chainFits [digonStep l, (digonStep l).back, ⟨squareWalk i, 1, b⟩] g = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z')
    (e₁ : h.modelWeb hD r
      (isWeb_of_chainFits (chainFits_tail (chainFits_tail hP))) = D.resolution z')
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z) :
    ht.retractMap N hr hD hne hc = h.modelMap hD N r _ _ hP e e' := by
  have hP' : chainFits [digonStep l, (digonStep l).back] g = true :=
    (chainFits_append (P := [digonStep l, (digonStep l).back]) (Q := [_]) hP).1
  have step : fallMap N hne hc =
      h.modelMap hD N r _ [] (chainFits_tail (chainFits_tail hP)) e₁ e' := by
    have u : D.IsStepAt (t 2) z' z := ⟨fun x hx => (hne x hx).symm, (if_pos hpos).mpr hc⟩
    rw [← foamMap_stepFoam_eq_fallMap hpos u]
    revert u hpos
    rw [hi]
    exact fun hpos u => h.foamMap_eq_modelMap hD r hpos u _ e₁ e'
  rw [IsBraidTriangle.retractMap, h.pinchMap_eq_modelMap hD r ht hw hr hs hz eg hP' e e₁, step]
  exact h.modelMap_comp hD r (digonStep l) [(digonStep l).back] ⟨squareWalk i, 1, b⟩ [] hP e e₁
    e'

/-- **The section is a chain.** -/
theorem sectionMap_eq_modelMap {g : List ℕ}
    (hg₁ : (⟨riseWalk i, 1, false⟩ : Step).web g = stateWeb s)
    (hP : chainFits [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back] g = true)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z') :
    ht.sectionMap N hr hD hne hc = h.modelMap hD N r _ _ hP e e' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (webEquiv (N := N) e).surjective x
  rw [modelMap_apply]
  exact (h.webEquiv_chainMap_section hD r ht hw hi hs hP hz hg₁ e e' hr hne hc y).symm

/-- **The natural section is the section chain**, if that chain agrees with itself after itself
and the step down between. -/
theorem naturalSection_eq_modelMap {g : List ℕ} {b : Bool}
    (hg₁ : (⟨riseWalk i, 1, false⟩ : Step).web g = stateWeb s)
    (hP : chainFits [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back] g = true)
    (hQ : chainFits [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back,
      ⟨squareWalk i, 1, b⟩, ⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back] g = true)
    (hag : agree g [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back, ⟨squareWalk i, 1, b⟩,
      ⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back]
      [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back] = true)
    (hg : lastWeb [⟨riseWalk i, 1, false⟩, digonStep l, (digonStep l).back,
      ⟨squareWalk i, 1, b⟩] g = g)
    (hpos : D.IsPositive (t 2)) (u : D.IsStepAt (t 2) z' z) (ha : (z' (t 0) : ℕ) = 1)
    (hb : (z' (t 1) : ℕ) = 0)
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = D.resolution z)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = D.resolution z') :
    (ht.naturalSection N hD hpos).G u ha hb = h.modelMap hD N r _ _ hP e e' := by
  let rise : Step := ⟨riseWalk i, 1, false⟩
  let co := digonStep l
  have hlast : lastWeb [rise, co, co.back] (lastWeb [rise, co, co.back, ⟨squareWalk i, 1, b⟩] g) =
      lastWeb [rise, co, co.back] g := congrArg _ hg
  have hR : chainFits ([rise, co, co.back] ++ [⟨squareWalk i, 1, b⟩]) g = true :=
    (chainFits_append (P := [rise, co, co.back, ⟨squareWalk i, 1, b⟩])
      (Q := [rise, co, co.back]) hQ).1
  have hS : chainFits [rise, co, co.back]
      (lastWeb [rise, co, co.back, ⟨squareWalk i, 1, b⟩] g) = true :=
    (chainFits_append (P := [rise, co, co.back, ⟨squareWalk i, 1, b⟩])
      (Q := [rise, co, co.back]) hQ).2
  have hT := (chainFits_append hR).2
  have e₂ : h.modelWeb hD r (isWeb_of_chainFits hS) = D.resolution z :=
    (h.modelWeb_congr hD r hg _ _).trans e
  have e₃ : h.modelWeb hD r (isWeb_lastWeb hQ) = D.resolution z' :=
    (h.modelWeb_congr hD r hlast _ _).trans e'
  show (ht.sectionMap N (IsBraidTriangle.isMiddleCorner_of_step hD hpos u ha hb) hD _ _).comp
    ((fallMap N _ _).comp (ht.sectionMap N _ hD _ _)) = _
  have fall : fallMap N (fun x hx => (u.1 x hx).symm) ((if_pos hpos).mp u.2) =
      h.modelMap hD N r _ [] hT e' e₂ := by
    rw [← foamMap_stepFoam_eq_fallMap hpos u]
    revert u hpos
    rw [hi]
    exact fun hpos u => h.foamMap_eq_modelMap hD r hpos u hT e' e₂
  conv_lhs => enter [2, 2]; rw [h.sectionMap_eq_modelMap hD r ht hw hi _ hs hz _ _ hg₁ hP e e']
  rw [fall, h.sectionMap_eq_modelMap hD r ht hw hi _ hs hz _ _
      (show rise.web (lastWeb [rise, co, co.back, ⟨squareWalk i, 1, b⟩] g) = stateWeb s by
        rw [hg]; exact hg₁) hS e₂ e₃,
    h.modelMap_comp hD r rise [co, co.back] ⟨squareWalk i, 1, b⟩ [] hR e e' e₂]
  refine (h.modelMap_comp hD r rise [co, co.back, ⟨squareWalk i, 1, b⟩] rise [co, co.back] hQ e e₂
    e₃).trans ?_
  refine h.modelMap_eq_of_agree hD r rise _ rise _ hQ hP hag ?_ (fun t ht' => ?_) (fun t ht' => ?_)
    e e₃ e'
  · rw [← hlast]
    exact (lastWeb_append [rise, co, co.back, ⟨squareWalk i, 1, b⟩] [rise, co, co.back] g).symm
  all_goals
    fin_cases ht' <;>
      simp [rise, riseWalk, squareWalk, Step.back] <;>
      (cases l <;> simp [digonStep])

end Middle

end IsBraidWord

end DrawnDiagram

end GlFoam
