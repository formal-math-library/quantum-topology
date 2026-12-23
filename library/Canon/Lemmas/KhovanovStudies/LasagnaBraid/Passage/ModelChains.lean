/-
Maps of the cubes of a placed third move as chains of the local model.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeTerms
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.AgreeHalf
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedCube
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTriple

/-!
# Maps that are chains of the model

A map between two webs over an outer choice of a placed diagram is a chain of the model when a
list of steps gives it.  Such maps compose by joining their lists, are the same when their lists
are, and are equal when their lists agree, or agree beyond a third.  The steps of a placed cube
in both directions, the parts of its middle corner and the turns are chains.

* `KhovanovStudies.LasagnaBraid.IsModelChain`: the maps, with `IsModelChain.comp`,
  `IsModelChain.eq_of_agree` and `IsModelChain.eq_of_agreeBeyond`.
* `KhovanovStudies.LasagnaBraid.placedSection`, `KhovanovStudies.LasagnaBraid.placedRetraction`: the
  section and the retraction at the middle corner of a placed cube.
* `KhovanovStudies.LasagnaBraid.isModelChain_cubeMap`, `KhovanovStudies.LasagnaBraid.isModelChain_up`,
  `KhovanovStudies.LasagnaBraid.isModelChain_turned`: the chains.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A chain fits when its parts fit one after the other. -/
theorem chainFits_append_of : ∀ {P Q : List Step} {g : List ℕ}, chainFits P g = true →
    chainFits Q (lastWeb P g) = true → chainFits (P ++ Q) g = true
  | [], _, _, _, h => h
  | s :: P, Q, g, h, h' => by
    have := chainFits_append_of (P := P) (chainFits_tail (s := s) h) h'
    simp only [List.cons_append, chainFits] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, this⟩

variable {P : Placed} {N : ℕ} {o : Fin P.m → Fin 2}

/-- The steps of the list give the map between the webs over the outer choice. -/
def IsModelChain (P : Placed) (o : Fin P.m → Fin 2) (g : List ℕ) (L : List Step)
    {Γ Γ' : PlaneWeb} (φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') : Prop :=
  ∃ (s : Step) (Q : List Step) (hP : chainFits (s :: Q) g = true)
    (e : P.word.modelWeb P.uncoloured (P.base o) (isWeb_of_chainFits hP) = Γ)
    (e' : P.word.modelWeb P.uncoloured (P.base o) (isWeb_lastWeb hP) = Γ'),
    s :: Q = L ∧ P.word.modelMap P.uncoloured N (P.base o) s Q hP e e' = φ

namespace IsModelChain

variable {g g' : List ℕ} {L L' R : List Step} {Γ Γ' Γ'' : PlaneWeb}
  {φ φ' : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
  {ψ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ''}

/-- **Chains compose by joining them.** -/
theorem comp (hψ : IsModelChain P o g' L' ψ) (hφ : IsModelChain P o g L φ)
    (eg : lastWeb L g = g') : IsModelChain P o g (L ++ L') (ψ ∘ₗ φ) := by
  obtain ⟨t, Q', hQ, f', f'', rfl, rfl⟩ := hψ
  obtain ⟨s, Q, hP, e, e', rfl, rfl⟩ := hφ
  have hR : chainFits (s :: (Q ++ t :: Q')) g = true :=
    chainFits_append_of (P := s :: Q) hP (eg ▸ hQ)
  exact ⟨s, Q ++ t :: Q', hR, e, (P.word.modelWeb_congr P.uncoloured (P.base o)
    ((lastWeb_append (s :: Q) (t :: Q') g).trans (congrArg _ eg)) _ _).trans f'', rfl,
    (P.word.modelMap_comp_of_eq P.uncoloured (P.base o) s Q t Q' hP hQ hR eg e e' f' f'' _).symm⟩

/-- One list gives one map. -/
theorem unique (hφ : IsModelChain P o g L φ) (hφ' : IsModelChain P o g L φ') : φ = φ' := by
  obtain ⟨s, Q, hP, e, e', rfl, rfl⟩ := hφ
  obtain ⟨s', Q', hP', f, f', h, rfl⟩ := hφ'
  cases h
  rfl

/-- **Chains that agree give one map.** -/
theorem eq_of_agree (hφ : IsModelChain P o g L φ) (hφ' : IsModelChain P o g L' φ')
    (hag : agree g L L' = true ∧ lastWeb L' g = lastWeb L g ∧
      ∀ t ∈ L ++ L', t.walk.any (fun x => !x.2) = true) : φ = φ' := by
  obtain ⟨s, Q, hP, e, e', rfl, rfl⟩ := hφ
  obtain ⟨s', Q', hP', f, f', rfl, rfl⟩ := hφ'
  obtain ⟨ha, he, hb⟩ := hag
  exact P.word.modelMap_eq_of_agree P.uncoloured (P.base o) s Q s' Q' hP hP' ha he
    (IsBraidWord.exists_back_of_subset fun t ht => hb t (List.mem_append_left _ ht))
    (IsBraidWord.exists_back_of_subset fun t ht => hb t (List.mem_append_right _ ht)) e e' f'

/-- Chains that agree in packed numbers give one map. -/
theorem eq_of_agreePacked (hφ : IsModelChain P o g L φ) (hφ' : IsModelChain P o g L' φ')
    (hag : agreePacked g L L' = true ∧ lastWeb L' g = lastWeb L g ∧
      ∀ t ∈ L ++ L', t.walk.any (fun x => !x.2) = true) : φ = φ' :=
  hφ.eq_of_agree hφ' ⟨agree_of_agreePacked hag.1, hag.2⟩

/-- **Chains that agree beyond a third** give one map if they do so followed by the third. -/
theorem eq_of_agreeBeyond (hφ : IsModelChain P o g L φ) (hφ' : IsModelChain P o g L' φ')
    (hψ : IsModelChain P o g' R ψ)
    (hag : agreePackedBeyond g L L' R = true ∧ lastWeb L g = g' ∧ lastWeb L' g = g' ∧
      ∀ t ∈ L ++ L' ++ R, t.walk.any (fun x => !x.2) = true)
    (h₀ : ψ ∘ₗ φ = ψ ∘ₗ φ') : φ = φ' := by
  obtain ⟨s, Q, hP, e, e', rfl, rfl⟩ := hφ
  obtain ⟨s', Q', hP', f, f', rfl, rfl⟩ := hφ'
  obtain ⟨t, T, hR, i, i', rfl, rfl⟩ := hψ
  obtain ⟨ha, rfl, he', hb⟩ := hag
  exact modelMap_eq_of_agreeBeyond P.word P.uncoloured (P.base o) s Q s' Q' t T hP hP' hR
    (agreeBeyond_of_agreePackedBeyond ha) he'
    (IsBraidWord.exists_back_of_subset fun u hu =>
      hb u (List.mem_append_left _ (List.mem_append_left _ hu)))
    (IsBraidWord.exists_back_of_subset fun u hu =>
      hb u (List.mem_append_left _ (List.mem_append_right _ hu)))
    (IsBraidWord.exists_back_of_subset fun u hu => hb u (List.mem_append_right _ hu))
    e e' f' i i' h₀

/-- A chain followed by an identification of equal states is that chain. -/
theorem stateCast_comp {z z' : P.E.State} (hz : z = z')
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateModule P.E N ℤ z} (hφ : IsModelChain P o g L φ) :
    IsModelChain P o g L ((stateCast N ℤ hz).toLinearMap ∘ₗ φ) := by
  subst hz
  exact hφ

/-- A chain after an identification of equal states is that chain. -/
theorem comp_stateCast {z z' : P.E.State} (hz : z = z')
    {φ : StateModule P.E N ℤ z' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    (hφ : IsModelChain P o g L φ) :
    IsModelChain P o g L (φ ∘ₗ (stateCast N ℤ hz).toLinearMap) := by
  subst hz
  exact hφ

end IsModelChain

/-- The ways down to a triple edge and up from it are chains. -/
theorem isModelChain_triple (l : Bool) :
    IsModelChain P o (stateWeb (topState l)) [tripleStep l]
        (P.word.tripleDown P.uncoloured N o l) ∧
      IsModelChain P o (tripleWeb l) [(tripleStep l).back]
        (P.word.tripleUp P.uncoloured N o l) :=
  ⟨⟨_, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩

/-- The way between the triple edges is a chain. -/
theorem isModelChain_edge :
    IsModelChain P o (tripleWeb true) [edgeStep 0, edgeStep 1, edgeStep 2]
      (P.word.tripleEdge P.uncoloured N o).toLinearMap :=
  ⟨_, _, _, _, _, rfl, rfl⟩

/-- The steps up of a cube are atoms. -/
theorem leads_rise : ∀ (l : Bool) (i : Fin 3) (x y : BraidCorner), BraidCorner.IsDrop i x y →
    Leads [⟨riseWalk (threeCrossing l i), 1, false⟩] (cornerState l y) (cornerState l x) := by
  refine fun l i x y h => leads_of_suitsThen [([], _)]
    (List.forall_mem_singleton.2 (isAtomOff_crossing.1 _).2) ?_
  revert l i x y
  decide +kernel

variable (l : Bool) {i : Fin 3} {x y : BraidCorner}

/-- The steps down of a cube are chains. -/
theorem isModelChain_cubeMap (h : BraidCorner.IsDrop i x y) :
    IsModelChain P o (stateWeb (cornerState l x)) [dropStep (threeCrossing l i)]
      (cubeMap (hD := P.uncoloured) (e := P.split) (ι := braidThree l) (o := o) N ℤ
        (P.isPositive_three l) h) := by
  have hA := leads_drop l i x y h
  exact ⟨_, _, chainFits_of_atoms _ _ hA.1, P.word.modelWeb_corner P.uncoloured o l x rfl _,
    P.word.modelWeb_corner P.uncoloured o l y hA.2 _, rfl,
    (P.word.cubeMap_eq_modelMap P.uncoloured N o l (P.isPositive_three l) (braidThree_eq l i) h _
      _ _).symm⟩

/-- The membrane up between two local choices is a chain. -/
theorem isModelChain_riseMap {c c' : Fin 5 → Fin 2} {s s' : ℕ} (hc : IsLocal c s)
    (hc' : IsLocal c' s') {j : Fin 4} {a : Fin 5} (ha : a = j.castSucc)
    (h : Leads [⟨riseWalk j, 1, false⟩] s s')
    (hne : ∀ x, x ≠ P.split (.inr a) →
      localState P.uncoloured P.split o c' x = localState P.uncoloured P.split o c x)
    (hval : (localState P.uncoloured P.split o c' (P.split (.inr a)) : ℕ) =
      localState P.uncoloured P.split o c (P.split (.inr a)) + 1) :
    IsModelChain P o (stateWeb s) [⟨riseWalk j, 1, false⟩] (riseMap N hne hval) := by
  subst ha
  have hP := chainFits_of_atoms _ _ h.1
  refine ⟨_, _, hP, web_local hc rfl _ P o, web_local hc' h.2 _ P o, rfl, ?_⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ :=
    (webEquiv (N := N) (web_local hc rfl (isWeb_of_chainFits hP) P o)).surjective x
  have := P.word.neZero_edgeWalk (fits_of_chainFits hP)
  rw [P.word.modelMap_apply, P.word.chainMap_singleton]
  exact (P.word.riseMap_webEquiv P.uncoloured (P.base o) hne hval _ _ _ _ _ y).symm

/-- The steps up of a cube are chains. -/
theorem isModelChain_up (h : BraidCorner.IsDrop i x y) :
    IsModelChain P o (stateWeb (cornerState l y)) [⟨riseWalk (threeCrossing l i), 1, false⟩]
      (placedUp P N l o h) :=
  isModelChain_riseMap (isLocal_corner l y) (isLocal_corner l x) (braidThree_eq l i)
    (leads_rise l i x y h) _ _

/-- The section at the middle corner of a placed cube. -/
def placedSection (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2) :
    PlacedSpace P N l o .a →ₗ[SymPoly N ℤ] PlacedSpace P N l o .ac :=
  (P.word.triangle l).sectionMap N (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o)
    P.uncoloured
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
      (show BraidCorner.IsDrop 2 .ac .a by decide)).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
      (show BraidCorner.IsDrop 2 .ac .a by decide)).2

/-- The retraction at the middle corner of a placed cube. -/
def placedRetraction (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2) :
    PlacedSpace P N l o .ac →ₗ[SymPoly N ℤ] PlacedSpace P N l o .a :=
  (P.word.triangle l).retractMap N (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o)
    P.uncoloured
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
      (show BraidCorner.IsDrop 2 .ac .a by decide)).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
      (show BraidCorner.IsDrop 2 .ac .a by decide)).2

/-- The last crossing of a triangle is a crossing of the word. -/
theorem braidThree_two (l : Bool) : braidThree l 2 = (lastCrossing l).castSucc := by
  rw [braidThree_eq, threeCrossing_two]

/-- The section is a chain. -/
theorem isModelChain_section :
    IsModelChain P o (stateWeb (cornerState l .a)) (sectionSteps l)
      (placedSection P N l o) := by
  obtain ⟨hs, hac, -⟩ := leads_middle l
  obtain ⟨hP, hg₁, hlast, -⟩ := sectionSteps_spec l _ hs
  rw [hac] at hg₁ hlast
  have hc := isLocal_corner l .ac
  exact ⟨_, _, hP, P.word.modelWeb_corner P.uncoloured o l .a rfl _,
    P.word.modelWeb_corner P.uncoloured o l .ac hlast _, rfl,
    (P.word.sectionMap_eq_modelMap P.uncoloured (P.base o) (P.word.triangle l)
      (P.word.edgeWalk_triangle l) (congrArg (fun A => P.split (.inr A)) (braidThree_two l))
      _ hc.1 (P.word.modelState_localState (fun _ => rfl) P.uncoloured o hc.2.1 hc.2.2) _ _ hg₁
      hP _ _).symm⟩

/-- The retraction is a chain. -/
theorem isModelChain_retraction :
    IsModelChain P o (stateWeb (cornerState l .ac))
      [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]
      (placedRetraction P N l o) := by
  have w : ∀ l, chainFits [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]
        (stateWeb (cornerState l .ac)) = true ∧
      lastWeb [digonStep l, (digonStep l).back] (stateWeb (cornerState l .ac)) =
        stateWeb (cornerState l .ac) ∧
      lastWeb [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]
        (stateWeb (cornerState l .ac)) = stateWeb (cornerState l .a) := by
    decide +kernel
  obtain ⟨hP, h₁, hlast⟩ := w l
  have hc := isLocal_corner l .ac
  exact ⟨_, _, hP, P.word.modelWeb_corner P.uncoloured o l .ac rfl _,
    P.word.modelWeb_corner P.uncoloured o l .a hlast _, rfl,
    (P.word.retractMap_eq_modelMap P.uncoloured (P.base o) (P.word.triangle l)
      (P.word.edgeWalk_triangle l) (congrArg (fun A => P.split (.inr A)) (braidThree_two l))
      _ hc.1 (P.word.modelState_localState (fun _ => rfl) P.uncoloured o hc.2.1 hc.2.2) _ _ rfl
      (P.isPositive_three l 2) hP _ (P.word.modelWeb_corner P.uncoloured o l .ac h₁ _) _).symm⟩

/-- **The turned corner and the turned pair are chains.** -/
theorem isModelChain_turned :
    IsModelChain P o (stateWeb (cornerState true .b)) (sectionSteps false ++ [dropStep 1])
        ((P.turns N).b (hD := P.uncoloured) o).toLinearMap ∧
      IsModelChain P o (stateWeb (cornerState true .ab))
        (sectionSteps false ++ [dropStep 1] ++ (sectionSteps true ++ [dropStep 0]))
        ((P.turns N).ab (hD := P.uncoloured) o).toLinearMap := by
  obtain ⟨f₁, w₁, f₂, w₂, f₃, w₃⟩ :
      chainFits (sectionSteps false ++ [dropStep 1]) (stateWeb 2) = true ∧
      lastWeb (sectionSteps false ++ [dropStep 1]) (stateWeb 2) = stateWeb (cornerState false .c) ∧
      chainFits (sectionSteps false ++ [dropStep 1]) (stateWeb 3) = true ∧
      lastWeb (sectionSteps false ++ [dropStep 1]) (stateWeb 3) = stateWeb 9 ∧
      chainFits (sectionSteps true ++ [dropStep 0]) (stateWeb 9) = true ∧
      lastWeb (sectionSteps true ++ [dropStep 0]) (stateWeb 9) =
        stateWeb (cornerState false .bc) := by
    decide +kernel
  set T := P.turns N
  have u₁ := T.step (hD := P.uncoloured) o 1 (l := ![1, 1, 0, 1, 0]) (l' := ![1, 0, 0, 1, 0])
    (by decide)
  have u₂ := T.step (hD := P.uncoloured) o 2 (l := ![1, 0, 1, 1, 0]) (l' := ![1, 0, 0, 1, 0])
    (by decide)
  have h₉ : IsLocal ![1, 0, 0, 1, 0] 9 := by decide
  have k₁ : IsModelChain P o (stateWeb 3) (sectionSteps false ++ [dropStep 1])
      (T.upper.turn (T.step_pqs o) u₁ (PairTurns.val_middle o).2.1.1
        (PairTurns.val_middle o).2.1.2) :=
    ⟨_, _, f₂, P.word.modelWeb_corner P.uncoloured o true .ab rfl _,
      web_local h₉ w₂ _ P o, rfl,
      (P.word.turn_eq_modelMap P.uncoloured N P.isPositive_three o false (s := 3) (by decide)
        (by decide) rfl (j := 1) rfl (T.step_pqs o) u₁ _ _ rfl f₂ _ _).symm⟩
  have k₂ : IsModelChain P o (stateWeb 9) (sectionSteps true ++ [dropStep 0])
      (T.lower.turn u₂ (T.step_prs o) (PairTurns.val_middle o).2.2.1
        (PairTurns.val_middle o).2.2.2) :=
    ⟨_, _, f₃, web_local h₉ rfl _ P o, P.word.modelWeb_corner P.uncoloured o false .bc w₃ _, rfl,
      (P.word.turn_eq_modelMap P.uncoloured N P.isPositive_three o true (s := 9) (by decide)
        (by decide) rfl (j := 0) rfl u₂ (T.step_prs o) _ _ rfl f₃ _ _).symm⟩
  refine ⟨⟨_, _, f₁, P.word.modelWeb_corner P.uncoloured o true .b rfl _,
    P.word.modelWeb_corner P.uncoloured o false .c w₁ _, rfl,
    (P.word.turn_eq_modelMap P.uncoloured N P.isPositive_three o false (s := 2) (by decide)
      (isLocal_corner false .ac).2.1 (isLocal_corner false .ac).2.2 (j := 1) rfl (T.step_qs o)
      (T.step_qs' o) _ _ rfl f₁ _ _).symm⟩, ?_⟩
  exact k₂.comp k₁ w₂

end KhovanovStudies.LasagnaBraid

end
