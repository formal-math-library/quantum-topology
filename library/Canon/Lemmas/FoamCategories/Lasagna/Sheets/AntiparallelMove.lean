/-
The chain maps of a standard antiparallel second move with plain pieces.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiDual
import Canon.Lemmas.FloerLinks.Reidemeister.AntiMoveMaps
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.AntiparallelSheets

/-!
# Plain maps of an antiparallel second move

Wherever the standard antiparallel bigon replaces the straight strands, the chain maps are given by
one list of pieces each way.  Between the choices oriented in the disc there is one piece of two
discs, into and out of both crossings thick a membrane, and the other parts are zero.

* `FloerLinks.StandardAntiBigon.proj₁_eq`: the map out of both crossings smoothed.
* `FloerLinks.StandardAntiBigon.forth`, `FloerLinks.StandardAntiBigon.back`: the pieces.
* `FloerLinks.StandardAntiBigon.forth_eq_nil_or`,
  `FloerLinks.StandardAntiBigon.back_eq_nil_or`: apart from the discs each piece is made of two
  sheets.
* `FloerLinks.StandardAntiBigon.exists_isHomotopyInverse`: the chain maps.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc)

variable {N : ℕ} {l : Bool}

/-- **Out of both crossings smoothed the projection is the saddle turned over after the cap.** -/
theorem proj₁_eq (hN : 2 ≤ N) (i : Surrounding l)
    (m : CurlMaps N (AntiSquare.circleTransition N i.straightened i.uncoloured)
      (fun o o' => splitTransition i.uncoloured i.straightened.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      fun o o' => splitTransition i.uncoloured i.straightened.split N ℤ (o, ![0, 1]) (o', ![0, 1]))
    (K : i.straightened.LocalSquares i.uncoloured N) (o : Fin i.bottom.numCrossings → Fin 2)
    (saddle : StateSpace N ℤ (AntiSquare.circleWeb i.straightened i.uncoloured o)
      →ₗ[SymPoly N ℤ] StateSpace N ℤ
        (i.bottom.resolution (AntiSquare.straightChoice i.straightened i.uncoloured o)))
    (hb : (K.corners o).back₁ = m.backLeft o)
    (hf : (K.corners o).first₂ = riseMap N
      (AntiSquare.choice_thick i.straightened i.uncoloured o).1.1
      (AntiSquare.choice_thick i.straightened i.uncoloured o).1.2)
    (hinto : (K.corners o).into =
      AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) o)
    (hout : (K.corners o).out =
      AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) o)
    (hcap : m.cap = AntiSquare.circleCap N i.straightened i.uncoloured)
    (hdown : m.down o = fallMap N
      (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive o).1
      (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive o).2)
    (hpinch : (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) o).comp
        (AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) o) = -LinearMap.id)
    (hdual : (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) o).comp
        (riseMap N (AntiSquare.choice_thick i.straightened i.uncoloured o).1.1
          (AntiSquare.choice_thick i.straightened i.uncoloured o).1.2) =
      saddle.comp ((AntiSquare.circleCap N i.straightened i.uncoloured 0 o).comp (fallMap N
        (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive o).1
        (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_positive o).2))) :
    (K.corners o).proj₁ = saddle.comp (AntiSquare.circleCap N i.straightened i.uncoloured 0 o) := by
  refine LinearMap.ext fun x => ?_
  have pinch := fun y => LinearMap.congr_fun hpinch y
  have dual := fun y => LinearMap.congr_fun hdual y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at pinch dual
  rw [← hdown, ← hcap] at dual
  simp only [BigonSquare.proj₁, LinearMap.comp_apply, LinearMap.neg_apply, hinto, hout, hf, hb,
    pinch, neg_neg, dual]
  rw [← hcap]
  congr 1
  simp only [CurlMaps.backLeft, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine (Finset.sum_eq_single 0 (fun a _ ha => ?_)
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)).trans ?_
  · rw [m.cap_down_quadCupComb hN (show 0 < N - 1 by omega), if_neg ha]
  · rw [m.cap_down_quadCupComb hN (show 0 < N - 1 by omega), if_pos rfl]

open Classical in
/-- The pieces from the strands to the bigon: into both crossings smoothed the saddle with a cup
above it, into both thick a membrane. -/
noncomputable def forth (N : ℕ) (l : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun s s' =>
  if s = 0 ∧ s' = 0 then [foldTerm N l] else if s' 0 = 1 ∧ s' 1 = 1 then [upTerm N l] else []

open Classical in
/-- The pieces from the bigon to the strands: out of both crossings smoothed a cap with the saddle
turned over above it, out of both thick a membrane with the opposite sign. -/
noncomputable def back (N : ℕ) (l : Bool) : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N) := fun s s' =>
  if s = 0 ∧ s' = 0 then [unfoldTerm N l]
  else if s 0 = 1 ∧ s 1 = 1 then [scaleTerm (-1) (downTerm N l)] else []

/-- Between the choices oriented in the disc there is one piece each way. -/
theorem forth_back_zero : forth N l 0 0 = [foldTerm N l] ∧ back N l 0 0 = [unfoldTerm N l] :=
  ⟨if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩⟩

/-- **Every other part of the map from the strands to the bigon is one piece made of two sheets**,
or zero. -/
theorem forth_eq_nil_or {s s' : ℕ → ℕ} (h : (s, s') ≠ (0, 0)) : forth N l s s' = [] ∨
    ∃ T : LocalTerm N, forth N l s s' = [T] ∧ (T.coeff = 1 ∨ T.coeff = -1) ∧ T.dots = [] ∧
      ∃ t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ)), HasRun T.pieces t t' IsPreconnected := by
  unfold forth
  rw [if_neg fun e => h (Prod.ext e.1 e.2)]
  split_ifs
  · exact .inr ⟨_, rfl, .inl rfl, rfl, _, _, hasRun_upTerm⟩
  · exact .inl rfl

/-- **Every other part of the map from the bigon to the strands is, up to sign, one piece made of
two sheets**, or zero. -/
theorem back_eq_nil_or {s s' : ℕ → ℕ} (h : (s, s') ≠ (0, 0)) : back N l s s' = [] ∨
    ∃ T : LocalTerm N, back N l s s' = [T] ∧ (T.coeff = 1 ∨ T.coeff = -1) ∧ T.dots = [] ∧
      ∃ t t' : Fin 2 → Set ((ℝ × ℝ) × (ℝ × ℝ)), HasRun T.pieces t t' IsPreconnected := by
  unfold back
  rw [if_neg fun e => h (Prod.ext e.1 e.2)]
  split_ifs
  · exact .inr ⟨_, rfl, .inr (mul_one _), rfl, _, _, hasRun_downTerm (N := N)⟩
  · exact .inl rfl

section Inner

variable {E E' : DrawnDiagram} {m : ℕ}

/-- The strands leave no choices inside. -/
theorem innerState_strands (hs : SameInside (strands l) E disc 0 m) (r : E.State) :
    innerState E m r = 0 :=
  funext fun c => dif_neg (by have := numCrossings_strands hs; omega)

/-- **The pieces for the choices `a` at the bigon.** -/
theorem forth_back_innerState (hA : AgreeOutside E E' disc m)
    (hs : SameInside (strands l) E disc 0 m) (hs' : SameInside (bigon l false) E' disc 0 m)
    (r : E.State) (o : Fin E.numCrossings → Fin 2) (a : Fin 2 → Fin 2) :
    forth N l (innerState E m r)
        (innerState E' m (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a)) =
      (if a = ![0, 0] then [foldTerm N l] else if a = ![1, 1] then [upTerm N l] else []) ∧
    back N l (innerState E' m (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a))
        (innerState E m r) =
      if a = ![0, 0] then [unfoldTerm N l]
      else if a = ![1, 1] then [scaleTerm (-1) (downTerm N l)] else [] := by
  have hm' := numCrossings_bigon hs'
  set s := innerState E' m (AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a)
  have inner : ∀ c : Fin 2, s c = a c := fun c =>
    (dif_pos (by omega)).trans (val_choice_crossingAt hA hs hs' o a c)
  have smooth : s = 0 ↔ a = ![0, 0] := by
    refine ⟨fun h => funext fun c => Fin.ext ?_, fun h => funext fun c => ?_⟩
    · rw [← inner, h]
      fin_cases c <;> rfl
    · by_cases hc : c < 2
      · refine (inner ⟨c, hc⟩).trans ?_
        rw [h]
        have key : ∀ c : Fin 2, ((![0, 0] : Fin 2 → Fin 2) c : ℕ) = 0 := by decide
        exact key _
      · exact dif_neg (by omega)
  have thick : s 0 = 1 ∧ s 1 = 1 ↔ a = ![1, 1] := by
    have key : ∀ a : Fin 2 → Fin 2, (a 0 : ℕ) = 1 ∧ (a 1 : ℕ) = 1 ↔ a = ![1, 1] := by decide
    rw [← key, ← inner, ← inner]
    rfl
  simp only [forth, back, innerState_strands hs, true_and, and_true, smooth, thick]

/-- **Resolutions that agree outside** come from the choices there and two more at the bigon. -/
theorem exists_choices (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
    (hs' : SameInside (bigon l false) E' disc 0 m) {r : E.State} {R : E'.State}
    (h : SameOuter E E' m r R) : ∃ (o : Fin E.numCrossings → Fin 2) (a : Fin 2 → Fin 2),
      AntiSquare.straightChoice (straightening hA hs hs') hA.2.2.2.2.1 o = r ∧
        AntiSquare.choice (straightening hA hs hs') hA.2.2.2.2.1 o a = R := by
  have hu := (straightening hA hs hs').colour_eq hA.2.2.2.2.1
  obtain ⟨⟨o, b⟩, rfl⟩ := (splitState hu (Equiv.sumEmpty (Fin E.numCrossings) (Fin 0))).surjective r
  obtain ⟨⟨o', a⟩, rfl⟩ :=
    (splitState hA.2.2.2.2.1 (straightening hA hs hs').split).surjective R
  obtain rfl : b = Fin.elim0 := funext fun b => b.elim0
  obtain rfl : o' = o := funext fun b => Fin.ext <|
    (AntiSquare.val_choice_crossing (straightening hA hs hs') hA.2.2.2.2.1 o' a b).symm.trans
      ((h b _ (val_outerCrossing hs hs' b).symm (numCrossings_strands hs ▸ b.isLt)).symm.trans
        (val_splitState hu (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0) (.inl b)))
  exact ⟨o', a, rfl, rfl⟩

end Inner

set_option maxHeartbeats 4000000 in
-- the families of local complexes are large terms to unify
/-- **The maps of a standard antiparallel second move are made of these pieces**, whatever lies
outside. -/
theorem exists_isHomotopyInverse (hN : 2 ≤ N) {E E' : DrawnDiagram} {m : ℕ}
    (hA : AgreeOutside E E' disc m) (hs : SameInside (strands l) E disc 0 m)
    (hs' : SameInside (bigon l false) E' disc 0 m) :
    ∃ (F : GradedChainMap N E E' 0) (G : GradedChainMap N E' E 0),
      IsLocalMapWith disc m (forth N l) F ∧ IsLocalMapWith disc m (back N l) G ∧
        F.IsHomotopyInverse G := by
  have hpinch : ∀ i : Surrounding l,
      (AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) i.choices).comp
        (AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) i.choices) =
        -LinearMap.id := fun i =>
    AntiSquare.straightDown_comp_straightUp i.straightened i.uncoloured (stepThick i) hN i.choices
  let i₀ : Surrounding l := ⟨E, E', m, hA, hs, hs', fun _ => 0⟩
  obtain ⟨mL, mR, K, hcc, hsteps, ⟨h₁, h₂, h₃, h₄⟩, hb₁, hb₂, hinto, hout, hfirst, hlast⟩ :=
    AntiSquare.exists_localSquares i₀.straightened i₀.uncoloured (stepThick i₀) hN (N := N)
  have hm : E.numCrossings = m := numCrossings_strands hs
  have hcrossA : ((crossingAt hs' 0 : Fin E'.numCrossings) : ℕ) = E.numCrossings := by
    simp [crossingAt, level, hm]
  have hcrossB : ((crossingAt hs' 1 : Fin E'.numCrossings) : ℕ) = E.numCrossings + 1 := by
    simp [crossingAt, level, hm]
  obtain ⟨F, G, hFG, hzero, hval⟩ := FoamCat.exists_isHomotopyInverse_antiBigon i₀.straightened
    i₀.uncoloured K h₁ h₂ h₃ h₄ (fun d => val_outerCrossing hs hs' d) hcrossA hcrossB
  have hu := i₀.straightened.colour_eq i₀.uncoloured
  let eD : Fin E.numCrossings ⊕ Fin 0 ≃ Fin E.numCrossings := Equiv.sumEmpty _ _
  have states : ∀ r : E.State, ∃ o, splitState hu eD (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, a⟩, rfl⟩ := (splitState hu eD).surjective r
    exact ⟨o, by rw [show a = Fin.elim0 from funext fun b => b.elim0]⟩
  have outer : ∀ (o o' : Fin E.numCrossings → Fin 2) a,
      SameOuter E E' m (splitState hu eD (o, Fin.elim0))
        (splitState i₀.uncoloured i₀.straightened.split (o', a)) ↔ o' = o := fun o o' a => by
    constructor
    · intro h
      funext b
      have := h b _ (val_outerCrossing hs hs' b).symm (hm ▸ b.isLt)
      exact Fin.ext ((AntiSquare.val_choice_crossing i₀.straightened i₀.uncoloured o' a
        b).symm.trans (this.symm.trans (val_splitState hu eD (o, Fin.elim0) (.inl b))))
    · rintro rfl
      exact sameOuter_choice hA hs hs' o' a
  refine ⟨F, G, isLocalMapWith_of_isPieceSum (fun r R h => ?_) (fun r R h => ?_),
    isLocalMapWith_of_isPieceSum (fun R r h => ?_) (fun R r h => ?_), hFG⟩
  all_goals
    obtain ⟨o, rfl⟩ := states r
    obtain ⟨⟨o', a⟩, rfl⟩ := (splitState i₀.uncoloured i₀.straightened.split).surjective R
    obtain ⟨eF, eG⟩ :=
      forth_back_innerState (N := N) hA hs hs' (splitState hu eD (o, Fin.elim0)) o' a
  · exact (hzero o o' a fun q => h ((outer o o' a).2 q.1)).1
  · obtain rfl := (outer o o' a).1 h
    let i : Surrounding l := ⟨E, E', m, hA, hs, hs', o'⟩
    refine cast (congrArg (fun L => IsPieceSum disc L _) eF.symm) ?_
    split_ifs with h₀ h₁
    · subst h₀
      rw [(hval o').1, incl₁_eq hN i₀ mR K o' (saddleMap N i) (hb₂ o') (hlast o') (hinto o')
        hcc.2.2.1 (hsteps.2.2.1 o')
        (fallMap_comp_straightUp i.agree i.inside i.inside' i.choices)]
      exact isPieceSum_foldTerm i
    · subst h₁
      rw [(hval o').2.1, BigonSquare.incl₂, hinto]
      exact isPieceSum_upTerm i
    · rw [(hzero o' o' a fun q => q.2.elim h₀ h₁).1]
      exact IsPieceSum.nil
  · exact (hzero o o' a fun q =>
      h (FoamCat.StandardBigon.sameOuter_comm.2 ((outer o o' a).2 q.1))).2
  · obtain rfl := (outer o o' a).1 (FoamCat.StandardBigon.sameOuter_comm.1 h)
    let i : Surrounding l := ⟨E, E', m, hA, hs, hs', o'⟩
    refine cast (congrArg (fun L => IsPieceSum disc L _) eG.symm) ?_
    split_ifs with h₀ h₁
    · subst h₀
      rw [(hval o').2.2.1, proj₁_eq hN i₀ mL K o' (saddleBack N i) (hb₁ o') (hfirst o') (hinto o')
        (hout o') hcc.2.1 (hsteps.2.1 o') (hpinch i) (straightDown_comp_riseMap i)]
      exact isPieceSum_unfoldTerm i
    · subst h₁
      have e : (K.corners o').proj₂ =
          -AntiSquare.straightDown N i.straightened i.uncoloured (stepThick i) i.choices := by
        refine LinearMap.ext fun x => ?_
        rw [BigonSquare.proj₂, hinto, hout]
        exact LinearMap.congr_fun (hpinch i) _
      rw [(hval o').2.2.2, e]
      exact (isPieceSum_downTerm i).neg
    · rw [(hzero o' o' a fun q => q.2.elim h₀ h₁).2]
      exact IsPieceSum.nil

end StandardAntiBigon

end FloerLinks
