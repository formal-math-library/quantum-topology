/-
The matrix of a second Reidemeister move in zips, unzips and digons.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.BigonRound
import Canon.Lemmas.FloerLinks.InnerMoves.CutMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.BigonComponents
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMiddleMaps

/-!
# The source's matrices of a second move

Two strands that run the same way are replaced by a standard bigon, whatever lies outside the disc.
The source gives the chain maps as matrices.  Between the resolutions without thick edges there is
the identity, and into the one with two thick edges a zip after which a digon is opened, with the
sign that belongs to the order of the crossings.  Such chain maps exist, and they are maps of the
move.

* `FoamCat.HasSecondMatrix`: the matrices.
* `FoamCat.exists_hasSecondMatrix`: they are those of chain maps.
* `FoamCat.HasSecondMatrix.isReidemeisterMap`: **these are maps of the move.**
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks KhovanovStudies.LasagnaBraid

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open StandardBigon

variable {N : ℕ}

/-- The map of a step at a negative crossing is the map up. -/
theorem foamMap_stepFoam_eq_riseMap {D : DrawnDiagram} {c : Fin D.numCrossings} {r r' : D.State}
    (hc : ¬D.IsPositive c) (u : D.IsStepAt c r r') :
    StateSpace.foamMap N ℤ (D.stepFoam u) = riseMap N u.1 ((if_neg hc).mp u.2) := by
  rw [stepFoam, dif_neg hc]
  rfl

variable (m : ℕ) {D : DrawnDiagram} {t u : D.State}

/-- The map opens a digon on the thick edge at one of the crossings `m` and `m + 1`, which form a
bigon: a zip at the other one, after which the digon between the two thick edges is closed and
opened. -/
def OpensDigon
    (φ : StateSpace N ℤ (D.resolution t) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution u)) : Prop :=
  ∃ (a b c : Fin D.numCrossings) (h : D.IsParallelBigon a b) (hD : ∀ x, D.colour x = 1)
    (ha : (u a : ℕ) = 1) (hb : (u b : ℕ) = 1) (hne : ∀ d, d ≠ c → u d = t d)
    (hc : (u c : ℕ) = t c + 1), (a : ℕ) = m ∧ (b : ℕ) = m + 1 ∧ (c = a ∨ c = b) ∧
      φ = h.bigonPinchMap N hD ha hb ∘ₗ riseMap N hne hc

/-- The map closes such a digon: the reverse, with an unzip at the end. -/
def ClosesDigon
    (φ : StateSpace N ℤ (D.resolution u) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution t)) : Prop :=
  ∃ (a b c : Fin D.numCrossings) (h : D.IsParallelBigon a b) (hD : ∀ x, D.colour x = 1)
    (ha : (u a : ℕ) = 1) (hb : (u b : ℕ) = 1) (hne : ∀ d, d ≠ c → u d = t d)
    (hc : (u c : ℕ) = t c + 1), (a : ℕ) = m ∧ (b : ℕ) = m + 1 ∧ (c = a ∨ c = b) ∧
      φ = fallMap N hne hc ∘ₗ h.bigonPinchMap N hD ha hb

variable {m}

/-- **The unzip at one edge of an opened digon undoes it.** -/
theorem OpensDigon.unzip_comp {c : Fin D.numCrossings} (unzip : D.IsStepAt c u t)
    {φ : StateSpace N ℤ (D.resolution t) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution u)}
    (h : OpensDigon m φ) : StateSpace.foamMap N ℤ (D.stepFoam unzip) ∘ₗ φ = .id := by
  obtain ⟨a, b, c', h, hD, ha, hb, hne, hc, -, -, hcc, rfl⟩ := h
  obtain rfl : c' = c := by
    by_contra q
    rw [unzip.1 _ q] at hc
    exact absurd hc (Nat.succ_ne_self _).symm
  have hp : D.IsPositive c' := by
    by_contra hn
    have := (if_neg hn).mp unzip.2
    omega
  rw [foamMap_stepFoam_eq_fallMap hp, ← LinearMap.comp_assoc]
  exact h.roundMap_eq_id hD ha hb hcc hne hc

/-- **A digon that is closed undoes the zip before it.** -/
theorem ClosesDigon.comp_zip {c : Fin D.numCrossings} (zip : D.IsStepAt c t u)
    {φ : StateSpace N ℤ (D.resolution u) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution t)}
    (h : ClosesDigon m φ) : φ ∘ₗ StateSpace.foamMap N ℤ (D.stepFoam zip) = .id := by
  obtain ⟨a, b, c', h, hD, ha, hb, hne, hc, -, -, hcc, rfl⟩ := h
  obtain rfl : c' = c := by
    by_contra q
    rw [zip.1 _ q] at hc
    exact absurd hc (Nat.succ_ne_self _).symm
  have hn : ¬D.IsPositive c' := fun hp => by
    have := (if_pos hp).mp zip.2
    omega
  rw [foamMap_stepFoam_eq_riseMap hn]
  exact h.roundMap_eq_id hD ha hb hcc hne hc

variable {E E' : DrawnDiagram}

/-- The maps `f` and `g` have the source's matrices of a second move that makes a bigon of two
strands which run the same way, and back.  The bigon is formed by the two last crossings of `E'`,
and whatever lies outside the disc is kept. -/
structure HasSecondMatrix (m : ℕ) (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0) :
    Prop where
  /-- The diagrams are the same outside the disc. -/
  agreeOutside : AgreeOutside E E' disc m
  /-- Inside there are two strands. -/
  sameInside_strands : SameInside strands E disc 0 m
  /-- They are replaced by a bigon. -/
  sameInside_bigon : ∃ pos, SameInside (bigon pos) E' disc 0 m
  /-- Between the resolutions without thick edges there are identity foams. -/
  identity : ∀ r s, SameOuter E E' m r s → innerState E' m s 0 = 0 → innerState E' m s 1 = 0 →
    (∃ W, IsTraceFoam .refl W ∧ f.component r s = StateSpace.foamMap N ℤ W) ∧
    ∃ W, IsTraceFoam .refl W ∧ g.component s r = StateSpace.foamMap N ℤ W
  /-- Into the resolution with two thick edges there is minus the sign of the first crossing times
  the zip of the complex after which a digon is opened. -/
  opens : ∀ {r s t u} {a c : Fin E'.numCrossings} (zip : E'.IsStepAt c s t)
    {φ : StateSpace N ℤ (E'.resolution t) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution u)},
    SameOuter E E' m r s → innerState E' m s 0 = 0 → innerState E' m s 1 = 0 → (a : ℕ) = m →
      m ≤ (c : ℕ) → OpensDigon m φ → f.component r u = (-E'.crossingSign a) •
        φ ∘ₗ StateSpace.foamMap N ℤ (E'.stepFoam zip) ∘ₗ f.component r s
  /-- Out of it there is this sign times the reverse. -/
  closes : ∀ {r s t u} {a c : Fin E'.numCrossings} (unzip : E'.IsStepAt c t s)
    {φ : StateSpace N ℤ (E'.resolution u) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution t)},
    SameOuter E E' m r s → innerState E' m s 0 = 0 → innerState E' m s 1 = 0 → (a : ℕ) = m →
      m ≤ (c : ℕ) → ClosesDigon m φ → g.component u r = E'.crossingSign a •
        g.component s r ∘ₗ StateSpace.foamMap N ℤ (E'.stepFoam unzip) ∘ₗ φ
  /-- There are no other entries. -/
  eq_zero : ∀ r s, ¬(SameOuter E E' m r s ∧ innerState E' m s 0 = innerState E' m s 1) →
    f.component r s = 0 ∧ g.component s r = 0

section Bigon

variable {pos : Bool} {D : DrawnDiagram} (hs : SameInside (bigon pos) D disc 0 m)
  (hf : FitsDisc D disc m) (hD : ∀ x, D.colour x = 1) (e : Fin m ⊕ Fin 2 ≃ Fin D.numCrossings)
  (hec : ∀ c, e (.inr c) = crossingIndex hs c) (he : ∀ b, (e (.inl b) : ℕ) = b) {o : Fin m → Fin 2}
  {t u : D.State}

/-- A state that differs at one crossing of the bigon from one with given choices. -/
theorem eq_splitState_update {l l' : Fin 2 → Fin 2} {i : Fin 2}
    (h : ∀ d, d ≠ e (.inr i) → t d = splitState hD e (o, l) d)
    (hi : (t (e (.inr i)) : ℕ) = l' i) (hl : ∀ j, j ≠ i → l' j = l j) :
    t = splitState hD e (o, l') := by
  funext d
  refine Fin.ext ?_
  obtain ⟨z, rfl⟩ := e.surjective d
  by_cases hz : z = .inr i
  · subst hz
    rw [hi, val_splitState]
    rfl
  · rw [h _ fun q => hz (e.injective q), val_splitState, val_splitState]
    rcases z with b | j
    · rfl
    · exact congrArg Fin.val (hl j fun q => hz (q ▸ rfl)).symm

include he in
/-- The crossings from `m` on are those of the bigon. -/
theorem exists_eq_inr {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) : ∃ i, e (.inr i) = c := by
  obtain ⟨z | i, rfl⟩ := e.surjective c
  · exact absurd z.2 (not_lt.2 (hc.trans_eq (he z)))
  · exact ⟨i, rfl⟩

include hec in
/-- The crossing of the bigon that is positive. -/
theorem isPositive_inr_iff (i : Fin 2) : D.IsPositive (e (.inr i)) ↔ i = posIndex pos := by
  rw [hec, (exists_crossing hs _).2]
  revert i
  cases pos <;> simp [posIndex]

include hf hec in
/-- **The corner map up opens a digon.** -/
theorem opensDigon_cornerUp (i : Fin 2) (o : Fin m → Fin 2) : OpensDigon m
    ((isParallelBigon' hs hf).cornerUp N hD e (hec 0) (hec 1) i o) :=
  ⟨_, _, e (.inr i), isParallelBigon' hs hf, hD, _, _, (splitState_update hD e i o).1,
    (splitState_update hD e i o).2, rfl, rfl, IsParallelBigon.corner_eq e (hec 0) (hec 1) i,
    (isParallelBigon' hs hf).cornerUp_eq hD e (hec 0) (hec 1) i o⟩

include hf hec in
/-- **The corner map down closes a digon.** -/
theorem closesDigon_cornerDown (i : Fin 2) (o : Fin m → Fin 2) : ClosesDigon m
    ((isParallelBigon' hs hf).cornerDown N hD e (hec 0) (hec 1) i o) :=
  ⟨_, _, e (.inr i), isParallelBigon' hs hf, hD, _, _, (splitState_update hD e i o).1,
    (splitState_update hD e i o).2, rfl, rfl, IsParallelBigon.corner_eq e (hec 0) (hec 1) i,
    (isParallelBigon' hs hf).cornerDown_eq hD e (hec 0) (hec 1) i o⟩

include hec in
/-- From one crossing smoothed there is only one step to a state with both thick. -/
theorem eq_splitState_thick {c : Fin D.numCrossings} {i : Fin 2} {u : D.State}
    (hc : c = crossingIndex hs 0 ∨ c = crossingIndex hs 1) (h₀ : (u (crossingIndex hs 0) : ℕ) = 1)
    (h₁ : (u (crossingIndex hs 1) : ℕ) = 1)
    (hne : ∀ d, d ≠ c → u d = splitState hD e (o, oneSmooth i) d)
    (h : (u c : ℕ) = splitState hD e (o, oneSmooth i) c + 1) :
    c = e (.inr i) ∧ u = splitState hD e (o, fun _ => 1) := by
  have hu : ∀ j, (u (e (.inr j)) : ℕ) = 1 := fun j => by
    rw [hec]
    fin_cases j <;> assumption
  obtain ⟨j, rfl⟩ : ∃ j, e (.inr j) = c := by
    rcases hc with rfl | rfl
    exacts [⟨0, hec 0⟩, ⟨1, hec 1⟩]
  rw [hu, val_splitState] at h
  obtain rfl : j = i := by
    by_contra q
    simp only [Sum.elim_inr] at h
    rw [← (step_thick i).1 j q] at h
    exact absurd h (by decide)
  exact ⟨rfl, eq_splitState_update hD e hne ((hu j).trans rfl) fun d hd => (step_thick j).1 d hd⟩

end Bigon

section Matrix

variable {pos : Bool} {f : GradedChainMap N E E' 0} {g : GradedChainMap N E' E 0}

/-- The sign of the first crossing of the bigon. -/
theorem crossingSign_first (hs : SameInside (bigon pos) E' disc 0 m)
    {a : Fin E'.numCrossings} (ha : (a : ℕ) = m) : E'.crossingSign a = bif pos then 1 else -1 := by
  obtain rfl : a = crossingIndex hs 0 := Fin.ext ha
  have h := (exists_crossing hs 0).2
  cases pos
  · exact if_neg fun q => absurd (h.1 q) (by decide)
  · exact if_pos (h.2 (by decide))

-- the state spaces at the resolutions are slow to unify
set_option maxHeartbeats 1000000 in
/-- **The pieces of a standard bigon make the source's matrices.** -/
theorem hasSecondMatrix_bigon (hA : AgreeOutside E E' disc m)
    (hs : SameInside strands E disc 0 m)
    (hs' : SameInside (bigon pos) E' disc 0 m)
    (hF : IsLocalMapWith disc m (forth N pos) f) (hG : IsLocalMapWith disc m (back N pos) g) :
    HasSecondMatrix m f g := by
  have hu : ∀ x, E.colour x = 1 := hA.2.2.2.1
  have hu' : ∀ x, E'.colour x = 1 := hA.2.2.2.2.1
  have hf' : FitsDisc E' disc m := hA.2.2.2.2.2.2.1
  have hm : m = E.numCrossings := by
    have h : (0 : ℕ) + m = E.numCrossings + 0 := hs.2.1
    omega
  obtain ⟨eD, hD⟩ : ∃ eD : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings, ∀ b, (eD (.inl b) : ℕ) = b :=
    ⟨finSumFinEquiv.trans (finCongr hm), fun _ => rfl⟩
  obtain ⟨e, he, hec⟩ : ∃ e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings, (∀ b, (e (.inl b) : ℕ) = b) ∧
      ∀ c, e (.inr c) = crossingIndex hs' c :=
    ⟨finSumFinEquiv.trans (finCongr (numCrossings_bigon hs').symm), fun _ => rfl, fun _ => rfl⟩
  have outer := sameOuter_iff hu hu' eD e hD he
  have inner := innerState_splitState hs' hu' e hec
  have split : ∀ r : E.State, ∃ o, splitState hu eD (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu eD).surjective r
    exact ⟨o, congrArg (fun l => splitState hu eD (o, l)) (funext fun b => b.elim0)⟩
  have smooth : ∀ {r : E.State} {s : E'.State}, SameOuter E E' m r s → innerState E' m s 0 = 0 →
      innerState E' m s 1 = 0 → ∃ o, splitState hu eD (o, Fin.elim0) = r ∧
        splitState hu' e (o, fun _ => 0) = s := fun {r s} hrs h₀ h₁ => by
    obtain ⟨o, rfl⟩ := split r
    obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
    obtain rfl := (outer o o' l).1 hrs
    refine ⟨o', rfl, congrArg (fun l => splitState hu' e (o', l)) (funext fun i => ?_)⟩
    rw [(inner o' l).1] at h₀
    rw [(inner o' l).2] at h₁
    fin_cases i
    exacts [(Fin.ext h₀).symm, (Fin.ext h₁).symm]
  have straight := fun o => exists_straight hA hs hs' (N := N) ((outer o o fun _ => 0).2 rfl)
    fun c => (val_splitState_crossingIndex hs' hu' e hec o (fun _ => 0) c).trans rfl
  refine ⟨hA, hs, ⟨pos, hs'⟩, fun r s hrs h₀ h₁ => ?_, ?_, ?_, fun r s h => ?_⟩
  · obtain ⟨o, rfl, rfl⟩ := smooth hrs h₀ h₁
    obtain ⟨parent, hsub, -, supp, straight, unstraight⟩ := straight o
    obtain ⟨V, hV, hVe⟩ := exists_traceFoam_back hsub
    exact ⟨⟨_, (InnerMoves.isTraceFoam_straight hsub).1,
      (forth_component hA hs' hu hu' eD e hD he hec hF o supp straight).1⟩,
      V, hV, (back_component hA hs' hu hu' eD e hD he hec hG o unstraight).1.trans (hVe N).symm⟩
  · intro r s t u a c zip φ hrs h₀ h₁ ha hc hφ
    obtain ⟨o, rfl, rfl⟩ := smooth hrs h₀ h₁
    obtain ⟨i, rfl⟩ := exists_eq_inr e he hc
    have hn : ¬E'.IsPositive (e (.inr i)) := fun hp => by
      have h := (if_pos hp).mp zip.2
      rw [val_splitState] at h
      exact absurd h (Nat.succ_ne_zero _).symm
    obtain rfl : i = negIndex pos :=
      (by decide : ∀ (pos : Bool) (i : Fin 2), i ≠ posIndex pos → i = negIndex pos) pos i
        (mt (isPositive_inr_iff hs' e hec i).2 hn)
    obtain rfl : t = splitState hu' e (o, oneSmooth (posIndex pos)) :=
      eq_splitState_update hu' e zip.1 (by
        rw [(if_neg hn).mp zip.2, val_splitState]
        cases pos <;> rfl) (by cases pos <;> decide)
    obtain ⟨x, y, z, h, hD', hx, hy, hne, hz, hxm, hym, hzz, rfl⟩ := hφ
    obtain rfl : x = crossingIndex hs' 0 := Fin.ext hxm
    obtain rfl : y = crossingIndex hs' 1 := Fin.ext hym
    obtain ⟨rfl, rfl⟩ := eq_splitState_thick hs' hu' e hec hzz hx hy hne hz
    obtain ⟨parent, hsub, -, supp, straight, unstraight⟩ := straight o
    obtain ⟨f₀, f₁⟩ := forth_component hA hs' hu hu' eD e hD he hec hF o supp straight
    rw [crossingSign_first hs' ha, foamMap_stepFoam_eq_riseMap hn, f₀]
    refine LinearMap.ext fun v => (f₁ v).trans ?_
    rw [(by decide +kernel : ∀ pos : Bool,
      -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
        outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) = -bif pos then 1 else -1) pos,
      (isParallelBigon' hs' hf').cornerUp_eq]
    rfl
  · intro r s t u a c unzip φ hrs h₀ h₁ ha hc hφ
    obtain ⟨o, rfl, rfl⟩ := smooth hrs h₀ h₁
    obtain ⟨i, rfl⟩ := exists_eq_inr e he hc
    have hp : E'.IsPositive (e (.inr i)) := by
      by_contra hn
      have h := (if_neg hn).mp unzip.2
      rw [val_splitState] at h
      exact absurd h (Nat.succ_ne_zero _).symm
    obtain rfl := (isPositive_inr_iff hs' e hec i).1 hp
    obtain rfl : t = splitState hu' e (o, oneSmooth (negIndex pos)) :=
      eq_splitState_update hu' e (fun d hd => (unzip.1 d hd).symm) (by
        rw [(if_pos hp).mp unzip.2, val_splitState]
        cases pos <;> rfl) (by cases pos <;> decide)
    obtain ⟨x, y, z, h, hD', hx, hy, hne, hz, hxm, hym, hzz, rfl⟩ := hφ
    obtain rfl : x = crossingIndex hs' 0 := Fin.ext hxm
    obtain rfl : y = crossingIndex hs' 1 := Fin.ext hym
    obtain ⟨rfl, rfl⟩ := eq_splitState_thick hs' hu' e hec hzz hx hy hne hz
    obtain ⟨parent, hsub, -, supp, straight, unstraight⟩ := straight o
    obtain ⟨g₀, g₁⟩ := back_component hA hs' hu hu' eD e hD he hec hG o unstraight
    rw [crossingSign_first hs' ha, foamMap_stepFoam_eq_fallMap hp, g₀]
    refine LinearMap.ext fun v => (g₁ v).trans ?_
    rw [(by decide +kernel : ∀ pos : Bool,
      -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
        outerSign (posIndex pos) (oneSmooth (negIndex pos))) = bif pos then 1 else -1) pos,
      (isParallelBigon' hs' hf').cornerDown_eq]
    rfl
  · obtain ⟨o, rfl⟩ := split r
    obtain ⟨⟨o', l⟩, rfl⟩ := (splitState hu' e).surjective s
    have h' : ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1)) := by
      rintro ⟨rfl, hl⟩
      refine h ⟨(outer o' o' l).2 rfl, ?_⟩
      rw [(inner o' l).1, (inner o' l).2]
      rcases hl with rfl | rfl <;> rfl
    exact ⟨forth_component_eq_zero hs' hu hu' eD e hD he hec hF h',
      back_component_eq_zero hs' hu hu' eD e hD he hec hG h'⟩

-- the state spaces at the resolutions are slow to unify
set_option maxHeartbeats 1000000 in
/-- **The matrices determine the maps.** -/
theorem HasSecondMatrix.component_eq {f' : GradedChainMap N E E' 0} {g' : GradedChainMap N E' E 0}
    (h : HasSecondMatrix m f g) (h' : HasSecondMatrix m f' g') (r : E.State) (s : E'.State) :
    f.component r s = f'.component r s ∧ g.component s r = g'.component s r := by
  obtain ⟨pos, hs'⟩ := h.sameInside_bigon
  have hu' : ∀ x, E'.colour x = 1 := h.agreeOutside.2.2.2.2.1
  have hf' : FitsDisc E' disc m := h.agreeOutside.2.2.2.2.2.2.1
  obtain ⟨e, hec⟩ : ∃ e : Fin m ⊕ Fin 2 ≃ Fin E'.numCrossings,
      ∀ c, e (.inr c) = crossingIndex hs' c :=
    ⟨finSumFinEquiv.trans (finCongr (numCrossings_bigon hs').symm), fun _ => rfl⟩
  by_cases hr : SameOuter E E' m r s ∧ innerState E' m s 0 = innerState E' m s 1
  swap
  · exact ⟨(h.eq_zero r s hr).1.trans (h'.eq_zero r s hr).1.symm,
      (h.eq_zero r s hr).2.trans (h'.eq_zero r s hr).2.symm⟩
  have smooth : ∀ {s : E'.State}, SameOuter E E' m r s → innerState E' m s 0 = 0 →
      innerState E' m s 1 = 0 →
        f.component r s = f'.component r s ∧ g.component s r = g'.component s r := by
    intro s hrs h₀ h₁
    obtain ⟨⟨W, hW, e₁⟩, V, hV, e₂⟩ := h.identity r s hrs h₀ h₁
    obtain ⟨⟨W', hW', e₁'⟩, V', hV', e₂'⟩ := h'.identity r s hrs h₀ h₁
    exact ⟨e₁.trans ((Trace.foamMap_eq_of_isTraceFoam _ hW hW').trans e₁'.symm),
      e₂.trans ((Trace.foamMap_eq_of_isTraceFoam _ hV hV').trans e₂'.symm)⟩
  obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hu' e).surjective s
  have inner := innerState_splitState hs' hu' e hec o
  obtain ⟨hrs, hl⟩ := hr
  rw [(inner l).1, (inner l).2] at hl
  rcases (by omega : ((l 0 : ℕ) = 0 ∧ (l 1 : ℕ) = 0) ∨ ((l 0 : ℕ) = 1 ∧ (l 1 : ℕ) = 1)) with hl | hl
  · exact smooth hrs ((inner l).1.trans hl.1) ((inner l).2.trans hl.2)
  obtain rfl : l = fun _ => 1 := by
    funext i
    fin_cases i
    exacts [Fin.ext hl.1, Fin.ext hl.2]
  have hrs' : SameOuter E E' m r (splitState hu' e (o, fun _ => 0)) := fun c c' hcc hc => by
    rw [hrs c c' hcc hc]
    obtain ⟨b | i, rfl⟩ := e.surjective c'
    · rw [val_splitState, val_splitState]
      rfl
    · rw [hec] at hcc
      exact absurd hc (not_lt.2 (hcc ▸ Nat.le_add_right _ _))
  have le : ∀ i, m ≤ (e (.inr i) : ℕ) := fun i => by
    rw [hec]
    exact Nat.le_add_right _ _
  have ha : (e (.inr 0) : ℕ) = m := by
    rw [hec]
    rfl
  have hp := (isPositive_inr_iff hs' e hec (posIndex pos)).2 rfl
  have hn := mt (isPositive_inr_iff hs' e hec (negIndex pos)).1 (posIndex_ne pos).symm
  have up := splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
    (step_smooth (posIndex_ne pos)).2.1
  have down := splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
    (step_smooth (posIndex_ne pos).symm).2.1
  have zip : E'.IsStepAt (e (.inr (negIndex pos))) (splitState hu' e (o, fun _ => 0))
    (splitState hu' e (o, oneSmooth (posIndex pos))) := ⟨up.1, (if_neg hn).mpr up.2⟩
  have unzip : E'.IsStepAt (e (.inr (posIndex pos)))
      (splitState hu' e (o, oneSmooth (negIndex pos))) (splitState hu' e (o, fun _ => 0)) :=
    ⟨fun d hd => (down.1 d hd).symm, (if_pos hp).mpr down.2⟩
  have opens := opensDigon_cornerUp (N := N) hs' hf' hu' e hec (posIndex pos) o
  have closes := closesDigon_cornerDown (N := N) hs' hf' hu' e hec (negIndex pos) o
  have key := smooth hrs' (inner fun _ => 0).1 (inner fun _ => 0).2
  constructor
  · rw [h.opens zip hrs' (inner _).1 (inner _).2 ha (le _) opens,
      h'.opens zip hrs' (inner _).1 (inner _).2 ha (le _) opens, key.1]
  · rw [h.closes unzip hrs' (inner _).1 (inner _).2 ha (le _) closes,
      h'.closes unzip hrs' (inner _).1 (inner _).2 ha (le _) closes, key.2]

/-- **There are chain maps with the source's matrices**, whatever lies outside the disc. -/
theorem exists_hasSecondMatrix (hA : AgreeOutside E E' disc m) (hs : SameInside strands E disc 0 m)
    (hs' : SameInside (bigon pos) E' disc 0 m) :
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0), HasSecondMatrix m f g :=
  have ⟨f, g, hf, hg, _⟩ := exists_isHomotopyInverse hA hs hs'
  ⟨f, g, hasSecondMatrix_bigon hA hs hs' hf hg⟩

/-- Maps with these matrices are made of the pieces of the standard bigon. -/
theorem HasSecondMatrix.isLocalMapWith (h : HasSecondMatrix m f g)
    (hs' : SameInside (bigon pos) E' disc 0 m) :
    IsLocalMapWith disc m (forth N pos) f ∧ IsLocalMapWith disc m (back N pos) g := by
  have hs := h.sameInside_strands
  obtain ⟨F, G, hF, hG, -⟩ := exists_isHomotopyInverse (N := N) h.agreeOutside hs hs'
  have key := h.component_eq (hasSecondMatrix_bigon h.agreeOutside hs hs' hF hG)
  refine ⟨fun r s => ?_, fun s r => ?_⟩
  · rw [(key r s).1]
    exact hF r s
  · rw [(key r s).2]
    exact hG s r

/-- **The source's matrices of a second move are maps of the move**, whatever lies outside the
disc. -/
theorem HasSecondMatrix.isReidemeisterMap (h : HasSecondMatrix m f g) :
    IsReidemeisterMap disc f ∧ IsReidemeisterMap disc g :=
  have ⟨_, hs'⟩ := h.sameInside_bigon
  isReidemeisterMap_bigon h.agreeOutside (h.isLocalMapWith hs').1 (h.isLocalMapWith hs').2
    h.sameInside_strands hs'

/-- **They are inverse up to homotopy.** -/
theorem HasSecondMatrix.isHomotopyInverse (h : HasSecondMatrix m f g) : f.IsHomotopyInverse g := by
  obtain ⟨pos, hs'⟩ := h.sameInside_bigon
  have hA := h.agreeOutside
  obtain ⟨F, G, hF, hG, hFG⟩ := exists_isHomotopyInverse (N := N) hA h.sameInside_strands hs'
  obtain ⟨hf, hg⟩ := h.isLocalMapWith hs'
  rwa [eq_of_isLocalMapWith hA.1 hA.2.1.isClosed hf hF,
    eq_of_isLocalMapWith hA.1 hA.2.1.isClosed hg hG]

end Matrix

end FoamCat
