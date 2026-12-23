/-
The two parts of a map that passes through a born pair of crossings.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Sweep.LoopScalar

/-!
# Passing through a pair of crossings

A map of chains is supported in a relation of states if its components outside the relation
vanish.  Supports compose as relations do.  A map that is born balanced at a pair `X`, `Y` of
crossings of opposite signs, does not lower `X`, keeps `Y` and is read balanced is the sum of the
two chain maps that pass through the pair smoothed and through the pair of webs.

* `FurtherProofs.LasagnaBraid.gate`: the chains at the states in a set.
* `FurtherProofs.LasagnaBraid.IsSupported`: components only inside a relation.
* `FurtherProofs.LasagnaBraid.exists_pairSplit`: the sum of the two parts.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' B B' : DrawnDiagram} {d : ℤ} {i i' i'' : ℤ}

open Classical in
/-- The chains at the states in a set. -/
def gate (D : DrawnDiagram) (P : Set D.State) (i : ℤ) :
    D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i :=
  LinearMap.pi fun r => if r.1 ∈ P then LinearMap.proj r else 0

open Classical in
theorem gate_apply (P : Set D.State) (x : D.Chain N ℤ i) (r : {r : D.State // D.stateDegree r = i}) :
    gate D P i x r = if r.1 ∈ P then x r else 0 := by
  rw [gate, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem gate_mem {P : Set D.State} {j : ℤ} {x : D.Chain N ℤ i} (hx : x ∈ D.chainPart N ℤ i j) :
    gate D P i x ∈ D.chainPart N ℤ i j := by
  intro r hr
  rw [gate_apply]
  split_ifs
  · exact hx r hr
  · exact Submodule.zero_mem _

open Classical in
/-- A map of chains has components only between states that are related. -/
def IsSupported (T : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (R : D.State → D'.State → Prop) : Prop :=
  ∀ (r : {r : D.State // D.stateDegree r = i}) (s : {s : D'.State // D'.stateDegree s = i'})
    (x : StateSpace N ℤ (D.resolution r.1)), ¬R r.1 s.1 → T (Pi.single r x) s = 0

/-- A map supported in no pair of states is zero. -/
theorem IsSupported.eq_zero {T : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'}
    {R : D.State → D'.State → Prop} (h : IsSupported T R) (hR : ∀ r s, ¬R r s) : T = 0 := by
  classical
  refine LinearMap.ext fun y => funext fun s => ?_
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => h r s _ (hR _ _)

/-- A support may be enlarged. -/
theorem IsSupported.mono {T : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'}
    {R R' : D.State → D'.State → Prop} (h : IsSupported T R) (hR : ∀ r s, R r s → R' r s) :
    IsSupported T R' :=
  fun r s x hn => h r s x fun hr => hn (hR _ _ hr)

/-- Supports compose. -/
theorem IsSupported.comp {T : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'}
    {T' : D'.Chain N ℤ i' →ₗ[SymPoly N ℤ] D''.Chain N ℤ i''} {R : D.State → D'.State → Prop}
    {R' : D'.State → D''.State → Prop} (h' : IsSupported T' R') (h : IsSupported T R) :
    IsSupported (T'.comp T) fun r t => ∃ s, R r s ∧ R' s t := by
  classical
  intro r t x hn
  rw [LinearMap.comp_apply, ← Finset.univ_sum_single (T (Pi.single r x)), map_sum,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : R r.1 s.1
  · exact h' s t _ fun ht => hn ⟨s.1, hs, ht⟩
  · rw [h r s x hs, Pi.single_zero, map_zero, Pi.zero_apply]

/-- The gate is supported on the diagonal of its set. -/
theorem isSupported_gate (P : Set D.State) :
    IsSupported (gate (N := N) D P i) fun r s => r = s ∧ r ∈ P := by
  classical
  intro r s x hn
  rw [gate_apply]
  split_ifs with hs
  · exact Pi.single_eq_of_ne (fun e => hn ⟨by rw [e], by rw [← e]; exact hs⟩) _
  · rfl

/-- A chain map is supported where its components are. -/
theorem isSupported_toFun (f : GradedChainMap N D D' d) {R : D.State → D'.State → Prop}
    (hR : ∀ r s, f.component r s ≠ 0 → R r s) : IsSupported (f.toFun i) R := by
  classical
  intro r s x hn
  rw [← component_apply f r.2 s.2 x,
    show f.component r.1 s.1 = 0 from by_contra fun h => hn (hR _ _ h), LinearMap.zero_apply]

/-- The differential is supported on the steps. -/
theorem isSupported_differential :
    IsSupported (D.differential N ℤ i i') fun r s => ∃ c, D.IsStepAt c r s := by
  classical
  intro r s x hn
  rw [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply]
  by_cases ht : t = r
  · subst ht
    rw [DrawnDiagram.transition, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [dif_neg fun h => hn ⟨c, h⟩]
    exact LinearMap.zero_apply _
  · rw [Pi.single_eq_of_ne ht, map_zero]

/-- A step at a crossing raises its degree by one. -/
theorem crossingDegree_of_step {c : Fin D.numCrossings} {r r' : D.State} (h : D.IsStepAt c r r') :
    crossingDegree D c r' = crossingDegree D c r + 1 := by
  have h2 := h.2
  simp only [crossingDegree, DrawnDiagram.crossingSign]
  split_ifs at h2 ⊢ <;> push_cast [h2] <;> omega

/-- A step at another crossing keeps the degree. -/
theorem crossingDegree_of_step_ne {c e : Fin D.numCrossings} {r r' : D.State}
    (h : D.IsStepAt c r r') (he : e ≠ c) : crossingDegree D e r' = crossingDegree D e r := by
  simp only [crossingDegree, h.1 e he]

/-- The states at which two crossings carry the choice `b`. -/
def pairStates (B : DrawnDiagram) (X Y : Fin B.numCrossings) (b : ℕ) : Set B.State :=
  {r | (r X : ℕ) = b ∧ (r Y : ℕ) = b}

/-- The degree of the pair. -/
def pairDegree (B : DrawnDiagram) (X Y : Fin B.numCrossings) (r : B.State) : ℤ :=
  crossingDegree B X r + crossingDegree B Y r

/-- At balanced states of a pair of opposite signs the two choices are equal. -/
theorem choice_eq_of_pairDegree {X Y : Fin B.numCrossings}
    (hXY : B.crossingSign X = -B.crossingSign Y) {r : B.State} (h : pairDegree B X Y r = 0) :
    (r X : ℕ) = r Y := by
  simp only [pairDegree, crossingDegree, DrawnDiagram.crossingSign] at h hXY ⊢
  split_ifs at h hXY <;> omega

/-- A step from a balanced state to a balanced state keeps both choices. -/
theorem choice_eq_of_step {X Y : Fin B.numCrossings} (hne : X ≠ Y) {c : Fin B.numCrossings}
    {r r' : B.State} (h : B.IsStepAt c r r') (hr : pairDegree B X Y r = 0)
    (hr' : pairDegree B X Y r' = 0) : (r' X : ℕ) = r X ∧ (r' Y : ℕ) = r Y := by
  simp only [pairDegree] at hr hr'
  rcases eq_or_ne c X with rfl | hX
  · have h1 := crossingDegree_of_step h
    have h2 := crossingDegree_of_step_ne h hne.symm
    omega
  rcases eq_or_ne c Y with rfl | hY
  · have h1 := crossingDegree_of_step h
    have h2 := crossingDegree_of_step_ne h hne
    omega
  rw [h.1 X hX.symm, h.1 Y hY.symm]
  exact ⟨rfl, rfl⟩

/-- A step from a balanced state does not lower the degree of the pair. -/
theorem pairDegree_nonneg_of_step {X Y : Fin B.numCrossings} (hne : X ≠ Y)
    {c : Fin B.numCrossings} {r r' : B.State} (h : B.IsStepAt c r r')
    (hr : pairDegree B X Y r = 0) : 0 ≤ pairDegree B X Y r' := by
  simp only [pairDegree] at hr ⊢
  rcases eq_or_ne c X with rfl | hX
  · have h1 := crossingDegree_of_step h
    have h2 := crossingDegree_of_step_ne h hne.symm
    omega
  rcases eq_or_ne c Y with rfl | hY
  · have h1 := crossingDegree_of_step h
    have h2 := crossingDegree_of_step_ne h hne
    omega
  have h1 := crossingDegree_of_step_ne h hX.symm
  have h2 := crossingDegree_of_step_ne h hY.symm
  omega

variable {X Y : Fin B.numCrossings} {X' Y' : Fin B'.numCrossings}
  {f : GradedChainMap N D B 0} {g : GradedChainMap N B B' 0} {k : GradedChainMap N B' D' 0}

set_option maxHeartbeats 800000 in
-- the chains are products of state spaces, whose instances are slow to unify
/-- The part of a map through a pair that passes at one choice of the pair. -/
theorem exists_pairPart (hne : X ≠ Y)
    (hXY : B.crossingSign X = -B.crossingSign Y)
    (hf : ∀ r s, f.component r s ≠ 0 → pairDegree B X Y s = 0)
    (hk : ∀ s r, k.component s r ≠ 0 → pairDegree B' X' Y' s = 0)
    (hgX : IsMonotone (crossingDegree B X) (crossingDegree B' X') g.component)
    (hgY : ∀ r s, g.component r s ≠ 0 → crossingDegree B' Y' s = crossingDegree B Y r) (b : ℕ) :
    ∃ S : GradedChainMap N D D' 0, ∀ i, S.toFun i = (k.toFun i).comp ((g.toFun i).comp
      ((gate B (pairStates B X Y b) i).comp (f.toFun i))) := by
  have key : ∀ i i', ((k.toFun i').comp (g.toFun i')).comp
      (((B.differential N ℤ i i').comp (gate B (pairStates B X Y b) i) -
        (gate B (pairStates B X Y b) i').comp (B.differential N ℤ i i')).comp (f.toFun i)) = 0 := by
    intro i i'
    have hkg : IsSupported ((k.toFun i').comp (g.toFun i'))
        fun s _ => pairDegree B X Y s ≤ 0 := by
      refine ((isSupported_toFun k (R := fun s _ => pairDegree B' X' Y' s = 0) hk).comp
        (isSupported_toFun g (R := fun r s => crossingDegree B X r ≤ crossingDegree B' X' s ∧
          crossingDegree B' Y' s = crossingDegree B Y r)
          fun r s h => ⟨hgX.le h, hgY r s h⟩)).mono ?_
      rintro r t ⟨s, ⟨h1, h2⟩, h3⟩
      simp only [pairDegree] at h3 ⊢
      omega
    refine (hkg.comp ((IsSupported.comp (R' := fun r s => (∃ c, B.IsStepAt c r s) ∧
        ¬((r ∈ pairStates B X Y b) ↔ s ∈ pairStates B X Y b)) ?_
      (isSupported_toFun f (R := fun _ s => pairDegree B X Y s = 0) hf)))).eq_zero ?_
    · intro r s x hn
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Pi.sub_apply]
      by_cases hst : ∃ c, B.IsStepAt c r.1 s.1
      · have hiff := not_not.1 fun h => hn ⟨hst, h⟩
        classical
        rw [gate_apply]
        have e : gate B (pairStates B X Y b) i (Pi.single r x) =
            if r.1 ∈ pairStates B X Y b then Pi.single r x else 0 := funext fun t => by
          rw [gate_apply]
          by_cases ht : t = r
          · subst ht
            split_ifs <;> rfl
          · split_ifs <;> simp [Pi.single_eq_of_ne ht]
        rw [e]
        by_cases hr : r.1 ∈ pairStates B X Y b
        · rw [if_pos hr, if_pos (hiff.1 hr), sub_self]
        · rw [if_neg hr, if_neg fun h => hr (hiff.2 h), map_zero, Pi.zero_apply, sub_zero]
      · have h1 := ((isSupported_differential (D := B) (i' := i')).comp
          (isSupported_gate (pairStates B X Y b))) r s x fun h => by
            obtain ⟨t, ⟨rfl, -⟩, ht⟩ := h
            exact hst ht
        have h2 := ((isSupported_gate (pairStates B X Y b)).comp
          (isSupported_differential (D := B) (i := i))) r s x fun h => by
            obtain ⟨t, ht, rfl, -⟩ := h
            exact hst ht
        rw [LinearMap.comp_apply] at h1 h2
        rw [h1, h2, sub_zero]
    · rintro r t ⟨s', ⟨s, hs, ⟨c, hc⟩, hmem⟩, hle⟩
      obtain ⟨hX, hY⟩ :=
        choice_eq_of_step hne hc hs (le_antisymm hle (pairDegree_nonneg_of_step hne hc hs))
      have hs' := choice_eq_of_pairDegree hXY hs
      refine hmem ?_
      simp only [pairStates, Set.mem_ofPred_eq, hX, hY]
  refine ⟨⟨fun i => (k.toFun i).comp ((g.toFun i).comp
    ((gate B (pairStates B X Y b) i).comp (f.toFun i))), fun i i' => ?_, fun i j x hx => ?_⟩,
    fun _ => rfl⟩
  · refine LinearMap.ext fun x => ?_
    have e := LinearMap.congr_fun (key i i') x
    have ek := fun y => LinearMap.congr_fun (k.comm i i') y
    have eg := fun y => LinearMap.congr_fun (g.comm i i') y
    have ef := LinearMap.congr_fun (f.comm i i') x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply,
      sub_eq_zero] at e ek eg ef ⊢
    rw [ek, eg, e, ef]
  · have h1 := k.shifts i _ _
      (g.shifts i _ _ (gate_mem (P := pairStates B X Y b) (f.shifts i j x hx)))
    simpa using h1

set_option maxHeartbeats 800000 in
-- the chains are products of state spaces, whose instances are slow to unify
/-- **The two parts of a map through a pair.**  Born balanced, not lowered at `X`, exact at `Y`
and read balanced, the map is the sum of the part through the pair smoothed and the part through
the pair of webs. -/
theorem exists_pairSplit (hB : B.IsUncoloured) (hne : X ≠ Y)
    (hXY : B.crossingSign X = -B.crossingSign Y)
    (hf : ∀ r s, f.component r s ≠ 0 → pairDegree B X Y s = 0)
    (hk : ∀ s r, k.component s r ≠ 0 → pairDegree B' X' Y' s = 0)
    (hgX : IsMonotone (crossingDegree B X) (crossingDegree B' X') g.component)
    (hgY : ∀ r s, g.component r s ≠ 0 → crossingDegree B' Y' s = crossingDegree B Y r) :
    ∃ S P : GradedChainMap N D D' 0,
      (∀ i, (k.toFun i).comp ((g.toFun i).comp (f.toFun i)) = S.toFun i + P.toFun i) ∧
      (∀ i, S.toFun i = (k.toFun i).comp ((g.toFun i).comp
        ((gate B (pairStates B X Y 0) i).comp (f.toFun i)))) ∧
      ∀ i, P.toFun i = (k.toFun i).comp ((g.toFun i).comp
        ((gate B (pairStates B X Y 1) i).comp (f.toFun i))) := by
  obtain ⟨S, hS⟩ := exists_pairPart hne hXY hf hk hgX hgY 0
  obtain ⟨P, hP⟩ := exists_pairPart hne hXY hf hk hgX hgY 1
  refine ⟨S, P, fun i => ?_, hS, hP⟩
  rw [hS, hP, ← LinearMap.comp_add, ← LinearMap.comp_add, ← LinearMap.add_comp]
  congr 2
  refine LinearMap.ext fun x => funext fun r => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, gate_apply, gate_apply]
  by_cases hbal : pairDegree B X Y r.1 = 0
  · have e := choice_eq_of_pairDegree hXY hbal
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hB r.1 X) with h | h
    · rw [if_pos (show r.1 ∈ pairStates B X Y 0 from ⟨h, e.symm.trans h⟩),
        if_neg fun h1 : r.1 ∈ pairStates B X Y 1 => zero_ne_one (h.symm.trans h1.1), add_zero]
    · rw [if_neg fun h1 : r.1 ∈ pairStates B X Y 0 => zero_ne_one (h1.1.symm.trans h),
        if_pos (show r.1 ∈ pairStates B X Y 1 from ⟨h, e.symm.trans h⟩), zero_add]
  · have hx : f.toFun i x r = 0 := by
      rw [toFun_apply_eq_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show f.component s.1 r.1 = 0 from by_contra fun h => hbal (hf _ _ h),
        LinearMap.zero_apply]
    rw [hx]
    split_ifs <;> simp

end FurtherProofs.LasagnaBraid
