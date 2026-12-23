/-
The colour entries of maps of chains and of parts, and parts that split over the roots.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SmoothPart

/-!
# Split parts

A family of linear maps of the chains of two diagrams has entries between coloured resolutions,
and composites become products.  A map of parts has its entries between the states of the parts
and commutes with the steps among them.  It is split if, over the rational functions of the
roots, it has an inverse after it up to a homotopy inside the part.  Maps with a left inverse are
split, split maps compose and stay split under homotopy, and a split map of whole complexes has
an entry from each survivor to some survivor.

* `KhovanovStudies.LasagnaBraid.chainEntries`, `familyEntries`: the entries.
* `KhovanovStudies.LasagnaBraid.familyEntries_comm`: a map of parts commutes with the steps.
* `KhovanovStudies.LasagnaBraid.IsSplitPart`: split parts, with `comp`, `of_isHomotopic` and
  `of_isLeftInvertible`.
* `KhovanovStudies.LasagnaBraid.exists_survivor_entry_of_split`: **an entry at a survivor.**
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' : DrawnDiagram} {P : Set D.State} {P' : Set D'.State}
  {P'' : Set D''.State} {i i' i'' : ℤ}

/-- The component of a map of chains between two resolutions. -/
def chainComponent (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (r : {r : D.State // D.stateDegree r = i}) (s : {s : D'.State // D'.stateDegree s = i'}) :
    StateSpace N ℤ (D.resolution r.1) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution s.1) :=
  (LinearMap.proj s).comp (φ.comp (LinearMap.single (SymPoly N ℤ)
    (fun t : {t : D.State // D.stateDegree t = i} => StateSpace N ℤ (D.resolution t.1)) r))

/-- The entries of a map of chains between coloured resolutions of the two degrees. -/
def chainEntries (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    Matrix (Coloured N D) (Coloured N D') (RatFunInt N) := fun x y =>
  if hx : D.stateDegree x.1 = i then
    if hy : D'.stateDegree y.1 = i' then
      mapEntries (chainComponent φ ⟨x.1, hx⟩ ⟨y.1, hy⟩) x.2 y.2
    else 0
  else 0

/-- There are no entries outside the two degrees. -/
theorem chainEntries_eq_zero (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    {x : Coloured N D} {y : Coloured N D'}
    (h : D.stateDegree x.1 ≠ i ∨ D'.stateDegree y.1 ≠ i') : chainEntries φ x y = 0 := by
  rcases h with h | h
  · exact dif_neg h
  · rw [chainEntries]
    split_ifs <;> rfl

/-- The components of a composite are composed like matrices. -/
theorem chainComponent_comp (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (ψ : D'.Chain N ℤ i' →ₗ[SymPoly N ℤ] D''.Chain N ℤ i'')
    (r : {r : D.State // D.stateDegree r = i}) (t : {t : D''.State // D''.stateDegree t = i''}) :
    chainComponent (ψ.comp φ) r t = ∑ s, (chainComponent ψ s t).comp (chainComponent φ r s) := by
  classical
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sum_apply, chainComponent, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply]
  conv_lhs => rw [← Finset.univ_sum_single (φ (Pi.single r v)), map_sum, Finset.sum_apply]

/-- **Composites are products.** -/
theorem chainEntries_comp (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i')
    (ψ : D'.Chain N ℤ i' →ₗ[SymPoly N ℤ] D''.Chain N ℤ i'') :
    chainEntries (ψ.comp φ) = chainEntries φ * chainEntries ψ := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  by_cases hx : D.stateDegree x.1 = i
  swap
  · rw [chainEntries_eq_zero _ (.inl hx)]
    exact (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left
      (chainEntries_eq_zero _ (.inl hx)) _).symm
  by_cases hz : D''.stateDegree z.1 = i''
  swap
  · rw [chainEntries_eq_zero _ (.inr hz)]
    exact (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _
      (chainEntries_eq_zero _ (.inr hz))).symm
  rw [chainEntries, dif_pos hx, dif_pos hz, chainComponent_comp, mapEntries_sum, Matrix.sum_apply,
    Fintype.sum_sigma, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun s => D'.stateDegree s = i')) fun s _ hs => ?_]
  · refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (Finset.sum_subtype _ (fun s => by simp) _).symm
    rw [mapEntries_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [chainEntries, dif_pos hx, dif_pos s.2, chainEntries, dif_pos s.2, dif_pos hz]
  · exact Finset.sum_eq_zero fun δ _ => mul_eq_zero_of_left
      (chainEntries_eq_zero _ (.inr fun e => hs (by simp [e]))) _

/-- The entries of a sum. -/
theorem chainEntries_add (φ ψ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    chainEntries (φ + ψ) = chainEntries φ + chainEntries ψ := by
  ext x y
  rw [Matrix.add_apply]
  simp only [chainEntries]
  split_ifs with hx hy
  · have hadd : ∀ A B : StateSpace N ℤ (D.resolution x.1) →ₗ[SymPoly N ℤ]
        StateSpace N ℤ (D'.resolution y.1), mapEntries (A + B) = mapEntries A + mapEntries B :=
      fun A B => mapEntries_eq fun v γ' => by
        simp only [LinearMap.add_apply, map_add, Pi.add_apply, Matrix.add_apply, mul_add,
          Finset.sum_add_distrib, ← stateVector_map]
    rw [show chainComponent (φ + ψ) ⟨x.1, hx⟩ ⟨y.1, hy⟩ = chainComponent φ ⟨x.1, hx⟩ ⟨y.1, hy⟩ +
      chainComponent ψ ⟨x.1, hx⟩ ⟨y.1, hy⟩ from LinearMap.ext fun v => rfl, hadd, Matrix.add_apply]
  all_goals rw [add_zero]

open Classical in
/-- The entries of the gate. -/
theorem chainEntries_gate (x y : Coloured N D) :
    chainEntries (gate (N := N) D P i) x y =
      if D.stateDegree x.1 = i ∧ x.1 ∈ P ∧ x = y then 1 else 0 := by
  rw [chainEntries]
  by_cases hx : D.stateDegree x.1 = i
  swap
  · rw [dif_neg hx, if_neg fun h => hx h.1]
  rw [dif_pos hx]
  obtain ⟨r, γ⟩ := x
  obtain ⟨s, δ⟩ := y
  by_cases hrs : r = s ∧ r ∈ P
  · obtain ⟨rfl, hP⟩ := hrs
    rw [dif_pos hx, mapEntries_eq (M := 1) fun v γ' => by
      simp [chainComponent, gate_apply, hP, Matrix.one_apply]]
    by_cases hγ : γ = δ
    · subst hγ
      rw [Matrix.one_apply_eq, if_pos ⟨hx, hP, rfl⟩]
    · rw [Matrix.one_apply_ne hγ, if_neg fun h => hγ (by simpa using h.2.2)]
  · rw [if_neg fun h => hrs ⟨congrArg Sigma.fst h.2.2, h.2.1⟩]
    split_ifs with hy
    · rw [show chainComponent (gate (N := N) D P i) ⟨r, hx⟩ ⟨s, hy⟩ = 0 from
        LinearMap.ext fun v => isSupported_gate P ⟨r, hx⟩ ⟨s, hy⟩ v hrs, mapEntries_zero]
      rfl
    · rfl

/-- The entries of the differential are the steps between the two degrees. -/
theorem chainEntries_differential (x y : Coloured N D) (hx : D.stateDegree x.1 = i)
    (hy : D.stateDegree y.1 = i') :
    chainEntries (D.differential N ℤ i i') x y = (∑ c, stepEntries N D c) x y := by
  rw [chainEntries, dif_pos hx, dif_pos hy, sum_stepEntries_apply]
  refine congrFun (congrFun (congrArg mapEntries (LinearMap.ext fun v => ?_)) x.2) y.2
  simp only [chainComponent, DrawnDiagram.differential, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  classical
  rw [Finset.sum_eq_single ⟨x.1, hx⟩ (fun t _ ht => by rw [Pi.single_eq_of_ne ht, map_zero])
    (by simp), Pi.single_eq_same]

/-- A step entry that is not zero raises the degree by one. -/
theorem stateDegree_of_sum_stepEntries {x y : Coloured N D}
    (h : (∑ c, stepEntries N D c) x y ≠ 0) : D.stateDegree y.1 = D.stateDegree x.1 + 1 := by
  rw [Matrix.sum_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine D.stateDegree_step (c := c) (by_contra fun hs => hc ?_)
  simp only [stepEntries]
  rw [dif_neg hs]

/-- The entries of a family of maps of chains that keep the degree. -/
def familyEntries (F : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i) :
    Matrix (Coloured N D) (Coloured N D') (RatFunInt N) :=
  fun x y => chainEntries (F (D.stateDegree x.1)) x y

/-- Outside one degree there are no entries of the map there. -/
theorem chainEntries_family (F : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i)
    {x : Coloured N D} {y : Coloured N D'} (hx : D.stateDegree x.1 = i) :
    chainEntries (F i) x y = familyEntries F x y := by
  subst hx
  rfl

/-- The matrix of a chain map is that of its family. -/
theorem familyEntries_toFun (f : GradedChainMap N D D' 0) :
    familyEntries f.toFun = componentEntries f := by
  ext x y
  simp only [familyEntries, chainEntries, componentEntries, dif_pos, GradedChainMap.component]
  split_ifs with h
  · rfl
  · rw [mapEntries_zero]
    rfl

/-- Composites of families are products. -/
theorem familyEntries_comp (F : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i)
    (G : ∀ i, D'.Chain N ℤ i →ₗ[SymPoly N ℤ] D''.Chain N ℤ i) :
    familyEntries (fun i => (G i).comp (F i)) = familyEntries F * familyEntries G := by
  ext x z
  rw [familyEntries, chainEntries_comp, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : D'.stateDegree w.1 = D.stateDegree x.1
  · rw [chainEntries_family G hw]
    rfl
  · rw [familyEntries, chainEntries_eq_zero _ (.inr hw), zero_mul, zero_mul]

/-- The entries of the gate at a set of states. -/
def gateEntries (N : ℕ) (D : DrawnDiagram) (P : Set D.State) :
    Matrix (Coloured N D) (Coloured N D) (RatFunInt N) :=
  familyEntries fun i => gate D P i

/-- The steps among the states of a part. -/
def partSteps (N : ℕ) (D : DrawnDiagram) (P : Set D.State) :
    Matrix (Coloured N D) (Coloured N D) (RatFunInt N) :=
  gateEntries N D P * (∑ c, stepEntries N D c) * gateEntries N D P

/-- The gate at all states. -/
theorem gateEntries_univ : gateEntries N D Set.univ = 1 := by
  classical
  ext x y
  simp [gateEntries, familyEntries, chainEntries_gate, Matrix.one_apply]

/-- The steps among all states. -/
theorem partSteps_univ : partSteps N D Set.univ = ∑ c, stepEntries N D c := by
  rw [partSteps, gateEntries_univ, Matrix.one_mul, Matrix.mul_one]

/-- The gate before a map of parts changes nothing. -/
theorem gate_mul_familyEntries (u : PartMap N D D' P P' 0) :
    gateEntries N D P * familyEntries u.toFun = familyEntries u.toFun := by
  rw [gateEntries, ← familyEntries_comp]
  exact congrArg familyEntries (funext u.comp_gate)

/-- The gate after a map of parts changes nothing. -/
theorem familyEntries_mul_gate (u : PartMap N D D' P P' 0) :
    familyEntries u.toFun * gateEntries N D' P' = familyEntries u.toFun := by
  rw [gateEntries, ← familyEntries_comp]
  exact congrArg familyEntries (funext u.gate_comp)

/-- The entries of a cut are those of the map between the gates. -/
theorem familyEntries_cut (f : GradedChainMap N D D' 0) (u : PartMap N D D' P P' 0)
    (hu : ∀ i, u.toFun i = (gate D' P' i).comp ((f.toFun i).comp (gate D P i))) :
    familyEntries u.toFun =
      gateEntries N D P * componentEntries f * gateEntries N D' P' := by
  rw [gateEntries, gateEntries, ← familyEntries_toFun, ← familyEntries_comp,
    ← familyEntries_comp]
  exact congrArg familyEntries (funext hu)

/-- The entries of a family of maps that lower the degree by one. -/
def lowerEntries (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    Matrix (Coloured N D) (Coloured N D') (RatFunInt N) :=
  fun x y => chainEntries (h (D.stateDegree x.1) (D.stateDegree x.1 - 1)) x y

/-- The differential, then a family that lowers the degree. -/
theorem familyEntries_differential_lower
    (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    familyEntries (fun i => (h (i + 1) i).comp (D.differential N ℤ i (i + 1))) =
      (∑ c, stepEntries N D c) * lowerEntries h := by
  ext x y
  rw [familyEntries, chainEntries_comp, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : D.stateDegree w.1 = D.stateDegree x.1 + 1
  · rw [chainEntries_differential x w rfl hw, lowerEntries, hw, add_sub_cancel_right]
  · rw [chainEntries_eq_zero _ (.inr hw), zero_mul,
      not_not.1 fun e : (∑ c, stepEntries N D c) x w ≠ 0 => hw (stateDegree_of_sum_stepEntries e),
      zero_mul]

/-- A family that lowers the degree, then the differential. -/
theorem familyEntries_lower_differential
    (h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    familyEntries (fun i => (D'.differential N ℤ (i - 1) i).comp (h i (i - 1))) =
      lowerEntries h * ∑ c, stepEntries N D' c := by
  ext x y
  rw [familyEntries, chainEntries_comp, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : D'.stateDegree w.1 = D.stateDegree x.1 - 1
  swap
  · rw [lowerEntries, chainEntries_eq_zero _ (.inr hw), zero_mul, zero_mul]
  by_cases hy : D'.stateDegree y.1 = D.stateDegree x.1
  · rw [chainEntries_differential w y hw hy]
    rfl
  · rw [chainEntries_eq_zero (D'.differential N ℤ _ _) (.inr hy), mul_zero,
      not_not.1 fun e : (∑ c, stepEntries N D' c) w y ≠ 0 =>
        hy (by have := stateDegree_of_sum_stepEntries e; omega), mul_zero]

/-- **A map of parts commutes with the steps among their states.** -/
theorem familyEntries_comm (u : PartMap N D D' P P' 0) :
    familyEntries u.toFun * partSteps N D' P' = partSteps N D P * familyEntries u.toFun := by
  rw [partSteps, partSteps, ← Matrix.mul_assoc, ← Matrix.mul_assoc, familyEntries_mul_gate,
    Matrix.mul_assoc (gateEntries N D P * _) (gateEntries N D P), gate_mul_familyEntries]
  ext x z
  by_cases hz : D'.stateDegree z.1 = D.stateDegree x.1 + 1
  · set i := D.stateDegree x.1
    have e := congrFun (congrFun (congrArg chainEntries (u.comm i (i + 1))) x) z
    simp only [chainEntries_comp] at e
    refine Eq.trans ?_ (e.trans ?_)
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : D'.stateDegree w.1 = i + 1
      · rw [gateEntries, chainEntries_family (fun j => gate D' P' j) hw, Matrix.mul_apply,
          Matrix.mul_apply]
        refine congrArg (· * _) (Finset.sum_congr rfl fun v _ => ?_)
        by_cases hv : D'.stateDegree v.1 = i
        · rw [chainEntries_differential v w hv hw]
          rfl
        · rw [familyEntries, chainEntries_eq_zero (u.toFun i) (.inr hv), zero_mul, zero_mul]
      · rw [chainEntries_eq_zero (gate D' P' (i + 1)) (.inl hw), mul_zero, gateEntries,
          familyEntries, chainEntries_eq_zero (gate D' P' (D'.stateDegree w.1)) (x := w) (y := z)
            (.inr fun e => hw (e.symm.trans hz)), mul_zero]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : D.stateDegree w.1 = i + 1
      · rw [chainEntries_family u.toFun hw, Matrix.mul_apply, Matrix.mul_apply]
        refine congrArg (· * _) (Finset.sum_congr rfl fun v _ => ?_)
        by_cases hv : D.stateDegree v.1 = i
        · rw [chainEntries_differential v w hv hw]
          rfl
        · rw [gateEntries, familyEntries, chainEntries_eq_zero (gate D P i) (.inr hv), zero_mul,
            zero_mul]
      · rw [chainEntries_eq_zero (u.toFun (i + 1)) (.inl hw), mul_zero, familyEntries,
          chainEntries_eq_zero (u.toFun (D.stateDegree w.1)) (x := w) (y := z)
            (.inr fun e => hw (e.symm.trans hz)), mul_zero]
  · refine Eq.trans (b := 0) ?_ ?_ <;> rw [Matrix.mul_apply]
    · refine Finset.sum_eq_zero fun w _ => ?_
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      rw [Matrix.mul_apply] at h1
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hv
      have e1 : D'.stateDegree v.1 = D.stateDegree x.1 :=
        by_contra fun e => h3 (chainEntries_eq_zero _ (.inr e))
      have e2 := stateDegree_of_sum_stepEntries h4
      have e3 : D'.stateDegree z.1 = D'.stateDegree w.1 :=
        by_contra fun e => h2 (chainEntries_eq_zero _ (.inr e))
      omega
    · refine (Finset.sum_eq_zero fun w _ => ?_).symm
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      rw [Matrix.mul_apply] at h1
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hv
      have e1 : D.stateDegree v.1 = D.stateDegree x.1 :=
        by_contra fun e => h3 (chainEntries_eq_zero _ (.inr e))
      have e2 := stateDegree_of_sum_stepEntries h4
      have e3 : D'.stateDegree z.1 = D.stateDegree w.1 :=
        by_contra fun e => h2 (chainEntries_eq_zero _ (.inr e))
      omega

/-- **The part is split**: over the rational functions of the roots it has an inverse after it,
up to a homotopy inside the part. -/
def IsSplitPart (u : PartMap N D D' P P' 0) : Prop :=
  ∃ (T : Matrix (Coloured N D') (Coloured N D) (RatFunInt N))
    (K : Matrix (Coloured N D) (Coloured N D) (RatFunInt N)),
    T * partSteps N D P = partSteps N D' P' * T ∧
      familyEntries u.toFun * T =
        gateEntries N D P + (partSteps N D P * K + K * partSteps N D P)

/-- **Split parts compose.** -/
theorem IsSplitPart.comp {u : PartMap N D D' P P' 0} {v : PartMap N D' D'' P' P'' 0}
    (hu : IsSplitPart u) (hv : IsSplitPart v) : IsSplitPart (u.comp v) := by
  obtain ⟨T, K, hT, hK⟩ := hu
  obtain ⟨T', K', hT', hK'⟩ := hv
  refine ⟨T' * T, K + familyEntries u.toFun * K' * T, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hT', Matrix.mul_assoc]
  · have e : familyEntries (u.comp v).toFun = familyEntries u.toFun * familyEntries v.toFun :=
      familyEntries_comp u.toFun v.toFun
    rw [e, ← Matrix.mul_assoc, Matrix.mul_assoc (familyEntries u.toFun) _ T', hK']
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, familyEntries_comm,
      familyEntries_mul_gate, hK]
    simp only [Matrix.mul_assoc, hT]
    abel

/-- The entries of maps homotopic inside the parts differ by a homotopy of the steps. -/
theorem exists_entries_of_isHomotopic {u v : PartMap N D D' P P' 0}
    (h : PartMap.IsHomotopic u v) :
    ∃ K : Matrix (Coloured N D) (Coloured N D') (RatFunInt N), familyEntries v.toFun =
      familyEntries u.toFun + (partSteps N D P * K + K * partSteps N D' P') := by
  obtain ⟨h, -, hg, -, he⟩ := h
  have hin : ∀ i i', h i i' = (gate D' P' i').comp ((h i i').comp (gate D P i)) :=
    fun i i' => LinearMap.ext fun x => (hg i i' x).symm
  have hlow : lowerEntries h =
      gateEntries N D P * lowerEntries h * gateEntries N D' P' := by
    ext x z
    conv_lhs => rw [lowerEntries, hin, chainEntries_comp, chainEntries_comp]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : D'.stateDegree w.1 = D.stateDegree x.1 - 1
    · rw [gateEntries, gateEntries, chainEntries_family (fun i => gate D' P' i) hw,
        Matrix.mul_apply, Matrix.mul_apply]
      refine congrArg (· * _) (Finset.sum_congr rfl fun y _ => ?_)
      by_cases hy : D.stateDegree y.1 = D.stateDegree x.1
      · rw [lowerEntries, hy]
        rfl
      · rw [familyEntries, chainEntries_eq_zero (gate D P _) (.inr hy), zero_mul, zero_mul]
    · rw [chainEntries_eq_zero (gate D' P' _) (.inl hw), mul_zero, Matrix.mul_apply]
      refine (mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ => ?_) _).symm
      by_cases hy : D.stateDegree y.1 = D.stateDegree x.1
      · exact mul_eq_zero_of_right _ (chainEntries_eq_zero _ (.inr (by rw [hy]; exact hw)))
      · exact mul_eq_zero_of_left (chainEntries_eq_zero _ (.inr hy)) _
  refine ⟨lowerEntries h, ?_⟩
  have hv : v.toFun = fun i => u.toFun i + ((gate D' P' i).comp
      ((D'.differential N ℤ (i - 1) i).comp (h i (i - 1))) +
        ((h (i + 1) i).comp (D.differential N ℤ i (i + 1))).comp (gate D P i)) :=
    funext fun i => LinearMap.ext fun x => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, ← he, add_sub_cancel]
  have e : ∀ F G : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i,
      familyEntries (fun i => F i + G i) = familyEntries F + familyEntries G := fun F G =>
    Matrix.ext fun x y => congrFun (congrFun (chainEntries_add _ _) x) y
  rw [hv, e, e, familyEntries_comp (fun i => (D'.differential N ℤ (i - 1) i).comp (h i (i - 1)))
    (fun i => gate D' P' i), familyEntries_comp (fun i => gate D P i)
    (fun i => (h (i + 1) i).comp (D.differential N ℤ i (i + 1))),
    familyEntries_lower_differential, familyEntries_differential_lower, add_comm (_ * _)]
  congr 1
  have hg1 : ∀ {E : DrawnDiagram} (Q : Set E.State),
      gateEntries N E Q * gateEntries N E Q = gateEntries N E Q := fun Q => by
    rw [gateEntries, ← familyEntries_comp]
    exact congrArg familyEntries (funext fun i => LinearMap.ext fun x => gate_gate x)
  have h1 : gateEntries N D P * lowerEntries h = lowerEntries h := by
    rw [hlow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg1]
  have h2 : lowerEntries h * gateEntries N D' P' = lowerEntries h := by
    rw [hlow, Matrix.mul_assoc _ _ (gateEntries N D' P'), hg1]
  simp only [partSteps]
  congr 1
  · rw [Matrix.mul_assoc (_ * _) (gateEntries N D P), h1, ← Matrix.mul_assoc]
    rfl
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
    rfl

/-- **Maps homotopic to split maps are split.** -/
theorem IsSplitPart.of_isHomotopic {u v : PartMap N D D' P P' 0} (hu : IsSplitPart u)
    (h : PartMap.IsHomotopic u v) : IsSplitPart v := by
  obtain ⟨T, K, hT, hK⟩ := hu
  obtain ⟨L, hL⟩ := exists_entries_of_isHomotopic h
  refine ⟨T, K + L * T, hT, ?_⟩
  rw [hL, Matrix.add_mul, hK, Matrix.add_mul, Matrix.mul_assoc L _ T, ← hT]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **Maps with a left inverse are split.** -/
theorem IsSplitPart.of_isLeftInvertible {u : PartMap N D D' P P' 0} (h : IsLeftInvertible u) :
    IsSplitPart u := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨L, hL⟩ := exists_entries_of_isHomotopic hT.symm
  refine ⟨familyEntries T.toFun, L, familyEntries_comm T, ?_⟩
  rw [← familyEntries_comp]
  exact hL

open Classical in
/-- **A split map has an entry from each survivor to some survivor.** -/
theorem exists_survivor_entry_of_split (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {u : PartMap N D D' Set.univ Set.univ 0} (h : IsSplitPart u) {x : Coloured N D}
    (hx : IsSurvivor x) : ∃ w, IsSurvivor w ∧ componentEntries u.toChainMap x w ≠ 0 := by
  by_contra hnone
  push Not at hnone
  rw [← familyEntries_toFun] at hnone
  obtain ⟨T, K₀, hT, hK₀⟩ := h
  simp only [partSteps_univ] at hT hK₀
  rw [gateEntries_univ] at hK₀
  set S := familyEntries u.toFun
  obtain ⟨K, -, hK⟩ := FloerLinks.Monochrome.exists_contraction (N := N) hD'
  have hcomm := familyEntries_comm u
  rw [partSteps_univ, partSteps_univ] at hcomm
  have hcyc : Matrix.vecMul (S x) (∑ c, stepEntries N D' c) = 0 := by
    funext w
    show (S * ∑ c, stepEntries N D' c) x w = 0
    rw [hcomm, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun v _ => mul_eq_zero_of_left (hx.sum_stepEntries_eq_zero hD v).1 _
  have hbdry : Matrix.vecMul (Matrix.vecMul (S x) K) (∑ c, stepEntries N D' c) = S x := by
    have e := congrArg (Matrix.vecMul (S x)) hK
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hcyc,
      Matrix.zero_vecMul, zero_add] at e
    rw [e]
    funext w
    rw [Matrix.vecMul_diagonal]
    split_ifs with hw
    · rw [mul_zero]
      exact (hnone w hw).symm
    · rw [mul_one]
  have h0 : (S * T) x x = 0 := by
    rw [Matrix.mul_apply]
    show Matrix.vecMul (S x) T x = 0
    rw [← hbdry, Matrix.vecMul_vecMul, ← hT, ← Matrix.vecMul_vecMul]
    exact Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (hx.sum_stepEntries_eq_zero hD v).2
  have h1 : ((∑ c, stepEntries N D c) * K₀ + K₀ * ∑ c, stepEntries N D c) x x = 0 := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_zero fun v _ => mul_eq_zero_of_left (hx.sum_stepEntries_eq_zero hD v).1 _,
      Finset.sum_eq_zero fun v _ => mul_eq_zero_of_right _ (hx.sum_stepEntries_eq_zero hD v).2,
      add_zero]
  rw [hK₀, Matrix.add_apply, h1, add_zero, Matrix.one_apply_eq] at h0
  exact one_ne_zero h0

end KhovanovStudies.LasagnaBraid

end
