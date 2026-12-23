/-
Chain maps in a disc between the resolutions without thick edges there.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ReidemeisterUnique
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram

/-!
# Maps in a disc between resolutions without thick edges there

Between resolutions that have no thick edge in a disc a chain map made of pieces in the disc,
followed by one back, is diagonal on colourings and of degree zero, so it is an integer.  Steps
outside the disc keep the integer.

* `FoamCat.exists_int_of_diagonal`: diagonal endomorphisms of degree zero.
* `FoamCat.IsThinPair`: resolutions without thick edges in the disc, the same outside.
* `FoamCat.exists_int_of_isThinPair`: **there and back is one integer.**
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FloerLinks FloerLinks.RootValue
open FloerLinks.Monochrome

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N m : ℕ} {E E' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)}

/-- A component of a chain map of degree zero keeps the degree. -/
theorem component_mem_part {D D' : DrawnDiagram} (f : GradedChainMap N D D' 0) (r : D.State)
    (r' : D'.State) {j : ℤ} {x : StateSpace N ℤ (D.resolution r)}
    (hx : x ∈ StateSpace.part N ℤ (D.resolution r) (j - D.stateShift N r)) :
    f.component r r' x ∈ StateSpace.part N ℤ (D'.resolution r') (j - D'.stateShift N r') := by
  classical
  by_cases h : D'.stateDegree r' = D.stateDegree r
  swap
  · rw [Sweep.component_eq_zero f h]
    exact Submodule.zero_mem _
  rw [Sweep.component_apply f rfl h]
  have hy : Pi.single (M := fun s : {s : D.State // D.stateDegree s = D.stateDegree r} =>
      StateSpace N ℤ (D.resolution s.1)) ⟨r, rfl⟩ x ∈ D.chainPart N ℤ (D.stateDegree r) j := by
    intro s _
    by_cases hs : s = ⟨r, rfl⟩
    · subst hs
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hs]
      exact Submodule.zero_mem _
  simpa using f.shifts _ _ _ hy ⟨r', h⟩ (Set.mem_univ _)

/-- **An endomorphism of degree zero that is diagonal on colourings is an integer.** -/
theorem exists_int_of_diagonal {D : DrawnDiagram} {r : D.State}
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}
    (hdiag : ∀ γ γ', Sweep.mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) j) : ∃ z : ℤ, φ = z • LinearMap.id := by
  classical
  have vec : ∀ v (γ : {γ // γ ∈ (D.resolution r).colourings N}), stateVector N D r (φ v) γ.1 =
      stateVector N D r v γ.1 * Sweep.mapEntries φ γ γ := fun v γ => by
    rw [Sweep.stateVector_map, Finset.sum_eq_single γ (fun δ _ hδ => by
      rw [show Sweep.mapEntries φ δ γ = 0 from by_contra fun h => hδ (hdiag _ _ h), mul_zero])
      (by simp)]
  refine Sweep.exists_int_eq_smul (D.hasIntegralSplitting_resolution N r)
    (ClassCyclic.isClassCyclic_resolution D N r)
    (ClassCyclic.hasConnectedClasses_resolution D N r) Sweep.separatesColourings_univ
    (fun e _ => LinearMap.ext fun v => RootValue.stateVector_injective (funext fun γ => ?_)) hdeg
  by_cases hγ : (D.resolution r).IsColouring γ
  · have hdot : ∀ (w : StateSpace N ℤ (D.resolution r)) δ, stateVector N D r
        (Window.dotMap (D.hasIntegralSplitting_resolution N r).covectorsSeparate e w) δ =
          stateVector N D r w δ *
            algebraMap _ _ (∑ i ∈ δ e, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ)) := by
      intro w δ
      obtain ⟨u, rfl⟩ := classOfVector_surjective w
      rw [Window.dotMap, StateSpace.matrixMap_classOfVector, RootValue.stateVector_classOfVector,
        RootValue.stateVector_classOfVector]
      exact Matrix.vecMul_diagonal _ _ _
    let g : {γ // γ ∈ (D.resolution r).colourings N} :=
      ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hdot, vec _ g, vec v g, hdot]
    exact mul_right_comm _ _ _
  · rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hγ,
      eq_zero_of_mem_colourLattice (stateVector_mem _) hγ]

/-- The entries determine a map of classes. -/
theorem mapEntries_injective {r : E.State} {r' : E'.State}
    {φ ψ : StateSpace N ℤ (E.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution r')}
    (h : ∀ γ γ', Sweep.mapEntries φ γ γ' = Sweep.mapEntries ψ γ γ') : φ = ψ :=
  LinearMap.ext fun v => stateVector_injective (funext fun γ' => by
    by_cases hγ : (E'.resolution r').IsColouring γ'
    · let γ : {γ // γ ∈ (E'.resolution r').colourings N} :=
        ⟨γ', by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      rw [Sweep.stateVector_map φ v γ, Sweep.stateVector_map ψ v γ]
      exact Finset.sum_congr rfl fun _ _ => by rw [h]
    · rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hγ,
        eq_zero_of_mem_colourLattice (stateVector_mem _) hγ])

-- the extended state spaces are slow to unify
set_option maxHeartbeats 1000000 in
/-- The value at one pigment is the entry between the oriented resolutions. -/
theorem monochromeValue_eq_mapEntries {D D' : DrawnDiagram} {d : ℤ} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (f : GradedChainMap N D D' d) (a : Fin N) :
    monochromeValue hD a (f.toFun 0) =
      Sweep.mapEntries (f.component (orientedState D) (orientedState D'))
        (monochromeColouring hD a) (monochromeColouring hD' a) := by
  classical
  have key : (extendedPart (orientedIndex D')).comp (((f.toFun 0).baseChange (RatFunInt N)).comp
        (extendedSingle (orientedIndex D))) =
      (f.component (orientedState D) (orientedState D')).baseChange (RatFunInt N) := by
    rw [extendedPart, extendedSingle, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    exact (Sweep.component_apply f (stateDegree_orientedState D) (stateDegree_orientedState D')
      x).symm
  rw [monochromeValue, monochromeFunctional_eq, monochromeCycle, extendedMap, Sweep.mapEntries,
    ← key]
  rfl

/-- The entry at one pigment of a map of a move is not zero, and it is the same for all. -/
theorem monochrome_entry (hN : 2 ≤ N) (hE : E.IsUncoloured) (hE' : E'.IsUncoloured)
    {f f' : GradedChainMap N E E' 0} (hf : IsReidemeisterMap U f) (hf' : IsReidemeisterMap U f')
    (a : Fin N) :
    Sweep.mapEntries (f.component (orientedState E) (orientedState E')) (monochromeColouring hE a)
        (monochromeColouring hE' a) ≠ 0 ∧
      Sweep.mapEntries (f'.component (orientedState E) (orientedState E'))
          (monochromeColouring hE a) (monochromeColouring hE' a) =
        Sweep.mapEntries (f.component (orientedState E) (orientedState E'))
          (monochromeColouring hE a) (monochromeColouring hE' a) := by
  obtain ⟨p, hp, hp'⟩ := FurtherTheory.exists_isRootBalanced_pair hN hf hf'
  rw [← monochromeValue_eq_mapEntries hE hE', ← monochromeValue_eq_mapEntries hE hE']
  exact ⟨(hp.isRootNormal hE' hE a).trans_ne (TangleMaps.rootFactor_ne_zero hE hE' p a),
    (hp'.isRootNormal hE' hE a).trans (hp.isRootNormal hE' hE a).symm⟩

/-- A map made of pieces that is empty between certain states has no entry there. -/
theorem component_eq_zero_of_nil {d : ℤ} {D D' : DrawnDiagram} {f : GradedChainMap N D D' d}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hf : IsLocalMapWith U m tf f) {r : D.State}
    {s : D'.State} (h : SameOuter D D' m r s → tf (innerState D m r) (innerState D' m s) = []) :
    f.component r s = 0 := by
  by_cases ho : SameOuter D D' m r s
  · obtain ⟨W, -, e⟩ := (hf r s).2 ho
    have : IsEmpty (Fin (tf (innerState D m r) (innerState D' m s)).length) := by
      rw [h ho]
      exact Fin.isEmpty
    rw [e, Finset.univ_eq_empty, Finset.sum_empty]
  · exact (hf r s).1 ho

/-- The state has no thick edge from the crossing `m` on. -/
def IsThinFrom (m : ℕ) (r : E.State) : Prop :=
  ∀ c : Fin E.numCrossings, m ≤ (c : ℕ) → (r c : ℕ) = 0

/-- The states make the same choices outside the disc and have no thick edge in it. -/
def IsThinPair (m : ℕ) (r : E.State) (s : E'.State) : Prop :=
  SameOuter E E' m r s ∧ IsThinFrom m r ∧ IsThinFrom m s

/-- The oriented resolutions have no thick edges. -/
theorem isThinPair_orientedState : IsThinPair m (orientedState E) (orientedState E') :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Such a pair read backwards is one. -/
theorem IsThinPair.symm {r : E.State} {s : E'.State} (h : IsThinPair m r s) : IsThinPair m s r :=
  ⟨fun c c' e hc => (h.1 c' c e.symm (e ▸ hc)).symm, h.2.2, h.2.1⟩

/-- For every state there is one with its choices outside and no thick edge inside. -/
theorem exists_isThinFrom (hm : m ≤ E.numCrossings) (hu : E.IsUncoloured) (hu' : E'.IsUncoloured)
    (r : E.State) : ∃ s : E'.State, SameOuter E E' m r s ∧ IsThinFrom m s := by
  refine ⟨fun c => ⟨if h : (c : ℕ) < m then r ⟨c, h.trans_le hm⟩ else 0, ?_⟩, fun c c' e hc => ?_,
    fun c hc => ?_⟩
  · have h2 : min (E'.leftColour c) (E'.rightColour c) + 1 = 2 := by
      simp [leftColour, rightColour, hu' _]
    rw [h2]
    split_ifs with h
    · exact Nat.lt_succ_of_le (Sweep.choice_le_one hu r _)
    · norm_num
  · refine Eq.trans ?_ (dif_pos (e ▸ hc)).symm
    exact congrArg (fun c => (r c : ℕ)) (Fin.ext e)
  · exact dif_neg (not_lt.2 hc)

/-- A state without thick edges inside is determined by the choices outside. -/
theorem IsThinPair.unique (hm : m ≤ E.numCrossings) {r : E.State} {s s' : E'.State}
    (h : IsThinPair m r s) (h' : IsThinPair m r s') : s = s' :=
  funext fun c => Fin.ext (by
    rcases lt_or_ge (c : ℕ) m with hc | hc
    · exact (h.1 ⟨c, hc.trans_le hm⟩ c rfl hc).symm.trans (h'.1 ⟨c, hc.trans_le hm⟩ c rfl hc)
    · rw [h.2.2 c hc, h'.2.2 c hc])

/-- **No vertex in the disc** without thick edges there. -/
theorem not_isVertex_of_isThinFrom (hA : AgreeOutside E E' U m) {r : E.State}
    (hr : IsThinFrom m r) : ∀ p ∈ U, ¬(E.resolution r).IsVertex p := fun p hp hv => by
  obtain ⟨c, hc, h⟩ := TraceMatching.exists_node_of_isVertex hA.2.2.2.1 hv
  have hcm : (c : ℕ) < m := not_le.1 fun h => by
    rw [hr c h] at hc
    exact absurd hc zero_ne_one
  obtain ⟨k, hk, rfl⟩ : ∃ k : Fin 8, 4 ≤ k ∧ p = E.node c k := by
    rcases h with h | h
    exacts [⟨4, le_rfl, h⟩, ⟨7, by decide, h⟩]
  exact notMem_of_mem_interior hA.1.convex hA.2.2.1 (hA.2.2.2.2.2.1.2.2.1 c hcm)
    (node_mem_interior c hk) hp

/-- A step between states that differ outside keeps the choices inside. -/
theorem IsThinPair.eq_of_step (hm : m ≤ E.numCrossings) (hm' : m ≤ E'.numCrossings)
    {r r' : E.State} {s s' t : E'.State} (hne : r ≠ r') (h : IsThinPair m r s)
    (h' : IsThinPair m r' s') (ht : SameOuter E E' m r t) {c' : Fin E'.numCrossings}
    (hc' : ∀ d, d ≠ c' → (s' d : ℕ) = t d) : t = s := by
  obtain ⟨c, hc⟩ : ∃ c, (r c : ℕ) ≠ r' c := by
    by_contra q
    push Not at q
    exact hne (funext fun c => Fin.ext (q c))
  have hcm : (c : ℕ) < m := not_le.1 fun q => hc (by rw [h.2.1 c q, h'.2.1 c q])
  obtain rfl : (⟨c, hcm.trans_le hm'⟩ : Fin E'.numCrossings) = c' := by
    by_contra q
    have e := hc' _ q
    rw [← h'.1 c _ rfl hcm, ← ht c _ rfl hcm] at e
    exact hc e.symm
  refine IsThinPair.unique hm ⟨ht, h.2.1, fun d hd => ?_⟩ h
  rw [← hc' d fun e => by rw [e] at hd; exact absurd hcm (not_lt.2 hd), h'.2.2 d hd]

/-- **A chain map that keeps the choices outside commutes with the steps** there. -/
theorem transition_comp_component (hm : m ≤ E.numCrossings) (hm' : m ≤ E'.numCrossings)
    {F : GradedChainMap N E E' d} (hF : ∀ r s, ¬SameOuter E E' m r s → F.component r s = 0)
    {r r' : E.State} {s s' : E'.State} (hne : r ≠ r') (h : IsThinPair m r s)
    (h' : IsThinPair m r' s') :
    E'.transition N ℤ s s' ∘ₗ F.component r s = F.component r' s' ∘ₗ E.transition N ℤ r r' := by
  classical
  have hne' : s' ≠ s := fun e => hne (IsThinPair.unique hm' h.symm (e ▸ h'.symm))
  have e := Sweep.sum_transition_component F r s'
  rwa [Finset.sum_eq_single s (fun t _ hts => ?_) (by simp),
    Finset.sum_eq_single r' (fun t _ ht => ?_) (by simp)] at e
  · by_cases q : SameOuter E E' m t s'
    · rw [DrawnDiagram.transition_eq_zero N ℤ fun c' hc' => ht (h'.symm.eq_of_step hm' hm hne'
        h.symm (fun c c' e hc => (q c' c e.symm (e ▸ hc)).symm) (c' := c')
          fun d hd => congrArg Fin.val (hc'.1 d hd).symm), LinearMap.comp_zero]
    · rw [hF t s' q, LinearMap.zero_comp]
  · by_cases q : SameOuter E E' m r t
    · rw [DrawnDiagram.transition_eq_zero N ℤ fun c' hc' => hts (h.eq_of_step hm hm' hne h' q
        (c' := c') fun d hd => congrArg Fin.val (hc'.1 d hd)), LinearMap.zero_comp]
    · rw [hF r t q, LinearMap.comp_zero]

/-- **Steps outside the disc** join each state without thick edges inside to the oriented one. -/
theorem IsThinFrom.eq_of_steps (hN : 2 ≤ N) (hu : E.IsUncoloured) {α : Type*} {z : E.State → α}
    (hz : ∀ c (x y : Sweep.Coloured N E), Sweep.stepEntries N E c x y ≠ 0 → IsThinFrom m x.1 →
      IsThinFrom m y.1 → z x.1 = z y.1) {r : E.State} (hr : IsThinFrom m r) :
    z r = z (orientedState E) := by
  classical
  induction h : ∑ c, (r c : ℕ) using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    by_cases h0 : ∀ c, (r c : ℕ) = 0
    · rw [show r = orientedState E from funext fun c => Fin.ext (h0 c)]
    push Not at h0
    obtain ⟨c, hc⟩ := h0
    obtain ⟨x, rfl, hx⟩ := Sweep.exists_forall_slideWeight_ne_zero hu hN r
    obtain ⟨y, hstep, hy⟩ : ∃ y : Sweep.Coloured N E,
        (E.IsStepAt c x.1 y.1 ∨ E.IsStepAt c y.1 x.1) ∧ (IsThinFrom m y.1 → z x.1 = z y.1) := by
      by_cases hs : (x.1 c : ℕ) = Sweep.sourceChoice E c
      · obtain ⟨y, hy⟩ := (Sweep.exists_step_from_iff hu).2 ⟨hs, hx c⟩
        exact ⟨y, .inl ((Sweep.stepEntries_ne_zero_iff hu).1 hy).1, hz c x y hy hr⟩
      · obtain ⟨y, hy⟩ := (Sweep.exists_step_to_iff hu).2 ⟨hs, hx c⟩
        exact ⟨y, .inr ((Sweep.stepEntries_ne_zero_iff hu).1 hy).1,
          fun ht => (hz c y x hy ht hr).symm⟩
    have hoff : ∀ e, e ≠ c → y.1 e = x.1 e := fun e he =>
      hstep.elim (fun h => h.1 e he) fun h => (h.1 e he).symm
    have hyc : (y.1 c : ℕ) = 0 := by
      have := Sweep.choice_le_one hu x.1 c
      rcases hstep with h | h <;> rcases Sweep.choices_of_step hu h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have ht : IsThinFrom m y.1 := fun e he => by
      rcases eq_or_ne e c with rfl | q
      exacts [hyc, by rw [hoff e q, hr e he]]
    refine (hy ht).trans (ih _ (Finset.sum_lt_sum (fun e _ => ?_)
      ⟨c, Finset.mem_univ c, by omega⟩) ht rfl)
    rcases eq_or_ne e c with rfl | q
    exacts [by omega, by rw [hoff e q]]

section There

variable (hA : AgreeOutside E E' U m) {F : GradedChainMap N E E' 0} {G : GradedChainMap N E' E 0}
  {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} (hF : IsLocalMapWith U m tf F)
  (hG : IsLocalMapWith U m tg G)
include hA hF hG

/-- There and back between two resolutions without thick edges in the disc is an integer. -/
theorem exists_int_of_isRankedInside {r : E.State} {s : E'.State} (h : IsThinPair m r s)
    (hr : RootValue.IsRankedInside U (E.resolution r)) :
    ∃ z : ℤ, G.component s r ∘ₗ F.component r s = z • LinearMap.id := by
  classical
  refine exists_int_of_diagonal (fun γ γ' h' => ?_) fun j x hx => ?_
  · rw [Sweep.mapEntries_comp, Matrix.mul_apply] at h'
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    obtain ⟨h₁, c₁⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA hF
      (x := ⟨r, γ⟩) (y := ⟨s, δ⟩) (left_ne_zero_of_mul hδ)
    obtain ⟨-, c₂⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA.symm hG
      (x := ⟨s, δ⟩) (y := ⟨r, γ'⟩) (right_ne_zero_of_mul hδ)
    exact Subtype.ext (Locality.colours_eq_of_ranked (not_isVertex_of_isThinFrom hA h.2.1) hr
      (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2
      (FurtherTheory.sameOuterColours_trans hA h₁ c₁ c₂))
  · have h := component_mem_part G s r (component_mem_part F r s (j := j + E.stateShift N r)
      (by rwa [add_sub_cancel_right]))
    rwa [add_sub_cancel_right] at h

/-- A step outside the disc keeps this integer. -/
theorem int_eq_of_step {x y : Sweep.Coloured N E} {c : Fin E.numCrossings}
    (h : Sweep.stepEntries N E c x y ≠ 0) {s s' : E'.State} (hx : IsThinPair m x.1 s)
    (hy : IsThinPair m y.1 s') {z z' : ℤ}
    (hz : G.component s x.1 ∘ₗ F.component x.1 s = z • LinearMap.id)
    (hz' : G.component s' y.1 ∘ₗ F.component y.1 s' = z' • LinearMap.id) : z = z' := by
  classical
  have hu := hA.2.2.2.1
  have hm : m ≤ E.numCrossings := hA.2.2.2.2.2.1.1
  have hm' : m ≤ E'.numCrossings := hA.2.2.2.2.2.2.1.1
  have hne : ∀ {c x y}, E.IsStepAt c x y → (x c : ℕ) ≠ y c := fun h e => by
    have h2 := h.2
    split_ifs at h2 <;> omega
  have hc := ((Sweep.stepEntries_ne_zero_iff hu).1 h).1
  have hT : Sweep.mapEntries (E.transition N ℤ x.1 y.1) x.2 y.2 ≠ 0 := by
    rwa [← Sweep.sum_stepEntries_apply, Matrix.sum_apply,
      Finset.sum_eq_single c (fun e _ he => by_contra fun hne' => ?_) (by simp)]
    exact hne hc (congrArg Fin.val
      (((Sweep.stepEntries_ne_zero_iff hu).1 hne').1.1 c he.symm)).symm
  have hxy : x.1 ≠ y.1 := fun e => hne hc (by rw [e])
  have hss : s ≠ s' := fun e => hxy (IsThinPair.unique hm' hx.symm (e.symm ▸ hy.symm))
  have e₁ := transition_comp_component hm hm' (fun r s => (hF r s).1) hxy hx hy
  have e₂ := transition_comp_component hm' hm (fun r s => (hG r s).1) hss hx.symm hy.symm
  have e : z • E.transition N ℤ x.1 y.1 = z' • E.transition N ℤ x.1 y.1 := calc
    _ = E.transition N ℤ x.1 y.1 ∘ₗ (z • LinearMap.id) := by
      rw [LinearMap.comp_smul, LinearMap.comp_id]
    _ = (z' • LinearMap.id) ∘ₗ E.transition N ℤ x.1 y.1 := by
      rw [← hz, ← hz', ← LinearMap.comp_assoc, e₂, LinearMap.comp_assoc, e₁, LinearMap.comp_assoc]
    _ = _ := by rw [LinearMap.smul_comp, LinearMap.id_comp]
  have e' := congrFun (congrFun (congrArg Sweep.mapEntries e) x.2) y.2
  rw [Sweep.mapEntries_zsmul, Sweep.mapEntries_zsmul, Matrix.smul_apply, Matrix.smul_apply,
    zsmul_eq_mul, zsmul_eq_mul] at e'
  exact_mod_cast mul_right_cancel₀ hT e'

/-- **On thin resolutions there and back is one integer**: for maps made of pieces, between the
resolutions without thick edges in the disc. -/
theorem exists_int_of_isThinPair (hN : 2 ≤ N)
    (hr : ∀ r : E.State, IsThinFrom m r → RootValue.IsRankedInside U (E.resolution r)) :
    ∃ z : ℤ, ∀ (r : E.State) (s : E'.State), IsThinPair m r s →
      G.component s r ∘ₗ F.component r s = z • LinearMap.id := by
  have hu := hA.2.2.2.1
  have hm : m ≤ E.numCrossings := hA.2.2.2.2.2.1.1
  choose σ hσ hσ' using exists_isThinFrom (E' := E') hm hu hA.2.2.2.2.1
  have pair : ∀ {r : E.State}, IsThinFrom m r → IsThinPair m r (σ r) :=
    fun {r} h => ⟨hσ r, h, hσ' r⟩
  choose! z hz using fun (r : E.State) (h : IsThinFrom m r) =>
    exists_int_of_isRankedInside hA hF hG (pair h) (hr r h)
  refine ⟨z (orientedState E), fun r s h => ?_⟩
  rw [← h.2.1.eq_of_steps hN hu fun c x y h hx hy =>
    int_eq_of_step hA hF hG h (pair hx) (pair hy) (hz _ hx) (hz _ hy)]
  obtain rfl := IsThinPair.unique hm (pair h.2.1) h
  exact hz r h.2.1

end There

end FoamCat
