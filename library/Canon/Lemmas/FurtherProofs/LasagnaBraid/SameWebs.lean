/-
Parts of two diagrams with the same resolutions.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.PartMap

/-!
# Parts with the same resolutions

When two diagrams have the same resolutions along a map of their states, and on a set of states
the same degrees, shifts and transitions, the identity of the resolutions is a map of parts.

* `FurtherProofs.LasagnaBraid.spaceCast`: the classes of equal webs.
* `FurtherProofs.LasagnaBraid.transition_of_sameCrossings`: one transition.
* `FurtherProofs.LasagnaBraid.webPart`: the identity between the parts.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D E : DrawnDiagram}

/-- The classes of equal webs. -/
def spaceCast {Γ Γ' : PlaneWeb} (h : Γ' = Γ) :
    StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' := by
  subst h
  exact LinearMap.id

theorem spaceCast_mem {Γ Γ' : PlaneWeb} (h : Γ' = Γ) {j : ℤ} {x : StateSpace N ℤ Γ}
    (hx : x ∈ StateSpace.part N ℤ Γ j) : spaceCast h x ∈ StateSpace.part N ℤ Γ' j := by
  subst h
  exact hx

/-- The membrane of equal webs in equal squares is one map. -/
theorem spaceCast_membrane {Γ Γ' Δ Δ' : PlaneWeb} {P Q : Fin 4 → ℝ × ℝ} (e : Δ = Γ)
    (e' : Δ' = Γ') (eP : Q = P) (h : IsSquareStep Γ Γ' P) (h' : IsSquareStep Δ Δ' Q)
    (x : StateSpace N ℤ Γ) :
    StateSpace.foamMap N ℤ (FoamBetween.membrane h') (spaceCast e x) =
      spaceCast e' (StateSpace.foamMap N ℤ (FoamBetween.membrane h) x) := by
  subst e e' eP
  rfl

open Classical in
/-- The gate on the chains at one resolution. -/
theorem gate_single (P : Set D.State) {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (x : StateSpace N ℤ (D.resolution r.1)) :
    gate D P i (Pi.single r x) = if r.1 ∈ P then Pi.single r x else 0 := funext fun s => by
  rw [gate_apply]
  by_cases hs : s = r
  · subst hs
    split_ifs <;> rfl
  · split_ifs <;> simp [Pi.single_eq_of_ne hs]

/-- The differential on the chains at one resolution. -/
theorem differential_single {i i' : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (x : StateSpace N ℤ (D.resolution r.1)) (s : {s : D.State // D.stateDegree s = i'}) :
    D.differential N ℤ i i' (Pi.single r x) s = D.transition N ℤ r.1 s.1 x := by
  classical
  rw [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply,
    Finset.sum_eq_single r (fun t _ ht => by
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne ht, map_zero]) (by simp)]
  rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]

/-- A step at crossings with one ladder has one map. -/
theorem foamMap_stepFoam_of_node {c : Fin D.numCrossings} {d : Fin E.numCrossings}
    (hn : E.node d = D.node c) (hp : E.IsPositive d ↔ D.IsPositive c) {r r' : D.State}
    {s s' : E.State} (e : E.resolution s = D.resolution r) (e' : E.resolution s' = D.resolution r')
    (h : D.IsStepAt c r r') (h' : E.IsStepAt d s s') (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (E.stepFoam h') (spaceCast e x) =
      spaceCast e' (StateSpace.foamMap N ℤ (D.stepFoam h) x) := by
  by_cases hc : D.IsPositive c
  · rw [DrawnDiagram.stepFoam, dif_pos (hp.2 hc), DrawnDiagram.stepFoam, dif_pos hc]
    exact spaceCast_membrane _ _ (by rw [hn]) _ _ x
  · rw [DrawnDiagram.stepFoam, dif_neg fun a => hc (hp.1 a), DrawnDiagram.stepFoam, dif_neg hc]
    exact spaceCast_membrane _ _ (by rw [hn]) _ _ x

/-- Between states whose steps are at crossings with one ladder, one sign and one direction the
transitions are one map. -/
theorem transition_of_sameCrossings (σ : Fin D.numCrossings ≃ Fin E.numCrossings) {r r' : D.State}
    {s s' : E.State} (e : E.resolution s = D.resolution r) (e' : E.resolution s' = D.resolution r')
    (hstep : ∀ c, E.IsStepAt (σ c) s s' ↔ D.IsStepAt c r r')
    (hnode : ∀ c, D.IsStepAt c r r' → E.node (σ c) = D.node c)
    (hpos : ∀ c, D.IsStepAt c r r' → (E.IsPositive (σ c) ↔ D.IsPositive c))
    (hsign : ∀ c, E.stepSign (σ c) s = D.stepSign c r) (x : StateSpace N ℤ (D.resolution r)) :
    E.transition N ℤ s s' (spaceCast e x) = spaceCast e' (D.transition N ℤ r r' x) := by
  classical
  rw [DrawnDiagram.transition, DrawnDiagram.transition, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : D.IsStepAt c r r'
  · rw [dif_pos ((hstep c).2 hs), dif_pos hs, LinearMap.smul_apply, LinearMap.smul_apply,
      map_zsmul, foamMap_stepFoam_of_node (hnode c hs) (hpos c hs) e e' hs, hsign]
  · rw [dif_neg fun a => hs ((hstep c).1 a), dif_neg hs, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

variable (τ : D.State ≃ E.State) (hres : ∀ r, E.resolution (τ r) = D.resolution r)
  {S : Set D.State} {S' : Set E.State}

open Classical in
/-- The identity of the resolutions on the chains at the states of a set. -/
def webChain (hdeg : ∀ r ∈ S, E.stateDegree (τ r) = D.stateDegree r) (i : ℤ) :
    D.Chain N ℤ i →ₗ[SymPoly N ℤ] E.Chain N ℤ i :=
  LinearMap.pi fun s => if h : τ.symm s.1 ∈ S then
      (spaceCast ((congrArg E.resolution (τ.apply_symm_apply s.1).symm).trans
          (hres (τ.symm s.1)))).comp
        (LinearMap.proj (⟨τ.symm s.1, ((hdeg _ h).symm.trans
          (congrArg E.stateDegree (τ.apply_symm_apply s.1))).trans s.2⟩ :
            {r : D.State // D.stateDegree r = i}))
    else 0

variable {τ hres} {hdeg : ∀ r ∈ S, E.stateDegree (τ r) = D.stateDegree r}

theorem webChain_apply_of_mem {i : ℤ} (y : D.Chain N ℤ i) {t : D.State} (ht : t ∈ S)
    (hd : D.stateDegree t = i) (hd' : E.stateDegree (τ t) = i) :
    webChain τ hres hdeg i y ⟨τ t, hd'⟩ = spaceCast (hres t) (y ⟨t, hd⟩) := by
  classical
  rw [webChain, LinearMap.pi_apply, dif_pos (show τ.symm (τ t) ∈ S by
    rw [Equiv.symm_apply_apply]; exact ht)]
  have key : ∀ (u : D.State) (hu : D.stateDegree u = i) (_ : u = t)
      (he : E.resolution (τ t) = D.resolution u),
      spaceCast he (y ⟨u, hu⟩) = spaceCast (hres t) (y ⟨t, hd⟩) := by
    rintro u hu rfl he
    rfl
  exact key _ _ (τ.symm_apply_apply t) _

theorem webChain_apply_of_notMem {i : ℤ} (y : D.Chain N ℤ i) {t : D.State} (ht : t ∉ S)
    (hd' : E.stateDegree (τ t) = i) : webChain τ hres hdeg i y ⟨τ t, hd'⟩ = 0 := by
  classical
  rw [webChain, LinearMap.pi_apply, dif_neg (fun h => ht (by
    rw [Equiv.symm_apply_apply] at h; exact h))]
  rfl

theorem webChain_single_of_notMem {i : ℤ} {r : {r : D.State // D.stateDegree r = i}}
    (hr : r.1 ∉ S) (x : StateSpace N ℤ (D.resolution r.1)) :
    webChain τ hres hdeg i (Pi.single r x) = 0 := funext fun s => by
  obtain ⟨s, hsd⟩ := s
  obtain ⟨t, rfl⟩ := τ.surjective s
  by_cases ht : t ∈ S
  · rw [webChain_apply_of_mem _ ht ((hdeg t ht).symm.trans hsd),
      Pi.single_eq_of_ne fun e => hr (by rw [← e]; exact ht), map_zero]
    rfl
  · rw [webChain_apply_of_notMem _ ht]
    rfl

theorem webChain_single {i : ℤ} {r : {r : D.State // D.stateDegree r = i}} (hr : r.1 ∈ S)
    (x : StateSpace N ℤ (D.resolution r.1)) :
    webChain τ hres hdeg i (Pi.single r x) =
      Pi.single (⟨τ r.1, (hdeg _ hr).trans r.2⟩ : {s : E.State // E.stateDegree s = i})
        (spaceCast (hres r.1) x) := funext fun s => by
  obtain ⟨r, hrd⟩ := r
  obtain ⟨s, hsd⟩ := s
  obtain ⟨t, rfl⟩ := τ.surjective s
  by_cases hrt : t = r
  · subst hrt
    rw [webChain_apply_of_mem _ hr hrd, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne fun e => hrt (τ.injective (Subtype.mk.inj e))]
    by_cases ht : t ∈ S
    · rw [webChain_apply_of_mem _ ht ((hdeg t ht).symm.trans hsd),
        Pi.single_eq_of_ne fun e => hrt (Subtype.mk.inj e), map_zero]
    · rw [webChain_apply_of_notMem _ ht]

theorem webChain_comm
    (htr : ∀ r ∈ S, ∀ r' ∈ S, ∀ x, E.transition N ℤ (τ r) (τ r') (spaceCast (hres r) x) =
      spaceCast (hres r') (D.transition N ℤ r r' x))
    (hS : ∀ r, τ r ∈ S' ↔ r ∈ S) (i i' : ℤ) :
    (gate E S' i').comp ((E.differential N ℤ i i').comp (webChain τ hres hdeg i)) =
      (webChain τ hres hdeg i').comp ((D.differential N ℤ i i').comp (gate D S i)) :=
  LinearMap.pi_ext fun r x => funext fun s => by
  classical
  obtain ⟨s, hsd⟩ := s
  obtain ⟨t, rfl⟩ := τ.surjective s
  simp only [LinearMap.comp_apply]
  rw [gate_apply, gate_single]
  by_cases ht : t ∈ S
  swap
  · rw [if_neg fun h => ht ((hS t).1 h), webChain_apply_of_notMem _ ht]
  rw [if_pos ((hS t).2 ht), webChain_apply_of_mem _ ht ((hdeg t ht).symm.trans hsd)]
  by_cases hr : r.1 ∈ S
  · rw [webChain_single hr, if_pos hr, differential_single, differential_single]
    exact htr r.1 hr t ht x
  · rw [webChain_single_of_notMem hr, if_neg hr, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply,
      map_zero]

theorem webChain_mem (hsh : ∀ r ∈ S, E.stateShift N (τ r) = D.stateShift N r) {i j : ℤ}
    {y : D.Chain N ℤ i} (hy : y ∈ D.chainPart N ℤ i j) :
    webChain τ hres hdeg i y ∈ E.chainPart N ℤ i j := by
  classical
  refine Submodule.mem_pi.2 fun s _ => ?_
  obtain ⟨s, hsd⟩ := s
  obtain ⟨t, rfl⟩ := τ.surjective s
  show _ ∈ StateSpace.part N ℤ (E.resolution (τ t)) (j - E.stateShift N (τ t))
  by_cases ht : t ∈ S
  · have hd := (hdeg t ht).symm.trans hsd
    have h1 : y ⟨t, hd⟩ ∈ StateSpace.part N ℤ (D.resolution t) (j - D.stateShift N t) :=
      Submodule.mem_pi.1 hy ⟨t, hd⟩ (Set.mem_univ _)
    rw [hsh t ht]
    exact Eq.mpr (congrArg (fun z => z ∈ StateSpace.part N ℤ (E.resolution (τ t))
      (j - D.stateShift N t)) (webChain_apply_of_mem y ht hd hsd)) (spaceCast_mem (hres t) h1)
  · exact Eq.mpr (congrArg (fun z => z ∈ StateSpace.part N ℤ (E.resolution (τ t))
      (j - E.stateShift N (τ t))) (webChain_apply_of_notMem y ht hsd)) (Submodule.zero_mem _)

/-- **The identity between the parts.** -/
def webPart (hdeg : ∀ r ∈ S, E.stateDegree (τ r) = D.stateDegree r)
    (hsh : ∀ r ∈ S, E.stateShift N (τ r) = D.stateShift N r)
    (htr : ∀ r ∈ S, ∀ r' ∈ S, ∀ x, E.transition N ℤ (τ r) (τ r') (spaceCast (hres r) x) =
      spaceCast (hres r') (D.transition N ℤ r r' x))
    (hS : ∀ r, τ r ∈ S' ↔ r ∈ S) : PartMap N D E S S' 0 where
  toFun := webChain τ hres hdeg
  gate_comp i := LinearMap.ext fun y => funext fun s => by
    classical
    obtain ⟨s, hsd⟩ := s
    obtain ⟨t, rfl⟩ := τ.surjective s
    rw [LinearMap.comp_apply, gate_apply]
    split_ifs with hs
    · rfl
    · rw [webChain_apply_of_notMem y fun h => hs ((hS t).2 h)]
  comp_gate i := LinearMap.ext fun y => funext fun s => by
    classical
    obtain ⟨s, hsd⟩ := s
    obtain ⟨t, rfl⟩ := τ.surjective s
    rw [LinearMap.comp_apply]
    by_cases ht : t ∈ S
    · have hd := (hdeg t ht).symm.trans hsd
      rw [webChain_apply_of_mem _ ht hd hsd, webChain_apply_of_mem _ ht hd hsd, gate_apply,
        if_pos ht]
    · rw [webChain_apply_of_notMem _ ht, webChain_apply_of_notMem _ ht]
  comm i i' := webChain_comm htr hS i i'
  shifts i j y hy := by
    rw [add_zero]
    exact webChain_mem hsh hy

end FurtherProofs.LasagnaBraid
