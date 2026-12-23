/-
Twin shape of maps made of equal lists of pieces.
-/
import Canon.Lemmas.FloerLinks.Moved.Moves
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Isotopy

/-!
# Twins made of one list of pieces

A map between diagrams that agree outside a disc and one between the diagrams switched at a pair,
whose moving crossing lies inside and whose waiting one outside, have equal components between
the states with one choice at the pair as soon as their lists of pieces are equal there: the webs
are equal, and the realisations of a piece have one map.  With a map back that is inverse on the
smoothed part they have twin shape.  The same holds after an affine map of the plane.

## Main results

* `KhovanovStudies.LasagnaBraid.component_switchAt_of_terms`: **equal components**.
* `KhovanovStudies.LasagnaBraid.hasTwinShape_of_terms`: **twin shape**.
* `KhovanovStudies.LasagnaBraid.isPairMonotone_chainMap`,
  `KhovanovStudies.LasagnaBraid.component_compose_chainMap`: the hypotheses after an affine map.
* `KhovanovStudies.LasagnaBraid.hasTwinShape_chainMap`: twin shape after an affine map.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- Realisations of a piece between equal webs have one map. -/
theorem foamMap_spaceCast {Γ Γ' Δ Δ' : PlaneWeb} (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    {T : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (e : Δ = Γ) (e' : Δ' = Γ')
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) (v : StateSpace N ℤ Γ) :
    StateSpace.foamMap N ℤ V (spaceCast e v) = spaceCast e' (StateSpace.foamMap N ℤ W v) := by
  subst e e'
  rw [TangleMaps.foamMap_eq_of_isRealizedBy hU hUc hW hV]
  rfl

/-- Sums over equal lists of pieces between equal webs are one map. -/
theorem apply_spaceCast_of_pieces {Γ Γ' Δ Δ' : PlaneWeb} (hU : StrictConvex ℝ U)
    (hUc : IsClosed U) {L L' : List (LocalTerm N)} (hl : L' = L)
    (φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')
    (ψ : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ')
    (hφ : ∃ W : Fin L.length → FoamBetween Γ Γ', (∀ k, (L.get k).IsRealizedBy U (W k)) ∧
      φ = ∑ k, (L.get k).coeff • StateSpace.foamMap N ℤ (W k))
    (hψ : ∃ V : Fin L'.length → FoamBetween Δ Δ', (∀ k, (L'.get k).IsRealizedBy U (V k)) ∧
      ψ = ∑ k, (L'.get k).coeff • StateSpace.foamMap N ℤ (V k))
    (e : Δ = Γ) (e' : Δ' = Γ') (v : StateSpace N ℤ Γ) :
    ψ (spaceCast e v) = spaceCast e' (φ v) := by
  subst hl
  obtain ⟨W, hW, rfl⟩ := hφ
  obtain ⟨V, hV, rfl⟩ := hψ
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
    foamMap_spaceCast hU hUc e e' (hW _) (hV _)]

variable {d : ℤ} {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}
  {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- **Equal lists give equal components**, in a diagram and in a switched one. -/
theorem component_switchAt_of_terms (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    {P : Finset (Fin D.numCrossings)} {P' : Finset (Fin D'.numCrossings)}
    {f : GradedChainMap N D D' d} {g : GradedChainMap N (switchAt D P) (switchAt D' P') d}
    (hf : IsLocalMapWith U m tf f) (hg : IsLocalMapWith U m tg g) {r : D.State} {r' : D'.State}
    (ht : tf (innerState D m r) (innerState D' m r') = tg (innerState D m r) (innerState D' m r'))
    (e : (switchAt D P).resolution (switchState D P r) = D.resolution r)
    (e' : (switchAt D' P').resolution (switchState D' P' r') = D'.resolution r')
    (v : StateSpace N ℤ (D.resolution r)) :
    g.component (switchState D P r) (switchState D' P' r') (spaceCast e v) =
      spaceCast e' (f.component r r' v) := by
  have e₁ : innerState (switchAt D P) m (switchState D P r) = innerState D m r :=
    funext (innerState_switchAt P m r)
  have e₂ : innerState (switchAt D' P') m (switchState D' P' r') = innerState D' m r' :=
    funext (innerState_switchAt P' m r')
  obtain ⟨h0, h1⟩ := hg (switchState D P r) (switchState D' P' r')
  by_cases hs : SameOuter D D' m r r'
  · refine apply_spaceCast_of_pieces hU hUc ?_ (f.component r r')
      (g.component (switchState D P r) (switchState D' P' r')) ((hf r r').2 hs)
      (h1 ((sameOuter_switchAt P P' m r r').2 hs)) e e' v
    rw [e₁, e₂, ht]
  · rw [h0 fun h => hs ((sameOuter_switchAt P P' m r r').1 h), (hf r r').1 hs,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- Inside the disc the choices of states of a pair are those at its moving crossing. -/
theorem innerState_eq_choice {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) (r : D.State) :
    innerState D m r ((c : ℕ) - m) = r c := by
  rw [innerState, dif_pos (by have := c.isLt; omega)]
  exact congrArg (fun e => (r e : ℕ))
    (Fin.ext (show m + ((c : ℕ) - m) = c by omega) : (⟨m + ((c : ℕ) - m), _⟩ : Fin _) = c)

/-- A cut of a map with a map back that is inverse on the part has a left inverse. -/
theorem isLeftInvertible_cut {f : GradedChainMap N D D' 0} {f' : GradedChainMap N D' D 0}
    (hf : IsPairMonotone x y x' y' f) (hf' : IsPairMonotone x' y' x y f') {b : ℕ}
    (hinv : ∀ r ∈ pairStates D x y b, ∀ r' ∈ pairStates D x y b,
      (FoamKom.compose f f').component r r' = (FoamKom.identity N D).component r r') :
    IsLeftInvertible (hf.cut b) := by
  classical
  refine ⟨hf'.cut b, .of_eq fun i => ?_⟩
  rw [← hf.cut_comp hf' (k := FoamKom.compose f f') (fun _ => rfl) b i, idPart_toFun,
    IsPairMonotone.cut_toFun]
  refine LinearMap.pi_ext fun r v => funext fun s => ?_
  simp only [LinearMap.comp_apply]
  rw [gate_apply, gate_single]
  by_cases hr : r.1 ∈ pairStates D x y b
  · rw [if_pos hr]
    split_ifs with hs
    · rw [← component_apply (FoamKom.compose f f') r.2 s.2 v, hinv r.1 hr s.1 hs,
        component_apply (FoamKom.identity N D) r.2 s.2 v]
      rfl
    · have hsr : s ≠ r := fun e => hs (by rw [e]; exact hr)
      rw [Pi.single_eq_of_ne hsr]
  · rw [if_neg hr, map_zero]
    simp

/-- Equal lists where the moving crossings agree give equal components at one choice of the
pair. -/
theorem component_twin_of_terms (hU : StrictConvex ℝ U) (hUc : IsClosed U) {b : ℕ}
    {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hx : m ≤ (x : ℕ)) (hx' : m ≤ (x' : ℕ))
    (hf : IsLocalMapWith U m tf f) (hg : IsLocalMapWith U m tg g)
    (htf : ∀ a a', a ((x : ℕ) - m) = a' ((x' : ℕ) - m) → tf a a' = tg a a')
    {r : D.State} (hr : r ∈ pairStates D x y b) {r' : D'.State}
    (hr' : r' ∈ pairStates D' x' y' b) (v : StateSpace N ℤ (D.resolution r)) :
    g.component (switchState D {x, y} r) (switchState D' {x', y'} r')
        (spaceCast (resolution_twin r) v) =
      spaceCast (resolution_twin r') (f.component r r' v) := by
  have e : innerState D m r ((x : ℕ) - m) = innerState D' m r' ((x' : ℕ) - m) :=
    (innerState_eq_choice hx r).trans
      (hr.1.trans (hr'.1.symm.trans (innerState_eq_choice hx' r').symm))
  exact component_switchAt_of_terms hU hUc hf hg (htf _ _ e) (resolution_twin r)
    (resolution_twin r') v

/-- **Twins made of one list of pieces have twin shape.** -/
theorem hasTwinShape_of_terms (hA : AgreeOutside D D' U m) (h : IsSignedPair D x y)
    (h' : IsSignedPair D' x' y') (hy : (y : ℕ) < m) (hyy : (y' : ℕ) = y) (hx : m ≤ (x : ℕ))
    (hx' : m ≤ (x' : ℕ)) {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hf : IsLocalMapWith U m tf f) (hg : IsLocalMapWith U m tg g)
    (hmf : IsPairMonotone x y x' y' f)
    (hmg : IsPairMonotone (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) x y x' y' g)
    (htf : ∀ a b, a ((x : ℕ) - m) = b ((x' : ℕ) - m) → tf a b = tg a b)
    {f' : GradedChainMap N D' D 0} (hmf' : IsPairMonotone x' y' x y f')
    (hinv : ∀ r ∈ pairStates D x y 0, ∀ r' ∈ pairStates D x y 0,
      (FoamKom.compose f f').component r r' = (FoamKom.identity N D).component r r') :
    HasTwinShape x y x' y' f g := by
  have hP : ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
      (c ∈ ({x, y} : Finset _) ↔ c' ∈ ({x', y'} : Finset _)) := fun c c' e hc => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hcut : ∀ b i, ((hmf.cut b).comp (twinPart N h' b)).toFun i =
      ((twinPart N h b).comp (hmg.cut b)).toFun i := fun b =>
    cut_comp_twinPart h h' hmf hmg fun _ hr _ hr' =>
      component_twin_of_terms hA.1 hA.2.1.isClosed hx hx' hf hg htf hr hr'
  obtain ⟨hsame, hsplit⟩ :=
    isSplitPart_of_isSmoothTwin (ι := twinPart N h 0) (ι' := twinPart N h' 0) (v := hmg.cut 0)
      ⟨.of_eq (hcut 0), isLeftInvertible_cut hmf hmf' hinv⟩
  refine ⟨h, h', f, g, hmf, hmg, FoamKom.isHomotopic_of_eq rfl fun _ => rfl,
    FoamKom.isHomotopic_of_eq rfl fun _ => rfl,
    keepsEnds_of_isLocalMapWith h.uncoloured h'.uncoloured hA hf hyy.symm hy,
    keepsEnds_of_isLocalMapWith (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) h.uncoloured
      h'.uncoloured (agreeOutside_switchAt hA hP) hg hyy.symm hy,
    ⟨1, .of_eq fun i => ?_⟩, hsame, hsplit⟩
  rw [PartMap.zsmul_toFun, one_smul]
  exact hcut 1 i

/-! ### After an affine map -/

variable (A : OrientedAffine)

/-- Moving keeps the signs. -/
theorem crossingSign_diagram (E : DrawnDiagram) (c : Fin E.numCrossings) :
    (A.diagram E).crossingSign c = E.crossingSign c := by
  classical
  exact if_congr (A.isPositive_diagram E c) rfl rfl

/-- Moving keeps the degree at a crossing. -/
theorem crossingDegree_diagram (c : Fin D.numCrossings) (r : D.State) :
    crossingDegree (A.diagram D) c (A.stateEquiv D r) = crossingDegree D c r := by
  rw [crossingDegree, crossingDegree, A.val_stateEquiv, crossingSign_diagram]

/-- A moved map has a component only where the map has one. -/
theorem component_ne_zero_of_chainMap {f : GradedChainMap N D D' d} {r : D.State} {r' : D'.State}
    (h : (A.chainMap f).component (A.stateEquiv D r) (A.stateEquiv D' r') ≠ 0) :
    f.component r r' ≠ 0 := fun h0 => h (A.component_ext fun v => by
  rw [A.component_chainMap, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply])

/-- **Moved maps are monotone at the pair.** -/
theorem isPairMonotone_chainMap {f : GradedChainMap N D D' 0}
    (h : IsPairMonotone x y x' y' f) :
    IsPairMonotone (D := A.diagram D) (D' := A.diagram D') x y x' y' (A.chainMap f) where
  sign_moving := by
    rw [crossingSign_diagram, crossingSign_diagram]
    exact h.sign_moving
  sign_waiting := by
    rw [crossingSign_diagram, crossingSign_diagram]
    exact h.sign_waiting
  monotone := A.forall_state.2 fun r => A.forall_state.2 fun r' hlt => by
    rw [crossingDegree_diagram, crossingDegree_diagram] at hlt
    by_contra hne
    exact component_ne_zero_of_chainMap A hne (h.monotone r r' hlt)
  keep := A.forall_state.2 fun r => A.forall_state.2 fun r' hne => by
    rw [crossingDegree_diagram, crossingDegree_diagram]
    exact h.keep r r' (component_ne_zero_of_chainMap A hne)

/-- Maps equal in every degree have equal components. -/
theorem component_congr {d' : ℤ} {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : ∀ i, f.toFun i = g.toFun i) (r : D.State) (r' : D'.State) :
    f.component r r' = g.component r r' := by
  simp only [GradedChainMap.component, h]

/-- **A map back that is inverse on a part stays so.** -/
theorem component_compose_chainMap {f : GradedChainMap N D D' 0}
    {f' : GradedChainMap N D' D 0} {b : ℕ}
    (hinv : ∀ r ∈ pairStates D x y b, ∀ r' ∈ pairStates D x y b,
      (FoamKom.compose f f').component r r' = (FoamKom.identity N D).component r r') :
    ∀ r ∈ pairStates (A.diagram D) x y b, ∀ r' ∈ pairStates (A.diagram D) x y b,
      (FoamKom.compose (A.chainMap f) (A.chainMap f')).component r r' =
        (FoamKom.identity N (A.diagram D)).component r r' := by
  refine A.forall_state.2 fun r hr => A.forall_state.2 fun r' hr' => A.component_ext fun v => ?_
  rw [component_congr (g := A.chainMap (FoamKom.compose f f')) (fun i => ?_),
    component_congr (f := FoamKom.identity N (A.diagram D))
      (g := A.chainMap (FoamKom.identity N D)) (fun i => ?_), A.component_chainMap,
    A.component_chainMap, hinv r hr r' hr']
  · exact LinearMap.ext fun z => ((A.chainEquiv N D i).apply_symm_apply z).symm
  · exact LinearMap.ext fun z =>
      congrArg (fun w => A.chainEquiv N D i (f'.toFun i w))
        ((A.chainEquiv N D' i).symm_apply_apply _)

/-- **Twins made of one list keep twin shape after an affine map.** -/
theorem hasTwinShape_chainMap (hA : AgreeOutside D D' U m) (h : IsSignedPair D x y)
    (h' : IsSignedPair D' x' y') (hy : (y : ℕ) < m) (hyy : (y' : ℕ) = y) (hx : m ≤ (x : ℕ))
    (hx' : m ≤ (x' : ℕ)) {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hf : IsLocalMapWith U m tf f) (hg : IsLocalMapWith U m tg g)
    (hmf : IsPairMonotone x y x' y' f)
    (hmg : IsPairMonotone (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) x y x' y' g)
    (htf : ∀ a b, a ((x : ℕ) - m) = b ((x' : ℕ) - m) → tf a b = tg a b)
    {f' : GradedChainMap N D' D 0} (hmf' : IsPairMonotone x' y' x y f')
    (hinv : ∀ r ∈ pairStates D x y 0, ∀ r' ∈ pairStates D x y 0,
      (FoamKom.compose f f').component r r' = (FoamKom.identity N D).component r r') :
    HasTwinShape (D := A.diagram D) (D' := A.diagram D') x y x' y' (A.chainMap f)
      (A.chainMap g) :=
  hasTwinShape_of_terms (A.agreeOutside_diagram hA)
    ⟨h.uncoloured, h.ne, by
      rw [crossingSign_diagram, crossingSign_diagram]
      exact h.sign⟩
    ⟨h'.uncoloured, h'.ne, by
      rw [crossingSign_diagram, crossingSign_diagram]
      exact h'.sign⟩
    hy hyy hx hx' (A.isLocalMapWith_chainMap hf) (A.isLocalMapWith_chainMap hg)
    (isPairMonotone_chainMap A hmf) (isPairMonotone_chainMap A hmg)
    (fun a b e => congrArg (List.map A.term) (htf a b e)) (isPairMonotone_chainMap A hmf')
    (component_compose_chainMap A hinv)

end KhovanovStudies.LasagnaBraid

end
