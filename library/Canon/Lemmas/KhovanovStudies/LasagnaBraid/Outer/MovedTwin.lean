/-
Twin moves after an affine map.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.MoveTwin
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.TwinComponents

/-!
# Twin moves after an affine map

An oriented affine map of the plane carries twins at a pair to twins at the moved pair: it keeps
the signs, commutes with the equality of the resolutions of switched diagrams and with the gates.

* `KhovanovStudies.LasagnaBraid.stateSpaceEquiv_cast`: the isomorphisms and equal resolutions.
* `KhovanovStudies.LasagnaBraid.gate_chainEquiv`: the gates.
* `KhovanovStudies.LasagnaBraid.into_chainMap`, `KhovanovStudies.LasagnaBraid.outOf_chainMap`,
  `KhovanovStudies.LasagnaBraid.inverse_chainMap`: proportions and inverses.
* `KhovanovStudies.LasagnaBraid.exists_switched`: the maps to and from the switched diagram.
* `KhovanovStudies.LasagnaBraid.IsTwinMove.exists_moved`: **moved twins are twins.**
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} (A : OrientedAffine) {D E : DrawnDiagram}

/-- The isomorphisms of equal webs renamed to equal webs are one. -/
theorem renameEquiv_spaceCast {π : ℝ × ℝ ≃ ℝ × ℝ} {Γ Δ Γ' Δ' : PlaneWeb} (e : Δ = Γ)
    (e' : Δ' = Γ') (hΓ : IsDualWeb N Γ) (hΔ : IsDualWeb N Δ) (hΓ' : IsDualWeb N Γ')
    (hΔ' : IsDualWeb N Δ') (h : PlaneWeb.IsRenaming π Γ Γ') (h' : PlaneWeb.IsRenaming π Δ Δ')
    (v : StateSpace N ℤ Γ) :
    renameEquiv hΔ hΔ' h' (spaceCast e v) = spaceCast e' (renameEquiv hΓ hΓ' h v) := by
  subst e e'
  rfl

/-- Moving commutes with the equality of resolutions. -/
theorem stateSpaceEquiv_cast {W : DrawnDiagram} {r : D.State} {s : W.State}
    (e : W.resolution s = D.resolution r)
    (e' : (A.diagram W).resolution (A.stateEquiv W s) =
      (A.diagram D).resolution (A.stateEquiv D r))
    (v : StateSpace N ℤ (D.resolution r)) :
    A.stateSpaceEquiv N W s (spaceCast e v) = spaceCast e' (A.stateSpaceEquiv N D r v) :=
  renameEquiv_spaceCast e e' (D.isDualWeb_resolution N r) (W.isDualWeb_resolution N s)
    ((A.diagram D).isDualWeb_resolution N _) ((A.diagram W).isDualWeb_resolution N _)
    (A.isRenaming_resolution D r) (A.isRenaming_resolution W s) v

/-- Moving commutes with the gates at a pair. -/
theorem gate_chainEquiv (x y : Fin D.numCrossings) (b : ℕ) (i : ℤ) (z : D.Chain N ℤ i) :
    gate (A.diagram D) (pairStates (A.diagram D) x y b) i (A.chainEquiv N D i z) =
      A.chainEquiv N D i (gate D (pairStates D x y b) i z) := funext fun q => by
  classical
  obtain ⟨q, rfl⟩ := (A.degreeEquiv D i).surjective q
  rw [gate_apply, A.chainEquiv_apply, A.chainEquiv_apply, gate_apply]
  by_cases h : q.1 ∈ pairStates D x y b
  · exact (if_pos h).trans (congrArg (A.stateSpaceEquiv N D q.1) (if_pos h).symm)
  · exact (if_neg h).trans
      ((map_zero (A.stateSpaceEquiv N D q.1)).symm.trans (congrArg _ (if_neg h).symm))

/-- Moving keeps the degree of a pair. -/
theorem pairDegree_diagram (x y : Fin D.numCrossings) (r : D.State) :
    pairDegree (A.diagram D) x y (A.stateEquiv D r) = pairDegree D x y r := by
  rw [pairDegree, pairDegree, crossingDegree_diagram, crossingDegree_diagram]

/-- **Proportional components into the states stay proportional**, in any diagram equal to the
moved one. -/
theorem into_chainMap {W V : DrawnDiagram} {τ : D.State → W.State}
    (hq : ∀ s, W.resolution (τ s) = D.resolution s) {f : GradedChainMap N E D 0}
    {g : GradedChainMap N E W 0} {g₂ : GradedChainMap N (A.diagram E) V 0}
    (hV : V = A.diagram W) (hg : HEq g₂ (A.chainMap g)) {z : ℤ} (r : E.State) (s : D.State)
    (hc : ∀ v : StateSpace N ℤ (E.resolution r),
      g.component r (τ s) v = z • spaceCast (hq s) (f.component r s v))
    {t : V.State} (ht : ∀ (c : Fin V.numCrossings) (c' : Fin W.numCrossings),
      (c : ℕ) = c' → (t c : ℕ) = τ s c')
    (e : V.resolution t = (A.diagram D).resolution (A.stateEquiv D s))
    (v : StateSpace N ℤ ((A.diagram E).resolution (A.stateEquiv E r))) :
    g₂.component (A.stateEquiv E r) t v =
      z • spaceCast e ((A.chainMap f).component (A.stateEquiv E r) (A.stateEquiv D s) v) := by
  subst hV
  obtain rfl := eq_of_heq hg
  obtain rfl : t = A.stateEquiv W (τ s) := funext fun c => Fin.ext (ht c c rfl)
  obtain ⟨v, rfl⟩ := (A.stateSpaceEquiv N E r).surjective v
  rw [A.component_chainMap, A.component_chainMap, hc v, map_zsmul,
    stateSpaceEquiv_cast A (hq s) e]

/-- **Proportional components out of the states stay proportional**, in any diagram equal to the
moved one. -/
theorem outOf_chainMap {W V : DrawnDiagram} {τ : D.State → W.State}
    (hq : ∀ s, W.resolution (τ s) = D.resolution s) {f' : GradedChainMap N D E 0}
    {g' : GradedChainMap N W E 0} {g₂ : GradedChainMap N V (A.diagram E) 0}
    (hV : V = A.diagram W) (hg : HEq g₂ (A.chainMap g')) {z : ℤ} (s : D.State) (r : E.State)
    (hc : ∀ v : StateSpace N ℤ (D.resolution s),
      g'.component (τ s) r (spaceCast (hq s) v) = z • f'.component s r v)
    {t : V.State} (ht : ∀ (c : Fin V.numCrossings) (c' : Fin W.numCrossings),
      (c : ℕ) = c' → (t c : ℕ) = τ s c')
    (e : V.resolution t = (A.diagram D).resolution (A.stateEquiv D s))
    (v : StateSpace N ℤ ((A.diagram D).resolution (A.stateEquiv D s))) :
    g₂.component t (A.stateEquiv E r) (spaceCast e v) =
      z • (A.chainMap f').component (A.stateEquiv D s) (A.stateEquiv E r) v := by
  subst hV
  obtain rfl := eq_of_heq hg
  obtain rfl : t = A.stateEquiv W (τ s) := funext fun c => Fin.ext (ht c c rfl)
  obtain ⟨v, rfl⟩ := (A.stateSpaceEquiv N D s).surjective v
  rw [← stateSpaceEquiv_cast A (hq s) e, A.component_chainMap, A.component_chainMap, hc v,
    map_zsmul]

/-- A moved twin has a component only where the twin has one. -/
theorem pairDegree_switched {P : Finset (Fin D.numCrossings)} {x y : Fin D.numCrossings}
    (g : GradedChainMap N E (switchAt D P) 0)
    (hg : ∀ r s, g.component r s ≠ 0 → pairDegree (switchAt D P) x y s = 0) :
    ∀ R S, @GradedChainMap.component N (A.diagram E) (switchAt (A.diagram D) P) 0 (A.chainMap g)
        R S ≠ 0 → pairDegree (switchAt (A.diagram D) P) x y S = 0 :=
  A.forall_state.2 fun r => (A.stateEquiv (switchAt D P)).surjective.forall.2 fun s hn =>
    (pairDegree_diagram (D := switchAt D P) A x y s).trans
      (hg r s (component_ne_zero_of_chainMap A hn))

/-- A moved twin back has a component only where the twin back has one. -/
theorem pairDegree_switched_back {P : Finset (Fin D.numCrossings)} {x y : Fin D.numCrossings}
    (g' : GradedChainMap N (switchAt D P) E 0)
    (hg : ∀ s r, g'.component s r ≠ 0 → pairDegree (switchAt D P) x y s = 0) :
    ∀ S R, @GradedChainMap.component N (switchAt (A.diagram D) P) (A.diagram E) 0 (A.chainMap g')
        S R ≠ 0 → pairDegree (switchAt (A.diagram D) P) x y S = 0 :=
  (A.stateEquiv (switchAt D P)).surjective.forall.2 fun s => A.forall_state.2 fun r hn =>
    (pairDegree_diagram (D := switchAt D P) A x y s).trans
      (hg s r (component_ne_zero_of_chainMap A hn))

/-- Proportional components into a part stay proportional. -/
theorem into_switched {P : Finset (Fin D.numCrossings)} {x y : Fin D.numCrossings} {b : ℕ} {z : ℤ}
    {f : GradedChainMap N E D 0} (g : GradedChainMap N E (switchAt D P) 0)
    (hq : ∀ s, (switchAt D P).resolution (switchState D P s) = D.resolution s)
    (hq' : ∀ S, (switchAt (A.diagram D) P).resolution (switchState (A.diagram D) P S) =
      (A.diagram D).resolution S)
    (hc : ∀ r, ∀ s ∈ pairStates D x y b, ∀ v : StateSpace N ℤ (E.resolution r),
      g.component r (switchState D P s) v =
        z • spaceCast (hq s) (f.component r s v)) :
    ∀ R, ∀ S ∈ pairStates (A.diagram D) x y b, ∀ v : StateSpace N ℤ ((A.diagram E).resolution R),
      @GradedChainMap.component N (A.diagram E) (switchAt (A.diagram D) P) 0 (A.chainMap g) R
          (switchState (A.diagram D) P S) v =
        z • spaceCast (hq' S)
          ((A.chainMap f).component R S v) :=
  A.forall_state.2 fun r => A.forall_state.2 fun s hs =>
    into_chainMap A hq (V := switchAt (A.diagram D) P) rfl
      (g₂ := A.chainMap g) HEq.rfl r s (hc r s hs)
      (fun c d q => congrArg (fun a => (s a : ℕ)) (Fin.ext q : (c : Fin D.numCrossings) = d))
      (hq' (A.stateEquiv D s))

/-- Proportional components out of a part stay proportional. -/
theorem outOf_switched {P : Finset (Fin D.numCrossings)} {x y : Fin D.numCrossings} {b : ℕ} {z : ℤ}
    {f' : GradedChainMap N D E 0} (g' : GradedChainMap N (switchAt D P) E 0)
    (hq : ∀ s, (switchAt D P).resolution (switchState D P s) = D.resolution s)
    (hq' : ∀ S, (switchAt (A.diagram D) P).resolution (switchState (A.diagram D) P S) =
      (A.diagram D).resolution S)
    (hc : ∀ s ∈ pairStates D x y b, ∀ r, ∀ v : StateSpace N ℤ (D.resolution s),
      g'.component (switchState D P s) r (spaceCast (hq s) v) =
        z • f'.component s r v) :
    ∀ S ∈ pairStates (A.diagram D) x y b, ∀ R, ∀ v : StateSpace N ℤ ((A.diagram D).resolution S),
      @GradedChainMap.component N (switchAt (A.diagram D) P) (A.diagram E) 0 (A.chainMap g')
          (switchState (A.diagram D) P S) R
          (spaceCast (hq' S) v) =
        z • (A.chainMap f').component S R v :=
  A.forall_state.2 fun s hs => A.forall_state.2 fun r =>
    outOf_chainMap A hq (V := switchAt (A.diagram D) P) rfl
      (g₂ := A.chainMap g') HEq.rfl s r (hc s hs r)
      (fun c d q => congrArg (fun a => (s a : ℕ)) (Fin.ext q : (c : Fin D.numCrossings) = d))
      (hq' (A.stateEquiv D s))

/-- Conjugated maps are inverse through conjugated projections. -/
theorem inverse_conj {R X X' C C' : Type*} [Semiring R] [AddCommMonoid X] [AddCommMonoid X']
    [AddCommMonoid C] [AddCommMonoid C'] [Module R X] [Module R X'] [Module R C] [Module R C']
    (eX : X ≃ₗ[R] X') (eC : C ≃ₗ[R] C') {f : X →ₗ[R] C} {f' : C →ₗ[R] X} {γ : C →ₗ[R] C}
    {γ' : C' →ₗ[R] C'} (hγ : ∀ z, γ' (eC z) = eC (γ z)) (h₁ : f'.comp (γ.comp f) = LinearMap.id)
    (h₂ : γ.comp (f.comp (f'.comp γ)) = γ) :
    (eX.toLinearMap ∘ₗ f' ∘ₗ eC.symm.toLinearMap).comp
        (γ'.comp (eC.toLinearMap ∘ₗ f ∘ₗ eX.symm.toLinearMap)) = LinearMap.id ∧
      γ'.comp ((eC.toLinearMap ∘ₗ f ∘ₗ eX.symm.toLinearMap).comp
        ((eX.toLinearMap ∘ₗ f' ∘ₗ eC.symm.toLinearMap).comp γ')) = γ' := by
  constructor
  · refine LinearMap.ext fun w => ?_
    obtain ⟨w, rfl⟩ := eX.surjective w
    have e := LinearMap.congr_fun h₁ w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply, hγ] at e ⊢
    rw [e]
  · refine LinearMap.ext fun w => ?_
    obtain ⟨w, rfl⟩ := eC.surjective w
    have e := LinearMap.congr_fun h₂ w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hγ] at e ⊢
    rw [e]

/-- Inverse maps through a pair stay inverse. -/
theorem inverse_chainMap {x y : Fin D.numCrossings} {f : GradedChainMap N E D 0}
    {f' : GradedChainMap N D E 0} (i : ℤ)
    (h₁ : (f'.toFun i).comp ((gate D (pairStates D x y 0) i).comp (f.toFun i)) = LinearMap.id)
    (h₂ : (gate D (pairStates D x y 0) i).comp ((f.toFun i).comp
      ((f'.toFun i).comp (gate D (pairStates D x y 0) i))) = gate D (pairStates D x y 0) i) :
    ((A.chainMap f').toFun i).comp ((gate (A.diagram D) (pairStates (A.diagram D) x y 0) i).comp
        ((A.chainMap f).toFun i)) = LinearMap.id ∧
      (gate (A.diagram D) (pairStates (A.diagram D) x y 0) i).comp (((A.chainMap f).toFun i).comp
          (((A.chainMap f').toFun i).comp
            (gate (A.diagram D) (pairStates (A.diagram D) x y 0) i))) =
        gate (A.diagram D) (pairStates (A.diagram D) x y 0) i := by
  exact inverse_conj (A.chainEquiv N E i) (A.chainEquiv N D i)
    (gate_chainEquiv A x y 0 i) h₁ h₂

/-- The moved maps to and from a switched diagram, as maps of the moved diagram switched. -/
theorem exists_switched {P : Finset (Fin D.numCrossings)} {x y : Fin D.numCrossings}
    {U : Set (ℝ × ℝ)} {f : GradedChainMap N E D 0} {f' : GradedChainMap N D E 0}
    {g : GradedChainMap N E (switchAt D P) 0} {g' : GradedChainMap N (switchAt D P) E 0}
    (hq : ∀ s, (switchAt D P).resolution (switchState D P s) = D.resolution s)
    {P' : Finset (Fin (A.diagram D).numCrossings)} (hP : P' = P)
    (hq' : ∀ S, (switchAt (A.diagram D) P').resolution (switchState (A.diagram D) P' S) =
      (A.diagram D).resolution S)
    (hg : ∀ r s, g.component r s ≠ 0 → pairDegree (switchAt D P) x y s = 0)
    (hg' : ∀ s r, g'.component s r ≠ 0 → pairDegree (switchAt D P) x y s = 0)
    (hinto : ∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ r, ∀ s ∈ pairStates D x y b,
      ∀ v : StateSpace N ℤ (E.resolution r), g.component r (switchState D P s) v =
        z • spaceCast (hq s) (f.component r s v))
    (hout : ∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ s ∈ pairStates D x y b, ∀ r,
      ∀ v : StateSpace N ℤ (D.resolution s),
        g'.component (switchState D P s) r (spaceCast (hq s) v) =
          z • f'.component s r v)
    (hG : IsReidemeisterMap U g) (hG' : IsReidemeisterMap U g') :
    ∃ (G : GradedChainMap N (A.diagram E) (switchAt (A.diagram D) P') 0)
      (G' : GradedChainMap N (switchAt (A.diagram D) P') (A.diagram E) 0),
      IsReidemeisterMap (A.map '' U) G ∧ IsReidemeisterMap (A.map '' U) G' ∧
      (∀ R S, G.component R S ≠ 0 → pairDegree (switchAt (A.diagram D) P') x y S = 0) ∧
      (∀ S R, G'.component S R ≠ 0 → pairDegree (switchAt (A.diagram D) P') x y S = 0) ∧
      (∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ R, ∀ S ∈ pairStates (A.diagram D) x y b,
        ∀ v : StateSpace N ℤ ((A.diagram E).resolution R),
          G.component R (switchState (A.diagram D) P' S) v =
            z • spaceCast (hq' S)
              ((A.chainMap f).component R S v)) ∧
      ∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ S ∈ pairStates (A.diagram D) x y b, ∀ R,
        ∀ v : StateSpace N ℤ ((A.diagram D).resolution S),
          G'.component (switchState (A.diagram D) P' S) R
              (spaceCast (hq' S) v) =
            z • (A.chainMap f').component S R v := by
  subst hP
  exact ⟨A.chainMap g, A.chainMap g', A.isReidemeisterMap_chainMap hG, A.isReidemeisterMap_chainMap hG',
    pairDegree_switched A g hg, pairDegree_switched_back A g' hg',
    fun b => (hinto b).imp fun _ h => ⟨h.1, into_switched A g hq hq' h.2⟩,
    fun b => (hout b).imp fun _ h => ⟨h.1, outOf_switched A g' hq hq' h.2⟩⟩

/-- **Moved twins are twins**, and moved maps of a move are maps of a move. -/
theorem IsTwinMove.exists_moved {x y : Fin D.numCrossings} {U : Set (ℝ × ℝ)}
    {f : GradedChainMap N E D 0} {f' : GradedChainMap N D E 0}
    {g : GradedChainMap N E (switchAt D {x, y}) 0} {g' : GradedChainMap N (switchAt D {x, y}) E 0}
    (h : IsTwinMove x y f f' g g') (hF : IsReidemeisterMap U f) (hF' : IsReidemeisterMap U f')
    (hG : IsReidemeisterMap U g) (hG' : IsReidemeisterMap U g') :
    ∃ (F : GradedChainMap N (A.diagram E) (A.diagram D) 0)
      (F' : GradedChainMap N (A.diagram D) (A.diagram E) 0)
      (G : GradedChainMap N (A.diagram E) (switchAt (A.diagram D) {x, y}) 0)
      (G' : GradedChainMap N (switchAt (A.diagram D) {x, y}) (A.diagram E) 0),
      IsTwinMove (D := A.diagram D) x y F F' G G' ∧ IsReidemeisterMap (A.map '' U) F ∧
        IsReidemeisterMap (A.map '' U) F' ∧ IsReidemeisterMap (A.map '' U) G ∧
        IsReidemeisterMap (A.map '' U) G' := by
  obtain ⟨G, G', iG, iG', bornG, readG, into, outOf⟩ :=
    exists_switched A (@resolution_twin D x y)
      (P' := Insert.insert (α := Fin (A.diagram D).numCrossings) x
        (Singleton.singleton (α := Fin (A.diagram D).numCrossings) y)) rfl
      (@resolution_twin (A.diagram D) x y) h.born_twin h.read_twin h.into h.outOf hG hG'
  refine ⟨A.chainMap f, A.chainMap f', G, G',
    { signed := ⟨h.signed.uncoloured, h.signed.ne, by
        rw [crossingSign_diagram, crossingSign_diagram]
        exact h.signed.sign⟩
      born := A.forall_state.2 fun r => A.forall_state.2 fun s hn =>
        (pairDegree_diagram A x y s).trans (h.born r s (component_ne_zero_of_chainMap A hn))
      read := A.forall_state.2 fun s => A.forall_state.2 fun r hn =>
        (pairDegree_diagram A x y s).trans (h.read s r (component_ne_zero_of_chainMap A hn))
      born_twin := bornG
      read_twin := readG
      into := into
      outOf := outOf
      inverse := fun i => (inverse_chainMap A i (h.inverse i) (h.inverse_gate i)).1
      inverse_gate := fun i => (inverse_chainMap A i (h.inverse i) (h.inverse_gate i)).2 },
    A.isReidemeisterMap_chainMap hF, A.isReidemeisterMap_chainMap hF', iG, iG'⟩

end KhovanovStudies.LasagnaBraid

end
