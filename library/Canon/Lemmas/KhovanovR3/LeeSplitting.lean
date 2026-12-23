/-
Lee's splitting at a third Reidemeister move in Lee's position.
-/
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.LabelAt
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.ResolveRange
import Canon.Lemmas.KhovanovR3.LeePosition
import Canon.Lemmas.KhovanovR3.SmoothedTriangleCode
import Canon.Lemmas.KhovanovR3.TriangleChains
import Mathlib.Algebra.DirectSum.Module

/-!
# Lee's splitting at a third Reidemeister move

In the cube of resolutions of each of the two diagrams the enhanced states over `000` and over
the state in which the triangle is a small circle (`010` in `D`, `100` in `D'`) are matched with
their images under two edge maps; cancelling the matched pairs splits the chains into two
acyclic subcomplexes and the subcomplex `X₁` of the chains `v + β v`, and the complexes left over
by the two diagrams are identified by the bijection of the remaining enhanced states.

## Main results

* `KhovanovR3.IsLeePosition.transport_comm`: the identification of the remaining enhanced
  states is a chain map for the differentials left by the two cancellations;
* `KhovanovR3.IsLeePosition.exists_splitting_eq`: the splittings of the two complexes and the
  isomorphism of their first parts, for a move in Lee's position, all six parts being described;
* `KhovanovR3.IsLeePosition.exists_splitting`: the same without the description of the acyclic
  parts.
-/

namespace KhovanovR3

open Diagram Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace
  MatchingSplitting

universe u

variable {R : Type u} [CommRing R] {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart}
  {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

open Classical in
/-- The identification of the enhanced states left over on the two sides of the move carries
the differential that Lee's cancellation leaves on the first diagram to the one it leaves on the
second. -/
theorem IsLeePosition.transport_comm (hL : IsLeePosition D D' a b c x y z e r)
    (hT' : IsTriangleCube D'.circleOf (fun k => D'.edgeOf (k, 0)) (fun k => D'.edgeOf (k, 2))
      (e b) (e a) (e c) false (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))))
    {e₀ : (Src D.Circle b a c false ⊕ Tgt D.Circle b a c false) ⊕
      (Src D.Circle b a c false ⊕ Tgt D.Circle b a c false) ⊕
        Rest D.Circle b a c false ≃ Gen D.Circle}
    (hM : IsTriangleMatching D.circleOf b a c false (innerEdges D x y z) e₀)
    {e₁ : (Src D'.Circle (e b) (e a) (e c) false ⊕ Tgt D'.Circle (e b) (e a) (e c) false) ⊕
      (Src D'.Circle (e b) (e a) (e c) false ⊕ Tgt D'.Circle (e b) (e a) (e c) false) ⊕
        Rest D'.Circle (e b) (e a) (e c) false ≃ Gen D'.Circle}
    (hM₁ : IsTriangleMatching D'.circleOf (e b) (e a) (e c) false
      (innerEdges D' (dartEquiv e r (D.opp x)) (dartEquiv e r (D.opp y))
        (dartEquiv e r (D.opp z))) e₁)
    (hc' : IsCancellation (differential R D') ((sigmaChains R D').conj (restr R (IsSource e₁)))
        ((sigmaChains R D').conj (restr R (IsTarget e₁)))
        ((sigmaChains R D').conj
          (matchInv e₁ fun k => (matchSign (Λ := ℤ) CubeCommutes.edgeSign (e b) (e a) (e c) false k : R))))
    (β : {S : EnhancedState D // RestState b a c false S.state} ≃
      {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state})
    (hβ : ∀ (w : Gen D.Circle) (hw : RestState b a c false w.1)
      (x' : Gen (pullCirc e D'.Circle)),
      Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hL.loops.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false w x' →
      (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
        (EnhancedState.equivSigma D').symm (push e D'.Circle x'))
    (v : EnhancedState D → R) :
    transport R β (pW ((sigmaChains R D).conj (restr R (IsSource e₀)))
        ((sigmaChains R D).conj (restr R (IsTarget e₀)))
        (differential R D (incl (differential R D) ((sigmaChains R D).conj (restr R (IsSource e₀)))
          ((sigmaChains R D).conj (restr R (IsTarget e₀)))
          ((sigmaChains R D).conj
            (matchInv e₀ fun k => (matchSign (Λ := ℤ) CubeCommutes.edgeSign b a c false k : R))) v))) =
      pW ((sigmaChains R D').conj (restr R (IsSource e₁)))
        ((sigmaChains R D').conj (restr R (IsTarget e₁)))
        (differential R D' (incl (differential R D')
          ((sigmaChains R D').conj (restr R (IsSource e₁)))
          ((sigmaChains R D').conj (restr R (IsTarget e₁)))
          ((sigmaChains R D').conj (matchInv e₁ fun k =>
            (matchSign (Λ := ℤ) CubeCommutes.edgeSign (e b) (e a) (e c) false k : R)))
          (transport R β v))) := by
  have hP := hL.isTrianglePair
  have hTp := hP.tri'
  obtain ⟨e₀', hM'⟩ := hTp.exists_matching
  have hU := isUnital_mulCoeff_comulCoeff
  have hI : IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff CubeCommutes.edgeSign
      (PlanarCube.incidence D) :=
    CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _
  have hI₁ : IsCubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
      CubeCommutes.edgeSign (PlanarCube.incidence D') :=
    CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _
  have hI' := isCubeIncidence_pull e hI₁
  have hd := sigmaChains_symm_conj_differential (R := R) hL.planar
  have hd' := pullChains_symm_conj_differential (R := R) e hL.planar'
  have hsq' : ∀ (s : D.State) (k : D.Crossing), CubeCommutes.edgeSign (s ∘ e.symm) (e k) *
      CubeCommutes.edgeSign (s ∘ e.symm) (e k) = 1 :=
    fun s k => KhovanovB.CubeRelabel.edgeSign_mul_self _ _
  have hdd' : ∀ f : Gen (pullCirc e D'.Circle) → R,
      (pullChains R e).symm.conj (differential R D')
        ((pullChains R e).symm.conj (differential R D') f) = 0 := by
    intro f
    have h := LinearMap.congr_fun (differential_comp_differential R hL.planar') (pullChains R e f)
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, h, map_zero]
  have hcp := (hM'.isCancellation (R := R) hTp hI' hU hsq' hd' hdd').conj (pullChains R e)
  rw [pullChains_conj_symm_conj] at hcp
  have hA : (pullChains R e).conj (restr R (IsSource e₀')) =
      (sigmaChains R D').conj (restr R (IsSource e₁)) := by
    refine LinearMap.ext fun f => funext fun S => ?_
    rw [pullChains_conj_restr_apply, sigmaChains_conj_restr_apply,
      isSource_push_iff e hT' hM' hM₁, Equiv.apply_symm_apply]
  have hB : (pullChains R e).conj (restr R (IsTarget e₀')) =
      (sigmaChains R D').conj (restr R (IsTarget e₁)) := by
    refine LinearMap.ext fun f => funext fun S => ?_
    rw [pullChains_conj_restr_apply, sigmaChains_conj_restr_apply,
      isTarget_push_iff e hT' hM' hM₁, Equiv.apply_symm_apply]
  rw [hA, hB] at hcp
  have hΨ := hcp.ψ_unique hc'
  have key := hP.conj_pW_d_incl_comm (R := R) (by decide) (by decide) hU isSignSystem_edgeSign
    (fun s k => congrFun (congrFun hL.sign_eq s) k) hI hI' hM hM'
    (fun s _ => hL.triGauge_eq_one s) hd hd' (sigmaChains R D) (pullChains R e)
    (transport R β)
    (fun u x' hx => by
      rw [pullChains_symm_apply]
      exact transport_apply_of_not β u fun h => hx ((restState_push_iff e x').2 h))
    (fun u w x' hw hp => by
      rw [pullChains_symm_apply, ← hβ w hw x' hp, transport_apply_coe]
      rfl) v
  rw [sigmaChains_conj_symm_conj, pullChains_conj_symm_conj, hA, hB, hΨ] at key
  exact key

open Classical in
/-- **Lee's cancellations on the two sides of the move**, with the identification of the
enhanced states left over as a chain map of what remains. -/
theorem IsLeePosition.exists_cancellations (hL : IsLeePosition D D' a b c x y z e r)
    (β : {S : EnhancedState D // RestState b a c false S.state} ≃
      {S' : EnhancedState D' // RestState (e b) (e a) (e c) false S'.state})
    (hβ : ∀ (w : Gen D.Circle) (hw : RestState b a c false w.1)
      (x' : Gen (pullCirc e D'.Circle)),
      Partner (outerEdge D x y z) (flipOuterEdge (dartEquiv e r) hL.loops.symm) D.circleOf
        (pullCircle e D'.circleOf) b a c false w x' →
      (β ⟨(EnhancedState.equivSigma D).symm w, hw⟩).1 =
        (EnhancedState.equivSigma D').symm (push e D'.Circle x')) :
    ∃ (pU pV ψ p₁ p₂ : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R))
      (pU' pV' ψ' p₁' p₂' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R)),
      IsCancellation (differential R D) pU pV ψ ∧ IsTwoParts pU p₁ p₂ ∧
      (∀ j, IsGraded (fun i => bracketPiece R D i j) (differential R D) pU pV ψ p₁ p₂) ∧
      (∀ f : EnhancedState D → R,
        pW pU pV f = f ↔ ∀ S, f S ≠ 0 → RestState b a c false S.state) ∧
      (∀ v : EnhancedState D → R, (∀ S, v S ≠ 0 → RestState b a c false S.state) →
        incl (differential R D) pU pV ψ v = v + splitOff R D a x false (Matrix.vecMulLinear
          (Matrix.of fun S T : EnhancedState D =>
            if S.state a = true ∧ S.state b = false ∧ S.state c = false ∧ T.state b = true
            then ((incidence D S T).natAbs : R) else 0) v)) ∧
      IsCancellation (differential R D') pU' pV' ψ' ∧ IsTwoParts pU' p₁' p₂' ∧
      (∀ j, IsGraded (fun i => bracketPiece R D' i j) (differential R D') pU' pV' ψ' p₁' p₂') ∧
      (∀ f : EnhancedState D' → R,
        pW pU' pV' f = f ↔ ∀ S, f S ≠ 0 → RestState (e b) (e a) (e c) false S.state) ∧
      (∀ v : EnhancedState D' → R,
        (∀ S, v S ≠ 0 → RestState (e b) (e a) (e c) false S.state) →
        incl (differential R D') pU' pV' ψ' v =
          v + splitOff R D' (e a) (dartEquiv e r (D.opp x)) false (Matrix.vecMulLinear
            (Matrix.of fun S T : EnhancedState D' =>
              if S.state (e a) = true ∧ S.state (e b) = false ∧ S.state (e c) = false ∧
                T.state (e b) = true
              then ((incidence D' S T).natAbs : R) else 0) v)) ∧
      (∀ v, transport R β (pW pU pV v) = transport R β v) ∧
      (∀ v, pW pU' pV' (transport R β v) = transport R β v) ∧
      (∀ v, transport R β (pW pU pV (differential R D (incl (differential R D) pU pV ψ v))) =
        pW pU' pV' (differential R D' (incl (differential R D') pU' pV' ψ' (transport R β v)))) ∧
      ((∀ f, f ∈ LinearMap.range p₁ ↔ ∀ S, f S ≠ 0 →
          S.state b = false ∧ S.state a = false ∧ S.state c = false) ∧
        ∀ f, f ∈ LinearMap.range p₂ ↔ ∃ u : EnhancedState D → R, (∀ T, u T ≠ 0 →
          T.state b = true ∧ T.state a = true ∧ T.state c = false) ∧
          splitOff R D a x false u = f) ∧
      (∀ f, f ∈ LinearMap.range p₁' ↔ ∀ S, f S ≠ 0 →
          S.state (e b) = false ∧ S.state (e a) = false ∧ S.state (e c) = false) ∧
        ∀ f, f ∈ LinearMap.range p₂' ↔ ∃ u : EnhancedState D' → R, (∀ T, u T ≠ 0 →
          T.state (e b) = true ∧ T.state (e a) = true ∧ T.state (e c) = false) ∧
          splitOff R D' (e a) (dartEquiv e r (D.opp x)) false u = f := by
  have hT := hL.isTrianglePair.tri
  obtain ⟨e₀, hM⟩ := hT.exists_matching
  obtain ⟨e₁, hM₁⟩ := hL.isTriangleCube'.exists_matching
  obtain ⟨hc, ⟨p₁, p₂, h2, hg, hr⟩, hpW, hincl⟩ :=
    hM.cancellation_chains (R := R) hL.planar hT (Or.inl hL.succ) hL.edgeOf_mem
  obtain ⟨hc', ⟨p₁', p₂', h2', hg', hr'⟩, hpW', hincl'⟩ :=
    hM₁.cancellation_chains (R := R) hL.planar' hL.isTriangleCube' (Or.inr hL.succ')
      hL.edgeOf_mem'
  refine ⟨_, _, _, p₁, p₂, _, _, _, p₁', p₂', hc, h2, hg, fun f => ⟨fun hf S hS => ?_,
    fun hf => ?_⟩, hincl, hc', h2', hg', fun f => ⟨fun hf S hS => ?_, fun hf => ?_⟩, hincl',
    fun v => ?_, fun v => ?_, fun v => hL.transport_comm hL.isTriangleCube' hM hM₁ hc' β hβ v,
    hr, hr'⟩
  · by_contra hn
    exact hS (by rw [← hf, hpW, if_neg hn])
  · funext S
    rw [hpW]
    by_cases h0 : f S = 0
    · rw [h0, ite_self]
    · rw [if_pos (hf S h0)]
  · by_contra hn
    exact hS (by rw [← hf, hpW', if_neg hn])
  · funext S
    rw [hpW']
    by_cases h0 : f S = 0
    · rw [h0, ite_self]
    · rw [if_pos (hf S h0)]
  · funext S'
    by_cases h : RestState (e b) (e a) (e c) false S'.state
    · obtain ⟨w, rfl⟩ : ∃ w, (β w).1 = S' := ⟨β.symm ⟨S', h⟩, by rw [Equiv.apply_symm_apply]⟩
      rw [transport_apply_coe, transport_apply_coe, hpW, if_pos w.2]
    · rw [transport_apply_of_not β _ h, transport_apply_of_not β _ h]
  · funext S'
    rw [hpW']
    by_cases h : RestState (e b) (e a) (e c) false S'.state
    · rw [if_pos h]
    · rw [if_neg h, transport_apply_of_not β _ h]

/-- **Lee's splitting for the third Reidemeister move**, for a move in Lee's position: the
splittings of the chains of the two diagrams, the identification `J` of the chains over the
remaining states and the isomorphism `ρ` of the first parts, for the parts `P₀`, `P₁`, `Q₀`,
`Q₁` described by the states over which their chains live.  The acyclic parts are Lee's: the chains
`u + d v` with `u`, `v` over the states in which `a`, `b`, `c` are smoothed by `0`, and the chains
`t u + d (t v)` with `u`, `v` over the states in which they are smoothed by `1`, `1`, `0`; the same
holds for the second diagram. -/
theorem IsLeePosition.exists_splitting_eq (hL : IsLeePosition D D' a b c x y z e r)
    (P₀ P₁ : Submodule R (EnhancedState D → R)) (Q₀ Q₁ : Submodule R (EnhancedState D' → R))
    (hP₀ : ∀ f, f ∈ P₀ ↔
      ∀ S, f S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true)
    (hP₁ : ∀ f, f ∈ P₁ ↔ ∀ S, f S ≠ 0 → S.state c = true)
    (hQ₀ : ∀ f, f ∈ Q₀ ↔
      ∀ S, f S ≠ 0 → S.state (e c) = false ∧ S.state (e a) = true ∧ S.state (e b) = false)
    (hQ₁ : ∀ f, f ∈ Q₁ ↔ ∀ S, f S ≠ 0 → S.state (e c) = true)
    (d δ t : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R))
    (hd : d = differential R D) (hδ : δ = edgeMap R D b) (ht : t = splitOff R D a x false)
    (d' δ' t' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
    (hd' : d' = differential R D') (hδ' : δ' = edgeMap R D' (e b))
    (ht' : t' = splitOff R D' (e a) (dartEquiv e r (D.opp x)) false) :
    ∃ (X : Fin 3 → Submodule R (EnhancedState D → R))
      (Y : Fin 3 → Submodule R (EnhancedState D' → R))
      (J ρ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)),
      ((∀ A : Submodule R (EnhancedState D → R), (∀ f, f ∈ A ↔ ∀ S, f S ≠ 0 →
            S.state a = false ∧ S.state b = false ∧ S.state c = false) → X 1 = A ⊔ A.map d) ∧
        (∀ B : Submodule R (EnhancedState D → R), (∀ f, f ∈ B ↔ ∀ S, f S ≠ 0 →
            S.state a = true ∧ S.state b = true ∧ S.state c = false) →
          X 2 = B.map t ⊔ (B.map t).map d) ∧
        (∀ A : Submodule R (EnhancedState D' → R), (∀ f, f ∈ A ↔ ∀ S, f S ≠ 0 →
            S.state (e a) = false ∧ S.state (e b) = false ∧ S.state (e c) = false) →
          Y 1 = A ⊔ A.map d') ∧
        ∀ B : Submodule R (EnhancedState D' → R), (∀ f, f ∈ B ↔ ∀ S, f S ≠ 0 →
            S.state (e a) = true ∧ S.state (e b) = true ∧ S.state (e c) = false) →
          Y 2 = B.map t' ⊔ (B.map t').map d') ∧
      X 0 = P₀.map (LinearMap.id + t ∘ₗ δ) ⊔ P₁ ∧
      Y 0 = Q₀.map (LinearMap.id + t' ∘ₗ δ') ⊔ Q₁ ∧
      (∀ k, X k ≤ (X k).comap d ∧ X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2) ∧
      (∀ k, Y k ≤ (Y k).comap d' ∧ Y k = ⨆ p : ℤ × ℤ, Y k ⊓ bracketPiece R D' p.1 p.2) ∧
      DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
      (∀ k, k ≠ 0 → ∀ v ∈ X k, d v = 0 → ∃ w ∈ X k, d w = v) ∧
      (∀ k, k ≠ 0 → ∀ v ∈ Y k, d' v = 0 → ∃ w ∈ Y k, d' w = v) ∧
      P₀.map J = Q₀ ∧ P₁.map J = Q₁ ∧
      (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
        ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
          (∀ k, S'.state (e k) =
            S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
          (∀ u : D.Dart, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
            S'.labelAt (Sum.inl (dartEquiv e r (D.trianglePerm x y z u))) =
              S.labelAt (Sum.inl u)) ∧
          ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
            S'.labelAt (Sum.inr l') = S.labelAt (Sum.inr l)) ∧
      (∀ v ∈ P₀, ∀ w ∈ P₁, ρ (v + t (δ v) + w) = J v + t' (δ' (J v)) + J w) ∧
      (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
      (∀ i j : ℤ, ∀ v ∈ X 0 ⊓ bracketPiece R D i j, ρ v ∈ bracketPiece R D' i j) ∧
      ∀ v ∈ X 0, ρ (d v) = d' (ρ v) := by
  subst hd hδ ht hd' hδ' ht'
  obtain ⟨β, hβs, hβd, hβ1, hβ2⟩ := hL.exists_partnerEquiv
  obtain ⟨hPR, hQR, hJ₀, hJ₁, hJinj, -, hJgr⟩ := transport_partner_clauses (R := R) e
    hL.ne_ac hL.ne_bc β hβs hβd P₀ P₁ Q₀ Q₁ hP₀ hP₁ hQ₀ hQ₁
  obtain ⟨pU, pV, ψ, p₁, p₂, pU', pV', ψ', p₁', p₂', hc, h2, hg, hpW, hincl, hc', h2', hg',
    hpW', hincl', hJ, hJW, hcomm, ⟨hr1, hr2⟩, hr1', hr2'⟩ := hL.exists_cancellations (R := R) β hβ2
  -- the edge maps without signs, in the two ways of writing them
  have hδ₀ : ∀ v ∈ P₀, Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D =>
      if S.state a = true ∧ S.state b = false ∧ S.state c = false ∧ T.state b = true
      then ((incidence D S T).natAbs : R) else 0) v = edgeMap R D b v := fun v hv =>
    vecMulLinear_natAbs_incidence_eq_edgeMap R b (fun S => S.state a = true)
      (fun S => S.state b = false) (fun S => S.state c = false) (fun _ _ hq _ => hq) v
      fun S hS => ⟨((hP₀ v).1 hv S hS).2.2, ((hP₀ v).1 hv S hS).2.1, ((hP₀ v).1 hv S hS).1⟩
  have hδ₁ : ∀ v ∈ P₁, Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D =>
      if S.state a = true ∧ S.state b = false ∧ S.state c = false ∧ T.state b = true
      then ((incidence D S T).natAbs : R) else 0) v = 0 := fun v hv =>
    vecMulLinear_natAbs_incidence_eq_zero R b (fun S => S.state a = true)
      (fun S => S.state b = false) (fun S => S.state c = false) v
      fun S hS h => Bool.noConfusion (((hP₁ v).1 hv S hS).symm.trans h)
  have hδ₀' : ∀ v ∈ Q₀, Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D' =>
      if S.state (e a) = true ∧ S.state (e b) = false ∧ S.state (e c) = false ∧
        T.state (e b) = true
      then ((incidence D' S T).natAbs : R) else 0) v = edgeMap R D' (e b) v := fun v hv =>
    vecMulLinear_natAbs_incidence_eq_edgeMap R (e b) (fun S => S.state (e a) = true)
      (fun S => S.state (e b) = false) (fun S => S.state (e c) = false) (fun _ _ hq _ => hq) v
      fun S hS => ⟨((hQ₀ v).1 hv S hS).2.1, ((hQ₀ v).1 hv S hS).2.2, ((hQ₀ v).1 hv S hS).1⟩
  have hδ₁' : ∀ v ∈ Q₁, Matrix.vecMulLinear (Matrix.of fun S T : EnhancedState D' =>
      if S.state (e a) = true ∧ S.state (e b) = false ∧ S.state (e c) = false ∧
        T.state (e b) = true
      then ((incidence D' S T).natAbs : R) else 0) v = 0 := fun v hv =>
    vecMulLinear_natAbs_incidence_eq_zero R (e b) (fun S => S.state (e a) = true)
      (fun S => S.state (e b) = false) (fun S => S.state (e c) = false) v
      fun S hS h => Bool.noConfusion (((hQ₁ v).1 hv S hS).symm.trans h)
  have hJrest : ∀ (v : EnhancedState D → R) (S' : EnhancedState D'),
      transport R β v S' ≠ 0 → RestState (e b) (e a) (e c) false S'.state :=
    fun v S' h => by_contra fun hn => h (transport_apply_of_not β v hn)
  have hJQ₀ : ∀ v ∈ P₀, transport R β v ∈ Q₀ := fun v hv => by
    rw [← hJ₀]
    exact ⟨v, hv, rfl⟩
  have hJQ₁ : ∀ v ∈ P₁, transport R β v ∈ Q₁ := fun v hv => by
    rw [← hJ₁]
    exact ⟨v, hv, rfl⟩
  obtain ⟨hρ1, hρ2, hρ3, hρ4⟩ := hc.map_X₁ hc' (transport R β) hJ hJW
    (fun v hv h0 => hJinj v ((hPR v).2 ((hpW v).1 hv)) h0)
    (fun w hw => ⟨transport R β.symm w, transport_symm_transport β.symm ((hpW' w).1 hw)⟩) hcomm
  obtain ⟨hs1, hs2, -, -⟩ :=
    hc.splitting h2 (fun i j => bracketPiece R D i j) iSup_bracketPiece hg
  obtain ⟨hs1', hs2', -, -⟩ :=
    hc'.splitting h2' (fun i j => bracketPiece R D' i j) iSup_bracketPiece hg'
  refine ⟨![X₁ (differential R D) pU pV ψ, cone (differential R D) p₁,
      cone (differential R D) p₂],
    ![X₁ (differential R D') pU' pV' ψ', cone (differential R D') p₁',
      cone (differential R D') p₂'],
    transport R β, incl (differential R D') pU' pV' ψ' ∘ₗ transport R β,
    ⟨fun A hA => ?_, fun B hB => ?_, fun A hA => ?_, fun B hB => ?_⟩,
    ?_, ?_, hs1, hs1', hs2, hs2', ?_, ?_, hJ₀, hJ₁, ?_, ?_, hρ2, hρ3, ?_, hρ4⟩
  · show LinearMap.range p₁ ⊔ (LinearMap.range p₁).map _ = _
    rw [show LinearMap.range p₁ = A from SetLike.ext fun f => (hr1 f).trans
      (Iff.trans (forall₂_congr fun S _ => and_left_comm) (hA f).symm)]
  · show LinearMap.range p₂ ⊔ (LinearMap.range p₂).map _ = _
    rw [show LinearMap.range p₂ = B.map (splitOff R D a x false) from
      SetLike.ext fun f => (hr2 f).trans (exists_congr fun u => and_congr_left'
        (Iff.trans (forall₂_congr fun S _ => and_left_comm) (hB u).symm))]
  · show LinearMap.range p₁' ⊔ (LinearMap.range p₁').map _ = _
    rw [show LinearMap.range p₁' = A from SetLike.ext fun f => (hr1' f).trans
      (Iff.trans (forall₂_congr fun S _ => and_left_comm) (hA f).symm)]
  · show LinearMap.range p₂' ⊔ (LinearMap.range p₂').map _ = _
    rw [show LinearMap.range p₂' = B.map (splitOff R D' (e a) (dartEquiv e r (D.opp x)) false) from
      SetLike.ext fun f => (hr2' f).trans (exists_congr fun u => and_congr_left'
        (Iff.trans (forall₂_congr fun S _ => and_left_comm) (hB u).symm))]
  · rw [← Submodule.map_id_add_comp_sup P₀ P₁ _ _ _ hδ₀ hδ₁]
    show X₁ (differential R D) pU pV ψ = _
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hu := (hpW _).1 (hc.pW_pW u)
      refine ⟨pW pU pV u, (hPR _).2 hu, ?_⟩
      rw [← hc.incl_pW u, hincl _ hu]
      rfl
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hincl u ((hPR u).1 hu)⟩
  · rw [← Submodule.map_id_add_comp_sup Q₀ Q₁ _ _ _ hδ₀' hδ₁']
    show X₁ (differential R D') pU' pV' ψ' = _
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have hu := (hpW' _).1 (hc'.pW_pW u)
      refine ⟨pW pU' pV' u, (hQR _).2 hu, ?_⟩
      rw [← hc'.incl_pW u, hincl' _ hu]
      rfl
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hincl' u ((hQR u).1 hu)⟩
  · intro k hk v hv hdv
    fin_cases k
    · exact absurd rfl hk
    · obtain ⟨h1, h3⟩ := hc.acyclic_cone h2 hv hdv
      exact ⟨ψ v, Submodule.mem_sup_left h3, h1⟩
    · obtain ⟨h1, h3⟩ := hc.acyclic_cone h2.symm hv hdv
      exact ⟨ψ v, Submodule.mem_sup_left h3, h1⟩
  · intro k hk v hv hdv
    fin_cases k
    · exact absurd rfl hk
    · obtain ⟨h1, h3⟩ := hc'.acyclic_cone h2' hv hdv
      exact ⟨ψ' v, Submodule.mem_sup_left h3, h1⟩
    · obtain ⟨h1, h3⟩ := hc'.acyclic_cone h2'.symm hv hdv
      exact ⟨ψ' v, Submodule.mem_sup_left h3, h1⟩
  · intro S hS'
    have hS : RestState b a c false S.state :=
      hS'.imp (fun h hf => Bool.noConfusion (h.symm.trans hf)) fun h => ⟨h.2, h.1⟩
    obtain ⟨X, hX, hXe⟩ := hβ1 ⟨S, hS⟩
    refine ⟨(β ⟨S, hS⟩).1, transport_single β ⟨S, hS⟩, hβs ⟨S, hS⟩, ?_, ?_⟩
    · intro u h1 h2 h3 h4 h5 h6
      rw [hXe]
      exact hL.labelAt_inl_of_partner hX h1 h2 h3 h4 h5 h6
    · intro l l' hl
      rw [hXe]
      exact hL.labelAt_inr_of_partner hX l l' hl
  · intro v hv w hw
    have e1 : v + splitOff R D a x false (edgeMap R D b v) + w =
        incl (differential R D) pU pV ψ (v + w) := by
      rw [hincl _ ((hPR _).1 (Submodule.add_mem_sup hv hw)), map_add, hδ₀ v hv, hδ₁ w hw,
        add_zero]
      abel
    rw [e1]
    show incl (differential R D') pU' pV' ψ'
      (transport R β (incl (differential R D) pU pV ψ (v + w))) = _
    rw [hρ1, hincl' _ (hJrest _), map_add, map_add, hδ₀' _ (hJQ₀ v hv), hδ₁' _ (hJQ₁ w hw),
      add_zero]
    abel
  · rintro i j v ⟨-, hvg⟩
    show incl (differential R D') pU' pV' ψ' (transport R β v) ∈ _
    rw [← hJ v]
    exact (hg' j).incl_mem i (hJgr i j _
      ⟨(hPR _).2 ((hpW _).1 (hc.pW_pW v)), (hg j).pW_mem i hvg⟩)

/-- **Lee's splitting for the third Reidemeister move**, for a move in Lee's position: the
splittings of the chains of the two diagrams, the identification `J` of the chains over the
remaining states and the isomorphism `ρ` of the first parts, for the parts `P₀`, `P₁`, `Q₀`,
`Q₁` described by the states over which their chains live. -/
theorem IsLeePosition.exists_splitting (hL : IsLeePosition D D' a b c x y z e r)
    (P₀ P₁ : Submodule R (EnhancedState D → R)) (Q₀ Q₁ : Submodule R (EnhancedState D' → R))
    (hP₀ : ∀ f, f ∈ P₀ ↔
      ∀ S, f S ≠ 0 → S.state c = false ∧ S.state b = false ∧ S.state a = true)
    (hP₁ : ∀ f, f ∈ P₁ ↔ ∀ S, f S ≠ 0 → S.state c = true)
    (hQ₀ : ∀ f, f ∈ Q₀ ↔
      ∀ S, f S ≠ 0 → S.state (e c) = false ∧ S.state (e a) = true ∧ S.state (e b) = false)
    (hQ₁ : ∀ f, f ∈ Q₁ ↔ ∀ S, f S ≠ 0 → S.state (e c) = true)
    (d δ t : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R))
    (hd : d = differential R D) (hδ : δ = edgeMap R D b) (ht : t = splitOff R D a x false)
    (d' δ' t' : (EnhancedState D' → R) →ₗ[R] (EnhancedState D' → R))
    (hd' : d' = differential R D') (hδ' : δ' = edgeMap R D' (e b))
    (ht' : t' = splitOff R D' (e a) (dartEquiv e r (D.opp x)) false) :
    ∃ (X : Fin 3 → Submodule R (EnhancedState D → R))
      (Y : Fin 3 → Submodule R (EnhancedState D' → R))
      (J ρ : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)),
      X 0 = P₀.map (LinearMap.id + t ∘ₗ δ) ⊔ P₁ ∧
      Y 0 = Q₀.map (LinearMap.id + t' ∘ₗ δ') ⊔ Q₁ ∧
      (∀ k, X k ≤ (X k).comap d ∧ X k = ⨆ p : ℤ × ℤ, X k ⊓ bracketPiece R D p.1 p.2) ∧
      (∀ k, Y k ≤ (Y k).comap d' ∧ Y k = ⨆ p : ℤ × ℤ, Y k ⊓ bracketPiece R D' p.1 p.2) ∧
      DirectSum.IsInternal X ∧ DirectSum.IsInternal Y ∧
      (∀ k, k ≠ 0 → ∀ v ∈ X k, d v = 0 → ∃ w ∈ X k, d w = v) ∧
      (∀ k, k ≠ 0 → ∀ v ∈ Y k, d' v = 0 → ∃ w ∈ Y k, d' w = v) ∧
      P₀.map J = Q₀ ∧ P₁.map J = Q₁ ∧
      (∀ S : EnhancedState D, S.state c = true ∨ S.state a = true ∧ S.state b = false →
        ∃ S' : EnhancedState D', J (Pi.single S 1) = Pi.single S' 1 ∧
          (∀ k, S'.state (e k) =
            S.state (if S.state c = true then Equiv.swap a b k else k : Fin D.numCrossings)) ∧
          (∀ u : D.Dart, u ≠ x → u ≠ y → u ≠ z → D.edge u ≠ x → D.edge u ≠ y → D.edge u ≠ z →
            S'.labelAt (Sum.inl (dartEquiv e r (D.trianglePerm x y z u))) =
              S.labelAt (Sum.inl u)) ∧
          ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
            S'.labelAt (Sum.inr l') = S.labelAt (Sum.inr l)) ∧
      (∀ v ∈ P₀, ∀ w ∈ P₁, ρ (v + t (δ v) + w) = J v + t' (δ' (J v)) + J w) ∧
      (X 0).map ρ = Y 0 ∧ (∀ v ∈ X 0, ρ v = 0 → v = 0) ∧
      (∀ i j : ℤ, ∀ v ∈ X 0 ⊓ bracketPiece R D i j, ρ v ∈ bracketPiece R D' i j) ∧
      ∀ v ∈ X 0, ρ (d v) = d' (ρ v) := by
  obtain ⟨X, Y, J, ρ, -, h⟩ := hL.exists_splitting_eq P₀ P₁ Q₀ Q₁ hP₀ hP₁ hQ₀ hQ₁ d δ t hd hδ ht d' δ' t' hd' hδ' ht'
  exact ⟨X, Y, J, ρ, h⟩

end KhovanovR3
