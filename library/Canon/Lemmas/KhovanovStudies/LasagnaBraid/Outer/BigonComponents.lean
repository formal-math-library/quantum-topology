/-
The components of the maps of a standard parallel second move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMove
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations
import Canon.Lemmas.FloerLinks.Sweep.Components

/-!
# The components of a standard second move

Realisations of a piece have one map, so a map made of the pieces of a standard parallel second
move has the components of the pieces: none unless the choices outside agree and the two crossings
are both smoothed or both thick, and there the straight map and the corrections.

* `KhovanovStudies.LasagnaBraid.component_eq_of_isPieceSum`: a component is any sum of its pieces.
* `KhovanovStudies.LasagnaBraid.forth_component`, `KhovanovStudies.LasagnaBraid.back_component`: the
  components of the two maps.
* `KhovanovStudies.LasagnaBraid.isReidemeisterMap_bigon`: the two maps are maps of a move.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FoamCat.StandardBigon

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000
-- the state spaces at the resolutions are slow to unify

variable {N : ℕ}

/-- **A component of a map made of pieces is any sum of those pieces.** -/
theorem component_eq_of_isPieceSum {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {m : ℕ}
    (hU : StrictConvex ℝ U) (hUc : IsClosed U)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {F : GradedChainMap N D D' d}
    (hF : IsLocalMapWith U m tf F) {r : D.State} {r' : D'.State} {L : List (LocalTerm N)}
    (hL : tf (innerState D m r) (innerState D' m r') = L) (hr : SameOuter D D' m r r')
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')}
    (h : IsPieceSum U L φ) : F.component r r' = φ := by
  subst hL
  obtain ⟨-, V, hV, rfl⟩ := h
  obtain ⟨W, hW, e⟩ := (hF r r').2 hr
  exact e.trans (Finset.sum_congr rfl fun k _ =>
    congrArg _ (TangleMaps.foamMap_eq_of_isRealizedBy hU hUc (hW k) (hV k)))

variable {a b : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside a b disc m)
  (hs' : SameInside (bigon pos) b disc 0 m) (hu : ∀ z, a.colour z = 1) (hu' : ∀ z, b.colour z = 1)
  (eD : Fin m ⊕ Fin 0 ≃ Fin a.numCrossings) (e : Fin m ⊕ Fin 2 ≃ Fin b.numCrossings)
  (hD : ∀ z, (eD (.inl z) : ℕ) = z) (he : ∀ z, (e (.inl z) : ℕ) = z)
  (hec : ∀ c, e (.inr c) = crossingIndex hs' c)
  {F : GradedChainMap N a b 0} {G : GradedChainMap N b a 0}
  (hF : IsLocalMapWith disc m (forth N pos) F) (hG : IsLocalMapWith disc m (back N pos) G)

include hD he hec hF in
/-- The map that makes the bigon joins only equal choices outside, to both smoothed or both
thick. -/
theorem forth_component_eq_zero {o o' : Fin m → Fin 2} {l : Fin 2 → Fin 2}
    (h : ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1))) :
    F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l)) = 0 := by
  by_cases hr : SameOuter a b m (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l))
  · obtain rfl := (sameOuter_iff hu hu' eD e hD he o o' l).1 hr
    obtain ⟨W, -, hW⟩ := (hF _ _).2 hr
    have hnil : forth N pos (innerState a m (splitState hu eD (o', Fin.elim0)))
        (innerState b m (splitState hu' e (o', l))) = [] := by
      obtain ⟨i₀, i₁⟩ := innerState_splitState hs' hu' e hec o' l
      simp only [not_and, not_or, forall_const] at h
      rw [forth, i₀, i₁, ite_choices, if_neg h.1, if_neg h.2]
    exact hW.trans (Finset.sum_eq_zero fun k _ => (Nat.not_lt_zero k.1
      (lt_of_lt_of_eq k.2 ((congrArg List.length hnil).trans List.length_nil))).elim)
  · exact (hF _ _).1 hr

include hD he hec hG in
/-- The map that removes the bigon joins only equal choices outside, from both smoothed or both
thick. -/
theorem back_component_eq_zero {o o' : Fin m → Fin 2} {l : Fin 2 → Fin 2}
    (h : ¬(o' = o ∧ (l = (fun _ => 0) ∨ l = fun _ => 1))) :
    G.component (splitState hu' e (o', l)) (splitState hu eD (o, Fin.elim0)) = 0 := by
  by_cases hr : SameOuter a b m (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o', l))
  · obtain rfl := (sameOuter_iff hu hu' eD e hD he o o' l).1 hr
    obtain ⟨W, -, hW⟩ := (hG _ _).2 (sameOuter_comm.2 hr)
    have hnil : back N pos (innerState b m (splitState hu' e (o', l)))
        (innerState a m (splitState hu eD (o', Fin.elim0))) = [] := by
      obtain ⟨i₀, i₁⟩ := innerState_splitState hs' hu' e hec o' l
      simp only [not_and, not_or, forall_const] at h
      rw [back, i₀, i₁, ite_choices, if_neg h.1, if_neg h.2]
    exact hW.trans (Finset.sum_eq_zero fun k _ => (Nat.not_lt_zero k.1
      (lt_of_lt_of_eq k.2 ((congrArg List.length hnil).trans List.length_nil))).elim)
  · exact (hG _ _).1 fun h' => hr (sameOuter_comm.1 h')

variable (o : Fin m → Fin 2)
  {φ : StateSpace N ℤ (a.resolution (splitState hu eD (o, Fin.elim0))) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (b.resolution (splitState hu' e (o, fun _ => 0)))}
  {ψ : StateSpace N ℤ (b.resolution (splitState hu' e (o, fun _ => 0))) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (a.resolution (splitState hu eD (o, Fin.elim0)))}

include hA hD he hec hF in
/-- **The components that make the bigon**: the straight map, and into both thick the
correction. -/
theorem forth_component
    (supp : webSupport (b.resolution (splitState hu' e (o, fun _ => 0))) \ interior disc =
      webSupport (a.resolution (splitState hu eD (o, Fin.elim0))) \ interior disc)
    (hφ : IsPieceSum disc [straightTerm N pos] φ) :
    F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o, fun _ => 0)) = φ ∧
      ∀ x, F.component (splitState hu eD (o, Fin.elim0)) (splitState hu' e (o, fun _ => 1)) x =
        -(outerSign (posIndex pos) (fun _ : Fin 2 => (1 : Fin 2)) *
            outerSign (negIndex pos) (fun _ : Fin 2 => (0 : Fin 2))) •
          (isParallelBigon' hs' hA.2.2.2.2.2.2.1).cornerUp N hu' e (hec 0) (hec 1) (posIndex pos) o
            (riseMap N (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
                (step_smooth (posIndex_ne pos)).2.1).1
              (splitState_local hu' e o (step_smooth (posIndex_ne pos)).1 rfl
                (step_smooth (posIndex_ne pos)).2.1).2 (φ x)) := by
  have hU : StrictConvex ℝ disc := hA.1
  have hUc : IsClosed disc := hA.2.1.isClosed
  have hr := fun l => (sameOuter_iff hu hu' eD e hD he o o l).2 rfl
  have hL : ∀ l, forth N pos (innerState a m (splitState hu eD (o, Fin.elim0)))
      (innerState b m (splitState hu' e (o, l))) = if l = (fun _ => 0) then [straightTerm N pos]
        else if l = (fun _ => 1) then intoThick N pos else [] := fun l => by
    obtain ⟨i₀, i₁⟩ := innerState_splitState hs' hu' e hec o l
    rw [forth, i₀, i₁, ite_choices]
  refine ⟨component_eq_of_isPieceSum hU hUc hF ((hL _).trans (if_pos rfl)) (hr _) hφ, fun x => ?_⟩
  rw [component_eq_of_isPieceSum hU hUc hF
      ((hL fun _ => 1).trans ((if_neg fun q => one_ne_zero (congrFun q 0)).trans (if_pos rfl)))
      (hr _) (isPieceSum_intoThick hs' hA.2.2.2.2.2.2.1 hu' e hec he hu eD o supp hφ),
    LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  rfl

include hA hD he hec hG in
/-- **The components that remove the bigon**: the straight map back, and out of both thick the
correction. -/
theorem back_component (hψ : IsPieceSum disc (unstraightTerms N pos) ψ) :
    G.component (splitState hu' e (o, fun _ => 0)) (splitState hu eD (o, Fin.elim0)) = ψ ∧
      ∀ x, G.component (splitState hu' e (o, fun _ => 1)) (splitState hu eD (o, Fin.elim0)) x =
        -(outerSign (negIndex pos) (oneSmooth (negIndex pos)) *
            outerSign (posIndex pos) (oneSmooth (negIndex pos))) •
          ψ (fallMap N (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
                (step_smooth (posIndex_ne pos).symm).2.1).1
              (splitState_local hu' e o (step_smooth (posIndex_ne pos).symm).1 rfl
                (step_smooth (posIndex_ne pos).symm).2.1).2
            ((isParallelBigon' hs' hA.2.2.2.2.2.2.1).cornerDown N hu' e (hec 0) (hec 1)
              (negIndex pos) o x)) := by
  have hU : StrictConvex ℝ disc := hA.1
  have hUc : IsClosed disc := hA.2.1.isClosed
  have hr := fun l => (sameOuter_comm (m := m)).2 ((sameOuter_iff hu hu' eD e hD he o o l).2 rfl)
  have hL : ∀ l, back N pos (innerState b m (splitState hu' e (o, l)))
      (innerState a m (splitState hu eD (o, Fin.elim0))) =
        if l = (fun _ => 0) then unstraightTerms N pos
        else if l = (fun _ => 1) then fromThick N pos else [] := fun l => by
    obtain ⟨i₀, i₁⟩ := innerState_splitState hs' hu' e hec o l
    rw [back, i₀, i₁, ite_choices]
  refine ⟨component_eq_of_isPieceSum hU hUc hG ((hL _).trans (if_pos rfl)) (hr _) hψ, fun x => ?_⟩
  rw [component_eq_of_isPieceSum hU hUc hG
      ((hL fun _ => 1).trans ((if_neg fun q => one_ne_zero (congrFun q 0)).trans (if_pos rfl)))
      (hr _) (isPieceSum_fromThick hs' hA.2.2.2.2.2.2.1 hu' e hec he hu eD o hψ),
    LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  rfl

omit hs' hu hu' eD e hD he hec o in
include hA hF hG in
/-- **The two maps are maps of a second move.** -/
theorem isReidemeisterMap_bigon (hs : SameInside strands a disc 0 m)
    (hs' : SameInside (bigon pos) b disc 0 m) :
    IsReidemeisterMap disc F ∧ IsReidemeisterMap disc G :=
  have ht := isTangleEquivalence N pos
  have hm : IsMoveMatrix strands (bigon pos) disc 0 (forth N pos) (back N pos) :=
    .inr (.inr (.inl ⟨isSecondMove pos, hasSecondEntries N pos⟩))
  ⟨isReidemeisterMap_of_isMoveMatrix hs hs' (agreeOutside pos) ht hm hA hF,
    isReidemeisterMap_of_isMoveMatrix hs' hs (agreeOutside pos).symm ht.symm hm.symm hA.symm hG⟩

end KhovanovStudies.LasagnaBraid

end
