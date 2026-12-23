/-
A first move has just one map each way, the source's matrix.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlFactors
import Canon.Lemmas.FoamCategories.Reidemeister.FirstMatrix
import Canon.Lemmas.FoamCategories.Reidemeister.RigidComponents
import Canon.Lemmas.FoamCategories.Reidemeister.RoundTrip
import Canon.Lemmas.FoamCategories.Reidemeister.SecondThin
import Canon.Lemmas.KhovanovStudies.KunnethPID.FreeChains

/-!
# The maps of a first move are the source's matrices

A map of a first move has entries only between a strand and the smoothed curl.  For reasons of
degree, or since it commutes with the differentials, such an entry goes through one fixed cup or
cap.  There and back the maps are the identity, so there is just one of them each way.

* `FoamCat.eq_of_isReidemeisterMap_loop`: where a loop replaces a strand, each map is the only one.
* `FoamCat.HasFirstMatrix.isReidemeisterMap_iff`: **the maps of a first move are exactly the
  source's matrices.**
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks FloerLinks.RootValue FloerLinks.Locality
open FloerLinks.Sweep

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {E E' : DrawnDiagram} {m : ℕ} {U : Set (ℝ × ℝ)} {f f' : GradedChainMap N E E' 0}
  {g g' : GradedChainMap N E' E 0}

section Entries

variable (hm : E.numCrossings = m) (hm' : E'.numCrossings = m + 1)
include hm

/-- Without crossings in the disc there is no choice there. -/
theorem innerState_eq_zero (r : E.State) : innerState E m r = 0 :=
  funext fun i => dif_neg (by omega)

include hm'

/-- A map to a curl is made of pieces, all at the smoothed curl. -/
theorem exists_pieces_to_curl (hf : IsReidemeisterMap U f) : IsMoveShape E U m 1 0 ∧
    ∃ tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsLocalMapWith U m tf f ∧
      ∀ r R, ¬(SameOuter E E' m r R ∧ innerState E' m R 0 = 0) → f.component r R = 0 := by
  obtain ⟨n, tf, tg, -, hl, -, h⟩ := hf
  rcases h with ⟨h, he⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, c', h, -⟩
  · obtain rfl : m = n := hm.symm.trans h.1.1
    refine ⟨h.1, tf, hl, fun r R hR => ?_⟩
    by_cases ho : SameOuter E E' m r R
    · obtain ⟨W, -, hW⟩ := (hl r R).2 ho
      have e : tf (innerState E m r) (innerState E' m R) = [] :=
        innerState_eq_zero hm r ▸ (he.2 _ fun q => hR ⟨ho, q⟩).1
      rw [hW]
      exact Finset.sum_eq_zero fun k _ => absurd k.2 (by simp [e])
    · exact (hl r R).1 ho
  · have h₁ := h.1.1
    have h₂ := h.2.1
    omega
  all_goals
    have h₁ := h.1.1
    have h₂ := h.2.1.1
    omega

/-- So is a map back. -/
theorem exists_pieces_from_curl (hg : IsReidemeisterMap U g) :
    ∃ tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N), IsLocalMapWith U m tg g ∧
      ∀ r R, ¬(SameOuter E' E m R r ∧ innerState E' m R 0 = 0) → g.component R r = 0 := by
  obtain ⟨n, tf, tg, -, hl, -, h⟩ := hg
  rcases h with ⟨h, -⟩ | ⟨h, he⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, c', h, -⟩
  · have h₁ := h.1.1
    have h₂ := h.2.1
    omega
  · obtain rfl : m = n := hm.symm.trans h.1.1
    refine ⟨tf, hl, fun r R hR => ?_⟩
    by_cases ho : SameOuter E' E m R r
    · obtain ⟨W, -, hW⟩ := (hl R r).2 ho
      have e : tf (innerState E' m R) (innerState E m r) = [] :=
        innerState_eq_zero hm r ▸ (he.2 _ fun q => hR ⟨ho, q⟩).2
      rw [hW]
      exact Finset.sum_eq_zero fun k _ => absurd k.2 (by simp [e])
    · exact (hl R r).1 ho
  all_goals
    have h₁ := h.1.1
    have h₂ := h.2.1.1
    omega

end Entries

/-- The map of a foam in the disc joins colourings that agree outside. -/
theorem sameOuterColours_of_foamMap (hA : AgreeOutside E E' U m) {D D' : DrawnDiagram}
    {r : D.State} {r' : D'.State} {W : FoamBetween (D.resolution r) (D'.resolution r')}
    {T : LocalTerm N} (hW : T.IsRealizedBy U W) {γ : {γ // γ ∈ (D.resolution r).colourings N}}
    {γ' : {γ // γ ∈ (D'.resolution r').colourings N}}
    (h : mapEntries (StateSpace.foamMap N ℤ W) γ γ' ≠ 0) : SameOuterColours U γ.1 γ'.1 := by
  classical
  obtain ⟨γ, hγ⟩ := γ
  obtain ⟨γ', hγ'⟩ := γ'
  rw [mapEntries_foamMap] at h
  obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hy
  exact fun i i' hi ht hh => bottomPigments_eq_topPigments hA.1 hA.2.1.isClosed hW y ht hh hi

section Diagonal

variable (hA : AgreeOutside E E' U m) (hm : E.numCrossings = m)
  (hr : ∀ r, IsRankedInside U (E.resolution r)) {r : E.State} {R : E'.State}
include hA hm hr

/-- A map to the curl followed by a foam back is diagonal. -/
theorem eq_of_mapEntries_cap {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hf : IsLocalMapWith U m tf f) {W : FoamBetween (E'.resolution R) (E.resolution r)}
    {T : LocalTerm N} (hW : T.IsRealizedBy U W) {γ γ'}
    (h : mapEntries ((StateSpace.foamMap N ℤ W).comp (f.component r R)) γ γ' ≠ 0) : γ = γ' := by
  classical
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, c₁⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA hf (x := ⟨r, γ⟩)
    (y := ⟨R, δ⟩) (left_ne_zero_of_mul hδ)
  have c₂ := sameOuterColours_of_foamMap hA hW (right_ne_zero_of_mul hδ)
  exact Subtype.ext (colours_eq_of_ranked
    (not_isVertex_resolution hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hm r) (hr r)
    (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2
    (FurtherTheory.sameOuterColours_trans hA h₁ c₁ c₂))

/-- So is a foam to the curl followed by a map back. -/
theorem eq_of_mapEntries_cup {tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hg : IsLocalMapWith U m tg g) {W : FoamBetween (E.resolution r) (E'.resolution R)}
    {T : LocalTerm N} (hW : T.IsRealizedBy U W) {γ γ'}
    (h : mapEntries ((g.component R r).comp (StateSpace.foamMap N ℤ W)) γ γ' ≠ 0) : γ = γ' := by
  classical
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, c₁⟩ := FurtherTheory.sameOuter_of_componentEntries_ne_zero hA.symm hg (x := ⟨R, δ⟩)
    (y := ⟨r, γ'⟩) (right_ne_zero_of_mul hδ)
  have c₂ := sameOuterColours_of_foamMap hA hW (left_ne_zero_of_mul hδ)
  have h₂ : SameOuter E E' m r R := fun d d' e hd => (h₁ d' d e.symm (e ▸ hd)).symm
  exact Subtype.ext (colours_eq_of_ranked
    (not_isVertex_resolution hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hm r) (hr r)
    (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2
    (FurtherTheory.sameOuterColours_trans hA h₂ c₂ c₁))

end Diagonal

set_option maxHeartbeats 1000000 in
-- the families of local complexes are large terms to unify
/-- **Where a loop replaces a strand there is just one map of the move each way.**  The maps that
put the circle in and take it out are those of foams in the disc. -/
theorem eq_of_isReidemeisterMap_loop (hN : 2 ≤ N) (hA : AgreeOutside E E' U m)
    (hm : E.numCrossings = m) (hm' : E'.numCrossings = m + 1) {c : Fin E'.numCrossings} {l : Bool}
    (S : CurlStraightening E E' c l) (hS : ∀ d : Fin E.numCrossings, ((S.crossing d).1 : ℕ) = d)
    (hcm : (c : ℕ) = m) (hc : E'.arcEnd (c, !l) = (c, l))
    (fcup : ∀ r R (h : S.Agrees r R 0) j, ∃ W : FoamBetween (E.resolution r) (E'.resolution R),
      (∃ T : LocalTerm N, T.IsRealizedBy U W) ∧
        StateSpace.foamMap N ℤ W = S.cupMap N hA.2.2.2.2.1 h hc j)
    (fcap : ∀ r R (h : S.Agrees r R 0) j, ∃ W : FoamBetween (E'.resolution R) (E.resolution r),
      (∃ T : LocalTerm N, T.IsRealizedBy U W) ∧
        StateSpace.foamMap N ℤ W = S.capMap N hA.2.2.2.2.1 h hc j)
    (hf : IsReidemeisterMap U f) (hg : IsReidemeisterMap U g) :
    (IsReidemeisterMap U f' → f' = f) ∧ (IsReidemeisterMap U g' → g' = g) := by
  classical
  have hr := isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.1
    (exists_pieces_to_curl hm hm' hf).1
  have hE : ∀ x, E.colour x = 1 := hA.2.2.2.1
  have hD' : ∀ x, E'.colour x = 1 := hA.2.2.2.2.1
  let eE : Fin m ⊕ Fin 0 ≃ Fin E.numCrossings := finSumFinEquiv.trans (finCongr hm.symm)
  let eD : Fin m ⊕ Fin 1 ≃ Fin E'.numCrossings := finSumFinEquiv.trans (finCongr hm'.symm)
  have he : ∀ b, eD (.inl b) = (S.crossing (eE (.inl b))).1 := fun b =>
    Fin.ext (hS (eE (.inl b))).symm
  have hec : eD (.inr 0) = c := Fin.ext hcm.symm
  obtain ⟨M, hup, hdown, Mcup, Mcap, -, -, -, -⟩ :=
    CurlStraightening.exists_curlMaps_circle S hE hD' eE eD he hec hc (N := N) (by omega)
  -- the choices
  have states : ∀ r : E.State, ∃ o, splitState hE eE (o, Fin.elim0) = r := fun r => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hE eE).surjective r
    exact ⟨o, by rw [show l = Fin.elim0 from funext fun b => b.elim0]⟩
  have states' : ∀ R : E'.State, ∃ o v, splitState hD' eD (o, fun _ => v) = R := fun R => by
    obtain ⟨⟨o, l⟩, rfl⟩ := (splitState hD' eD).surjective R
    exact ⟨o, l 0, by rw [show l = fun _ => l 0 from funext fun b => by rw [Subsingleton.elim b 0]]⟩
  have inner : ∀ (o : Fin m → Fin 2) v,
      innerState E' m (splitState hD' eD (o, fun _ => v)) 0 = (v : ℕ) := fun o v => by
    rw [innerState, dif_pos (by omega)]
    exact (congrArg (fun x => (splitState hD' eD (o, fun _ => v) x : ℕ))
      (Fin.ext rfl : _ = eD (.inr 0))).trans (val_splitState hD' eD _ _)
  have outer : ∀ (o o' : Fin m → Fin 2) v,
      SameOuter E E' m (splitState hE eE (o, Fin.elim0)) (splitState hD' eD (o', fun _ => v)) →
        o' = o := fun o o' v h => by
    funext b
    have := h (eE (.inl b)) (eD (.inl b)) rfl b.2
    rw [val_splitState, val_splitState] at this
    exact Fin.ext this.symm
  have zero : ∀ {f : GradedChainMap N E E' 0}, IsReidemeisterMap U f → ∀ o o' v,
      ¬(o' = o ∧ v = 0) → f.component (splitState hE eE (o, Fin.elim0))
        (splitState hD' eD (o', fun _ => v)) = 0 := fun hf o o' v h => by
    obtain ⟨-, tf, -, h0⟩ := exists_pieces_to_curl hm hm' hf
    exact h0 _ _ fun q => h ⟨outer o o' v q.1, Fin.ext ((inner o' v).symm.trans q.2)⟩
  have zero' : ∀ {g : GradedChainMap N E' E 0}, IsReidemeisterMap U g → ∀ o o' v,
      ¬(o' = o ∧ v = 0) → g.component (splitState hD' eD (o', fun _ => v))
        (splitState hE eE (o, Fin.elim0)) = 0 := fun hg o o' v h => by
    obtain ⟨tg, -, h0⟩ := exists_pieces_from_curl hm hm' hg
    exact h0 _ _ fun q => h ⟨outer o o' v fun d d' e hd => (q.1 d' d e.symm (e ▸ hd)).symm,
      Fin.ext ((inner o' v).symm.trans q.2)⟩
  -- there and back at one choice
  have round : ∀ {f : GradedChainMap N E E' 0} {g : GradedChainMap N E' E 0},
      IsReidemeisterMap U f → IsReidemeisterMap U g → ∀ o,
      (g.component (splitState hD' eD (o, fun _ => 0)) (splitState hE eE (o, Fin.elim0))).comp
        (f.component (splitState hE eE (o, Fin.elim0)) (splitState hD' eD (o, fun _ => 0))) =
          .id := fun {f g} hf hg o => by
    obtain ⟨-, tf, hl, -⟩ := exists_pieces_to_curl hm hm' hf
    obtain ⟨tg, hl', -⟩ := exists_pieces_from_curl hm hm' hg
    obtain ⟨p, hp⟩ := exists_isRootBalanced_of_isReidemeisterMap hf
    obtain ⟨q, hq⟩ := exists_isRootBalanced_of_isReidemeisterMap hg
    obtain ⟨_, _, _, _, g₀, _, _, _, _, _, _, _, _, hfg, -⟩ := hf.exists_pieces
    have e := two_mul_eq_of_isRootNormal hN hD' hE (d := 0) (by ring) (hq.isRootNormal hE)
    have e' := two_mul_eq_of_isRootNormal hN hD' hE (d := 0) (by ring)
      ((hp.inverse hfg).isRootNormal hE)
    obtain rfl : q = -p := by omega
    refine Eq.trans (Eq.symm ?_) (sum_component_comp_eq_id (by omega) hA hm hr hl hl' hp hq
      (splitState hE eE (o, Fin.elim0)))
    refine Finset.sum_eq_single (splitState hD' eD (o, fun _ => 0)) (fun R _ hR => ?_)
      fun h => absurd (Finset.mem_univ _) h
    obtain ⟨o', v, rfl⟩ := states' R
    rw [zero hf o o' v fun q => hR (by rw [q.1, q.2]), LinearMap.comp_zero]
  have shift : ∀ o, E'.stateShift N (splitState hD' eD (o, fun _ => 0)) =
      E.stateShift N (splitState hE eE (o, Fin.elim0)) + E'.crossingSign c * ((N : ℤ) - 1) :=
    fun o => by
      have h := S.stateShift_eq hE hD' eE eD he hec N o 0
      rw [h]
      simp
  have agrees := fun o => S.agrees_splitState hD' hE eD eE he hec o fun _ => 0
  have curl := fun o => CurlStraightening.splitState_curl hD' eD hec o
  -- the maps go through one map
  have hF : ∀ o, ∃ k : StateSpace N ℤ (E.resolution (splitState hE eE (o, Fin.elim0))) →ₗ[
      SymPoly N ℤ] StateSpace N ℤ (E'.resolution (splitState hD' eD (o, fun _ => 0))),
      ∀ {f : GradedChainMap N E E' 0}, IsReidemeisterMap U f → ∃ φ,
        f.component (splitState hE eE (o, Fin.elim0)) (splitState hD' eD (o, fun _ => 0)) =
          k.comp φ := fun o => by
    by_cases hp : E'.IsPositive c
    · refine ⟨M.cup 0 o, fun {f} hf => ⟨_, CurlMaps.eq_cup_comp M hN o fun j hj => ?_⟩⟩
      obtain ⟨-, tf, hl, -⟩ := exists_pieces_to_curl hm hm' hf
      obtain ⟨W, ⟨T, hW⟩, eW⟩ := fcap _ _ (agrees o) j
      have eM : M.cap j o = StateSpace.foamMap N ℤ W := (Mcap j o).trans eW.symm
      refine eq_zero_of_diagonal (d := 2 * ((j : ℤ) - (N - 1))) (fun γ γ' h => ?_) (by omega)
        fun i x hx => ?_
      · rw [eM] at h
        exact eq_of_mapEntries_cap hA hm hr hl hW h
      · have h := (M.shift_cap j).1 o _ _ (component_mem_part f (splitState hE eE (o, Fin.elim0))
          (splitState hD' eD (o, fun _ => 0)) (j := i + E.stateShift N (splitState hE eE
            (o, Fin.elim0))) (by rwa [add_sub_cancel_right]))
        rw [shift, crossingSign, if_pos hp] at h
        convert h using 2
        · ring
        · rfl
    · refine ⟨CurlMaps.dottedCup M o, fun {f} hf => ⟨_, CurlMaps.eq_dottedCup_comp M hN o ?_⟩⟩
      have hst : E'.IsStepAt c (splitState hD' eD (o, fun _ => 0))
          (splitState hD' eD (o, fun _ => 1)) := ⟨(curl o).1, by rw [if_neg hp]; exact (curl o).2⟩
      have h := sum_transition_component f (splitState hE eE (o, Fin.elim0))
        (splitState hD' eD (o, fun _ => 1))
      rw [Finset.sum_eq_single (splitState hD' eD (o, fun _ => 0)) (fun R _ hR => ?_)
        (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_zero fun s _ => ?_,
        transition_of_step N ℤ hst] at h
      · have hu : IsUnit (E'.stepSign c (splitState hD' eD (o, fun _ => 0))) := Units.isUnit _
        rw [LinearMap.smul_comp, hu.smul_eq_zero, stepFoam, dif_neg hp] at h
        rw [hup o]
        exact h
      · obtain ⟨o', rfl⟩ := states s
        rw [zero hf o' o 1 fun q => absurd q.2 (by decide), LinearMap.zero_comp]
      · obtain ⟨o', v, rfl⟩ := states' R
        rw [zero hf o o' v fun q => hR (by rw [q.1, q.2]), LinearMap.comp_zero]
  have hG : ∀ o, ∃ k : StateSpace N ℤ (E'.resolution (splitState hD' eD (o, fun _ => 0))) →ₗ[
      SymPoly N ℤ] StateSpace N ℤ (E.resolution (splitState hE eE (o, Fin.elim0))),
      ∀ {g : GradedChainMap N E' E 0}, IsReidemeisterMap U g → ∃ χ : StateSpace N ℤ
        (E.resolution (splitState hE eE (o, Fin.elim0))) →ₗ[SymPoly N ℤ] StateSpace N ℤ
          (E.resolution (splitState hE eE (o, Fin.elim0))),
        g.component (splitState hD' eD (o, fun _ => 0)) (splitState hE eE (o, Fin.elim0)) =
          χ.comp k := fun o => by
    by_cases hp : E'.IsPositive c
    · refine ⟨CurlMaps.dottedCap M o, fun {g} hg => ⟨_, CurlMaps.eq_comp_dottedCap M hN o ?_⟩⟩
      have hst : E'.IsStepAt c (splitState hD' eD (o, fun _ => 1))
          (splitState hD' eD (o, fun _ => 0)) :=
        ⟨fun d hd => ((curl o).1 d hd).symm, by rw [if_pos hp]; exact (curl o).2⟩
      have h := (sum_transition_component g (splitState hD' eD (o, fun _ => 1))
        (splitState hE eE (o, Fin.elim0))).symm
      rw [Finset.sum_eq_single (splitState hD' eD (o, fun _ => 0)) (fun R _ hR => ?_)
        (fun h => absurd (Finset.mem_univ _) h), Finset.sum_eq_zero fun s _ => ?_,
        transition_of_step N ℤ hst] at h
      · have hu : IsUnit (E'.stepSign c (splitState hD' eD (o, fun _ => 1))) := Units.isUnit _
        rw [LinearMap.comp_smul, hu.smul_eq_zero, stepFoam, dif_pos hp] at h
        rw [hdown o]
        exact h
      · obtain ⟨o', rfl⟩ := states s
        rw [zero' hg o' o 1 fun q => absurd q.2 (by decide), LinearMap.comp_zero]
      · obtain ⟨o', v, rfl⟩ := states' R
        rw [zero' hg o o' v fun q => hR (by rw [q.1, q.2]), LinearMap.zero_comp]
    · refine ⟨M.cap 0 o, fun {g} hg => ⟨_, CurlMaps.eq_comp_cap M hN o fun j hj => ?_⟩⟩
      obtain ⟨tg, hl, -⟩ := exists_pieces_from_curl hm hm' hg
      obtain ⟨W, ⟨T, hW⟩, eW⟩ := fcup _ _ (agrees o) j
      have eM : M.cup j o = StateSpace.foamMap N ℤ W := (Mcup j o).trans eW.symm
      refine eq_zero_of_diagonal (d := 2 * ((j : ℤ) - (N - 1))) (fun γ γ' h => ?_) (by omega)
        fun i x hx => ?_
      · rw [eM] at h
        exact eq_of_mapEntries_cup hA hm hr hl hW h
      · have h := component_mem_part g (splitState hD' eD (o, fun _ => 0)) (splitState hE eE
          (o, Fin.elim0)) (j := i + (2 * (j : ℤ) - (N - 1)) + E'.stateShift N (splitState hD' eD
            (o, fun _ => 0))) (by rw [add_sub_cancel_right]; exact (M.shift_cup j).1 o _ _ hx)
        rw [shift, crossingSign, if_neg hp] at h
        convert h using 2
        · ring
        · rfl
  have fin := fun o => KhovanovStudies.KunnethPID.finite_stateSpace
    (E.hasIntegralSplitting_resolution N (splitState hE eE (o, Fin.elim0)))
  refine ⟨fun hf' => eq_of_component fun r R => ?_, fun hg' => eq_of_component fun R r => ?_⟩
  all_goals
    obtain ⟨o, rfl⟩ := states r
    obtain ⟨o', v, rfl⟩ := states' R
    by_cases h : o' = o ∧ v = 0
    swap
  · rw [zero hf' _ _ _ h, zero hf _ _ _ h]
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hk⟩ := hF o'
    obtain ⟨φ, hφ⟩ := hk hf
    obtain ⟨φ', hφ'⟩ := hk hf'
    have := fin o'
    exact eq_of_eq_comp hφ' hφ (round hf' hg _) (round hf hg _)
  · rw [zero' hg' _ _ _ h, zero' hg _ _ _ h]
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, hk⟩ := hG o'
    obtain ⟨χ, hχ⟩ := hk hg
    obtain ⟨χ', hχ'⟩ := hk hg'
    have := fin o'
    exact eq_of_eq_comp' hχ' hχ (round hf hg' _) (round hf hg _)

open StandardCurl (disc)

open Classical in
/-- **A first move has just one map each way, the source's matrix**: between a diagram with a strand
and one with a curl in its place, the maps of a move in this disc are the source's matrices and no
others. -/
theorem HasFirstMatrix.isReidemeisterMap_iff (hN : 2 ≤ N) (h : HasFirstMatrix f g) :
    (IsReidemeisterMap disc f' ↔ f' = f) ∧ (IsReidemeisterMap disc g' ↔ g' = g) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hf, hg⟩ := h.isReidemeisterMap
  suffices key : (IsReidemeisterMap disc f' → f' = f) ∧ (IsReidemeisterMap disc g' → g' = g) from
    ⟨⟨key.1, fun e => e ▸ hf⟩, ⟨key.2, fun e => e ▸ hg⟩⟩
  obtain ⟨m, left, pos, hA, hs, hs', -⟩ := h
  cases left
  · obtain ⟨S, hS⟩ := RightCurl.exists_curlStraightening hA hs hs'
    have hc := RightCurl.arcEnd_loop hA hs'
    refine eq_of_isReidemeisterMap_loop hN hA (RightCurl.numCrossings_eq hs)
      (RightCurl.numCrossings_succ hs') S hS rfl hc (fun r R h j => ?_) (fun r R h j => ?_) hf hg
    · obtain ⟨W, hW, hb⟩ := RightCurl.exists_cupFoam (N := N) hA hs hs' S hS h hc j 0
      refine ⟨W, ⟨_, hW 1⟩, hb.unique ?_⟩
      convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc false).slab
        (dotPower j)) (E.isDualWeb_resolution N r) (E'.isDualWeb_resolution N R) using 1
      · rfl
      · funext g z
        simp
    · obtain ⟨W, hW, hb⟩ := RightCurl.exists_capFoam (N := N) hA hs hs' S hS h hc j 0
      refine ⟨W, ⟨_, hW 1⟩, hb.unique ?_⟩
      convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc false).symm.slab
        (dotPower j)) (E'.isDualWeb_resolution N R) (E.isDualWeb_resolution N r) using 1
      · rfl
      · funext g z
        simp
  · obtain ⟨S, hS⟩ := StandardCurl.exists_curlStraightening hA hs hs'
    have hc := StandardCurl.arcEnd_loop hA hs'
    refine eq_of_isReidemeisterMap_loop hN hA (StandardCurl.numCrossings_eq hs)
      (StandardCurl.numCrossings_succ hs') S hS rfl hc (fun r R h j => ?_) (fun r R h j => ?_) hf hg
    · obtain ⟨W, hW, hb⟩ := StandardCurl.exists_cupFoam (N := N) hA hs hs' S hS h hc j 0
      refine ⟨W, ⟨_, hW 1⟩, hb.unique ?_⟩
      convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).slab
        (dotPower j)) (E.isDualWeb_resolution N r) (E'.isDualWeb_resolution N R) using 1
      · rfl
      · funext g z
        simp
    · obtain ⟨W, hW, hb⟩ := StandardCurl.exists_capFoam (N := N) hA hs hs' S hS h hc j 0
      refine ⟨W, ⟨_, hW 1⟩, hb.unique ?_⟩
      convert SlabFoam.hasColourBlock_map ((S.isCycleStep_loop hA.2.2.2.2.1 h hc true).symm.slab
        (dotPower j)) (E'.isDualWeb_resolution N R) (E.isDualWeb_resolution N r) using 1
      · rfl
      · funext g z
        simp

end FoamCat
