/-
The shift of the quantum degree under the map of a flat piece.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated

/-!
# The shift of a flat piece

A chain map of a flat piece shifts the quantum degree by the degree of any of its foams whose map
is not zero, as matched resolutions have the same power of `q`.  So if all these foams have one
degree, the map on homology shifts by it, whatever shift the chain map was given with.

## Main results

* `FoamCat.GradedChainMap.map_part_le`: the map on homology shifts bidegrees.
* `FoamCat.stateShift_eq_of_agreeOutside`: matched states have the same power of `q`.
* `FoamCat.map_part_le_of_isFlatMap`: a flat map shifts by the degree of its foams.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {D D' : DrawnDiagram} {d : ℤ}

/-- The map on homology of a chain map of degree `d` shifts the quantum degree by `d`. -/
theorem GradedChainMap.map_part_le (F : GradedChainMap N D D' d) (p : ℤ × ℤ) :
    (KhR.part N k D p).map (F.homologyMap k) ≤ KhR.part N k D' (p + (0, d)) := by
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  rw [F.homologyMap_of, show p + (0, d) = (p.1, p.2 + d) from Prod.ext (add_zero _) rfl]
  exact ⟨F.bidegreeMap k p.1 p.2 y, rfl⟩

/-- A chain map that is zero is zero on homology. -/
theorem GradedChainMap.homologyMap_eq_zero (F : GradedChainMap N D D' d)
    (h : ∀ i, F.toFun i = 0) : F.homologyMap k = 0 := by
  have hs : ∀ i x, F.specialMap k i x = 0 := fun i x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => rw [F.specialMap_tmul_mk k, h, LinearMap.zero_apply]; simp
  refine KhR.hom_ext fun i j y => ?_
  rw [F.homologyMap_of]
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
    show KhR.of N k D' i (j + d) (Submodule.Quotient.mk (F.cycleMap k i j y)) = 0
    rw [show F.cycleMap k i j y = 0 from Subtype.ext (hs _ _), Submodule.Quotient.mk_zero]
    exact map_zero _

/-- The colours at the crossings of an uncoloured diagram are one, so its power of `q` counts the
signs and choices. -/
theorem stateShift_of_isUncoloured (h : D.IsUncoloured) (r : D.State) :
    D.stateShift N r = ∑ c, D.crossingSign c * (((N : ℤ) - 1) + (r c : ℕ)) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour, h _]

/-- Matched states of diagrams that agree outside a disc without crossings in it have the same
power of `q`. -/
theorem stateShift_eq_of_agreeOutside {U : Set (ℝ × ℝ)} {m : ℕ} (hag : AgreeOutside D D' U m)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m) {r : D.State} {r' : D'.State}
    (hr : SameOuter D D' m r r') : D'.stateShift N r' = D.stateShift N r := by
  obtain ⟨-, -, -, hD, hD', -, -, -, hcr⟩ := hag
  rw [stateShift_of_isUncoloured hD, stateShift_of_isUncoloured hD']
  refine (Fintype.sum_equiv (finCongr (hm.trans hm'.symm)) _ _ fun c => ?_).symm
  obtain ⟨h1, h2, h3, h4⟩ := hcr c (finCongr (hm.trans hm'.symm) c) rfl (hm ▸ c.2)
  have hval := hr c (finCongr (hm.trans hm'.symm) c) rfl (hm ▸ c.2)
  have hsign : D.IsPositive c ↔ D'.IsPositive (finCongr (hm.trans hm'.symm) c) := by
    simp only [DrawnDiagram.IsPositive, h1, h2, h3, h4]
  unfold DrawnDiagram.crossingSign
  by_cases hp : D.IsPositive c
  · rw [if_pos hp, if_pos (hsign.1 hp), hval]
  · rw [if_neg hp, if_neg (mt hsign.2 hp), hval]

/-- A foam realising a piece without dots has decorations one, of degree zero. -/
theorem LocalTerm.IsRealizedBy.degree_eq {T : LocalTerm N} {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb}
    {W : FoamBetween Γ Γ'} (h : T.IsRealizedBy U W) (hdots : T.dots = []) :
    W.toDecoratedFoam.IsHomogeneous ∧ W.toDecoratedFoam.degree N = W.toFoam.degree N := by
  obtain ⟨-, -, -, -, site, -, hdec⟩ := h
  have : IsEmpty (Fin T.dots.length) := by rw [hdots]; exact Fin.isEmpty'
  have hone : ∀ f, (W.decoration f).1 = 1 := fun f => by
    rw [hdec f, Finset.prod_eq_one]
    exact fun x => isEmptyElim x
  refine ⟨fun f => ⟨0, by rw [hone]; exact MvPolynomial.isHomogeneous_one _ _⟩, ?_⟩
  simp [DecoratedFoam.degree, hone]

/-- **A flat map shifts by the degree of its foams**: if every foam that realises the piece between
matched resolutions has degree `e`, the map on homology takes the part `(i, j)` to `(i, j + e)`. -/
theorem map_part_le_of_isFlatMap {U : Set (ℝ × ℝ)} {T : LocalTerm N}
    (F : GradedChainMap N D D' d) (hF : IsFlatMap U T F) {e : ℤ}
    (hdeg : ∀ m, AgreeOutside D D' U m → D.numCrossings = m → D'.numCrossings = m →
      ∀ (r : D.State) (r' : D'.State), SameOuter D D' m r r' →
      ∀ W : FoamBetween (D.resolution r) (D'.resolution r'), T.IsRealizedBy U W →
      W.toFoam.degree N = e) (p : ℤ × ℤ) :
    (KhR.part N k D p).map (F.homologyMap k) ≤ KhR.part N k D' (p + (0, e)) := by
  classical
  obtain ⟨m, hag, hm, hm', -, hdots, -, hcomp⟩ := hF
  by_cases h0 : ∀ i, F.toFun i = 0
  · rw [F.homologyMap_eq_zero h0]
    rintro _ ⟨_, -, rfl⟩
    exact zero_mem _
  suffices hde : d = e by exact hde ▸ F.map_part_le p
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨r, j, x, hx, r', hne⟩ : ∃ (r : {r : D.State // D.stateDegree r = i}) (j : ℤ)
      (x : StateSpace N ℤ (D.resolution r.1)), x ∈ StateSpace.part N ℤ (D.resolution r.1) j ∧
      ∃ r' : {r : D'.State // D'.stateDegree r = i},
        F.toFun i (Pi.single r x) r' ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    refine hi (LinearMap.pi_ext fun r x => funext fun r' => ?_)
    have hx : x ∈ ⨆ j, StateSpace.part N ℤ (D.resolution r.1) j := by
      rw [StateSpace.iSup_part]; exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem j x hx => simpa using hall r j x hx r'
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Pi.single_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy]
  obtain ⟨r, rfl⟩ := r
  obtain ⟨r', hr'⟩ := r'
  have hcomp' : F.component r r' x =
      F.toFun (D.stateDegree r) (Pi.single ⟨r, rfl⟩ x) ⟨r', hr'⟩ := by
    rw [GradedChainMap.component, dif_pos hr']
    rfl
  obtain ⟨h1, h2⟩ := hcomp r r'
  by_cases hs : SameOuter D D' m r r'
  swap
  · exact absurd (hcomp'.symm.trans (by rw [h1 hs]; rfl)) hne
  obtain ⟨W, hW, hWf⟩ := h2 hs
  have hshift := stateShift_eq_of_agreeOutside (N := N) hag hm hm' hs
  have hsingle : (Pi.single ⟨r, rfl⟩ x : D.Chain N ℤ (D.stateDegree r)) ∈
      D.chainPart N ℤ (D.stateDegree r) (j + D.stateShift N r) := fun s _ => by
    rcases eq_or_ne s ⟨r, rfl⟩ with rfl | hs
    · simpa using hx
    · simp [hs]
  have ha : F.toFun _ (Pi.single ⟨r, rfl⟩ x) ⟨r', hr'⟩ ∈
      StateSpace.part N ℤ (D'.resolution r') (j + D.stateShift N r + d - D'.stateShift N r') :=
    F.shifts _ _ _ hsingle ⟨r', hr'⟩ trivial
  have hb := StateSpace.foamMap_mem_part N ℤ W (hW.degree_eq hdots).1 hx
  rw [(hW.degree_eq hdots).2, hdeg m hag hm hm' r r' hs W hW] at hb
  rw [← hWf, hcomp'] at hb
  rw [show j + D.stateShift N r + d - D'.stateShift N r' = j + d by rw [hshift]; ring] at ha
  by_contra hde
  exact hne (Submodule.disjoint_def.1
    ((StateSpace.iSupIndep_part N ℤ (D'.resolution r')).pairwiseDisjoint (by omega)) _ ha hb)

end FoamCat
