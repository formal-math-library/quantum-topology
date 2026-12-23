/-
The colour matrices of maps made of pieces in a disc, at the monochrome colourings.
-/
import Canon.Lemmas.FloerLinks.RootValue.ArcRanks
import Canon.Lemmas.FloerLinks.RootValue.MoveValues
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers

/-!
# Maps of pieces at the monochrome colourings

Each component of a map made of pieces acts on colour vectors by a matrix.  Where the resolutions
of the source are ranked inside the disc, only the monochrome colouring of the oriented resolution
reaches the monochrome colouring; where those of the target are, only it is reached.  So the map
carries the monochrome functional with some factor in the first case and the cycle in the second,
and the factor of a piece of discs is a power of the value of a sphere.

## Main results

* `FloerLinks.RootValue.exists_componentMatrix`: the matrices.
* `FloerLinks.RootValue.exists_carriesFunctional`, `exists_carriesVector`: some factor.
* `FloerLinks.RootValue.carriesFunctional_piecePower`, `carriesVector_piecePower`: the power of
  a piece of discs.
* `FloerLinks.RootValue.exists_carriesFunctional_of_isNormalized`,
  `exists_carriesVector_of_isNormalized`: powers.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.Monochrome

namespace FloerLinks.RootValue

open TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {m : ℕ} {U : Set (ℝ × ℝ)}
  {f : GradedChainMap N D D' d} {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- A resolution of thickness one is the oriented one. -/
theorem eq_orientedState_of_thin (hD : D.IsUncoloured) {r : D.State}
    (h : ∀ e, (D.resolution r).thickness e = 1) : r = orientedState D := by
  funext c
  refine Fin.ext (show (r c : ℕ) = 0 from ?_)
  have e₂ : D.pieceThickness r (.inr (c, 2)) = 1 + (r c : ℕ) := by
    rw [pieceThickness_ladder hD]
    simp [ladderLabel]
  obtain ⟨i, hi⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 2)) (by rw [e₂]; omega)
  have := h i
  change D.pieceThickness r (D.pieceAt r i) = 1 at this
  rw [hi, e₂] at this
  omega

open Classical in
/-- **The matrix of a component**, whose entries at a monochrome colouring are concentrated at
the oriented resolution when the other end is ranked. -/
theorem exists_componentMatrix (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    (r : D.State) (r' : D'.State) :
    ∃ M : Matrix (Fin (D.resolution r).numEdges → Finset (Fin N))
        (Fin (D'.resolution r').numEdges → Finset (Fin N)) (RatFunInt N),
      (∀ v, stateVector N D' r' (f.component r r' v) =
        Matrix.vecMul (stateVector N D r v) M) ∧
      (IsRankedInside U (D.resolution r) → ∀ a γ, M γ (monochrome a) ≠ 0 →
        γ = monochrome a ∧ r = orientedState D) ∧
      (IsRankedInside U (D'.resolution r') → ∀ a γ', M (monochrome a) γ' ≠ 0 →
        γ' = monochrome a ∧ r' = orientedState D') := by
  by_cases h : SameOuter D D' m r r'
  swap
  · refine ⟨0, fun v => ?_, fun _ a γ hne => absurd rfl hne, fun _ a γ hne => absurd rfl hne⟩
    rw [(hf r r').1 h, LinearMap.zero_apply, map_zero, Matrix.vecMul_zero]
  obtain ⟨W, hW, hcomp⟩ := (hf r r').2 h
  have hsame := outerSegments_resolution_congr hA r r' h
  obtain ⟨hU, hUc, -, hD, hD', -⟩ := hA
  refine ⟨∑ k, algebraMap (SymPoly N ℤ) (RatFunInt N)
      ((tf (innerState D m r) (innerState D' m r')).get k).coeff • colourMatrix N (W k),
    fun v => ?_, fun hr a γ hne => ?_, fun hr a γ' hne => ?_⟩
  · rw [hcomp, LinearMap.sum_apply, map_sum, Matrix.vecMul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, map_smul, stateVector_foamMap, Matrix.vecMul_smul, algebraMap_smul]
  · rw [Matrix.sum_apply] at hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.smul_apply] at hk
    obtain ⟨e₁, e₂⟩ := monochrome_of_colourMatrix_into hU hUc.isClosed (hW k) hsame hr
      (right_ne_zero_of_smul hk)
    exact ⟨e₁, eq_orientedState_of_thin hD e₂⟩
  · rw [Matrix.sum_apply] at hne
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.smul_apply] at hk
    obtain ⟨e₁, e₂⟩ := monochrome_of_colourMatrix_from hU hUc.isClosed (hW k) hsame hr
      (right_ne_zero_of_smul hk)
    exact ⟨e₁, eq_orientedState_of_thin hD' e₂⟩

/-- The ratio multiplied by a number gives a carried functional. -/
theorem carriesFunctional_of_rootRatio (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N)
    {w : RatFunInt N} (h : ∀ x, rootRatio D' a (f.toFun 0 x) = w * rootRatio D a x) :
    CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a) (f.toFun 0)
      (w * rootGauge (D'.resolution (orientedState D')) a *
        (rootGauge (D.resolution (orientedState D)) a)⁻¹) := by
  refine carriesFunctional_of_rootValue a fun x => ?_
  have n₀ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD a)
  have n₁ := rootGauge_ne_zero (isFillable_monochrome (N := N) hD' a)
  have e := h x
  rw [rootRatio_apply, rootRatio_apply] at e
  field_simp at e ⊢
  linear_combination e

/-- Only the oriented resolution reaches the monochrome colouring from a ranked source. -/
theorem stateVector_component_eq_zero (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    (hr : ∀ r, IsRankedInside U (D.resolution r)) {r : D.State} (h : r ≠ orientedState D)
    (v : StateSpace N ℤ (D.resolution r)) (a : Fin N) :
    stateVector N D' (orientedState D') (f.component r (orientedState D') v) (monochrome a) =
      0 := by
  classical
  obtain ⟨M, hM, hin, -⟩ := exists_componentMatrix hA hf r (orientedState D')
  rw [hM, Matrix.vecMul, dotProduct]
  refine Finset.sum_eq_zero fun γ _ => mul_eq_zero_of_right _ ?_
  by_contra hne
  exact h (hin (hr r) a γ hne).2

/-- **Some factor on the functional**, if the resolutions of the source are ranked. -/
theorem exists_carriesFunctional (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    (hr : ∀ r, IsRankedInside U (D.resolution r)) (a : Fin N) :
    ∃ w, CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a)
      (f.toFun 0) w := by
  classical
  obtain ⟨M, hM, hin, -⟩ := exists_componentMatrix hA hf (orientedState D) (orientedState D')
  refine ⟨_, carriesFunctional_of_rootRatio hA.2.2.2.1 hA.2.2.2.2.1 a
    (w := M (monochrome a) (monochrome a) * rootGauge (D.resolution (orientedState D)) a *
      (rootGauge (D'.resolution (orientedState D')) a)⁻¹)
    fun x => rootRatio_toFun_of_top a
      (fun r _ hne v => stateVector_component_eq_zero hA hf hr hne v a) (fun v => ?_) x⟩
  have n₀ := rootGauge_ne_zero (isFillable_monochrome (N := N) hA.2.2.2.1 a)
  rw [hM, Matrix.vecMul, dotProduct, Finset.sum_eq_single (monochrome a)
    (fun γ _ hne => mul_eq_zero_of_right _ (by_contra fun h => hne (hin (hr _) a γ h).1))
    (by simp)]
  field_simp

open Classical in
/-- **Some factor on the cycle**, if the resolutions of the target are ranked: the entry at the
monochrome colourings of any matrix of the component between the oriented resolutions that
reaches nothing else from the monochrome colouring. -/
theorem carriesVector_of_ranked (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    (hr : ∀ r, IsRankedInside U (D'.resolution r)) (a : Fin N)
    {M : Matrix (Fin (D.resolution (orientedState D)).numEdges → Finset (Fin N))
      (Fin (D'.resolution (orientedState D')).numEdges → Finset (Fin N)) (RatFunInt N)}
    (hM : ∀ v, stateVector N D' _ (f.component (orientedState D) (orientedState D') v) =
      Matrix.vecMul (stateVector N D _ v) M)
    (hrow : ∀ γ', M (monochrome a) γ' ≠ 0 → γ' = monochrome a) :
    CarriesVector (monochromeCycle hA.2.2.2.1 a) (monochromeCycle hA.2.2.2.2.1 a)
      (f.toFun 0) (M (monochrome a) (monochrome a)) := by
  choose M' hM' _ hout using fun r' : {r : D'.State // D'.stateDegree r = 0} =>
    exists_componentMatrix hA hf (orientedState D) r'.1
  let M'' := Function.update M' (orientedIndex D') M
  refine carriesVector_of_entries hA.2.2.2.1 hA.2.2.2.2.1 a M'' (fun r' y => ?_) (fun γ' => ?_)
    fun r' γ' hne => ?_
  · rw [toFun_apply f _ r'.2, Finset.sum_eq_single (orientedIndex D)
      (fun r _ hr => by rw [Pi.single_eq_of_ne hr, map_zero]) (by simp), Pi.single_eq_same]
    by_cases h : r' = orientedIndex D'
    · subst h
      rw [show M'' (orientedIndex D') = M from Function.update_self ..]
      exact hM y
    · rw [show M'' r' = M' r' from Function.update_of_ne h ..]
      exact hM' r' y
  · rw [show M'' (orientedIndex D') = M from Function.update_self ..]
    split_ifs with h
    · rw [h]
    · exact by_contra fun h' => h (hrow γ' h').symm
  · rw [show M'' r' = M' r' from Function.update_of_ne hne ..]
    exact by_contra fun h => hne (Subtype.ext (hout r' (hr r'.1) a γ' h).2)

/-- Some factor on the cycle. -/
theorem exists_carriesVector (hA : AgreeOutside D D' U m) (hf : IsLocalMapWith U m tf f)
    (hr : ∀ r, IsRankedInside U (D'.resolution r)) (a : Fin N) :
    ∃ w, CarriesVector (monochromeCycle hA.2.2.2.1 a) (monochromeCycle hA.2.2.2.2.1 a)
      (f.toFun 0) w :=
  let ⟨_, hM, _, hout⟩ := exists_componentMatrix hA hf (orientedState D) (orientedState D')
  ⟨_, carriesVector_of_ranked hA hf hr a hM fun γ' h => (hout (hr _) a γ' h).1⟩

/-- A realised piece of discs between oriented resolutions is undecorated and of thickness one. -/
theorem thin_of_discs (hA : AgreeOutside D D' U m) {through : Prop} {T : LocalTerm N}
    (hT : T.IsDiscs through)
    {W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))}
    (hW : T.IsRealizedBy U W) :
    (∀ g, W.thickness g = 1) ∧ ∀ g, W.decoration g = 1 :=
  ⟨thickness_of_discs hA.1 hA.2.1.isClosed (fun x hx => (hT.2.2 x hx).1) hW
      (thickness_orientedState hA.2.2.2.1) (thickness_orientedState hA.2.2.2.2.1),
    decoration_eq_one_of_hasDots hW.2.2.2.2 hT.2.1⟩

/-- The power of the value of a sphere of a foam between oriented resolutions. -/
noncomputable def piecePower
    (W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))) : ℤ :=
  (eulerChar W.vertex Finset.univ + (D'.resolution (orientedState D')).circlesOf Finset.univ -
    (D.resolution (orientedState D)).circlesOf Finset.univ) / 2

/-- **A map that is one piece of discs between oriented resolutions carries the functional with
its power**, if the resolutions of the source are ranked. -/
theorem carriesFunctional_piecePower (hA : AgreeOutside D D' U m)
    (hf : IsLocalMapWith U m tf f) (hr : ∀ r, IsRankedInside U (D.resolution r)) {through : Prop}
    {T : LocalTerm N} (hT : T.IsDiscs through)
    {W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))}
    (hW : T.IsRealizedBy U W)
    (hcomp : f.component (orientedState D) (orientedState D') = StateSpace.foamMap N ℤ W)
    (a : Fin N) : CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a)
      (f.toFun 0) (rootFactor (piecePower W) D D' a) := by
  obtain ⟨hthin, hdec⟩ := thin_of_discs hA hT hW
  have htop := exists_topSide_of_ranked hA.1 hA.2.1.isClosed (fun x hx => (hT.2.2 x hx).1) hW
    (thickness_orientedState hA.2.2.2.1)
    (outerSegments_resolution_congr hA _ _ sameOuter_orientedState) (hr _)
  refine carriesFunctional_of_rootRatio hA.2.2.2.1 hA.2.2.2.2.1 a
    fun x => rootRatio_toFun_of_top a
      (fun r _ hne v => stateVector_component_eq_zero hA hf hr hne v a) (fun v => ?_) x
  rw [hcomp, piecePower, ← foamRoot_of_undecorated W hthin hdec]
  exact stateVector_foamMap_of_top hA.2.2.2.1 hA.2.2.2.2.1 hthin htop a v

/-- **A normalised map carries the functional with a power of the value of a sphere**, if the
resolutions of the source are ranked. -/
theorem exists_carriesFunctional_of_isNormalized (hA : AgreeOutside D D' U m)
    (hf : IsLocalMapWith U m tf f) (hr : ∀ r, IsRankedInside U (D.resolution r)) {through : Prop}
    (hn : IsNormalized U m through f) :
    ∃ p : ℤ, ∀ a, CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a)
      (f.toFun 0) (rootFactor p D D' a) := by
  obtain ⟨T, W, hT, hW, hcomp⟩ := exists_foam_of_isNormalized hn
  exact ⟨piecePower W, carriesFunctional_piecePower hA hf hr hT hW hcomp⟩

/-- **A map that is one piece of discs between oriented resolutions carries the cycle with its
power**, if the resolutions of the target are ranked. -/
theorem carriesVector_piecePower (hA : AgreeOutside D D' U m)
    (hf : IsLocalMapWith U m tf f) (hr : ∀ r, IsRankedInside U (D'.resolution r)) {through : Prop}
    {T : LocalTerm N} (hT : T.IsDiscs through)
    {W : FoamBetween (D.resolution (orientedState D)) (D'.resolution (orientedState D'))}
    (hW : T.IsRealizedBy U W)
    (hcomp : f.component (orientedState D) (orientedState D') = StateSpace.foamMap N ℤ W)
    (a : Fin N) : CarriesVector (monochromeCycle hA.2.2.2.1 a)
      (monochromeCycle hA.2.2.2.2.1 a) (f.toFun 0) (rootFactor (piecePower W) D D' a) := by
  classical
  obtain ⟨hthin, hdec⟩ := thin_of_discs hA hT hW
  have hends := reachesEnds_of_discs hA.1 hA.2.1.isClosed (fun x hx => (hT.2.2 x hx).1) hW
    (thickness_orientedState hA.2.2.2.1)
  have key : colourMatrix N W (monochrome a) (monochrome a) =
      rootFactor (piecePower W) D D' a := by
    have n₁ := rootGauge_ne_zero (isFillable_monochrome (N := N) hA.2.2.2.2.1 a)
    have e := entry_oriented hA.2.2.2.1 hA.2.2.2.2.1 hthin hends a
    rw [foamRoot_of_undecorated W hthin hdec] at e
    rw [rootFactor, piecePower]
    field_simp at e ⊢
    linear_combination e
  rw [← key]
  refine carriesVector_of_ranked hA hf hr a (fun v => ?_) fun γ' h => ?_
  · rw [hcomp, stateVector_foamMap]
  · exact (monochrome_of_colourMatrix_from hA.1 hA.2.1.isClosed hW
      (outerSegments_resolution_congr hA _ _ sameOuter_orientedState) (hr _) h).1

/-- **A normalised map carries the cycle with a power of the value of a sphere**, if the
resolutions of the target are ranked. -/
theorem exists_carriesVector_of_isNormalized (hA : AgreeOutside D D' U m)
    (hf : IsLocalMapWith U m tf f) (hr : ∀ r, IsRankedInside U (D'.resolution r)) {through : Prop}
    (hn : IsNormalized U m through f) :
    ∃ p : ℤ, ∀ a, CarriesVector (monochromeCycle hA.2.2.2.1 a)
      (monochromeCycle hA.2.2.2.2.1 a) (f.toFun 0) (rootFactor p D D' a) := by
  obtain ⟨T, W, hT, hW, hcomp⟩ := exists_foam_of_isNormalized hn
  exact ⟨piecePower W, carriesVector_piecePower hA hf hr hT hW hcomp⟩

end FloerLinks.RootValue
