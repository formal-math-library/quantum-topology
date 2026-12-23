/-
The power of the root value of a map of pieces does not depend on what lies outside.
-/
import Canon.Lemmas.FloerLinks.Locality.MonochromeRatio
import Canon.Lemmas.FloerLinks.Locality.Rigid

/-!
# Powers of root values in two completions

Between oriented resolutions coloured by one pigment a map of pieces is, in two completions of two
tangles, one list of pieces in two monochrome contexts.  So if its root value in the first
completion is a power of the value of a sphere, so it is in the second, and twice the powers
differ as the growths of circles do.  The crossings inside add alike to both growths of writhe.

## Main results

* `FloerLinks.Locality.isContext_orientedState`: the oriented resolutions are contexts.
* `FloerLinks.Locality.exists_isRootNormal_of_sameInside`: **the power passes on.**
* `FloerLinks.Locality.sum_crossingSign_sub_eq`: so does the growth of writhe.
-/

open GlFoam GlFoam.FoamBetween FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.TangleMaps

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {d : ℤ}

/-- The oriented resolution ends in arcs in a disc that its diagram fits. -/
theorem isArcEnd_orientedState (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hu : D.IsUncoloured) :
    OneLine.IsArcEnd U (D.resolution (orientedState D)) :=
  ⟨fun e => (isClearOutside_resolution hU.convex hne hD
      (hasClearSegments_of_strictConvex hU hD) _ e).imp id And.left,
    fun p _ _ => not_isVertex_of_thin (thickness_orientedState hu) p⟩

/-- **Oriented resolutions coloured by one pigment are contexts.** -/
theorem isContext_orientedState (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') (a : Fin N) :
    IsContext U (monochrome (Γ := D.resolution (orientedState D)) a)
      (monochrome (Γ := D'.resolution (orientedState D')) a)
      (monochrome (Γ := E.resolution (orientedState E)) a)
      (monochrome (Γ := E'.resolution (orientedState E')) a) := by
  obtain ⟨hU, hUc, hne, hu, hu', hf, hf', -⟩ := id hA
  obtain ⟨-, -, -, ku, ku', kf, kf', -⟩ := id hA'
  exact
    { strict := hU
      closed := hUc.isClosed
      arcs := isArcEnd_orientedState hU hne hf hu
      arcsTop := isArcEnd_orientedState hU hne hf' hu'
      arcs' := isArcEnd_orientedState hU hne kf ku
      arcsTop' := isArcEnd_orientedState hU hne kf' ku'
      inner := innerSegments_resolution_congr hU.convex hne hu ku hs hf kf _ _ fun i => by
        rw [innerState_orientedState, innerState_orientedState]
      innerTop := innerSegments_resolution_congr hU.convex hne hu' ku' hs' hf' kf' _ _ fun i => by
        rw [innerState_orientedState, innerState_orientedState]
      outer := outerSegments_resolution_congr hA _ _ sameOuter_orientedState
      outer' := outerSegments_resolution_congr hA' _ _ sameOuter_orientedState
      fillable := isFillable_monochrome hu a
      fillableTop := isFillable_monochrome hu' a
      fillable' := isFillable_monochrome ku a
      fillableTop' := isFillable_monochrome ku' a
      colours := fun _ _ _ _ _ _ => rfl
      coloursTop := fun _ _ _ _ _ _ => rfl
      coloursOuter := fun _ _ _ _ _ => rfl
      coloursOuter' := fun _ _ _ _ _ => rfl }

/-- The values of a map of pieces in two completions, read in the factors, differ by a power. -/
theorem monochromeValue_ratio (hA : AgreeOutside D D' U m)
    (hA' : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    {F : GradedChainMap N E E' d} (hf : IsLocalMapWith U m tf f) (hF : IsLocalMapWith U m' tf F)
    (a : Fin N) {k : ℤ}
    (hk : k = ((((E'.resolution (orientedState E')).circlesOf Finset.univ : ℤ) -
        (E.resolution (orientedState E)).circlesOf Finset.univ) -
      (((D'.resolution (orientedState D')).circlesOf Finset.univ : ℤ) -
        (D.resolution (orientedState D)).circlesOf Finset.univ)) / 2) :
    monochromeValue hA'.2.2.2.1 a (F.toFun 0) *
        (rootGauge (E.resolution (orientedState E)) a *
          rootGauge (D'.resolution (orientedState D')) a) =
      sphereRoot a ^ k * (monochromeValue hA.2.2.2.1 a (f.toFun 0) *
        (rootGauge (D.resolution (orientedState D)) a *
          rootGauge (E'.resolution (orientedState E')) a)) ∧
      (monochromeValue hA.2.2.2.1 a (f.toFun 0) ≠ 0 →
        Even ((((E'.resolution (orientedState E')).circlesOf Finset.univ : ℤ) -
            (E.resolution (orientedState E)).circlesOf Finset.univ) -
          (((D'.resolution (orientedState D')).circlesOf Finset.univ : ℤ) -
            (D.resolution (orientedState D)).circlesOf Finset.univ))) := by
  classical
  obtain ⟨W, hW, hfW⟩ := exists_component_listMatrix hf (funext innerState_orientedState)
    (funext innerState_orientedState) sameOuter_orientedState
  obtain ⟨V, hV, hFV⟩ := exists_component_listMatrix hF (funext innerState_orientedState)
    (funext innerState_orientedState) sameOuter_orientedState
  have C := isContext_orientedState (N := N) hA hA' hs hs' a
  have hthin : ∀ A ∈ [D.resolution (orientedState D), D'.resolution (orientedState D'),
      E.resolution (orientedState E), E'.resolution (orientedState E')],
      ∀ e, A.thickness e = 1 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨thickness_orientedState hA.2.2.2.1, thickness_orientedState hA.2.2.2.2.1,
      thickness_orientedState hA'.2.2.2.1, thickness_orientedState hA'.2.2.2.2.1⟩
  rw [monochromeValue_eq_listMatrix hA.2.2.2.1 a hfW,
    monochromeValue_eq_listMatrix hA'.2.2.2.1 a hFV]
  simp only [listMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, fun hne => ?_⟩
  · linear_combination algebraMap (SymPoly N ℤ) (RatFunInt N)
      ((tf (fun _ => 0) fun _ => 0).get i).coeff * (C.monochrome_entry hthin (hW i) (hV i) hk).1
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (C.monochrome_entry hthin (hW i) (hV i) hk).2 (right_ne_zero_of_mul hi)

/-- **The power passes on** to every completion, twice the powers differing as the growths of
circles. -/
theorem exists_isRootNormal_of_sameInside (hN : 0 < N) (hA : AgreeOutside D D' U m)
    (hA' : AgreeOutside E E' U m') (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m')
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
    {F : GradedChainMap N E E' d} (hf : IsLocalMapWith U m tf f) (hF : IsLocalMapWith U m' tf F)
    {p : ℤ} (hp : IsRootNormal p f) :
    ∃ q, 2 * q - 2 * p =
        (((E'.resolution (orientedState E')).circlesOf Finset.univ : ℤ) -
            (E.resolution (orientedState E)).circlesOf Finset.univ) -
          (((D'.resolution (orientedState D')).circlesOf Finset.univ : ℤ) -
            (D.resolution (orientedState D)).circlesOf Finset.univ) ∧ IsRootNormal q F := by
  have hgauge : ∀ (X : DrawnDiagram), X.IsUncoloured → ∀ a : Fin N,
      rootGauge (X.resolution (orientedState X)) a ≠ 0 := fun X hX a =>
    rootGauge_ne_zero (isFillable_monochrome (N := N) hX a)
  obtain ⟨-, -, -, hu, hu', -⟩ := id hA
  obtain ⟨-, -, -, ku, ku', -⟩ := id hA'
  let b : Fin N := ⟨0, hN⟩
  have hne : monochromeValue hu b (f.toFun 0) ≠ 0 := by
    rw [hp hu b]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (sphereRoot_ne_zero b)) (hgauge D' hu' b))
      (inv_ne_zero (hgauge D hu b))
  obtain ⟨j, hj⟩ := (monochromeValue_ratio hA hA' hs hs' hf hF b rfl).2 hne
  refine ⟨p + j, by omega, fun hE a => ?_⟩
  have key := (monochromeValue_ratio hA hA' hs hs' hf hF a (k := j) (by omega)).1
  rw [hp hu a] at key
  have g₀ := hgauge D hu a
  have g₁ := hgauge D' hu' a
  have g₂ := hgauge E ku a
  rw [TangleMaps.rootFactor] at key ⊢
  rw [zpow_add₀ (sphereRoot_ne_zero a)]
  refine mul_right_cancel₀ (mul_ne_zero g₂ g₁) (key.trans ?_)
  field_simp

/-- The crossings of two diagrams that are one tangle inside have the same signs there, and those
of two that agree outside the same signs there. -/
theorem sum_crossingSign_sub_eq (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') :
    ∑ c, D'.crossingSign c - ∑ c, D.crossingSign c =
      ∑ c, E'.crossingSign c - ∑ c, E.crossingSign c := by
  classical
  have sign : ∀ {X Y : DrawnDiagram} {c : Fin X.numCrossings} {c' : Fin Y.numCrossings},
      X.tail (X.overEdge c) = Y.tail (Y.overEdge c') ∧
        X.head (X.overEdge c) = Y.head (Y.overEdge c') ∧
        X.tail (X.underEdge c) = Y.tail (Y.underEdge c') ∧
        X.head (X.underEdge c) = Y.head (Y.underEdge c') →
      X.crossingSign c = Y.crossingSign c' := fun ⟨h₁, h₂, h₃, h₄⟩ => by
    simp only [DrawnDiagram.crossingSign, DrawnDiagram.IsPositive, h₁, h₂, h₃, h₄]
    exact if_congr Iff.rfl rfl rfl
  let s : ∀ X : DrawnDiagram, ℕ → ℤ := fun X i =>
    if h : i < X.numCrossings then X.crossingSign ⟨i, h⟩ else 0
  have split : ∀ (X : DrawnDiagram) (n : ℕ), n ≤ X.numCrossings →
      ∑ c, X.crossingSign c = ∑ i ∈ Finset.range n, s X i +
        ∑ i ∈ Finset.range (X.numCrossings - n), s X (n + i) := fun X n hn => by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hn, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun c _ => by simp [s]
  have outer : ∀ {X Y : DrawnDiagram} {n : ℕ}, AgreeOutside X Y U n →
      ∑ i ∈ Finset.range n, s X i = ∑ i ∈ Finset.range n, s Y i := fun {X Y n} h => by
    obtain ⟨-, -, -, -, -, hX, hY, -, hc⟩ := h
    have hX := hX.1
    have hY := hY.1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [s, dif_pos (show i < X.numCrossings by omega),
      dif_pos (show i < Y.numCrossings by omega)]
    exact sign (hc ⟨i, _⟩ ⟨i, _⟩ rfl hi)
  have inner : ∀ {X Y : DrawnDiagram} {n n' : ℕ}, n ≤ X.numCrossings → n' ≤ Y.numCrossings →
      SameInside X Y U n n' →
      ∑ i ∈ Finset.range (X.numCrossings - n), s X (n + i) =
        ∑ i ∈ Finset.range (Y.numCrossings - n'), s Y (n' + i) := fun {X Y n n'} hn hn' h => by
    have hnum := h.2.1
    rw [show Y.numCrossings - n' = X.numCrossings - n by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    simp only [s, dif_pos (show n + i < X.numCrossings by omega),
      dif_pos (show n' + i < Y.numCrossings by omega)]
    exact sign (h.2.2 _ _ (Nat.le_add_right n i) (by simp only; omega))
  obtain ⟨-, -, -, -, -, hD, hD', -⟩ := id hA
  obtain ⟨-, -, -, -, -, hE, hE', -⟩ := id hA'
  rw [split D m hD.1, split D' m hD'.1, split E m' hE.1, split E' m' hE'.1, outer hA, outer hA',
    inner hD.1 hE.1 hs, inner hD'.1 hE'.1 hs']
  ring

end FloerLinks.Locality
