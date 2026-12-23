/-
Isomorphisms of spin-c structures carry the linearised monopole equations with limits along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.LpRelation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.ForMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.EndLimits

/-!
# Linearised equations for isomorphic spin-c structures

Two spin-c structures over four-manifolds with the same ends are isomorphic, and the isomorphism is
a gauge transformation on the ends which does not depend on the time.  Then the linearised monopole
equations over the two manifolds correspond to each other, and so do the operators with given limits
at the ends.  The limits are moved by the gauge transformations of the slices.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.turn`: the gauge transformations of the
  slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.linearisation_carry`: the linearised
  equations at corresponding pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.eventually_isCarried`: the ends are cut
  at the same places.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.comp_comp_mem_operators`: **operators
  with given limits** correspond to each other.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {u w : M → PairSpace}

section Ends

variable {ι κ : Type*} [Fintype κ] {l : Filter ι} {X Y X' Y' : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'}
  {X₀ Y₀ : κ → Type*} [∀ k, NormedAddCommGroup (X₀ k)] [∀ k, NormedSpace ℝ (X₀ k)]
  [∀ k, NormedAddCommGroup (Y₀ k)] [∀ k, NormedSpace ℝ (Y₀ k)] {a₀ : ∀ k, X₀ k ≃L[ℝ] X₀ k}
  {b₀ : ∀ k, Y₀ k ≃L[ℝ] Y₀ k} {P : ∀ k, ι → Pieces X Y (X × X₀ k) (Y × Y₀ k)}
  {Q : ∀ k, ι → Pieces X' Y' (X' × X₀ k) (Y' × Y₀ k)}

/-- Terms which are limits of operators of finite rank off the ends do not change the limits. -/
private theorem mem_endClass_add {L D C : X →L[ℝ] Y} {K : ∀ k, X₀ k →L[ℝ] Y₀ k}
    (hL : L ∈ endClass l P D K) (hC : ∀ i, C ∘L core P i ∈ approximable X Y) :
    L ∈ endClass l P (D + C) K := by
  refine ⟨hL.1.mono fun i hi => ?_, hL.2⟩
  have h1 := sub_mem hi (hC i)
  rwa [← ContinuousLinearMap.sub_comp, sub_sub] at h1

/-- Operators with limits at the ends are carried to such operators if the principal parts
correspond to each other up to terms which are limits of operators of finite rank off the ends. -/
private theorem comp_comp_mem_endClass_of_eq {L D C : X →L[ℝ] Y} {D' C' : X' →L[ℝ] Y'}
    {K K' : ∀ k, X₀ k →L[ℝ] Y₀ k} (hL : L ∈ endClass l P D K)
    (hC : ∀ i, C ∘L core P i ∈ approximable X Y) (hC' : ∀ i, C' ∘L core Q i ∈ approximable X' Y')
    (h : ∀ k, ∀ᶠ i in l, (P k i).IsCarried (Q k i) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k)))
    (hD : b.toContinuousLinearMap ∘L (D + C) ∘L a.symm.toContinuousLinearMap = D' + C')
    (hK : ∀ k x, K' k (a₀ k x) = b₀ k (K k x)) :
    b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈ endClass l Q D' K' := by
  have h1 := comp_comp_mem_endClass (mem_endClass_add hL hC) h (D' := D' + C')
    (.of_forall fun i => by
      rw [hD, sub_self, ContinuousLinearMap.zero_comp]
      exact zero_mem _)
  have h2 := mem_endClass_add (C := -C') h1 fun i => by
    rw [ContinuousLinearMap.neg_comp]
    exact neg_mem (hC' i)
  rw [add_neg_cancel_right] at h2
  refine (congrArg (_ ∈ endClass l Q D' ·)
    (funext fun k => ContinuousLinearMap.ext fun x => ?_)).mp h2
  have h3 := hK k ((a₀ k).symm x)
  rw [(a₀ k).apply_symm_apply] at h3
  exact h3.symm

end Ends

namespace SpincBundle

/-- The linearised equations in terms of the equations. -/
private theorem linearisation_stretch_eq (G : T.Stretch) (hu : S.pairs.IsSmooth u)
    (hw : S.pairs.IsSmooth w) (x : M) :
    (S.stretch G).linearisation (stretchPair G u) (stretchPair G w) x = S.theory.fixing G u w x +
      (1 / 2 : ℝ) • (S.theory.equation G (u + (1 : ℝ) • w) x -
        S.theory.equation G (u + (-1 : ℝ) • w) x) := by
  rw [theory_equation_add_smul G hu hw, theory_equation_add_smul G hu hw]
  module

namespace Transport

variable (F : S'.Transport S)

private theorem carry_add_smul (u w : M → PairSpace) (s : ℝ) :
    F.carry (u + s • w) = F.carry u + s • fun x => F.linear x (w (F.map x)) := by
  funext x
  show F.linear x (u (F.map x) + s • w (F.map x)) + -toLp 2 (F.form x, 0) =
    F.linear x (u (F.map x)) + -toLp 2 (F.form x, 0) + s • F.linear x (w (F.map x))
  rw [map_add, map_smul]
  abel

/-- **The linearised equations** at corresponding pairs. -/
theorem linearisation_carry [BoundarylessManifold I M] [BoundarylessManifold I' M']
    (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) (x : M') :
    (S'.stretch 1).linearisation (stretchPair (T := T') 1 (F.carry u))
        (stretchPair (T := T') 1 fun x => F.linear x (w (F.map x))) x =
      F.value x ((S.stretch F.metric).linearisation (stretchPair F.metric u)
        (stretchPair F.metric w) (F.map x)) := by
  have h1 (s : ℝ) : S.pairs.IsSmooth (u + s • w) := hu.add (hw.const_smul s)
  rw [linearisation_stretch_eq 1 (F.isSmooth_carry_iff.2 hu) (F.isSmooth_linear_iff.2 hw),
    linearisation_stretch_eq F.metric hu hw, ← F.carry_add_smul, ← F.carry_add_smul,
    F.equation_carry (h1 1), F.equation_carry (h1 (-1)), F.fixing_carry hw, map_add, map_smul,
    map_sub]

end Transport

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M'] [SigmaCompactSpace M']

/-- Terms of order zero are limits of operators of finite rank off the ends. -/
private theorem comp_core_mem {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    (W : S.Ends N ε) (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) (r : Ioi (0 : ℝ)) :
    (B ∘L S.pairs.jetValue) ∘L core W.pieces r ∈
      approximable S.pairs.jets (Lp PairSpace 2 T.volume) := by
  have h1 := W.isEndSystem.comp_core_mem (W := PairSpace) (G := S.pairs)
    (F' := fun k => (N k).spinc.pairs)
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k)) B r
  exact h1

/-- The linearised equations are the principal part for the metric and a term of order zero. -/
private theorem exists_isEquationDeriv (G : T.Metric) (hu : S.theory.IsField u) :
    ∃ B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume,
      S.IsEquationDeriv G.toStretch u (S.metricOperator G + B ∘L S.pairs.jetValue) := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  obtain ⟨β, hβ, -, h⟩ := exists_isEquationDeriv_eq hu hK hG
  refine ⟨fieldMulL T.volume _ (memLp_pairProduct hu) + fieldMulL T.volume β hβ, ?_⟩
  rw [ContinuousLinearMap.add_comp, ← add_assoc]
  exact h

namespace Transport

variable {F : S'.Transport S} {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
  (ha : ∀ (J : S.pairs.jets) (w : M → PairSpace),
    S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
  (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x)))
include ha hb

/-- The operators of the linearised equations correspond to each other. -/
private theorem isEquationDeriv_comp (hu : S.pairs.IsSmooth u)
    {D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume} (hD : S.IsEquationDeriv F.metric u D) :
    S'.IsEquationDeriv 1 (F.carry u)
      (b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap) := fun J w hJ => by
  let v (y : M) : PairSpace := (F.linear (F.equiv.symm y)).symm (w (F.equiv.symm y))
  have hv : (fun x => F.linear x (v (F.map x))) = w := funext fun x => by
    have h1 : F.equiv.symm (F.map x) = x := F.equiv.symm_apply_apply x
    simp only [v, h1, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : S.pairs.IsJet (a.symm J).1 v := (ha _ v).1 (by rwa [hv, a.apply_symm_apply])
  filter_upwards [hb (D (a.symm J)), (F.ae_iff _).2 (hD _ v h1)] with x h2 h3
  have h4 := F.linearisation_carry hu h1.isSmooth x
  rw [hv] at h4
  exact h2.trans ((congrArg (F.value x) h3).trans h4.symm)

/-- **The isomorphisms** of the jets and of the values carry sections along the diffeomorphism. -/
theorem isCarriedAlong : IsCarriedAlong (F := S.pairs) (F₁ := S'.pairs) a b F.map
    (fun x => F.linear x) fun x => F.value x where
  tendsto_ae s := (F.ae_iff (· ∈ s)).2
  jetValue_eq J := by
    refine MetricBundle.jets_induction (P := fun J => S'.pairs.jetValue (a J) =ᵐ[T'.volume]
      fun x => F.linear x (S.pairs.jetValue J (F.map x)))
      (isClosed_setOf_ae_eq S.pairs.jetValue (S'.pairs.jetValue ∘L a.toContinuousLinearMap)
        (fun s => (F.ae_iff (· ∈ s)).2) fun x => F.linear x) (fun J w _ hJ => ?_) J
    filter_upwards [((ha J w).2 hJ).fst_ae_eq, (F.ae_iff _).2 hJ.fst_ae_eq] with x h1 h2
    exact h1.trans (congrArg (F.linear x) h2.symm)
  apply_eq := hb

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W' : S'.Ends N ε} {W : S.Ends N ε}
  {η : ∀ k, (N k).Slice → Circle}

omit ha hb [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M'] [SigmaCompactSpace M'] in
/-- The gauge transformation of the slice of the end `k`. -/
def IsFlat.turn (h : F.IsFlat W' W η) (k : κ) : (N k).turns := ⟨η k, h.contMDiff k⟩

omit ha hb in
/-- **Pairs which tend to monopoles** correspond to each other. -/
theorem IsFlat.carry_mem_near (h : F.IsFlat W' W η) {B : ∀ k, (N k).Monopole} {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) (hB : v ∈ W.near B) :
    F.carry v ∈ W'.near fun k => h.turn k • B k := by
  obtain ⟨v₀, R, hv₀, hn, h0⟩ := hB
  refine ⟨F.carry v₀, max R 1, F.isSmooth_carry_iff.2 hv₀, (F.isNear_carry_iff hv hv₀).2 hn,
    fun k t ht => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
  obtain ⟨h3, h4⟩ := h.time_slice_carry h2 v₀
  obtain ⟨h5, h6⟩ := h0 k t h1
  exact ⟨h3.trans h5, h4.trans (congrArg _ h6)⟩

variable [T2Space M']

/-- **The ends are cut** at the same places. -/
theorem IsFlat.eventually_isCarried (h : F.IsFlat W' W η) (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W'.pieces k r) a b
      (a.prodCongr ((N k).jetTurns (h.turn k))) (b.prodCongr ((N k).lpTurns (h.turn k))) := by
  have h1 : IsCarriedAlong (F := (N k).spinc.pairs) (F₁ := (N k).spinc.pairs)
      ((N k).jetTurns (h.turn k)) ((N k).lpTurns (h.turn k)) (fun p => (p.1, id p.2))
      (fun p => turnPair (η k p.2)) fun p => turnPair (η k p.2) :=
    ⟨tendsto_id, fun u => by
      rw [SliceDatum.jetValue_jetTurns]
      exact SliceDatum.coeFn_lpTurns (h.turn k) _, SliceDatum.coeFn_lpTurns (h.turn k)⟩
  exact W.isEndSystem.eventually_isCarried_along (k := k) (k₁ := k) (R := 1) W'.isEndSystem _ _ _ _
    rfl F.equiv.injective Function.surjective_id (fun p hp => h.map_eq k p (one_pos.trans hp))
    (isCarriedAlong ha hb) (A₀ := fun y => turnPair (η k y)) (B₀ := fun y => turnPair (η k y)) h1
    (fun p hp => ContinuousLinearMap.ext (h.linear_map hp p.2))
    fun p hp => ContinuousLinearMap.ext (h.value_map hp p.2)

/-- **Operators with given limits** correspond to each other. -/
theorem IsFlat.comp_comp_mem_operators [Fintype κ] (h : F.IsFlat W' W η) {G : T.Metric}
    (hG : G.toStretch = F.metric) {x : ∀ k, (N k).Label}
    {L : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume} (hL : L ∈ W.operators x G) :
    b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈
      W'.operators (fun k => h.turn k • x k) 1 := by
  have h0 : S.theory.IsField 0 := ⟨MetricBundle.isSmooth_zero, 0, fun _ => norm_zero.le⟩
  obtain ⟨B, hB⟩ := exists_isEquationDeriv G h0
  obtain ⟨B', hB'⟩ := exists_isEquationDeriv 1 (F.isField_carry_iff.2 h0)
  have h1 := (isEquationDeriv_comp ha hb h0.1 (hG ▸ hB)).eq hB'
  exact comp_comp_mem_endClass_of_eq hL (comp_core_mem W B) (comp_core_mem W' B')
    (h.eventually_isCarried ha hb) h1 fun k => SliceDatum.line_jetTurns (h.turn k)
      (c := .const ℝ (x k).term) (c' := .const ℝ (h.turn k • x k).term)
        fun _ => SliceDatum.carriesTerm_smul (h.turn k) (x k)

end Transport

end SpincBundle

end FurtherProofs.MonopoleKnot
