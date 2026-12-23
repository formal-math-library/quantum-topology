/-
The spectral flow from a connection to a gauge transform of it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HessianFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.WeightedEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.EndCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StaticAction

/-!
# The spectral flow to a gauge transform

Over a closed three-manifold the spectral flow of the perturbed Hessians from a connection to a
gauge transform of it is eight times the difference of the values of the Chern-Simons function, and
this difference is an integer.  Neither the connection nor the perturbation need be regular.

The flow does not change if both Hessians get the same small shift, since the gauge transformation
carries the one shift to the other one.  The flow between the shifted Hessians is the difference of
the indices of two operators with a weight over the cylinder.  A gauge transformation far out
carries these operators to each other, so their indices differ by eight times the number of its
zeros, and the charges differ by this number.

## Main results

* `FurtherProofs.InstantonKnot.IsSliceFlow.map`: an isometry of the smooth sections carries
  spectral flows along.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_hessianFlow_gaugeTransform`: the flow to a gauge
  transform.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module
open FarTopology.InstantonClosed (boundedFlow_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **An isometry of the smooth sections** carries spectral flows along. -/
theorem IsSliceFlow.map {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
    {D D' C C' : End ℝ (SmoothSection F)} {m : ℤ} (h : IsSliceFlow β D D' m)
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD' : D'.IsSymmetric) (hC : C.IsSymmetric)
    (hC' : C'.IsSymmetric) {K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume} (hK : IsExtension β K C)
    (hK' : IsExtension β K' C') (U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F)
    (hU : ∀ u, U (D u) = C (U u)) (hU' : ∀ u, U (D' u) = C' (U u)) : IsSliceFlow β C C' m := by
  obtain ⟨Z, Z', hZ, hZ', rfl⟩ := h
  have hF := hβ.compactResolvent_zero hβ' hβs
  let t := (SmoothSection.toLp F).toLinearMap
  let L : Lp V 2 T.volume ≃ₗᵢ[ℝ] Lp V 2 T.volume := U.toLinearEquiv.extendOfIsometry t t
    SmoothSection.denseRange_toLp SmoothSection.denseRange_toLp fun u =>
      ((SmoothSection.toLp F).norm_map _).trans
        ((U.norm_map u).trans ((SmoothSection.toLp F).norm_map u).symm)
  have hL (u : SmoothSection F) : L (SmoothSection.toLp F u) = SmoothSection.toLp F (U u) :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u
  exact ⟨K, K', hK, hK', (boundedFlow_eq_of_hasCore hF hF (hasCore_jet hF)
    (hasCore_comp (hasCore_jet hF) U.surjective) L
    (fun u => by rw [SmoothSection.jetValue_jet, hL, SmoothSection.jetValue_jet])
    (hZ'.mem_symmOps hF hD') (hK.mem_symmOps hF hC) (hK'.mem_symmOps hF hC')
    (fun u => by rw [hZ.perturbed_jet, hL, hU, hK.perturbed_jet])
    fun u => by rw [hZ'.perturbed_jet, hL, hU', hK'.perturbed_jet]).symm⟩

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The extended Hessian without a perturbation and with a shift. -/
private def shiftedHessian (hA : F.IsConnection A) (s : ℝ) :
    End ℝ (SmoothSection F.imaginaryPairs) :=
  F.hessian hA.1 + s • LinearMap.id

/-- The perturbed Hessian and the one with a shift and without a perturbation have the same flow to
a gauge transform. -/
private theorem SliceTerm.hessianFlow_eq (S : SliceTerm F) (hA : F.IsConnection A)
    (hB : F.IsConnection B) {g : F.gaugeGroup} (hg : F.gaugeTransform (g⁻¹).1 A = B) {s : ℝ} {m : ℤ}
    (h : IsSliceFlow pairSymbol (shiftedHessian hA s) (shiftedHessian hB s) m) :
    S.hessianFlow hA hB = m := by
  subst hg
  have hβ := F.isParallelSymbol_imaginaryPairs
  have hS {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
      (S.hessian hA).IsSymmetric := S.isSymmetric_hessian hA
  have hs {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
      (shiftedHessian hA s).IsSymmetric :=
    (QuaternionBundle.isSymmetric_hessian hA.1).add (LinearMap.IsSymmetric.id.smul (conj_trivial s))
  obtain ⟨K, K', hK, hK', rfl⟩ := id h
  have hL := (S.exists_isExtension_hessian hA).choose_spec
  have hL' := (S.exists_isExtension_hessian hB).choose_spec
  have h1 : IsSliceFlow pairSymbol (S.hessian hA) (shiftedHessian hA s) _ :=
    ⟨_, _, hL, hK, rfl⟩
  have h2 := h1.map hβ isDiracSymbol_pairSymbol inner_pairSymbol (hs hA) (hS hB) (hs hB) hL' hK'
    (F.conjugatePairs g)
    (fun u => (S.hessian_gaugeTransform hA (QuaternionBundle.inv_mem_gaugeGroup g.2) u).symm)
    fun u => by
      have h3 : F.hessian hB.1 (F.conjugatePairs g u) = F.conjugatePairs g (F.hessian hA.1 u) :=
        QuaternionBundle.hessian_gaugeTransform hA (QuaternionBundle.inv_mem_gaugeGroup g.2) u
      simp only [shiftedHessian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_add, map_smul, h3]
  have h3 := (h1.add hβ isDiracSymbol_pairSymbol inner_pairSymbol (hS hA) (hs hA) (hs hB) h).add hβ
    isDiracSymbol_pairSymbol inner_pairSymbol (hS hA) (hs hB) (hS hB)
    (h2.symm hβ isDiracSymbol_pairSymbol inner_pairSymbol (hS hB) (hs hB))
  have h4 : IsSliceFlow pairSymbol (S.hessian hA) (S.hessian hB) (S.hessianFlow hA hB) :=
    ⟨_, _, hL, hL', rfl⟩
  rw [h4.unique h3]
  abel

end Slice

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {φ : M → ℝ} {w : M → ℍ[ℝ]}

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The symbol commutes with conjugation. -/
private theorem imaginarySymbol_conjugate (k : Fin 4) (x : M) (a : ImaginaryForm 4) :
    imaginarySymbol k (conjugate w x a) = conjugate w x (imaginarySymbol k a) :=
  toForm.injective <| by
    rw [toForm_imaginarySymbol, toForm_conjugate, toForm_conjugate, toForm_imaginarySymbol,
      valueSymbol_quaternion]
    exact PropertyP.deformationSymbol_mapForm _ _ _

/-- Conjugation far out carries the operators with a weight to each other. -/
private theorem QuaternionBundle.IsConjugateFar.add_weightTerm
    {X Y : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : F.IsConjugateFar w (F.imaginaryForms.diracOperator imaginarySymbol X)
      (F.imaginaryForms.diracOperator imaginarySymbol Y)) (hφ : T.IsExponent φ) :
    F.IsConjugateFar w
      (F.imaginaryForms.diracOperator imaginarySymbol (X + T.weightTerm imaginarySymbol hφ))
      (F.imaginaryForms.diracOperator imaginarySymbol (Y + T.weightTerm imaginarySymbol hφ)) := by
  intro S hS
  obtain ⟨S', hS', h1⟩ := h S hS
  refine ⟨S' ∪ S, hS'.union hS, fun u u' K K' hu hK hK' huu' => ?_⟩
  have h0 (X : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
      (K : F.imaginaryForms.jets) :
      F.imaginaryForms.diracOperator imaginarySymbol (X + T.weightTerm imaginarySymbol hφ) K =
        F.imaginaryForms.diracOperator imaginarySymbol X K +
          T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K) := by
    rw [MetricBundle.diracOperator_eq_add, MetricBundle.diracOperator_eq_add (B := X), add_assoc]
    rfl
  rw [h0, h0]
  filter_upwards [h1 u u' K K' hu hK hK' huu',
    Lp.coeFn_add (F.imaginaryForms.diracOperator imaginarySymbol X K)
      (T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K)),
    Lp.coeFn_add (F.imaginaryForms.diracOperator imaginarySymbol Y K')
      (T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K')),
    T.coeFn_weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K),
    T.coeFn_weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue K'), hK.fst_ae_eq,
    hK'.fst_ae_eq] with x h2 h3 h4 h5 h6 h7 h8 hx
  obtain ⟨hx1, hx2⟩ := not_or.1 hx
  have h7' : F.imaginaryForms.jetValue K x = u x := h7
  have h8' : F.imaginaryForms.jetValue K' x = u' x := h8
  rw [h3, h4, Pi.add_apply, Pi.add_apply, h2 hx1, map_add, h5, h6, map_sum, h7', h8', huu' x hx2]
  simp only [imaginarySymbol_conjugate, map_smul]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {A B : M → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → F.End J} {R : ℝ} {C : ℝ≥0} {a b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [Fintype κ] in
/-- The linearised equation with a weight and without a perturbation. -/
private theorem IsEndSystem.exists_isEndOperator (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hR : 0 < R) (hA : F.IsConnection A) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (ha : ∀ k, (Φ k).bundle.IsConnection (a k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y))
    (hφ : T.IsExponent φ) {s : ℝ}
    (hφs : ∀ k (p : ℝ × (Φ k).toEnd.Slice), R < (Φ k).toEnd.sign * p.1 → ∀ i,
      frameDeriv T.frame i φ ((Φ k).toEnd.map p) = (Pi.single 0 s : Fin 4 → ℝ) i) :
    ∃ X : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      (0 : Perturbation F).sliceDeriv hA hAb hC 0 =
        F.imaginaryForms.diracOperator imaginarySymbol X ∧
      PropertyP.IsLayered τ (X + T.weightTerm imaginarySymbol hφ) ∧
      IsEndOperator τ (fun k => (Φ k).toEnd) (fun k => shiftedHessian (ha k) s) R imaginaryPair
        imaginaryPair (F.imaginaryForms.diracOperator imaginarySymbol
          (X + T.weightTerm imaginarySymbol hφ)) := by
  let Φ' (k : κ) : F.End J := { Φ k with term := 0 }
  have h' : IsEndSystem τ fun k => (Φ' k).toEnd := h
  have hP (k : κ) : (Φ' k).IsSliceTermAfter (0 : Perturbation F).toFun R :=
    fun A _ t y _ => PiLp.ext (Fin.cases rfl fun _ => rfl)
  obtain ⟨hm, e⟩ := (0 : Perturbation F).exists_sliceDeriv_eq hA hC hAb
  have h1 := h'.isEndOperator_sliceDeriv hR hP hA hC ha hAb hAa
  have h2 (k : κ) : (Φ' k).term.hessian (ha k) = (Φ k).bundle.hessian (ha k).1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  rw [e, funext h2] at h1
  exact ⟨_, e, ((PropertyP.isLayered_fieldMulL hm τ).add (h'.isLayered_valueDeriv hR hP hA hC)).add
    (MetricFrame.isLayered_weightTerm hφ imaginarySymbol τ),
    h1.add_weightTerm hR (fun p => by rw [imaginarySymbol_zero]) hφ hφs⟩

/-- **The flows between shifted Hessians at the ends**, if a gauge transformation carries one
connection to the other one far out. -/
private theorem IsEndSystem.exists_sum_eq [I.Boundaryless] (hE : finrank ℝ E = 4)
    (h : IsEndSystem τ fun k => (Φ k).toEnd) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hC : F.imaginaryForms.IsEmbedded C) (ha : ∀ k, (Φ k).bundle.IsConnection (a k))
    (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y))
    (hBb : ∀ k t y, R < (Φ k).toEnd.sign * t → B ((Φ k).toEnd.map (t, y)) = liftForm (b k y))
    {v : M → ℍ[ℝ]} (hv : F.IsSmooth v) {S : Set M} (hS : IsCompact S)
    (hvS : ∀ y ∉ S, ‖v y‖ = 1 ∧ F.gaugeTransform v A y = B y) {s c : ℝ} (hc : 0 < c)
    (hac : ∀ k, IsSliceOperator (shiftedHessian (ha k) s) (shiftedHessian (ha k) s) c)
    (hbc : ∀ k, IsSliceOperator (shiftedHessian (hb k) s) (shiftedHessian (hb k) s) c) {f : κ → ℤ}
    (hf : ∀ k, IsSliceFlow pairSymbol (shiftedHessian (ha k) s) (shiftedHessian (hb k) s) (f k)) :
    ∃ m : ℤ, ∑ k, (Φ k).toEnd.sign * (Φ k).bundle.chernSimonsDifference (a k) (b k) = m ∧
      ∑ k, (Φ k).toEnd.sign * f k = 8 * m := by
  have hφ := h.isExponent_signedTime.const_mul s
  obtain ⟨r, hr⟩ := h.hasSlope_const_mul_signedTime s
  have hR : 0 < max 1 (max R r) := lt_max_of_lt_left one_pos
  have hRr {t : ℝ} (ht : max 1 (max R r) < t) := max_lt_iff.1 (max_lt_iff.1 ht).2
  have hAb := h.exists_norm_le_of_isConnection hA ha hAa
  have hBb' := h.exists_norm_le_of_isConnection hB hb hBb
  obtain ⟨X, e, hX, hX'⟩ := h.exists_isEndOperator hR hA hAb hC ha
    (fun k t y ht => hAa k t y (hRr ht).1) hφ fun k p hp => hr k p (hRr hp).2
  obtain ⟨Y, e', hY, hY'⟩ := h.exists_isEndOperator hR hB hBb' hC hb
    (fun k t y ht => hBb k t y (hRr ht).1) hφ fun k p hp => hr k p (hRr hp).2
  have hlow {X : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
      (hX : PropertyP.IsLayered τ X) : F.imaginaryForms.IsLowerTerm
        (F.imaginaryForms.diracOperator imaginarySymbol X -
          F.imaginaryForms.diracOperator imaginarySymbol 0) := by
    have h1 : F.imaginaryForms.diracOperator imaginarySymbol X -
        F.imaginaryForms.diracOperator imaginarySymbol 0 = X ∘L F.imaginaryForms.jetValue :=
      ContinuousLinearMap.ext fun K => sub_eq_of_eq_add' (MetricBundle.diracOperator_eq_add K)
    rw [h1]
    exact F.imaginaryForms.isLowerTerm_comp_jetValue h.contMDiff h.isCompact_le hX
  have hβ := QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F)
  have hF (k : κ) := (Φ k).isSliceBundle_imaginaryForms
  have hF' (k : κ) := (Φ k).isSliceBundle_imaginaryValues
  obtain ⟨m, h1, h2⟩ := QuaternionBundle.exists_index_eq_add hE h.isExhaustion hA hB hAb hBb' hv hS
    hvS (hlow hX) (hlow hY)
    (hβ.isFredholm_of_isEndOperator isDiracSymbol_imaginarySymbol h hF hF' hX hX' hR hac hc).1
    (hβ.isFredholm_of_isEndOperator isDiracSymbol_imaginarySymbol h hF hF' hY hY' hR hbc hc).1
    (fun w L hw hL hwL hwA => by
      have h1 := IsEndSystem.isConjugateFar_sliceDeriv (Φ := fun k => { Φ k with term := 0 })
        (R := R) h (P := 0) (fun k A _ t y _ => PiLp.ext (Fin.cases rfl fun _ => rfl)) hA hB hAb
          hBb' hC hw hL hwL hwA
      rw [e, e'] at h1
      exact h1.add_weightTerm hφ)
    (h.hasBoundedEnergy hA ha hAa) (h.hasBoundedEnergy hB hb hBb)
    (h.integrable_chargeDensity hA ha hAa) (h.integrable_chargeDensity hB hb hBb)
  refine ⟨m, (h.charge_sub_charge_eq_sum hA hB ha hb hAa hBb).symm.trans h2, ?_⟩
  choose K K' hK hK' hKf using hf
  have h3 := hβ.index_sub_index_eq_sum_boundedFlow isDiracSymbol_imaginarySymbol h hF hF'
    (fun p => congrArg _ (imaginarySymbol_zero p))
    (fun k => (Φ k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol hX hY hX'
    hY' hR hac hbc hc hK hK'
  rw [h1, add_sub_cancel_left] at h3
  simp only [← hKf]
  refine h3.symm.trans ?_
  push_cast
  rfl

end Ends

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A gauge transformation of the slice at the late times of the cylinder. -/
private theorem QuaternionBundle.exists_gaugeTransform_cylinder (hu : u ∈ F.gaugeGroup)
    {B : ℝ × N → FormSpace} (h1 : ∀ t y, t < -2 → B (t, y) = liftForm (a y))
    (h2 : ∀ t y, 2 < t → B (t, y) = liftForm (F.gaugeTransform u a y)) :
    ∃ (v : ℝ × N → ℍ[ℝ]) (K : Set (ℝ × N)), F.cylinder.IsSmooth v ∧ IsCompact K ∧
      ∀ p ∉ K, ‖v p‖ = 1 ∧ F.cylinder.gaugeTransform v (pathForm fun _ => a) p = B p := by
  let v (p : ℝ × N) : ℍ[ℝ] := if p.1 < 0 then 1 else u p.2
  have key (p : ℝ × N) (hp : p ∉ Icc (-2 : ℝ) 2 ×ˢ (univ : Set N)) : ∃ g ∈ F.gaugeGroup,
      v =ᶠ[𝓝 p] (fun q => g q.2) ∧ B p = liftForm (F.gaugeTransform g a p.2) := by
    rcases lt_or_ge p.1 (-2) with h | h
    · refine ⟨1, one_mem _, ?_, ?_⟩
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show p.1 < 0 by linarith)] with q hq using if_pos hq
      · rw [gaugeTransform_one]
        exact h1 p.1 p.2 h
    · have h' : 2 < p.1 := not_le.1 fun h' => hp ⟨⟨h, h'⟩, mem_univ _⟩
      refine ⟨u, hu, ?_, h2 _ _ h'⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0 < p.1 by linarith)] with q hq using if_neg (not_lt.2 (le_of_lt hq))
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨w, K, hw, hK, hLK, hwv⟩ := exists_isSmooth_eq (F := F.cylinder) (v := v)
    hτ.isExhaustion (isCompact_Icc.prod isCompact_univ) fun p hp => by
      obtain ⟨g, hg, hgv, -⟩ := key p hp
      exact ((static_mem_gaugeGroup hg).1.isSmoothAt p).congr_of_eventuallyEq hgv
  refine ⟨w, K, hw, hK, fun p hp => ?_⟩
  obtain ⟨g, hg, hgv, hgB⟩ := key p fun h => hp (hLK h)
  have h3 : w =ᶠ[𝓝 p] fun q => g q.2 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp, hgv] with q hq hq'
      using (hwv q hq).trans hq'
  refine ⟨(congrArg norm h3.self_of_nhds).trans (hg.2 p.2), ?_⟩
  rw [gaugeTransform_congr h3, hgB]
  exact gaugeTransform_static hg (A := pathForm fun _ => a) (fun _ => rfl) p.1 p.2

variable [MeasurableSpace N] [BorelSpace N]

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The difference from a connection to itself. -/
private theorem chernSimonsDifference_self : F.chernSimonsDifference a a = 0 := by
  have h (y : N) : F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => a) (0, y) 0 =
      0 := by
    simp only [QuaternionBundle.transgression, sub_self]
    exact PropertyP.wedgeField_zero_left _ 0
  rw [QuaternionBundle.chernSimonsDifference]
  simp only [h, integral_zero, mul_zero]

/-- The shifted Hessian has a part of order zero. -/
private theorem exists_isExtension_shiftedHessian (ha : F.IsConnection a) (s : ℝ) :
    ∃ K, IsExtension pairSymbol K (shiftedHessian ha s) := by
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian ha
  have h1 : (0 : SliceTerm F).hessian ha = F.hessian ha.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  rw [h1] at hK
  refine hK.exists_of_norm_sub_le F.isParallelSymbol_imaginaryPairs (C := |s|) fun v => ?_
  rw [shiftedHessian, LinearMap.add_apply, add_sub_cancel_left]
  exact (norm_smul s v).le

omit [MeasurableSpace N] [BorelSpace N] in
/-- Both Hessians are bounded below with one small shift. -/
private theorem exists_isSliceOperator (ha : F.IsConnection a) (hb : F.IsConnection b) :
    ∃ s c : ℝ, 0 < c ∧ IsSliceOperator (shiftedHessian ha s) (shiftedHessian ha s) c ∧
      IsSliceOperator (shiftedHessian hb s) (shiftedHessian hb s) c := by
  obtain ⟨m, hm, hma⟩ := QuaternionBundle.exists_isSliceOperator_hessian ha.1
  obtain ⟨m', hm', hmb⟩ := QuaternionBundle.exists_isSliceOperator_hessian hb.1
  obtain ⟨s, hs, hsm⟩ := exists_between (lt_min hm hm')
  rw [← abs_of_pos hs] at hsm
  obtain ⟨c, hc, hac : IsSliceOperator (shiftedHessian ha s) (shiftedHessian ha s) c⟩ :=
    hma s hs.ne' (hsm.trans_le (min_le_left _ _))
  obtain ⟨c', hc', hbc : IsSliceOperator (shiftedHessian hb s) (shiftedHessian hb s) c'⟩ :=
    hmb s hs.ne' (hsm.trans_le (min_le_right _ _))
  exact ⟨s, min c c', lt_min hc hc', hac.mono (lt_min hc hc').le (min_le_left c c'),
    hbc.mono (lt_min hc hc').le (min_le_right c c')⟩

/-- The flow between the shifted Hessians. -/
private theorem SliceDatum.exists_eq (D : SliceDatum I) (hE : finrank ℝ E = 3)
    {a b : D.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : D.bundle.IsConnection a)
    (hb : D.bundle.IsConnection b) {B : ℝ × D.Slice → FormSpace}
    (hB : D.bundle.cylinder.IsConnection B) (hBa : ∀ t y, t < -2 → B (t, y) = liftForm (a y))
    (hBb : ∀ t y, 2 < t → B (t, y) = liftForm (b y)) {v : ℝ × D.Slice → ℍ[ℝ]}
    (hv : D.bundle.cylinder.IsSmooth v) {S : Set (ℝ × D.Slice)} (hS : IsCompact S)
    (hvS : ∀ p ∉ S, ‖v p‖ = 1 ∧ D.bundle.cylinder.gaugeTransform v (pathForm fun _ => a) p = B p)
    {s c : ℝ} (hc : 0 < c) (hac : IsSliceOperator (shiftedHessian ha s) (shiftedHessian ha s) c)
    (hbc : IsSliceOperator (shiftedHessian hb s) (shiftedHessian hb s) c) {n : ℤ}
    (h0 : IsSliceFlow pairSymbol (shiftedHessian ha s) (shiftedHessian ha s) 0)
    (hn : IsSliceFlow pairSymbol (shiftedHessian ha s) (shiftedHessian hb s) n) :
    ∃ k : ℤ, D.bundle.chernSimonsDifference a b = k ∧ n = 8 * k := by
  obtain ⟨C, hC⟩ := D.cylinder.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨k, h1, h2⟩ := IsEndSystem.exists_sum_eq (Φ := D.cylinder.toEnd) (R := 1)
    (a := Sum.rec (fun _ => a) fun _ => a) (b := Sum.rec (fun _ => a) fun _ => b)
    (f := Sum.rec (fun _ => 0) fun _ => n) (by rw [finrank_prod, finrank_self, hE])
    D.cylinder.isEndSystem ha.path.isConnection_pathForm hB (MetricBundle.isEmbedded _ hC)
    (Sum.rec (fun _ => ha) fun _ => ha) (Sum.rec (fun _ => ha) fun _ => hb)
    (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
    (Sum.rec (fun _ t y ht => hBa (t + -1) y (by linarith [show 1 < -1 * t from ht]))
      fun _ t y ht => hBb (t + 1) y (by linarith [show 1 < 1 * t from ht])) hv hS hvS hc
    (Sum.rec (fun _ => hac) fun _ => hac) (Sum.rec (fun _ => hac) fun _ => hbc)
    (Sum.rec (fun _ => h0) fun _ => hn)
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1 h2
  have h3 : -1 * D.bundle.chernSimonsDifference a a + 1 * D.bundle.chernSimonsDifference a b = k :=
    h1
  have h4 : -1 * ((0 : ℤ) : ℝ) + 1 * (n : ℝ) = 8 * k := h2
  rw [chernSimonsDifference_self, mul_zero, zero_add, one_mul] at h3
  rw [Int.cast_zero, mul_zero, zero_add, one_mul] at h4
  exact ⟨k, h3, by exact_mod_cast h4⟩

/-- **The spectral flow to a gauge transform** is eight times the difference of the values of the
Chern-Simons function, and this difference is an integer. -/
theorem SliceTerm.exists_hessianFlow_gaugeTransform (hE : finrank ℝ E = 3) (S : SliceTerm F)
    (ha : F.IsConnection a) (hu : u ∈ F.gaugeGroup) : ∃ k : ℤ,
      F.chernSimonsDifference a (F.gaugeTransform u a) = k ∧
        S.hessianFlow ha (ha.gaugeTransform hu) = 8 * k := by
  borelize N
  let D : SliceDatum I := { Slice := N, frame := T, bundle := F, term := 0 }
  have hb := ha.gaugeTransform hu
  obtain ⟨s, c, hc, hac, hbc⟩ := exists_isSliceOperator ha hb
  obtain ⟨K, hK⟩ := exists_isExtension_shiftedHessian ha s
  obtain ⟨K', hK'⟩ := exists_isExtension_shiftedHessian hb s
  have hF := F.isParallelSymbol_imaginaryPairs.compactResolvent_zero isDiracSymbol_pairSymbol
    inner_pairSymbol
  obtain ⟨B, hB, hBa, hBb⟩ := D.exists_isConnection_cylinder ha hb
  obtain ⟨v, L, hv, hL, hvL⟩ := QuaternionBundle.exists_gaugeTransform_cylinder hu hBa hBb
  have hn : IsSliceFlow pairSymbol (shiftedHessian ha s) (shiftedHessian hb s) _ :=
    ⟨K, K', hK, hK', rfl⟩
  obtain ⟨k, h1, h2⟩ := D.exists_eq hE ha hb hB hBa hBb hv hL hvL hc hac hbc
    ⟨K, K, hK, hK, boundedFlow_self hF (hK.mem_symmOps hF hac.inner_eq)⟩ hn
  exact ⟨k, h1, (S.hessianFlow_eq ha hb (g := (⟨u, hu⟩ : F.gaugeGroup)⁻¹) (by rw [inv_inv])
    hn).trans h2⟩

end Cylinder

end FurtherProofs.InstantonKnot
