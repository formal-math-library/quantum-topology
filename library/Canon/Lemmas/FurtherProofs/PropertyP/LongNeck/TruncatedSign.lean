/-
The conditions of solutions which are cut off on an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularToward
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateSign
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.CutBorder

/-!
# The conditions of solutions cut off on an end

A regular solution with insertions, replaced by its limit far out, is an approximate solution with
linear conditions which do not depend on the time from which on it is replaced.  For the linearised
problem at the solution itself they have the same sign as the derivative of its conditions.

## Main results

* `FurtherProofs.PropertyP.HasEndLimit.eventually_mem`: the linearised equation.
* `FurtherProofs.PropertyP.IsApproximateInsertion.insertionSign_mul_eq`: the signs of two
  approximate solutions.
* `FurtherProofs.PropertyP.IsRegularToward.relSign_border_eq_one`: the conditions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {s : M → ℝ} {x a : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The linearised equation at a solution which is cut off** far out tends to that at the
solution. -/
theorem HasEndLimit.eventually_mem (h : HasEndLimit he P s a x) (ht : IsTwist e q)
    (hs : IsNeckTimeFunction G e s) (hP : P.IsLocalOver fun y => max 0 (s y))
    (ha : IsConnection I q a) (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0)
    (hm : MemLp (deformationPotential he a) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hD : IsLinearization he P a D)
    {U : Set (TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))} (hU : U ∈ 𝓝 D) :
    ∀ᶠ r in atTop, ∀ D', MemLp (deformationPotential he (truncate s r x a)) ∞ (frameVolume e) →
      IsLinearization he P (truncate s r x a) D' → D' ∈ U := by
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ linearBound P K₀ * (δ : ℝ) < η := by
    have h1 : (0 : ℝ) < linearBound P K₀ + 1 := by positivity
    refine ⟨⟨η / (linearBound P K₀ + 1), by positivity⟩, div_pos hη h1, ?_⟩
    show (linearBound P K₀ : ℝ) * (η / (linearBound P K₀ + 1)) < η
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  filter_upwards [h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hδ)]
    with r hr D' hm' hD'
  have hb := isConnection_truncate (s := s) hs h.isConnection ha r
  refine hηU (mem_ball_iff_norm.2 ?_)
  rw [hD'.eq hd (isLinearization_sliceDeriv ht hb hm' hK₀ hd),
    hD.eq hd (isLinearization_sliceDeriv ht ha hm hK₀ hd)]
  exact (norm_sliceDeriv_sub_le_of_near ht ha hb hm hm' hK₀ hd hr.2.1).trans_lt hδη

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ} {p : ι → M} {K c ε δ : ℝ≥0}
  {ψ : (ι → ℍ[ℝ]) → ι → M}
  {l l₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ] in
/-- The linearised problem at an approximate solution is an isomorphism. -/
theorem IsApproximateInsertion.isInvertible_border {A : Fin 4 → M → ℍ[ℝ]}
    (h : IsApproximateInsertion he P C A ψ l K c ε δ)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hD : IsLinearization he P A D) :
    (border D l (C.derivPoints q A (ψ 0))).IsInvertible ∧
      ∀ z, ‖z‖ ≤ (c + 1) * ‖border D l (C.derivPoints q A (ψ 0)) z‖ := by
  obtain ⟨D', T, hD', hT, hTc, -⟩ := h.exists_equiv
  obtain rfl := hD'.eq hd hD
  refine ⟨⟨T, hT.symm⟩, fun z => ?_⟩
  have h1 := hTc (T z)
  rw [T.symm_apply_apply] at h1
  rw [hT]
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **The product of the signs** of two approximate solutions is their relative sign. -/
theorem IsApproximateInsertion.insertionSign_mul_eq {A A' : Fin 4 → M → ℍ[ℝ]}
    {ψ' : (ι → ℍ[ℝ]) → ι → M} {D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (h : IsApproximateInsertion he P C A ψ l K c ε δ)
    (h' : IsApproximateInsertion he P C A' ψ' l₁ K c ε δ) (hC : C.IsAdmissible P) (ht : IsTwist e q)
    {z : M → ℍ[ℝ]} (hz : IsComplexField he G z) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hD : IsLinearization he P A D)
    (hD' : IsLinearization he P A' D') (hDc : IsAlmostComplex (leftJets ht hz) (leftLp q hz) D)
    (hDD : D' - D ∈ approximable _ _) :
    insertionSign P C A (ψ 0) ht hz * insertionSign P C A' (ψ' 0) ht hz =
      relSign (border D l (C.derivPoints q A (ψ 0)))
        (border D' l₁ (C.derivPoints q A' (ψ' 0))) := by
  have := FiniteDimensional.complexToReal Φ
  have h1 := (h.isInvertible_border hd hD).1
  have h2 := hDc.border (pointLeft ι) (valueLeft ι Φ) l (C.derivPoints q A (ψ 0))
  have hJ := prodMap_comp_self (leftJets_comp_self ht hz) (pointLeft_comp_self ι)
  have hJ' := prodMap_comp_self (leftLp_comp_self q hz) (valueLeft_comp_self ι Φ)
  have h3 := complexSign_mul_relSign hJ hJ' h1 (h'.isInvertible_border hd hD').1 h2
    (border_sub_mem_approximable hDD _ _ _ _)
  rw [h.insertionSign_eq hC ht hz hK₀ hd hD hDc,
    h'.insertionSign_eq hC ht hz hK₀ hd hD' (hDc.of_sub_mem hDD), ← h3]
  rcases complexSign_eq_one_or hJ hJ' h1 h2 with h4 | h4 <;> simp [h4]

/-- **The conditions of a solution which is cut off** have the same sign as the derivative of the
conditions at the solution. -/
theorem IsRegularToward.relSign_border_eq_one (h : IsRegularToward he P C s x a p)
    (ht : IsTwist e q) (hs : IsNeckTimeFunction G e s) (hP : P.IsLocalOver fun y => max 0 (s y))
    (hm : MemLp (deformationPotential he a) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hC : C.IsAdmissible P)
    (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
    {r₀ : ℝ} (hr₀ : ∀ i, C.region i ⊆ {y | s y ≤ r₀}) (hδ : 0 < δ) (hψ : ψ 0 = p)
    (hA : ∀ᶠ r in atTop, IsApproximateInsertion he P C (truncate s r x a) ψ l₁ K c ε δ)
    (hl : IsInsertionLinearization P C a p D l) :
    (border D l₁ (C.derivPoints q a p)).IsInvertible ∧
      (border D l (C.derivPoints q a p)).IsInvertible ∧
      relSign (border D l₁ (C.derivPoints q a p)) (border D l (C.derivPoints q a p)) = 1 := by
  have := FiniteDimensional.complexToReal Φ
  have ha := h.isSolution.isConnection
  have hD := hl.isLinearization
  have hp : ∀ i, p i ∈ C.region i := fun i => hC.domain_subset i (h.mem_domain i)
  have hA' : ∀ {η : ℝ}, 0 < η → ∃ A D', (∀ y ∈ ⋃ i, C.region i, ∀ i, A i y = a i y) ∧
      IsApproximateInsertion he P C A ψ l₁ K c ε δ ∧ IsLinearization he P A D' ∧ ‖D' - D‖ ≤ η :=
    fun {η} hη => by
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((h.hasEndLimit.eventually_mem ht hs hP ha
      h.isSolution.selfDualCurvature_add hm hK₀ hd hD (Metric.closedBall_mem_nhds D hη)).and hA).and
        (eventually_ge_atTop r₀)).exists
    have h4 := h2.isSliceBound.memLp_deformationPotential h2.isConnection
    have h5 := isLinearization_sliceDeriv (P := P) ht h2.isConnection h4 hK₀ hd
    refine ⟨_, _, fun y hy i => truncate_eq_left x a ?_ i, h2, h5,
      mem_closedBall_iff_norm.1 (h1 _ h4 h5)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact (hr₀ i hi).trans h3
  have hinv : (border D l₁ (C.derivPoints q a p)).IsInvertible := by
    obtain ⟨A, D', h1, h2, h3, h4⟩ := hA' (η := (2 * (c + 1) : ℝ)⁻¹) (by positivity)
    obtain ⟨D₀, T, hD₀, hT, hTc, -⟩ := h2.exists_equiv
    obtain rfl := hD₀.eq hd h3
    rw [hψ, hC.derivPoints_congr hrun h2.isConnection h1 hp] at hT
    obtain ⟨T', hT', -⟩ := exists_equiv_border_of_near (c := c + 1) hT (by positivity)
      (fun w => (hTc w).trans (by gcongr; linarith)) ((norm_sub_rev _ _).trans_le h4) (by
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity)])
    exact ⟨T', hT'.symm⟩
  have hnear : ∀ J ξ, D J = 0 → ‖l J + C.derivPoints q a p ξ - (l₁ J + C.derivPoints q a p ξ)‖ ≤
      1 / 2 * ‖l₁ J + C.derivPoints q a p ξ‖ := fun J ξ hJ => by
    obtain ⟨u, hu⟩ := exists_isKernelValue_of_isLinearization ht ha hm hK₀ hd hD
      (isOpen_iUnion hC.isOpen_region) (disjoint_iUnion_left.2 hC.disjoint_support) hJ
    rw [hl.eq_derivForm hJ fun i => hu.hasValueOn (hC.isOpen_region i) (subset_iUnion C.region i)]
    refine le_of_forall_pos_le_add fun t ht0 => ?_
    obtain ⟨A, D', h1, h2, h3, h4⟩ := hA' (η := δ * t / ((c + 1) * (‖J‖ + 1))) (by positivity)
    have h5 : IsKernelValue he A (⋃ i, C.region i) J u :=
      ⟨hu.contMDiffOn, hu.ae_eq, fun y hy => by
        have h5 := hu.eq y hy
        rw [deformationPotential_eq] at h5 ⊢
        simpa only [h1 y hy] using h5⟩
    have h6 : C.derivForm q A (components u) p = C.derivForm q a (components u) p :=
      funext fun i => Insertions.IsImage.derivForm_eq (i := id) (f := id)
        ⟨fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
          fun _ => (image_id _).symm, fun _ => (image_id _).symm⟩ hC.isTransportWeight hrun
        (fun y hy => h1 y (mem_iUnion_of_mem i hy)) (fun _ _ _ => rfl) (hp i) rfl
    have h7 : c * ‖D' J‖ ≤ δ * t := by
      have h8 : D' J = (D' - D) J := by rw [sub_apply, hJ, sub_zero]
      rw [h8]
      calc c * ‖(D' - D) J‖ ≤ (c + 1) * (δ * t / ((c + 1) * (‖J‖ + 1)) * (‖J‖ + 1)) := by
            gcongr
            · linarith
            · exact ((D' - D).le_of_opNorm_le h4 J).trans (by gcongr; linarith)
        _ = δ * t := by field_simp
    have h7 := h2.norm_deriv_sub_le hd h3 h5 (ξ := ξ)
      (r := ‖l₁ J + C.derivPoints q a p ξ‖ + t) (by positivity) (h7.trans (by
        gcongr
        linarith [norm_nonneg (l₁ J + C.derivPoints q a p ξ)])) (by
        rw [hψ, hC.derivPoints_congr hrun h2.isConnection h1 hp]
        linarith)
    rw [hψ, hC.derivPoints_congr hrun h2.isConnection h1 hp, h6] at h7
    linarith [norm_nonneg (l₁ J + C.derivPoints q a p ξ)]
  exact ⟨hinv, isInvertible_border_of_near hinv hnear, relSign_border_eq_one_of_near hinv hnear⟩

end FurtherProofs.PropertyP
