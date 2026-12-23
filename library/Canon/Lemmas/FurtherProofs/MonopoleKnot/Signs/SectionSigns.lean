/-
Orientations over a cylinder which give the signs of the map `U` of monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.OfficialSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.DifferentialSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SectionConditions

/-!
# The signs of the map `U`

A section of the line bundle of a basepoint cuts trajectories out of the moduli spaces of dimension
two, and its derivative orients these spaces.  So the orientations of the linearised monopole
equations over the cylinder which give the signs of the differential give the signs of these
trajectories, too.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isSignOf_iff_sectionOperator`: the official signs of the
  trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine.hasOfficialCutSigns`: **the signs of the
  map `U`**.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Filter Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {χ : (D.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field D.Slice → ℂ}
  {p : D.Slice} {m : ℤ} {Λ Λ' : Completion (SmoothSection D.pairs) →L[ℝ] ℂ}

/-- Continuous maps which agree on smooth fields. -/
private theorem eq_of_forall_isJet {A B : D.spinc.pairs.jets →L[ℝ] ℂ}
    (h : ∀ (J : D.spinc.pairs.jets) (c : ℝ → D.Slice → ℝ) (κ : ℝ → MonopoleFloer.Field D.Slice),
      D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)) → A J = B J) (J : D.spinc.pairs.jets) :
    A J = B J := by
  refine MetricBundle.jets_induction (P := fun J => A J = B J)
    (isClosed_eq A.continuous B.continuous) (fun J u _ hJ => ?_) J
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective u
  exact h J c κ hJ

section Gauge

variable {x : MonopoleFloer.Field D.Slice}

/-- A gauge transform of a smooth field over the cylinder. -/
private theorem isJet_jetTurns_pathEquiv {K : D.spinc.pairs.jets} {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (c, κ)))
    (k : D.turns) : D.spinc.pairs.IsJet (D.jetTurns k K).1 (D.pathEquiv (c, fun t =>
      turnField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (κ t))) := by
  have h1 (p : ℝ × D.Slice) : turnPair (k.1 p.2) (D.pathEquiv (c, κ) p) =
      D.pathEquiv (c, fun t => turnField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (κ t)) p :=
    slicePair.injective ((turnTriple_slicePair _ _).symm.trans
      (toSection_turnField (fun y => (k.1 y : ℂ)) (c p.1, κ p.1) p.2).symm)
  exact (congrArg (D.spinc.pairs.IsJet _) (funext h1)).mp (isJet_jetTurns k K _ hK)

/-- The derivative at a gauge transform, for smooth fields. -/
private theorem apply_atTime_jetTurns_of_isJet (hf : D.IsEquivariantFunction χ f)
    (hx : IsSmoothField x) (k : D.turns) (hΛ : D.IsDerivAt f x Λ)
    (hΛ' : D.IsDerivAt f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x) Λ')
    (t : ℝ) {J : D.spinc.pairs.jets} {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) :
    Λ' (D.atTime t (D.jetTurns k J)) = χ (fun y => (k.1 y : ℂ)) * Λ (D.atTime t J) := by
  have hκ := isSmoothField_slice (isSmooth_path.1 hJ.isSmooth).2 t
  rw [hΛ'.apply_atTime (isJet_jetTurns_pathEquiv hJ k), hΛ.apply_atTime hJ]
  have h1 (s : ℝ) : f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x +
      s • turnField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (κ t)) =
        χ (fun y => (k.1 y : ℂ)) * f (x + s • κ t) := by
    rw [← gaugeField_add_smul, hf.apply_gaugeField (isSmoothField_add_smul hx hκ s)
      (coe_mem_gaugeGroup k)]
  simp only [h1]
  exact deriv_const_mul _ (hf.differentiable hx hκ 0)

/-- The derivative at a gauge transform. -/
private theorem apply_atTime_jetTurns (hf : D.IsEquivariantFunction χ f) (hx : IsSmoothField x)
    (k : D.turns) (hΛ : D.IsDerivAt f x Λ)
    (hΛ' : D.IsDerivAt f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x) Λ')
    (t : ℝ) (J : D.spinc.pairs.jets) :
    Λ' (D.atTime t (D.jetTurns k J)) = χ (fun y => (k.1 y : ℂ)) * Λ (D.atTime t J) :=
  eq_of_forall_isJet (A := Λ' ∘L D.atTime t ∘L (D.jetTurns k).toContinuousLinearMap)
    (B := χ (fun y => (k.1 y : ℂ)) • (Λ ∘L D.atTime t))
      (fun _ _ _ hJ => apply_atTime_jetTurns_of_isJet hf hx k hΛ hΛ' t hJ) J

/-- The orientation by the derivative at a gauge transform. -/
private theorem det_jetTurns (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hx : IsSmoothField x) (k : D.turns) (hΛ : D.IsDerivAt f x Λ)
    (hΛ' : D.IsDerivAt f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) x) Λ')
    (J : Fin 2 → D.spinc.pairs.jets) :
    (Matrix.of fun i j => realParts Λ' (D.atTime 0 (D.jetTurns k (J j))) i).det =
      (Matrix.of fun i j => realParts Λ (D.atTime 0 (J j)) i).det := by
  have h1 : ‖χ fun y => (k.1 y : ℂ)‖ ^ 2 = 1 := by
    rw [hτ.norm_character (coe_mem_gaugeGroup k), one_pow]
  exact (det_realParts_eq_mul fun j => apply_atTime_jetTurns hf hx k hΛ hΛ' 0 (J j)).trans
    ((congrArg (· * _) h1).trans (one_mul _))

end Gauge

/-- Solutions on which the conditions are positive. -/
private theorem exists_det_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (hS : S.IsInvertible) :
    ∃ J : Fin k → E, (∀ j, corner S (J j) = 0) ∧
      0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det := by
  obtain ⟨e, rfl⟩ := hS
  have h0 (j) : ((e.symm (0, Pi.single j 1)).1, (0 : Fin 0 → ℝ)) = e.symm (0, Pi.single j 1) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have h1 (j) : e ((e.symm (0, Pi.single j 1)).1, 0) = (0, Pi.single j 1) :=
    (congrArg e (h0 j)).trans (e.apply_symm_apply _)
  refine ⟨fun j => (e.symm (0, Pi.single j 1)).1, fun j => congrArg Prod.fst (h1 j), ?_⟩
  have h2 : (Matrix.of fun i j => (e ((e.symm (0, Pi.single j 1)).1, 0)).2 i) = 1 := by
    ext i j
    exact (congrFun (congrArg Prod.snd (h1 j)) i).trans
      ((Pi.single_apply j (1 : ℝ) i).trans Matrix.one_apply.symm)
  exact (congrArg Matrix.det h2).trans Matrix.det_one |>.symm ▸ one_pos

section Official

variable {d : D.OrientationData} {σ : D.LineSigns} {x y : D.Monopole}
  {z : ℝ → MonopoleFloer.Field D.Slice} (hσ : D.IsOfficialLine d σ) (hD : D.IsRegular)
  (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
  (hΛ : D.IsDerivAt f (z 0) Λ)

include hσ hD hτ hf hz hΛ in
/-- Gauge transforms of trajectories are oriented in the same way. -/
private theorem sign_sectionOperator_gaugeField (k : D.turns)
    (hΛ' : D.IsDerivAt f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (z 0)) Λ')
    (hi : (sectionOperator z Λ).IsInvertible) (hi' : (sectionOperator (fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (z t)) Λ').IsInvertible) :
    σ (.inl (k • y)) (.inl (k • x)) (sectionOperator (fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (z t)) Λ') =
        σ (.inl y) (.inl x) (sectionOperator z Λ) :=
  (exists_det_pos hi).elim fun J hJ => sign_gaugeField hσ.isNormalLine hD.hasRegularLines hz k rfl
    hi rfl hi' (J := J) hJ.1 hJ.2 (hJ.2.trans_eq
      (det_jetTurns hτ hf (isSmoothField_slice hz.smooth 0) k hΛ hΛ' J).symm)

variable (h : D.IsCutFunction f g m) (hm : 2 ≤ m) (h2 : D.flow x.1 y.1 = 2) (h0 : f (z 0) = 0)

include hD hf hz hΛ h hm h2 h0

private theorem isInvertible_of_isCutFunction : (sectionOperator z Λ).IsInvertible :=
  isInvertible_sectionOperator hD h hf x.2 y.2 hz hm h2 h0 hΛ

include hτ

/-- The derivative of a section orients trajectories of dimension two. -/
private theorem exists_realParts {σ₀ : ℤ}
    (hσ₀ : σ (.inl y) (.inl x) (sectionOperator z Λ) = σ₀) :
    ∃ (k : ℕ) (t₀ : ℝ) (Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ)
      (S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)),
      SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
        (fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs))) ∧
      (∃ b, D.IsGivenAt z t₀ Λ S b) ∧ (∀ b, D.IsGivenAt z t₀ Λ S b ↔
        IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
          (fun c => τ c.blowDown * f c.blowDown) (fun t => blowUp D.frame (z t)) b ∧
            b.m = 0) ∧ σ (.inl y) (.inl x) S = σ₀ := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  have h3 := separatesVariations_realParts hD h hf x.2 y.2 hz hm h2 h0 hΛ
  exact ⟨2, 0, realParts Λ, sectionOperator z Λ, h3, exists_isGivenAt (hN x) (hN y) hz h3 rfl
    (fun _ => rfl) (isInvertible_of_isCutFunction hD hf hz hΛ h hm h2 h0),
      fun b => isGivenAt_realParts_iff hD h hf x.2 y.2 hz hm h2 h0 hΛ hτ, hσ₀⟩

include hσ

/-- **The official sign** of a trajectory of dimension two which a section cuts out is that of the
linearised equations with the derivative of the section. -/
theorem isSignOf_iff_sectionOperator (σ' : ℤ) :
    d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) γ β ∧ β.m = 0) x.toClass y.toClass
          (gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field fun t => blowUp D.frame (z t)) σ' ↔
      σ' = σ (.inl y) (.inl x) (sectionOperator z Λ) := by
  refine hσ.isSignOf_iff hz subset_rfl (fun γ hγ => ?_) σ'
  have hγ := exists_of_mem_gaugeOrbit hγ
  obtain ⟨k, rfl⟩ := hγ
  have hk := coe_mem_gaugeGroup k
  have hw : IsFlowLine D.isLocalFrameOn D.field D.perturbation (k • x).1 (k • y).1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (z t) :=
    hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame x.2.smooth y.2.smooth hk
  have h2' : D.flow (k • x).1 (k • y).1 = 2 :=
    (flow_gaugeField_gaugeField hk x.2.smooth y.2.smooth).trans h2
  have h0' : f (gaugeField D.isLocalFrameOn D.field (fun y => (k.1 y : ℂ)) (z 0)) = 0 := by
    rw [hf.apply_gaugeField (isSmoothField_slice hz.smooth 0) hk, h0, mul_zero]
  have hΛ' := hf.exists_isDerivAt (isSmoothField_slice hw.smooth 0)
  obtain ⟨Λ', hΛ'⟩ := hΛ'
  exact ⟨k, _, rfl, hw, exists_realParts hD hτ hf hw hΛ' h hm h2' h0'
    (sign_sectionOperator_gaugeField hσ hD hτ hf hz hΛ k hΛ'
      (isInvertible_of_isCutFunction hD hf hz hΛ h hm h2 h0)
      (isInvertible_of_isCutFunction hD hf hw hΛ' h hm h2' h0'))⟩

end Official

section Linearization

variable {z : ℝ → MonopoleFloer.Field D.Slice}
  {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℂ}

/-- The condition of the linearised problem at a zero. -/
private theorem snd_linearization_apply
    (hL : ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
      conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L)
    (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g)
    (hz : IsSmoothField (z 0)) (h0 : f (z 0) = 0) (hΛ : D.IsDerivAt f (z 0) Λ)
    (J : D.spinc.pairs.jets) : (L ((), J)).2 = conj (g (z 0)) * Λ (D.atTime 0 J) :=
  eq_of_forall_isJet (A := .snd ℝ _ ℂ ∘L L ∘L .inr ℝ Unit D.spinc.pairs.jets)
    (B := conj (g (z 0)) • (Λ ∘L D.atTime 0)) (fun _ _ _ hJ => (linearization_apply_snd hL hf hg hz
      h0 (isSmoothField_slice (isSmooth_path.1 hJ.isSmooth).2 0) hJ).trans
        ((congrArg (· * _) (hΛ.apply_atTime hJ 0).symm).trans (mul_comm _ _))) J

private theorem det_basisOneI (v : Fin 2 → ℂ) :
    Complex.basisOneI.det v = (conj (v 0) * v 1).im := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  simp
  ring

/-- The conditions of the linearised problem have the orientation of the derivative. -/
private theorem sign_det_basisOneI
    (hL : ∀ J, (L ((), J)).2 = conj (g (z 0)) * Λ (D.atTime 0 J)) (hg : g (z 0) ≠ 0)
    {J : Fin 2 → D.spinc.pairs.jets}
    (hJ : 0 < (Matrix.of fun i j => realParts Λ (D.atTime 0 (J j)) i).det) :
    SignType.sign (Complex.basisOneI.det fun j => (L ((), J j)).2) = 1 := by
  rw [det_realParts Λ fun j => D.atTime 0 (J j)] at hJ
  rw [det_basisOneI, hL, hL, im_conj_mul_mul]
  exact sign_pos (mul_pos (pow_pos (norm_pos_iff.2 ((map_ne_zero _).2 hg)) 2) hJ)

end Linearization

private theorem mul_mul_sq_mul {s : SignType} (hs : s = 1) {u : ℤ} (hu : u * u = 1) (a b : ℤ) :
    a * s * ((-u) ^ 2 * b) = a * b := by
  rw [hs, neg_sq, pow_two, hu, SignType.coe_one, mul_one, one_mul]

/-- **The signs are those of the map `U`.** -/
theorem IsOfficialLine.hasOfficialCutSigns {d : D.OrientationData} {σ : D.LineSigns}
    (hσ : D.IsOfficialLine d σ) (hD : D.IsRegular) {o : D.Signs}
    (ho : o.AreGivenBy (D.officialSigns d σ)) (hτ : D.IsBasepointFactor p χ τ)
    (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g)
    (h : D.IsCutFunction f g m) (hm : 2 ≤ m) :
    D.HasOfficialCutSigns d o τ f g (frameSign Complex.basisOneI) := by
  rintro x y z s t hz hs ht h2 h0
  have hx := hs.isGenerator
  have hy := ht.isGenerator
  obtain rfl := (Monopole.isRepresentedBy ⟨x, hx⟩).eq hs
  obtain rfl := (Monopole.isRepresentedBy ⟨y, hy⟩).eq ht
  obtain ⟨Λ, hΛ⟩ := hf.exists_isDerivAt (isSmoothField_slice hz.smooth 0)
  refine ⟨_, isSignOf_iff_sectionOperator (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hσ hD hτ hf hz hΛ h hm
    h2 h0, fun L hL hLi => ?_⟩
  have hi := isInvertible_sectionOperator hD h hf hx hy hz hm h2 h0 hΛ
  refine (exists_det_pos hi).elim fun J hJ => ?_
  have h1 := sign_det_basisOneI
    (snd_linearization_apply hL hf hg (isSmoothField_slice hz.smooth 0) h0 hΛ)
    (h.ne_zero ⟨x, y, z, hx, hy, hz, h2.trans_le hm, rfl⟩ h0) hJ.2
  refine (sgn_eq_of_areGivenBy (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) ho hD hz Complex.basisOneI hL hLi
    (S := sectionOperator z Λ) rfl hi hJ.1 hJ.2).trans ?_
  exact mul_mul_sq_mul h1 (frameSign_mul_self _) _ _

end FurtherProofs.MonopoleKnot.SliceDatum
