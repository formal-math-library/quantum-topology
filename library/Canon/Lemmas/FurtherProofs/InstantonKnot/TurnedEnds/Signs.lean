/-
Coherent orientations for two bundles over the same four-manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MatchedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.TurnedEnds.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Orientations

/-!
# Coherent orientations for two bundles over the same four-manifold

Let an isomorphism of two bundles be on each end a gauge transformation of the slice.  Then families
of equations which correspond have coherent orientations which correspond, too: where the ends are
cut, the connections over the cylinders are moved by the gauge transformations, and these keep the
signs.  So both families have the same numbers of solutions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.isMatching`: the linearised equations
  correspond, also where the ends are cut.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTurn.exists_isCoherent`: **coherent orientations
  which count the same solutions**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {E₀ : Type*} [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J}
  {ε : κ → ℝ} {W' : F'.Ends S ε} {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} {R : ℝ}

/-- Gauge transforms correspond. -/
theorem IsTurn.carry_gaugeTransform (h : F'.IsTurn F U b) {u v : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (huv : ∀ x, v x = (U x).symm (u x)) (A : M → FormSpace) :
    h.carry (F.gaugeTransform u A) = F'.gaugeTransform v (h.carry A) := by
  obtain rfl : v = fun x => (U x).symm (u x) := funext huv
  exact funext fun x => (h.isBundleMap.gaugeTransform_eq (x := x) trivial (hu.1.isDiffAt _)
    (ne_zero_of_mem_gaugeGroup hu _)).symm

/-- On the ends one-forms are carried by the gauge transformation. -/
private theorem variation_map (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) (k : κ)
    {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) :
    (h.variation ((W'.endAt k).map p) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) =
      conjugate (fun y => (u k y)⁻¹) p.2 := by
  refine ContinuousLinearMap.ext fun a => toForm.injective ((h.toForm_variation _ a).trans
    (Eq.trans (PiLp.ext fun i => ?_) (toForm_conjugate _ _ a).symm))
  rw [formMap_one_apply, hW.map_eq k (hW.nonneg.trans_lt hp), hW.symm_apply k _ hp,
    PropertyP.twistForm_apply, inv_inv]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- **The bounded gauge transformations correspond.** -/
theorem IsTurn.exists_boundedGaugeGroup (h : F'.IsTurn F U b) (g : F.boundedGaugeGroup) :
    ∃ g' : F'.boundedGaugeGroup, ∀ x, g'.1.1 x = (U x).symm (g.1.1 x) := by
  let v (x : M) : ℍ[ℝ] := (U x).symm (g.1.1 x)
  have hv : v ∈ F'.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun x =>
    h.isBundleMap.isSmoothAt_comp (x := x) trivial (g.1.2.1.isSmoothAt _),
      fun x => by simp [v, g.1.2.2]⟩
  have h2 : F'.theory.IsField (0 : M → FormSpace) := ⟨isConnection_zero, 0, fun _ => norm_zero.le⟩
  have h3 : h.carry (F.gaugeTransform g.1.1 (h.carry.symm 0)) = F'.gaugeTransform v 0 := by
    rw [h.carry_gaugeTransform g.1.2 (v := v) fun _ => rfl, h.carry.apply_symm_apply]
  rw [← h.carry.apply_symm_apply (0 : M → FormSpace)] at h2
  obtain ⟨C, hC⟩ := (h3 ▸ h.isField_carry.2 (isField_gaugeTransform g (h.isField_carry.1 h2))).2
  refine ⟨⟨⟨v, hv⟩, C.toNNReal, fun y i => ?_⟩, fun _ => rfl⟩
  have h4 := (PiLp.norm_apply_le _ i).trans (hC y)
  rw [gaugeTransform_apply] at h4
  simpa [hv.2] using h4.trans (Real.le_coe_toNNReal C)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ} {h : F'.IsTurn F U b}

/-- The linearised equations correspond. -/
private theorem fieldOperator_carry
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) (z : Λ × (M → FormSpace))
    (J : F.imaginaryForms.jets) : (P'.problem fun _ _ => ()).fieldOperator (z.1, h.carry z.2)
      (hP.transfer.jets J) =
        hP.transfer.values z.1 ((P.problem fun _ _ => ()).fieldOperator z J) := by
  obtain ⟨l, A⟩ := z
  by_cases hA : F.theory.IsField A
  · exact hP.transfer.fieldOperator_pairs (fun _ _ => rfl) hA J
  · have hA' : ¬F'.theory.IsField (h.carry A) := fun hA' => hA (h.isField_carry.1 hA')
    have h1 : (P'.problem fun _ _ => ()).fieldOperator (l, h.carry A) = 0 := if_neg hA'
    have h2 : (P.problem fun _ _ => ()).fieldOperator (l, A) = 0 := if_neg hA
    rw [h1, h2]
    exact (map_zero (hP.transfer.values l)).symm

private theorem jetValue_conjugateJets (g : F.boundedGaugeGroup) (J : F.imaginaryForms.jets) :
    F.imaginaryForms.jetValue (conjugateJets g J) =ᵐ[T.volume]
      fun x => conjugate g.1.1 x (F.imaginaryForms.jetValue J x) := by
  have h1 : F.imaginaryForms.jetValue (conjugateJets g J) =
      conjugateLp g.1 (F.imaginaryForms.jetValue J) := by
    refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
      (conjugateJets g J) = conjugateLp g.1 (F.imaginaryForms.jetValue J)) (isClosed_eq
        (F.imaginaryForms.jetValue.continuous.comp (conjugateJets g).continuous)
        ((conjugateLp g.1).continuous.comp F.imaginaryForms.jetValue.continuous))
          (fun J w _ hJ => Lp.ext ?_) J
    filter_upwards [(isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
      coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h2 h3 h4
    exact h2.trans ((congrArg _ h3.symm).trans h4.symm)
  exact h1 ▸ coeFn_conjugateLp g.1 _

variable [SigmaCompactSpace M] [J.Boundaryless]

/-- **The families correspond**, also their linearised equations. -/
theorem IsTurn.isMatching (hW : W'.IsTurned W U u R)
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) (l : Λ) :
    Ends.IsMatching W W' P P' h.carry hP.transfer.jets (hP.transfer.values l)
      (fun k => SliceDatum.transform (hW.mem_gaugeGroup k))
      (fun k => conjugateJets (SliceDatum.staticInv (hW.mem_gaugeGroup k)))
      fun k => (conjugateLp (SliceDatum.staticInv
        (hW.mem_gaugeGroup k)).1).toContinuousLinearEquiv where
  exists_sectionDist_le := ⟨1, fun A B => by rw [h.sectionDist_carry, ENNReal.coe_one, one_mul]⟩
  isField := h.isField_carry.2
  mem_withLimits := (h.carry_mem_withLimits hW).2
  mem_near := h.carry_mem_near hW
  mk_apply k := SliceDatum.mk_transform (hW.mem_gaugeGroup k)
  fieldOperator_apply := fieldOperator_carry hP
  exists_boundedGaugeGroup g := by
    obtain ⟨g', hg⟩ := h.exists_boundedGaugeGroup g
    exact ⟨g', h.carry_gaugeTransform (inv_mem_gaugeGroup g.1.2)
      (v := fun x => (g'.1.1 x)⁻¹) (fun x => by rw [hg, map_inv_of_map_mul (h.symm_mul x)]),
        hP.transfer.conjugateJets_jets h.symm_mul hg h.toForm_variation,
          hP.transfer.conjugateLp_values h.symm_mul hg fun _ _ => rfl⟩
  eventually_isCarried k := by
    have h1 : IsCarriedAlong hP.transfer.jets (hP.transfer.values l) id
        (fun x => (h.variation x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4))
          fun x => (h.variation x : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) :=
      ⟨tendsto_id, h.exists_jetEquiv.choose_spec.2, h.exists_lpEquiv.choose_spec⟩
    exact W.isEndSystem.eventually_isCarried_along (k := k) W'.isEndSystem (k₁ := k) _ _ _ _ rfl
      injective_id (show Surjective (id : (S k).Slice → (S k).Slice) from surjective_id)
      (fun p hp => hW.map_eq k (hW.nonneg.trans_lt hp)) h1
      (A₀ := fun y => conjugate (fun y => (u k y)⁻¹) y)
      (B₀ := fun y => conjugate (fun y => (u k y)⁻¹) y)
      ⟨tendsto_id, jetValue_conjugateJets _, coeFn_conjugateLp _⟩
      (fun p hp => variation_map h hW k hp) fun p hp => variation_map h hW k hp

variable [FiniteDimensional ℝ Λ] {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (S k).Signs}

/-- **Coherent orientations** of the one family come from coherent orientations of the other one,
which count the same solutions. -/
theorem IsTurn.exists_isCoherent (hW : W'.IsTurned W U u R)
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    (ho₀ : ∀ k x, (o₀ k x).IsInvariant) {o' : ∀ x, P'.Signs (W'.withLimits x)}
    (ho : W'.IsCoherent r d o₀ P' o') : ∃ o : ∀ x, P.Signs (W.withLimits x),
      W.IsCoherent r d o₀ P o ∧ ∀ x (V : Set Λ),
        (P'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} (o' x).sgn =
          (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} (o x).sgn := by
  have hm := IsTurn.isMatching hW hP 0
  refine ⟨_, hm.isCoherent_signs_of_isPullback (fun k B C =>
    SliceDatum.exists_isPullback (ho₀ k) (hW.mem_gaugeGroup k) B C) ho, fun x V => ?_⟩
  have h1 : hP.transfer.isomorphism.IsTurned (hm.signs o' x) (o' x) 1 := by
    intro z z' hz hzz' p q L hL hi
    refine Eq.trans ?_ (one_mul _).symm
    exact congrArg (fun z => (o' x).sign z _) (Subtype.ext hzz')
  have h2 := F'.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  exact (h1.number_eq (C := {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V})
    (C' := {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V}) (fun z hz => hz.2.1) (fun z hz => hz.2.1)
      (fun z hz => and_congr_left' (h.carry_mem_withLimits hW)) fun z hz w hw =>
        (ho.isInvariant x).sgn_eq h2 hz.1.isField hw.1.isField hz.2.1 hw.2.1).trans (one_mul _)

end FurtherProofs.InstantonKnot.QuaternionBundle
