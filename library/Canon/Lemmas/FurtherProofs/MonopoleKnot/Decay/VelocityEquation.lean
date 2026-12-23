/-
The linear elliptic equation for the velocity of a trajectory of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Orthogonal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol

/-!
# The equation of the velocity

The velocity of a trajectory solves the linearised flow equation.  Since it is orthogonal to the
gauge orbits, this is an elliptic system on the cylinder, with a constant symbol, terms of order
zero, and the derivative of the perturbation.

## Main definition

* `FurtherProofs.MonopoleKnot.fieldSection`: the section of a variation at a point.

## Main results

* `FurtherProofs.MonopoleKnot.sum_frameDeriv_velocity`: the equation.
* `FurtherProofs.MonopoleKnot.TendsToPath.exists_sliceTerm_le`: the terms of order zero.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter MonopoleFloer
open FarTopology.InstantonClosed (IsCliffordSystem FrameFields systemApply)
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP (IsDiracSymbol)
open SeibergWitten (imQ direction contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A Clifford system with the identity is a symbol of Dirac type. -/
theorem isDiracSymbol_cons {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {σ : Fin 3 → V →L[ℝ] V} (h : IsCliffordSystem σ) :
    IsDiracSymbol (Fin.cons (.id ℝ V) σ : Fin 4 → V →L[ℝ] V) where
  inner_add_inner i j p q := by
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · simp [two_mul]
    · simp [h.skew, (Fin.succ_ne_zero j).symm]
    · simp [h.skew]
    · have h1 := congrArg (fun v => ⟪p, v⟫) (h.clifford i j q)
      simp only [inner_add_right, real_inner_smul_right] at h1
      simp only [Fin.cons_succ, h.skew, Fin.succ_inj]
      split_ifs with hij
      · rw [if_pos hij] at h1
        linarith
      · rw [if_neg hij] at h1
        linarith
  surjective := Fin.cases Function.surjective_id fun i v => by
    refine ⟨-σ i v, ?_⟩
    have h1 := h.clifford i i v
    rw [if_pos rfl, ← two_smul ℝ, neg_smul, ← smul_neg] at h1
    rw [Fin.cons_succ, map_neg, smul_right_injective V two_ne_zero h1, neg_neg]

/-- The section of a variation at a point. -/
def fieldSection : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ((1 / 2 : ℝ) • imQ v.1, v.2)
      map_add' := fun v w => congrArg (WithLp.toLp 2) (Prod.ext (by
        simp [SeibergWitten.imQ_add]) rfl)
      map_smul' := fun c v => congrArg (WithLp.toLp 2) (Prod.ext (by
        simp [SeibergWitten.imQ_smul, smul_comm c]) rfl) }

/-- The variation of a section at a point. -/
def sectionField : SpinorPair →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
  (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ) ∘L
    valueTriple).prod (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])

/-- The variation of the section of a variation. -/
theorem sectionField_fieldSection (v : (Fin 3 → ℝ) × ℍ[ℝ]) : sectionField (fieldSection v) = v := by
  refine Prod.ext (funext fun k => ?_) rfl
  fin_cases k <;> simp [sectionField, fieldSection, valueTriple_apply, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]

/-- The section of the variation of a path at a time. -/
theorem fieldSection_cylinderField {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) :
    fieldSection (cylinderField z (t, y)) = extendedSection (0, z t) y := by
  rw [extendedSection_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
  simp [cylinderField]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **The velocity of a trajectory** solves an elliptic equation on the cylinder. -/
theorem sum_frameDeriv_velocity {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {p : ℝ × Y}
    (h : ∀ᶠ t in 𝓝 p.1, timeDeriv 1 z t = -gradient he u q (z t)) :
    ∑ i, (Fin.cons (.id ℝ SpinorPair) sliceSymbol : Fin 4 → SpinorPair →L[ℝ] SpinorPair) i
      (frameDeriv (cylinderFrame e) i (fun p => fieldSection (cylinderField (timeDeriv 1 z) p)) p) =
    -(sliceTerm u (z p.1) he p.2 (fieldSection (cylinderField (timeDeriv 1 z) p)) +
      fieldSection (cylinderField (slicewiseDerivative q ![timeDeriv 1 z] z) p)) := by
  obtain ⟨t, y⟩ := p
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  have hzt := isSmoothField_slice hz t
  have hvt := isSmoothField_slice hv t
  set v := timeDeriv 1 z with hvz
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p => fieldSection (cylinderField v p) :=
    fieldSection.contMDiff.comp (contMDiff_cylinderField hv)
  have h1 : timeDeriv 1 v t = -fieldDerivative (gradient he u q) ![v t] (z t) := by
    have hc := hg.hasDerivAt_comp hz t
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · exact (congrFun iteratedDeriv_one t).trans ((EventuallyEq.deriv_eq (h.mono fun s hs =>
        congrFun (congrArg Prod.fst hs) y)).trans (hc y).1.neg.deriv)
    · exact (congrFun iteratedDeriv_one t).trans ((EventuallyEq.deriv_eq (h.mono fun s hs =>
        congrFun (congrArg Prod.snd hs) y)).trans (hc y).2.neg.deriv)
  have h2 : pairHessian he u (fun _ => 0) (z t) (0, v t) =
      (0, fieldDerivative (gradient he u fun _ => 0) ![v t] (z t)) := by
    have h4 := congrArg Prod.fst (pairHessian_smul hn hq.smooth hzt
      (w := (0, gradient he u q (z t))) ⟨contMDiff_const, isSmoothField_apply hg hzt⟩ (-1))
    change orbitAdjoint he u (z t) ((-1 : ℝ) • gradient he u q (z t)) =
      (-1 : ℝ) • orbitAdjoint he u (z t) (gradient he u q (z t)) at h4
    rw [orbitAdjoint_gradient hu hu0 hq hzt, smul_zero, neg_one_smul, ← h.self_of_nhds] at h4
    exact Prod.ext h4 (by rw [pairHessian, orbitDirection_zero, add_zero])
  have h3 := congrFun (coe_sliceOperator_zero hn hzt (FrameFields.mk he (extendedSection (0, v t))
    (contMDiff_extendedSection ⟨contMDiff_const, hvt⟩))) y
  rw [coe_sliceOperator, FrameFields.coe_mk, LinearEquiv.symm_apply_apply, h2] at h3
  have h4 : frameDeriv (cylinderFrame e) 0 (fun p => fieldSection (cylinderField v p)) (t, y) =
      fieldSection (cylinderField (timeDeriv 1 v) (t, y)) := by
    rw [cylinderField_timeDeriv (e := e) hv]
    exact frameDeriv_clm_apply (cylinderFrame e) 0 fieldSection
      ((contMDiff_cylinderField hv).mdifferentiableAt (by simp))
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h4,
    PropertyP.frameDeriv_cylinderFrame_succ (hF.mdifferentiableAt (x := (t, y)) (by simp)),
    fieldSection_cylinderField]
  have h5 : extendedSection (0, timeDeriv 1 v t) =
      -(extendedSection (0, fieldDerivative (gradient he u fun _ => 0) ![v t] (z t)) +
        extendedSection (0, slicewiseDerivative q ![v] z t)) := by
    rw [← map_add, ← map_neg]
    refine congrArg extendedSection (Prod.ext (by simp) (h1.trans ?_))
    rw [fieldDerivative_gradient_eq_add hn hq.smooth hzt hvt]
    exact congrArg (fun h => -(_ + fieldDerivative q h (z t))) (funext fun i => by fin_cases i; rfl)
  rw [h5, Pi.neg_apply, Pi.add_apply, h3]
  simp only [systemApply, ContinuousLinearMap.id_apply]
  abel

set_option maxSynthPendingDepth 3 in
omit [CompactSpace Y] hu hu0 hq in
/-- A bilinear term in fields that are bounded together is bounded. -/
private theorem exists_bilinTerm_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {V₁ V₂ V₃ W : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : Set (ℝ × Y)}
    (hK : IsCompact K) {k : ℕ} {f : ℕ → ℝ × Y → V₁}
    (hf : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V₁) ∞ (f n)) {R : ℝ≥0}
    (hR : ∀ n, supSize (cylinderFrame e) K k (f n) ≤ R) (S : V₁ →L[ℝ] V₂)
    {c : ℝ × Y → V₂ →L[ℝ] V₃ →L[ℝ] V₃}
    (hcs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V₂ →L[ℝ] V₃ →L[ℝ] V₃) ∞ c)
    {A : ℝ × Y → W →L[ℝ] W} (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W →L[ℝ] W) ∞ A)
    (T : V₃ →L[ℝ] W) (T' : W →L[ℝ] V₃) : ∃ C : ℝ≥0, ∀ n (v : ℝ × Y → W),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ v →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
        (fun p => A p (v p) + T (c p (S (f n p)) (T' (v p)))) ∧
      sobolevSize (cylinderFrame e) K k (fun p => A p (v p) + T (c p (S (f n p)) (T' (v p)))) ≤
        C * sobolevSize (cylinderFrame e) K k v := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hds (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V₃ →L[ℝ] V₃) ∞
      fun p => c p (S (f n p)) := hcs.clm_apply (S.contMDiff.comp (hf n))
  obtain ⟨C₁, h1⟩ := exists_sobolevSize_apply_le hc hK hA k
  obtain ⟨C₂, h2⟩ := exists_sobolevSize_apply_le hc hK (contMDiff_const (c := T)) k
  obtain ⟨C₃, h3⟩ := exists_sobolevSize_apply_le hc hK (contMDiff_const (c := T')) k
  set D := ‖ContinuousLinearMap.id ℝ (V₃ →L[ℝ] V₃)‖ₑ *
    (‖ContinuousLinearMap.id ℝ (V₂ →L[ℝ] V₃ →L[ℝ] V₃)‖ₑ *
      (supSize (cylinderFrame e) K k c * (‖S‖ₑ * R))) with hD
  have hD' : D ≠ ⊤ := by
    have h4 := (supSize_lt_top hc hK hcs (k := k)).ne
    finiteness
  refine ⟨C₁ + C₂ * (D.toNNReal * C₃), fun n v hv => ?_⟩
  have hv' := T'.contMDiff.comp hv
  have h5 := (hds n).clm_apply hv'
  have h6 := hA.clm_apply hv
  have h7 := T.contMDiff.comp h5
  refine ⟨h6.add h7, (sobolevSize_add_le hc h6 h7).trans ?_⟩
  push_cast
  rw [add_mul, mul_assoc, mul_assoc]
  refine add_le_add (h1 v hv) ((h2 _ h5).trans (mul_le_mul' le_rfl ?_))
  refine (sobolevSize_bilin_le hc hK (.id ℝ _) (hds n) hv').trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ (h3 v hv)
  rw [ENNReal.coe_toNNReal hD']
  refine mul_le_mul' le_rfl ((supSize_bilin_le hc (.id ℝ _) hcs (S.contMDiff.comp (hf n))).trans ?_)
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ((supSize_clm_le hc S (hf n)).trans ?_))
  exact mul_le_mul' le_rfl (hR n)

set_option maxSynthPendingDepth 3 in
omit hq in
/-- The terms of order zero are smooth, and bounded along a sequence of paths that converges. -/
theorem TendsToPath.exists_sliceTerm_le {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    {a b : ℝ} (hab : a ≤ b) (h : TendsToPath e (Icc a b) z w) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b ×ˢ univ) (k : ℕ) : ∃ C : ℝ≥0, ∀ n (v : ℝ × Y → SpinorPair),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ v →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
        (fun p => sliceTerm u (z n p.1) he p.2 (v p)) ∧
      sobolevSize (cylinderFrame e) K k (fun p => sliceTerm u (z n p.1) he p.2 (v p)) ≤
        C * sobolevSize (cylinderFrame e) K k v := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hs (n : ℕ) := contMDiff_cylinderField (hz n)
  obtain ⟨R, hR⟩ := ((h.isSupClose he hz hw ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hK hKab k).isSupCauchy hc hs
    (contMDiff_cylinderField hw)).exists_le hc hs hK
  have hx (x : MonopoleFloer.Field Y) (y : Y) (v : SpinorPair) : sliceTerm u x he y v =
      sliceTerm u 0 he y v + tripleValue (SeibergWitten.linearizationCross (direction he u y)
        ((2 : ℝ) • x.2 y, x.1 y) (valueTriple v)) := by
    have h0 : sliceTerm u 0 he y v = tripleValue (SeibergWitten.linearizationSymbol he u y 0 0
        (valueTriple v, 0)) := congrArg (fun φ => tripleValue (SeibergWitten.linearizationSymbol he
          u y φ 0 (valueTriple v, 0))) (smul_zero (2 : ℝ))
    rw [h0, ← map_add, ← SeibergWitten.linearizationSymbol_eq_add_cross he u y]
    rfl
  obtain ⟨C, hC⟩ := exists_bilinTerm_le he hK hs hR
    (((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).prod (.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]))
    ((SeibergWitten.contMDiff_linearizationCross_direction he ⟨hu, hu0⟩).comp contMDiff_snd)
    ((contMDiff_sliceTerm hu hu0 (he := he) (x := 0) ⟨contMDiff_const, contMDiff_const⟩).comp
      contMDiff_snd) tripleValue valueTriple
  refine ⟨C, fun n v hv => ?_⟩
  rw [funext fun p : ℝ × Y => hx (z n p.1) p.2 (v p)]
  exact hC n v hv

end FurtherProofs.MonopoleKnot
