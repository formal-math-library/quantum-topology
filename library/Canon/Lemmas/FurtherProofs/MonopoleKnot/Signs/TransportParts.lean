/-
Isomorphisms of spin-c structures act on one-forms and on spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportOperators

/-!
# Isomorphisms of spin-c structures on forms and on spinors

An isomorphism of spin-c structures along a diffeomorphism acts on pairs of a one-form and a spinor.
On one-forms it is given by the diffeomorphism alone, and on spinors it is complex linear.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.linear_eq`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Transport.value_eq`: the two parts at a point.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.exists_parts`: **the two parts** for sections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} (F : S'.Transport S)

/-- Left multiplications are complex linear. -/
private theorem exists_phase_mul (c : ℂ) (q : ℍ[ℝ]) : ∃ A : ℍ[ℝ] →L[ℝ] ℍ[ℝ],
    (∀ p, A p = MonopoleKnot.phase c (q * p)) ∧
      ∀ p, A (MonopoleKnot.phase Complex.I p) = MonopoleKnot.phase Complex.I (A p) :=
  ⟨(MonopoleKnot.phase c).toContinuousLinearMap ∘L .mul ℝ ℍ[ℝ] q, fun _ => rfl, fun p =>
    (congrArg (MonopoleKnot.phase c) (mul_assoc q p _).symm).trans (phase_comm _ _ _)⟩

/-- **The derivative of the diffeomorphism**: the metric and the rotation. -/
theorem derivMatrix_eq (x : M') : T'.derivMatrix T F.map x =
    F.rotation.matrix (F.map x) * F.metric.toFun (F.map x) := by
  refine T.eq_of_sum_smul_frame_eq (x := F.map x) fun i => ?_
  refine (MetricFrame.mfderiv_frame_eq_sum T' T F.map x i).symm.trans ?_
  refine (F.isGlobalIso.mfderiv_frame i x (F.isGlobalIso.mem_source x)).trans ?_
  exact (sum_mul_smul _ _ (fun l => T.frame l (F.map x)) i).symm

/-- **Variations of pairs** at a point. -/
theorem linear_eq (x : M') (p : PairSpace) :
    F.linear x p = toLp 2 (formMap (T'.derivMatrix T F.map x) (.id ℝ ℝ) p.fst,
      MonopoleKnot.phase (F.phase x) (F.rotation.left (F.map x) * p.snd)) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  refine Eq.trans (rotateForm_apply _ (F.rotation.matrix_mul_transpose (F.map x))
    (F.metric.formEquiv (fun _ => .refl ℝ ℝ) (F.map x) p.fst) i) ?_
  refine Eq.trans ?_ (formMap_apply _ (.id ℝ ℝ) p.fst i).symm
  rw [F.derivMatrix_eq, sum_mul_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (F.rotation.matrix (F.map x) i j • ·)
    (F.metric.formEquiv_apply (fun _ => .refl ℝ ℝ) (F.map x) p.fst j)

/-- **Values of the equations** at a point. -/
theorem value_eq (x : M') (p : PairSpace) :
    F.value x p = toLp 2 (formMap (valueTurn ((1 : T'.Stretch).turnAlong F.metric F.map x))
      (.id ℝ ℝ) p.fst, MonopoleKnot.phase (F.phase x) (F.rotation.right (F.map x) * p.snd)) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  have h1 : (1 : T'.Stretch).turnAlong F.metric F.map x = F.rotation.matrix (F.map x) := by
    have h2 : (1 : T'.Stretch).toFun x = 1 := rfl
    rw [MetricFrame.Stretch.turnAlong, h2, one_mul, F.derivMatrix_eq, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (F.metric.det_pos _).ne'.isUnit, mul_one]
  refine Eq.trans ?_ (formMap_apply _ (.id ℝ ℝ) p.fst i).symm
  rw [h1]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M'] [SigmaCompactSpace M']
  [T2Space M'] {F} {G : T.Metric} (hG : G.toStretch = F.metric)
  {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}
  (ha : ∀ (J : S.pairs.jets) (w : M → PairSpace),
    S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
  (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x)))
include hG ha hb

/-- **The parts of an isomorphism** on one-forms and on spinors. -/
theorem exists_parts :
    ∃ (a₁ : (MetricBundle.trivial T ℝ).forms.jets ≃L[ℝ] (MetricBundle.trivial T' ℝ).forms.jets)
      (b₁ : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume ≃L[ℝ]
        Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T'.volume)
      (a₂ : S.plus.jets ≃L[ℝ] S'.plus.jets) (b₂ : Lp ℍ[ℝ] 2 T.volume ≃L[ℝ] Lp ℍ[ℝ] 2 T'.volume),
      MetricBundle.CarriesForms a₁ b₁ F.map (fun _ => .refl ℝ ℝ) G 1 ∧
      (∀ u, a₂ (MetricBundle.mapJets S.isParallel_plus u) =
        MetricBundle.mapJets S'.isParallel_plus (a₂ u)) ∧
      (∀ f, b₂ ((MonopoleKnot.phase Complex.I).toContinuousLinearMap.compLpL 2 T.volume f) =
        (MonopoleKnot.phase Complex.I).toContinuousLinearMap.compLpL 2 T'.volume (b₂ f)) ∧
      (∀ u, MetricBundle.prodJets (MetricBundle.trivial T' ℝ).forms S'.plus (a u) =
        (a₁ (MetricBundle.prodJets (MetricBundle.trivial T ℝ).forms S.plus u).1,
          a₂ (MetricBundle.prodJets (MetricBundle.trivial T ℝ).forms S.plus u).2)) ∧
      ∀ f, lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T'.volume (b f) =
        (b₁ (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume f).1,
          b₂ (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume f).2) := by
  choose A hA hA' using fun x => exists_phase_mul (F.phase x) (F.rotation.left (F.map x))
  choose B hB hB' using fun x => exists_phase_mul (F.phase x) (F.rotation.right (F.map x))
  have h0 : IsCarriedAlong (F := (MetricBundle.trivial T ℝ).forms.prod S.plus)
    (F₁ := (MetricBundle.trivial T' ℝ).forms.prod S'.plus) a b F.map
    (fun x => F.linear x) fun x => F.value x := isCarriedAlong ha hb
  have h1 (x : M') (p : PairSpace) : F.linear x p = toLp 2
      (formMap (T'.derivMatrix T F.map x) (.id ℝ ℝ) p.fst, A x p.snd) := by
    rw [hA, linear_eq]
  have h2 (x : M') (p : PairSpace) : F.value x p = toLp 2
      (formMap (valueTurn ((1 : T'.Stretch).turnAlong G.toStretch F.map x)) (.id ℝ ℝ) p.fst,
        B x p.snd) := by
    rw [hB, value_eq, hG]
  have h3 := h0.exists_parts (A := fun x => formMap (T'.derivMatrix T F.map x) (.id ℝ ℝ)) (A' := A)
    (B := fun x => formMap (valueTurn ((1 : T'.Stretch).turnAlong G.toStretch F.map x)) (.id ℝ ℝ))
    (B' := B) h1 h2
  obtain ⟨a₁, b₁, a₂, b₂, h3, h4, h5, h6⟩ := h3
  exact ⟨a₁, b₁, a₂, b₂, h3, h4.mapJets_comm _ _ hA', h4.compLpL_comm hB', h5, h6⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
