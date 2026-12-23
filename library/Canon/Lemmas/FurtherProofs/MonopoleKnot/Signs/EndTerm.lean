/-
The deformed operators of a critical point of the blow-up are systems of Dirac type up to terms of
order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Spread
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SliceTerm

/-!
# The operators that orient a critical point

Let `T` be minus the extended Hessian of the unperturbed Chern-Simons-Dirac functional at the zero
pair.  The operators `(1 - s/2) K - (s/2) J K J + s J` that orient a critical point off the boundary
of the blow-up, read on smooth sections, are `-T` plus terms that are bounded in every order of the
scale of `T` and have formal adjoints which are bounded too.  These terms form an algebra, which
contains the multiplications with smooth fields of linear maps, the maps of rank one and the
commutators of `T` with the multiplications that commute with its symbol.

## Main definitions

* `FurtherProofs.MonopoleKnot.adjointableTerms hT`: the algebra of these terms.
* `FurtherProofs.MonopoleKnot.fieldMul e hZ`: the multiplication with the field `Z`.
* `FurtherProofs.MonopoleKnot.quarterTurn n`: the complex structure `J` at a point.
* `FurtherProofs.MonopoleKnot.stretch e f t`: the multiplication by `t` of the spinors that are
  orthogonal to `f`.
* `FurtherProofs.MonopoleKnot.pointTerm hn hq hc hr`: the terms in the operator `K` of a point.
* `FurtherProofs.MonopoleKnot.orbitTerm hn hc`: the term of rank one among them.

## Main results

* `FurtherProofs.MonopoleKnot.extendedSection_extendedHessian`: the operator `K`.
* `FurtherProofs.MonopoleKnot.exists_deformedHessian_eq`: the deformed operators.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module MonopoleFloer
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (imQ direction spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Algebra

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The operators that are bounded in every order of the scale of `T`, as is a formal adjoint. -/
def adjointableTerms (hT : SolvableOperator T) : Subalgebra ℝ (End ℝ S) where
  carrier := {Q | ∃ Q' : End ℝ S, (∀ n, hT.IsScaleBounded n n Q ∧ hT.IsScaleBounded n n Q') ∧
    ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫}
  mul_mem' := by
    rintro Q R ⟨Q', hQ, hQQ⟩ ⟨R', hR, hRR⟩
    exact ⟨R' * Q', fun n => ⟨(hQ n).1.comp (hR n).1, (hR n).2.comp (hQ n).2⟩, fun v w =>
      (hQQ _ _).trans (hRR _ _)⟩
  add_mem' := by
    rintro Q R ⟨Q', hQ, hQQ⟩ ⟨R', hR, hRR⟩
    refine ⟨Q' + R', fun n => ⟨InstantonKnot.isScaleBounded_add (hQ n).1 (hR n).1,
      InstantonKnot.isScaleBounded_add (hQ n).2 (hR n).2⟩, fun v w => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hQQ, hRR]
  algebraMap_mem' r := by
    have h := fun n => InstantonKnot.isScaleBounded_smul (hT.isScaleBounded_id (le_refl n)) r
    exact ⟨_, fun n => ⟨h n, h n⟩, fun v w =>
      (real_inner_smul_left v w r).trans (real_inner_smul_right v w r).symm⟩

variable {hT : SolvableOperator T}

/-- The algebra contains the maps of rank one. -/
theorem smulRight_mem_adjointableTerms (f g : S) :
    (innerₛₗ ℝ f).smulRight g ∈ adjointableTerms hT := by
  have h : ∀ (f g : S) (n : ℕ), hT.IsScaleBounded n n ((innerₛₗ ℝ f).smulRight g) := fun f g n => by
    obtain ⟨C, -, hC⟩ := hT.exists_norm_pow_le (Nat.zero_le n)
    refine ⟨‖f‖ * C * ‖(hT.shiftEquiv ^ n) g‖, fun u => ?_⟩
    rw [LinearMap.smulRight_apply, map_smul, norm_smul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm f u).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _)
  refine ⟨(innerₛₗ ℝ g).smulRight f, fun n => ⟨h f g n, h g f n⟩, fun v w => ?_⟩
  simp [real_inner_smul_right, real_inner_comm, mul_comm]

/-- A similar operator plus another one, in terms of the commutator. -/
theorem mul_add_eq_of_mul_eq_one {A : Type*} [Ring A] {R R' : A} (h : R' * R = 1) (L M T : A) :
    R' * (L * R + M) + T = R' * (R * T - T * R) + R' * ((L + T) * R + M) := by
  have h1 : T = R' * R * T := by rw [h, one_mul]
  nth_rw 1 [h1]
  noncomm_ring

end Algebra

section Fields

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable {Z : Y → P →L[ℝ] P}

variable (e) in
/-- The multiplication with a smooth field of linear maps. -/
def fieldMul (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z) : End ℝ (FrameFields e.isFrame P) where
  toFun v := .mk e.isFrame (fun y => Z y (v y)) (hZ.clm_apply v.contMDiff)
  map_add' _ _ := FrameFields.ext' (funext fun y => map_add (Z y) _ _)
  map_smul' _ _ := FrameFields.ext' (funext fun y => map_smul (Z y) _ _)

/-- The values of the product. -/
theorem fieldMul_apply (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z) (v : FrameFields e.isFrame P)
    (y : Y) : fieldMul e hZ v y = Z y (v y) :=
  rfl

variable [FiniteDimensional ℝ P] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {T : End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T} (h : IsJetScale hT)
  (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z)

include h

omit [FiniteDimensional ℝ P] in
/-- Operators that are bounded in the jet norms are bounded in the scale. -/
theorem isScaleBounded_of_jetNorm {n : ℕ} {Q : End ℝ (FrameFields e.isFrame P)}
    (hQ : ∃ C : ℝ, ∀ v, jetNorm e.toFun n ⇑(Q v) ≤ C * jetNorm e.toFun n ⇑v) :
    hT.IsScaleBounded n n Q := by
  obtain ⟨C, hC⟩ := hQ
  obtain ⟨A, hA⟩ := h.exists_norm_embed_le n
  obtain ⟨B, hB⟩ := h.exists_jetNorm_le n
  refine ⟨|A| * (|C| * B), fun v => ?_⟩
  rw [← hT.norm_embed, ← hT.norm_embed, mul_assoc, mul_assoc]
  have h0 := jetNorm_nonneg (e := e.toFun) n ⇑v
  exact (hA _).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left ((hC v).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans
      (mul_le_mul_of_nonneg_left (hB v) (abs_nonneg C)))) (abs_nonneg A)))

/-- Multiplications are bounded in every order, with a formal adjoint. -/
theorem fieldMul_mem_adjointableTerms : fieldMul e hZ ∈ adjointableTerms hT := by
  have hb : ∀ {Z : Y → P →L[ℝ] P} (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z) (n : ℕ),
      hT.IsScaleBounded n n (fieldMul e hZ) := fun hZ n => isScaleBounded_of_jetNorm h <|
    (exists_jetNorm_clm_le e.isFrame n hZ).imp fun C hC v => hC.2 v v.contMDiff
  let A : (P →L[ℝ] P) →ₗ[ℝ] (P →L[ℝ] P) :=
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun L L' => map_add _ L L'
      map_smul' := fun c L => by simp }
  refine ⟨fieldMul e (A.toContinuousLinearMap.contMDiff.comp hZ), fun n => ⟨hb _ n, hb _ n⟩,
    fun v w => ?_⟩
  rw [FrameFields.inner_def, FrameFields.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (ContinuousLinearMap.adjoint_inner_right (Z y) (v y) (w y)).symm)

/-- **The commutator** of a system of Dirac type with a multiplication that commutes with its
symbol is a multiplication. -/
theorem fieldMul_mul_sub_mem_adjointableTerms {σ : Fin 3 → P →L[ℝ] P}
    {A : Y → P →L[ℝ] P} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A)
    (hT' : ∀ v, ⇑(T v) = systemApply σ A e.toFun ⇑v) (hσ : ∀ k y p, Z y (σ k p) = σ k (Z y p)) :
    fieldMul e hZ * T - T * fieldMul e hZ ∈ adjointableTerms hT := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ fun y => Z y ∘L A y - A y ∘L Z y -
      ∑ k, σ k ∘L frameDeriv e.toFun k Z y :=
    ((hZ.clm_comp hA).sub (hA.clm_comp hZ)).sub (contMDiff_finsetSum fun k _ =>
      contMDiff_const.clm_comp (contMDiff_frameDeriv' e.isFrame k hZ))
  convert fieldMul_mem_adjointableTerms h h1 using 1
  refine LinearMap.ext fun v => FrameFields.ext' (funext fun y => ?_)
  have h2 : ∀ k, frameDeriv e.toFun k ⇑(fieldMul e hZ v) y =
      frameDeriv e.toFun k Z y (v y) + Z y (frameDeriv e.toFun k (⇑v) y) := fun k =>
    frameDeriv_fun_bilin e.toFun k (ContinuousLinearMap.id ℝ (P →L[ℝ] P))
      (hZ.mdifferentiableAt (by simp)) (v.contMDiff.mdifferentiableAt (by simp))
  have h3 := congrFun (hT' v) y
  have h4 := congrFun (hT' (fieldMul e hZ v)) y
  simp only [systemApply, h2, fieldMul_apply] at h3 h4
  rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, fieldMul_apply, h3, h4, fieldMul_apply]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, sum_apply, map_add,
    map_sum, hσ, Finset.sum_add_distrib]
  abel

end Fields

section Turn

/-- The complex structure on pairs of a quaternion and a spinor. -/
def quarterTurn (n : Fin 3 → ℝ) : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (Pi.single 0 1))).prodMap
      (-(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ n)) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

/-- The value of the complex structure. -/
theorem quarterTurn_apply (n : Fin 3 → ℝ) (v w : ℍ[ℝ]) : quarterTurn n (WithLp.toLp 2 (v, w)) =
    WithLp.toLp 2 (v * imQ (Pi.single 0 1), -(w * imQ n)) :=
  rfl

/-- The complex structure commutes with the symbol of the extended Hessian. -/
theorem quarterTurn_sliceSymbol (n : Fin 3 → ℝ) (k : Fin 3) (p : SpinorPair) :
    quarterTurn n (sliceSymbol k p) = sliceSymbol k (quarterTurn n p) := by
  obtain ⟨v, w⟩ := p
  simp [sliceSymbol_apply, quarterTurn_apply, sliceClifford_apply, mul_assoc]

/-- The square of the complex structure for a unit vector. -/
theorem quarterTurn_quarterTurn {n : Fin 3 → ℝ} (hn : ∑ j, n j ^ 2 = 1) (p : SpinorPair) :
    quarterTurn n (quarterTurn n p) = -p := by
  obtain ⟨v, w⟩ := p
  rw [Fin.sum_univ_three] at hn
  rw [quarterTurn_apply, quarterTurn_apply, neg_mul, neg_neg, mul_assoc, mul_assoc,
    SeibergWitten.imQ_mul_imQ_of_unit hn, SeibergWitten.imQ_mul_imQ_of_unit (by simp), mul_neg_one,
    mul_neg_one]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The complex structure of extended variations on sections. -/
theorem extendedSection_extendedI (w : Extended Y) (y : Y) :
    extendedSection (extendedI he u w) y =
      quarterTurn (direction he u y) (extendedSection w y) := by
  rw [extendedSection_apply, extendedSection_apply, quarterTurn_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (SeibergWitten.spinorSMul_I _ _))
  ext <;> simp [extendedI, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
    SeibergWitten.imQ_imK, -Quaternion.coe_div]
  ring

end Turn

section Closed

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}

/-- The spinor part of a section. -/
def sectionSpinor : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).prodMap (ContinuousLinearMap.id ℝ ℍ[ℝ]) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

/-- The value of the spinor part. -/
theorem sectionSpinor_apply (v w : ℍ[ℝ]) :
    sectionSpinor (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (0, w) :=
  rfl

variable (e) in
/-- A smooth triple as a section. -/
def tripleField {w : Extended Y} (hw : IsSmoothExtended w) : FrameFields e.isFrame SpinorPair :=
  .mk e.isFrame (extendedSection w) (contMDiff_extendedSection hw)

variable (e) in
/-- A smooth spinor as a section. -/
def spinorField {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    FrameFields e.isFrame SpinorPair :=
  tripleField e (w := (0, 0, ψ)) ⟨contMDiff_const, contMDiff_const, hψ⟩

/-- The inner product with a spinor. -/
theorem inner_tripleField {ψ : Y → ℍ[ℝ]} (h : IsSmoothExtended ((0, 0, ψ) : Extended Y))
    (v : FrameFields e.isFrame SpinorPair) : ⟪tripleField e h, v⟫ =
      ∫ y, ⟪ψ y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun := by
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 := inner_extendedSection (0, 0, ψ) (extendedSection.symm ⇑v) y
  rw [LinearEquiv.apply_symm_apply] at h2
  exact h2.trans (by simp)

variable (e) in
/-- The multiplication by `t` of the spinors that are orthogonal to `f`. -/
def stretch (f : FrameFields e.isFrame SpinorPair) (t : ℝ) :
    End ℝ (FrameFields e.isFrame SpinorPair) :=
  1 + (t - 1) • fieldMul e (contMDiff_const (c := sectionSpinor)) +
    (1 - t) • (innerₛₗ ℝ f).smulRight f

/-- The commutator of a stretching with a symmetric operator. -/
theorem stretch_mul_sub {T : End ℝ (FrameFields e.isFrame SpinorPair)} (hT : T.IsSymmetric)
    (f : FrameFields e.isFrame SpinorPair) (t : ℝ) : stretch e f t * T - T * stretch e f t =
      (t - 1) • (fieldMul e (contMDiff_const (c := sectionSpinor)) * T -
        T * fieldMul e (contMDiff_const (c := sectionSpinor))) + (1 - t) •
          ((innerₛₗ ℝ (T f)).smulRight f - (innerₛₗ ℝ f).smulRight (T f)) := by
  have h : (innerₛₗ ℝ f).smulRight f * T - T * (innerₛₗ ℝ f).smulRight f =
      (innerₛₗ ℝ (T f)).smulRight f - (innerₛₗ ℝ f).smulRight (T f) := LinearMap.ext fun v => by
    simp [hT f v]
  rw [← h, stretch]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  module

variable (e) in
/-- The derivative of the multiplication by `t` of the spinors that are orthogonal to `f`, for the
velocities `l` of `t` and `g` of `f`. -/
def stretchDeriv (f g : FrameFields e.isFrame SpinorPair) (t l : ℝ) :
    End ℝ (FrameFields e.isFrame SpinorPair) :=
  l • (fieldMul e (contMDiff_const (c := sectionSpinor)) - (innerₛₗ ℝ f).smulRight f) +
    (1 - t) • ((innerₛₗ ℝ f).smulRight g + (innerₛₗ ℝ g).smulRight f)

/-- The product of two stretchings along a unit spinor. -/
theorem stretch_mul_stretch {ψ : Y → ℍ[ℝ]} (h : IsSmoothExtended ((0, 0, ψ) : Extended Y))
    (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e.toFun = 1) (s t : ℝ) :
    stretch e (tripleField e h) s * stretch e (tripleField e h) t =
      stretch e (tripleField e h) (s * t) := by
  set f := tripleField e h
  set P := fieldMul e (contMDiff_const (c := sectionSpinor))
  set Q := (innerₛₗ ℝ f).smulRight f
  have hP : P * P = P := rfl
  have hPf : P f = f := FrameFields.ext' (funext fun y => by
    have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
    simp [P, f, fieldMul_apply, tripleField, extendedSection_apply, sectionSpinor_apply, h0])
  have hfP : ∀ v, ⟪f, P v⟫ = ⟪f, v⟫ := fun v => by
    rw [inner_tripleField, inner_tripleField]
    rfl
  have hff : ⟪f, f⟫ = 1 := by
    rw [inner_tripleField, ← h1]
    simp [f, tripleField]
  have hPQ : P * Q = Q := LinearMap.ext fun v => by simp [Q, hPf]
  have hQP : Q * P = Q := LinearMap.ext fun v => by simp [Q, hfP]
  have hQQ : Q * Q = Q := LinearMap.ext fun v => by
    simp only [Q, Module.End.mul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      real_inner_smul_right, hff, mul_one]
  change (1 + (s - 1) • P + (1 - s) • Q) * (1 + (t - 1) • P + (1 - t) • Q) =
    1 + (s * t - 1) • P + (1 - s * t) • Q
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP, hPQ, hQP, hQQ]
  module

/-- The variations below variations of a point of the blow-up, as sections. -/
theorem extendedSection_spread (h : IsSmoothExtended ((0, 0, c.spinor) : Extended Y))
    {w : Extended Y} (hw : IsSmoothExtended w) : extendedSection (spread e.toFun c w) =
      ⇑(stretch e (tripleField e h) c.radius (tripleField e hw)) := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  funext y
  have h1 : ⟪tripleField e h, tripleField e hw⟫ =
      ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e.toFun := by
    rw [inner_tripleField, tripleField, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
  simp only [stretch, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, h1, FrameFields.coe_add, FrameFields.coe_smul, Pi.add_apply, Pi.smul_apply,
    fieldMul_apply, Module.End.one_apply]
  simp only [tripleField, FrameFields.coe_mk, extendedSection_apply, sectionSpinor_apply, spread,
    pushTangent, toTangent]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [h0]
  · simp
    module

omit [CompactSpace Y] in
/-- An extended variation is smooth if the one of pairs below it is smooth. -/
theorem isSmoothExtended_of_spread (h : IsSmoothExtended ((0, 0, c.spinor) : Extended Y))
    (hr : c.radius ≠ 0) {w : Extended Y} (hw : IsSmoothExtended (spread e.toFun c w)) :
    IsSmoothExtended w := by
  set t := ∫ y, ⟪c.spinor y, w.2.2 y⟫ ∂frameVolume e.toFun with ht
  refine ⟨hw.1, hw.2.1, ?_⟩
  have h1 : w.2.2 = c.radius⁻¹ • ((spread e.toFun c w).2.2 - t • c.spinor) + t • c.spinor := by
    funext y
    simp [spread, pushTangent, toTangent, ← ht, smul_smul, inv_mul_cancel₀ hr]
  rw [h1]
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (t • c.spinor) :=
    (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h.2.2
  exact ((c.radius⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hw.2.2.sub h2)).add h2

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hq : IsTame e.isFrame u q)
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))

include hu hu0

/-- The extended Hessian of pairs is `-T` up to terms of order zero. -/
theorem sliceOperator_add_mem_adjointableTerms {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    sliceOperator hn hq.isSmoothMap hx + freeOperator hn ∈ adjointableTerms hT := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y =>
      sliceTerm u x e.isFrame y - sliceTerm u 0 e.isFrame y :=
    (contMDiff_sliceTerm hu hu0 hx).sub (contMDiff_sliceTerm hu hu0 h0)
  obtain ⟨L, -, hL⟩ := hq.exists_gradient
  have hP : perturbationOperator hq.isSmoothMap hx ∈ adjointableTerms hT := by
    have hb := fun n => isScaleBounded_of_jetNorm h
      (exists_jetNorm_perturbationOperator_le hq.isSmoothMap hx hq n)
    exact ⟨_, fun n => ⟨hb n, hb n⟩, isSymmetric_perturbationOperator _ hx hL⟩
  convert add_mem (fieldMul_mem_adjointableTerms h h1) hP using 1
  rw [sliceOperator_eq_add, add_right_comm]
  refine congrArg (· + _) (LinearMap.ext fun v => FrameFields.ext' (funext fun y => ?_))
  have h2 := congrFun (coe_sliceOperator_zero hn hx v) y
  have h3 := congrFun (coe_sliceOperator_zero hn h0 v) y
  simp only [systemApply] at h2 h3
  rw [LinearMap.add_apply, FrameFields.coe_add, Pi.add_apply, h2, fieldMul_apply, sub_apply]
  change _ + -(sliceOperator hn isSmoothMap_zero h0 v y) = _
  rw [h3]
  abel

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] hu hu0 in
include hn in
/-- The complex structure is smooth. -/
theorem contMDiff_quarterTurn : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y =>
    quarterTurn (direction e.isFrame u y) := by
  refine contMDiff_clm_of_apply fun p => ?_
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm :
    ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair).contMDiff.comp (contMDiff_const.prodMk_space
      ((-ContinuousLinearMap.mul ℝ ℍ[ℝ] p.snd ∘L SeibergWitten.imQCLM).contMDiff.comp hn))

/-- The complex structure is a term of order zero that commutes with `T` up to such terms. -/
theorem exists_extendedI_eq : ∃ J ∈ adjointableTerms hT, J * J = -1 ∧
    J * freeOperator hn - freeOperator hn * J ∈ adjointableTerms hT ∧ ∀ (w : Extended Y)
      (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
        extendedSection (extendedI e.isFrame u w) = ⇑(J v) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  have hJ := contMDiff_quarterTurn (e := e) hn
  refine ⟨fieldMul e hJ, fieldMul_mem_adjointableTerms h hJ, LinearMap.ext fun v =>
    FrameFields.ext' (funext fun y => ?_), fieldMul_mul_sub_mem_adjointableTerms h hJ hA hD
      fun k y p => ?_, fun w v hw => funext fun y => ?_⟩
  · exact quarterTurn_quarterTurn (SeibergWitten.sum_sq_direction e.isFrame u (hu0 y)) (v y)
  · rw [neg_apply, map_neg, quarterTurn_sliceSymbol]
    rfl
  · rw [extendedSection_extendedI, hw]
    rfl

/-- The spinor part commutes with `T` up to terms of order zero. -/
theorem sectionSpinor_mul_sub_mem_adjointableTerms :
    fieldMul e (contMDiff_const (c := sectionSpinor)) * freeOperator hn - freeOperator hn *
      fieldMul e (contMDiff_const (c := sectionSpinor)) ∈ adjointableTerms hT := by
  obtain ⟨A, hA, hD⟩ := exists_coe_freeOperator (e := e) hu hu0 hn
  refine fieldMul_mul_sub_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT)
    contMDiff_const hA hD fun k y p => ?_
  obtain ⟨v, w⟩ := p
  simp [sliceSymbol_apply, sectionSpinor_apply]

/-- The stretching commutes with `T` up to terms of order zero. -/
theorem stretch_mul_sub_mem_adjointableTerms (f : FrameFields e.isFrame SpinorPair) (t : ℝ) :
    stretch e f t * freeOperator hn - freeOperator hn * stretch e f t ∈ adjointableTerms hT := by
  rw [stretch_mul_sub hT.isSymmetric]
  exact add_mem ((adjointableTerms hT).smul_mem
    (sectionSpinor_mul_sub_mem_adjointableTerms hu hu0 hn hT) _) ((adjointableTerms hT).smul_mem
      (sub_mem (smulRight_mem_adjointableTerms _ f) (smulRight_mem_adjointableTerms f _)) _)

/-- The stretching is a term of order zero. -/
theorem stretch_mem_adjointableTerms (f : FrameFields e.isFrame SpinorPair) (t : ℝ) :
    stretch e f t ∈ adjointableTerms hT :=
  add_mem (add_mem (one_mem _) ((adjointableTerms hT).smul_mem (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const) _))
      ((adjointableTerms hT).smul_mem (smulRight_mem_adjointableTerms f f) _)

section Point

variable (hq' : IsSmoothMap q) (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0)

omit [CompactSpace Y] [T2Space Y] hu hu0 in
include hn hq' hc hr in
/-- Off the boundary the spinor part of the vector field is smooth. -/
theorem contMDiff_blownGradient :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (blownGradient e.isFrame u q c).2.2 :=
  (contMDiff_spinorGradient hn hq' hc.1 hr).sub
    ((rate e.isFrame u q c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2)

/-- The term of rank one in the operator of a point: the square of the norm of its spinor times the
component of a spinor in the direction of the constant changes of the phase. -/
def orbitTerm : End ℝ (FrameFields e.isFrame SpinorPair) :=
  (innerₛₗ ℝ (spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
    (contMDiff_const (c := Complex.I)) hc.1.2))).smulRight (tripleField e
      (w := (fun y => ‖c.spinor y‖ ^ 2, 0)) ⟨(contDiff_norm_sq ℝ).contMDiff.comp hc.1.2,
        contMDiff_const, contMDiff_const⟩)

/-- The terms of order zero in the operator of a point off the boundary of the blow-up. -/
def pointTerm : End ℝ (FrameFields e.isFrame SpinorPair) :=
  let f := spinorField e hc.1.2
  stretch e f c.radius⁻¹ * (sliceOperator hn hq' (x := c.blowDown)
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩ *
      stretch e f c.radius + (orbitTerm hn hc - stretchDeriv e f
        (spinorField e (contMDiff_blownGradient hn hq' hc hr)) c.radius
          (blownGradient e.isFrame u q c).2.1)) + freeOperator hn

omit [T2Space Y] hu hu0 in
include hr in
/-- The stretching by the inverse of the radius is inverse to that by the radius. -/
theorem stretch_inv_mul_stretch : stretch e (spinorField e hc.1.2) c.radius⁻¹ *
    stretch e (spinorField e hc.1.2) c.radius = 1 := by
  rw [spinorField, stretch_mul_stretch ⟨contMDiff_const, contMDiff_const, hc.1.2⟩ hc.2.2,
    inv_mul_cancel₀ hr]
  simp [stretch]

omit [T2Space Y] hu hu0 in
/-- **The operator of a point off the boundary** is `-T` up to these terms. -/
theorem extendedSection_extendedHessian {w : Extended Y} {v : FrameFields e.isFrame SpinorPair}
    (hv : extendedSection w = ⇑v) : extendedSection (extendedHessian e.isFrame u q c w) =
      ⇑(pointTerm hn hq' hc hr v - freeOperator hn v) := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have hφ : IsSmoothExtended ((0, 0, c.spinor) : Extended Y) :=
    ⟨contMDiff_const, contMDiff_const, hc.1.2⟩
  set L := sliceOperator (he := e.isFrame) hn hq' hx with hL
  set f := spinorField e hc.1.2 with hf
  set g := spinorField e (contMDiff_blownGradient hn hq' hc hr) with hg
  set h := spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn
    (contMDiff_const (c := Complex.I)) hc.1.2) with hh
  set M := orbitTerm hn hc - stretchDeriv e f g c.radius (blownGradient e.isFrame u q c).2.1 with hM
  have hB : pointTerm hn hq' hc hr =
    stretch e f c.radius⁻¹ * (L * stretch e f c.radius + M) + freeOperator hn := rfl
  have hw : IsSmoothExtended w := by
    rw [← extendedSection.symm_apply_apply w, hv]
    exact isSmoothExtended_symm v.contMDiff
  have h1 : extendedSection (spread e.toFun c w) = ⇑(stretch e f c.radius v) := by
    rw [extendedSection_spread hφ hw, show tripleField e hw = v from FrameFields.ext' hv]
    rfl
  have h2 : extendedSection (spread e.toFun c (extendedHessian e.isFrame u q c w)) =
      ⇑((L * stretch e f c.radius + M) v) := by
    have h3 : ⇑(L (stretch e f c.radius v)) = extendedSection (pairHessian e.isFrame u q c.blowDown
        (spread e.toFun c w)) := by
      rw [hL, coe_sliceOperator, ← h1, LinearEquiv.symm_apply_apply]
    have h4 : ∀ {ψ : Y → ℍ[ℝ]} (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ),
        ∫ z, ⟪ψ z, w.2.2 z⟫ ∂frameVolume e.toFun = ⟪spinorField e h, v⟫ := fun h => by
      have h5 := inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const, h⟩ v
      rw [← hv, LinearEquiv.symm_apply_apply] at h5
      exact h5.symm
    have h5 : ((fun y => ‖c.spinor y‖ ^ 2 * ⟪h, v⟫, 0) : Extended Y) =
        ⟪h, v⟫ • ((fun y => ‖c.spinor y‖ ^ 2, 0) : Extended Y) :=
      Prod.ext (funext fun y => mul_comm _ _) (smul_zero _).symm
    have h6 := spread_extendedHessian_add hn hq' hc hr hw
    simp only [toTangent, h4 hc.1.2, h4 (contMDiff_blownGradient hn hq' hc hr),
      h4 (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const (c := Complex.I))
        hc.1.2)] at h6
    have h7 : (0, 0, (blownGradient e.isFrame u q c).2.1 •
          (fun y => w.2.2 y - ⟪f, v⟫ • c.spinor y) + (1 - c.radius) •
            (⟪f, v⟫ • (blownGradient e.isFrame u q c).2.2 + ⟪g, v⟫ • c.spinor)) =
        (blownGradient e.isFrame u q c).2.1 •
          (((0, 0, w.2.2) : Extended Y) - ⟪f, v⟫ • (0, 0, c.spinor)) + (1 - c.radius) •
            (⟪f, v⟫ • (0, 0, (blownGradient e.isFrame u q c).2.2) + ⟪g, v⟫ • (0, 0, c.spinor)) :=
      Prod.ext (by simp) (Prod.ext (by simp) rfl)
    have h8 : extendedSection (0, 0, w.2.2) =
        ⇑(fieldMul e (contMDiff_const (c := sectionSpinor)) v) := funext fun y => by
      have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
      rw [fieldMul_apply, ← hv, extendedSection_apply, extendedSection_apply, sectionSpinor_apply]
      simp [h0]
    rw [eq_sub_of_add_eq h6, h5, h7]
    simp only [map_sub, map_add, map_smul, h8, ← h3, add_sub_assoc]
    rfl
  have h3 : IsSmoothExtended (extendedHessian e.isFrame u q c w) := by
    refine isSmoothExtended_of_spread (e := e) hφ hr ?_
    rw [← extendedSection.symm_apply_apply (spread _ _ _), h2]
    exact isSmoothExtended_symm ((L * stretch e f c.radius + M) v).contMDiff
  have h4 : stretch e f c.radius (tripleField e h3) = (L * stretch e f c.radius + M) v :=
    FrameFields.ext' ((extendedSection_spread hφ h3).symm.trans h2)
  rw [hB, LinearMap.add_apply, add_sub_cancel_right, Module.End.mul_apply, ← h4,
    ← Module.End.mul_apply, stretch_inv_mul_stretch hc hr]
  rfl

omit [CompactSpace Y] [T2Space Y] hu hu0 in
/-- The deformed operators of a point, from its operator and the complex structure. -/
theorem extendedSection_deformedHessian {B J : End ℝ (FrameFields e.isFrame SpinorPair)}
    (hB : ∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
      extendedSection (extendedHessian e.isFrame u q c w) = ⇑(B v - freeOperator hn v))
    (hJ : ∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
      extendedSection (extendedI e.isFrame u w) = ⇑(J v)) (hJJ : J * J = -1) (s : ℝ)
    (v : FrameFields e.isFrame SpinorPair) :
    extendedSection (deformedHessian e.isFrame u q s c (extendedSection.symm ⇑v)) =
      ⇑(B v + s • (J - (1 / 2 : ℝ) • (B + J * B * J -
        (J * freeOperator hn - freeOperator hn * J) * J)) v - freeOperator hn v) := by
  set T := freeOperator (he := e.isFrame) hn with hTT
  have h2 := extendedSection.apply_symm_apply (⇑v)
  have h3 := hJ _ _ h2
  have h4 := hJ _ _ (hB _ _ h3)
  rw [deformedHessian, map_add, map_sub, map_smul, map_smul, map_smul, h3, h4, hB _ _ h2]
  have h5 : J (J v) = -v := LinearMap.congr_fun hJJ v
  refine congrArg DFunLike.coe (?_ : (1 - s / 2) • (B v - T v) -
    (s / 2) • J (B (J v) - T (J v)) + s • J v = _)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    h5, map_neg, map_sub]
  module

end Point

/-- The derivative of the stretching is a term of order zero. -/
theorem stretchDeriv_mem_adjointableTerms (f g : FrameFields e.isFrame SpinorPair) (t l : ℝ) :
    stretchDeriv e f g t l ∈ adjointableTerms hT :=
  have h := smulRight_mem_adjointableTerms (hT := hT)
  add_mem ((adjointableTerms hT).smul_mem (sub_mem (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const) (h f f)) _)
      ((adjointableTerms hT).smul_mem (add_mem (h f g) (h g f)) _)

/-- The terms in the operator of a point off the boundary have order zero. -/
theorem pointTerm_mem_adjointableTerms (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0) :
    pointTerm hn hq.isSmoothMap hc hr ∈ adjointableTerms hT := by
  have hm := stretch_mem_adjointableTerms hu hu0 hn hT (spinorField e hc.1.2)
  rw [pointTerm, mul_add_eq_of_mul_eq_one (stretch_inv_mul_stretch hc hr)]
  exact add_mem (mul_mem (hm _) (stretch_mul_sub_mem_adjointableTerms hu hu0 hn hT _ _))
    (mul_mem (hm _) (add_mem (mul_mem (sliceOperator_add_mem_adjointableTerms hu hu0 hn hq hT _)
      (hm _)) (sub_mem (smulRight_mem_adjointableTerms _ _)
        (stretchDeriv_mem_adjointableTerms hu hu0 hn hT _ _ _ _))))

include hq in
/-- **The deformed operators of a critical point are `-T` plus terms of order zero** with formal
adjoints. -/
theorem exists_deformedHessian_eq (hc : IsCriticalPoint e.isFrame u q c) (hr : c.radius ≠ 0) :
    ∃ Q₀ Q₁ Q₀' Q₁' : End ℝ (FrameFields e.isFrame SpinorPair),
    (∀ n, hT.IsScaleBounded n n Q₀ ∧ hT.IsScaleBounded n n Q₁ ∧ hT.IsScaleBounded n n Q₀' ∧
      hT.IsScaleBounded n n Q₁') ∧
    (∀ v w, ⟪Q₀ v, w⟫ = ⟪v, Q₀' w⟫ ∧ ⟪Q₁ v, w⟫ = ⟪v, Q₁' w⟫) ∧
    ∀ (s : ℝ) (v : FrameFields e.isFrame SpinorPair),
      extendedSection (deformedHessian e.isFrame u q s c (extendedSection.symm ⇑v)) =
        ⇑(Q₀ v + s • Q₁ v - freeOperator hn v) := by
  have hB := pointTerm_mem_adjointableTerms hu hu0 hn hq hT hc.1 hr
  obtain ⟨J, hJ, hJJ, hJT, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  have h1 := sub_mem hJ ((adjointableTerms hT).smul_mem (sub_mem (add_mem hB (mul_mem
    (mul_mem hJ hB) hJ)) (mul_mem hJT hJ)) (1 / 2 : ℝ))
  obtain ⟨Q₀', h0, h0'⟩ := hB
  obtain ⟨Q₁', h1, h1'⟩ := h1
  exact ⟨_, _, Q₀', Q₁', fun n => ⟨(h0 n).1, (h1 n).1, (h0 n).2, (h1 n).2⟩,
    fun v w => ⟨h0' v w, h1' v w⟩, extendedSection_deformedHessian hn
      (fun _ _ => extendedSection_extendedHessian hn hq.isSmoothMap hc.1 hr) hI hJJ⟩

end Closed

end FurtherProofs.MonopoleKnot
