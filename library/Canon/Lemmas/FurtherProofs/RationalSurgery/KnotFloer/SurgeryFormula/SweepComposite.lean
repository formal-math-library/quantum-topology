/-
The three moves of a sweep composed.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepMoves

/-!
# The moves of a sweep composed

Three moves of the last family are read, the first two at one basepoint under every bound on the
multiplicities and the third at another one.  The first two compose to an identity between the
corners of the first and the third family, and as the last of the points of the first basepoint is
its first one, all its terms are shifted by their labels.  The maps of the moves give one map from
the first complex at the first basepoint to the last at the second, provided the discs of the
family between do not see the change of the basepoint.

## Main definitions

* `KnotFloer.SurgeryFormula.MoveInputs`: the ends, cycles and product of a move.
* `KnotFloer.SurgeryFormula.SweepInputs`: those of the three moves.
* `KnotFloer.SurgeryFormula.sweepMap`: the composite.

## Main results

* `KnotFloer.SurgeryFormula.MoveInputs.identity`, `comm`: what one move gives.
* `KnotFloer.SurgeryFormula.SweepInputs.exists_identity₁₂`: the first two moves composed.
* `KnotFloer.SurgeryFormula.SweepInputs.comm`: the composite commutes with the discs.
* `KnotFloer.SurgeryFormula.SweepInputs.exists_triangles_of_coefficientsAt`: its counts.
* `KnotFloer.SurgeryFormula.SweepInputs.exists_null`: its homotopy on a class.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
  FloerAnalysis.Surgery FloerAnalysis.FlavourLevels Manifold3
open FloerAnalysis.Degeneration (Gen exponentOf exponentOf_eq)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable (N m : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} (a δ β β' β₀ β₁ β₂ β₃ : Fin d → Circle → S) (w wz ww : Fin 3 → S)
  (Ja Jaβ Jaβ' Jδβ Jm Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃ :
    ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K K' T P K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- *The inputs of a move* of `β` to `β'`: its ends read at `w`, the corner `x` of `(δ, β)` and
that of the move cycles, and their product the corner `x'` with the label `ℓ`. -/
structure MoveInputs (x : Gen δ β) (x' : Gen δ β') (τ : Gen β β') (ℓ : ZMod m) : Prop where
  familyA : IsCurveFamily a
  familyD : IsCurveFamily δ
  family : IsCurveFamily β
  family' : IsCurveFamily β'
  crossesA : Crosses a δ
  crossesAβ : Crosses a β
  crossesAβ' : Crosses a β'
  crossesDβ : Crosses δ β
  crossesDβ' : Crosses δ β'
  crosses : Crosses β β'
  /-- The rectangles of the move, for some family of them at this bound. -/
  exists_rectangles : ∃ R, RectangleEnds (baseValue N) a δ β β' w Ja Jδβ Jm Jaβ' K T P K' R
  /-- Its triangles. -/
  triangles : TriangleEnds (baseValue N) a β β' w Jaβ Jm Jaβ' T
  /-- The corner is a cycle. -/
  cycle : ∀ y, discSum (twistedValue N m) δ β w Jδβ x y = 0
  /-- So is that of the move. -/
  cycleMove : ∀ y, discSum (twistedValue N m) β β' w Jm τ y = 0
  /-- The product. -/
  product : ∀ y [Decidable (y = x')],
    triangleSum (twistedValue N m) δ β β' w P x τ y =
      if y = x' then AddMonoidAlgebra.single ℓ 1 else 0

/-- *The inputs of a sweep*: those of the first two moves at `wz` for every bound, with label zero,
and those of the third at `ww` below `N`, with the label `ℓ`. -/
structure SweepInputs (x₀ : Gen δ β₀) (x₁ : Gen δ β₁) (x₂ : Gen δ β₂) (x₃ : Gen δ β₃)
    (τ₁ : Gen β₀ β₁) (τ₂ : Gen β₁ β₂) (τ₃ : Gen β₂ β₃) (ℓ : ZMod m) : Prop where
  /-- The first move. -/
  first : ∀ N, MoveInputs N m a δ β₀ β₁ wz Ja Ja₀ Ja₁ J₀ J₀₁ K₀ K₁ T₁ P₁ x₀ x₁ τ₁ 0
  /-- The second. -/
  second : ∀ N, MoveInputs N m a δ β₁ β₂ wz Ja Ja₁ Ja₂ J₁ J₁₂ K₁ K₂ T₂ P₂ x₁ x₂ τ₂ 0
  /-- The third. -/
  third : MoveInputs N m a δ β₂ β₃ ww Ja Ja₂ Ja₃ J₂ J₂₃ K₂ K₃ T₃ P₃ x₂ x₃ τ₃ ℓ

/-- *The map of a sweep*: the triangles of the three moves composed. -/
def sweepMap [Fintype (Gen a β₁)] [Fintype (Gen a β₂)] (τ₁ : Gen β₀ β₁) (τ₂ : Gen β₁ β₂)
    (τ₃ : Gen β₂ β₃) : Matrix (Gen a β₀) (Gen a β₃) (TwistedRing N m) :=
  secondCornerMap N m a β₀ β₁ wz T₁ τ₁ * secondCornerMap N m a β₁ β₂ wz T₂ τ₂ *
    secondCornerMap N m a β₂ β₃ ww T₃ τ₃

variable {N m a δ β β' β₀ β₁ β₂ β₃ w wz ww}
  {Ja Jaβ Jaβ' Jδβ Jm Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃}
  {K K' T P K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃}

section Move

variable {x : Gen δ β} {x' : Gen δ β'} {τ : Gen β β'} {ℓ : ZMod m}
  [Fintype (Gen a β)] [Fintype (Gen a β')] [Fintype (Gen β β')]
  (h : MoveInputs N m a δ β β' w Ja Jaβ Jaβ' Jδβ Jm K K' T P x x' τ ℓ)

include h

omit [Fintype (Gen a β)] [Fintype (Gen a β')] [Fintype (Gen β β')] in
/-- The chosen rectangles of a move. -/
theorem MoveInputs.rectangles :
    RectangleEnds (baseValue N) a δ β β' w Ja Jδβ Jm Jaβ' K T P K' h.exists_rectangles.choose :=
  h.exists_rectangles.choose_spec

/-- The map of a move commutes with the discs. -/
theorem MoveInputs.comm :
    middleDifferential N m a β w Jaβ * secondCornerMap N m a β β' w T τ =
      secondCornerMap N m a β β' w T τ * middleDifferential N m a β' w Jaβ' :=
  middleDifferential_mul_secondCornerMap h.familyA h.family h.family' h.crossesAβ h.crosses
    h.crossesAβ' h.triangles h.cycleMove

/-- The identity of a move. -/
theorem MoveInputs.identity [Fintype (Gen a δ)] [Fintype (Gen δ β)] [Fintype (Gen δ β')] :
    secondCornerMap N m a δ β w K x * secondCornerMap N m a β β' w T τ +
        (AddMonoidAlgebra.single ℓ 1 : TwistedRing N m) • secondCornerMap N m a δ β' w K' x' =
      middleDifferential N m a δ w Ja *
          (Matrix.of fun y v => rectangleSum (twistedValue N m) a δ β β' w
            h.exists_rectangles.choose y x τ v) +
        (Matrix.of fun y v => rectangleSum (twistedValue N m) a δ β β' w h.exists_rectangles.choose
          y x τ v) *
          middleDifferential N m a β' w Jaβ' :=
  move_identity h.familyA h.familyD h.family h.family' h.crossesA h.crossesDβ h.crosses
    h.crossesAβ h.crossesDβ' h.crossesAβ' h.rectangles h.cycle h.cycleMove h.product

end Move

variable {x₀ : Gen δ β₀} {x₁ : Gen δ β₁} {x₂ : Gen δ β₂} {x₃ : Gen δ β₃}
  {τ₁ : Gen β₀ β₁} {τ₂ : Gen β₁ β₂} {τ₃ : Gen β₂ β₃} {ℓ : ZMod m}
  [Fintype (Gen a β₀)] [Fintype (Gen a β₁)] [Fintype (Gen a β₂)]
  [Fintype (Gen a β₃)] [Fintype (Gen β₀ β₁)] [Fintype (Gen β₁ β₂)] [Fintype (Gen β₂ β₃)]

/-- **The composite commutes with the discs.** -/
theorem SweepInputs.comm
    (h : SweepInputs N m a δ β₀ β₁ β₂ β₃ wz ww Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃
      K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ)
    (hE : middleDifferential N m a β₂ wz Ja₂ = middleDifferential N m a β₂ ww Ja₂) :
    middleDifferential N m a β₀ wz Ja₀ * sweepMap N m a β₀ β₁ β₂ β₃ wz ww T₁ T₂ T₃ τ₁ τ₂ τ₃ =
      sweepMap N m a β₀ β₁ β₂ β₃ wz ww T₁ T₂ T₃ τ₁ τ₂ τ₃ *
        middleDifferential N m a β₃ ww Ja₃ := by
  simp only [sweepMap]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (h.first N).comm,
    Matrix.mul_assoc _ (middleDifferential N m a β₁ wz Ja₁), (h.second N).comm, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (middleDifferential N m a β₂ wz Ja₂), hE, h.third.comm, ← Matrix.mul_assoc]

omit [Fintype (Gen a β₃)] [Fintype (Gen β₂ β₃)] in
/-- **The first two moves composed**, under any bound `N'`: the homotopy is shifted by the labels
when the last of the points is the first and the second map has label zero. -/
theorem SweepInputs.exists_identity₁₂ [Fintype (Gen a δ)] [Fintype (Gen δ β₀)] [Fintype (Gen δ β₁)]
    [Fintype (Gen δ β₂)] {x₀ : Gen δ β₀} {x₁ : Gen δ β₁} {x₂ : Gen δ β₂} {x₃ : Gen δ β₃}
    {ℓ : ZMod 0} (h : SweepInputs N 0 a δ β₀ β₁ β₂ β₃ wz ww Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂
      J₂₃ K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ)
    (hw : wz 0 = wz 2) (N' : ℕ) (hT : IsUntwisted (secondCornerMap N' 0 a β₁ β₂ wz T₂ τ₂)) :
    ∃ H : Matrix (Gen a δ) (Gen a β₂) (TwistedRing N' 0), IsShifted labelShift H ∧
      secondCornerMap N' 0 a δ β₀ wz K₀ x₀ *
            (secondCornerMap N' 0 a β₀ β₁ wz T₁ τ₁ * secondCornerMap N' 0 a β₁ β₂ wz T₂ τ₂) +
          (AddMonoidAlgebra.single 0 1 : TwistedRing N' 0) •
            secondCornerMap N' 0 a δ β₂ wz K₂ x₂ =
        middleDifferential N' 0 a δ wz Ja * H + H * middleDifferential N' 0 a β₂ wz Ja₂ := by
  have e := moveNull_comp (h.first N').identity (h.second N').identity (h.second N').comm
  rw [← AddMonoidAlgebra.one_def, one_mul, one_smul, one_smul] at e
  refine ⟨_, (IsShifted.mul ?_ hT).add ?_, by rwa [← AddMonoidAlgebra.one_def, one_smul]⟩
  · exact isShifted_rectangleSum hw fun y v => ((h.first N').rectangles.rectangles y x₀ τ₁ v).1
  · exact isShifted_rectangleSum hw fun y v => ((h.second N').rectangles.rectangles y x₁ τ₂ v).1

/-- A count at a corner is carried by a triangle of its multiplicity at the first point. -/
theorem exists_triangle_of_coefficientsAt {b c : Fin d → Circle → S} {w : Fin 3 → S}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hT : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : Gen b c} {x : Gen a b}
    {v : Gen a c} {n : ℤ} (hn : n < N)
    (hne : coefficientsAt (secondCornerMap N m a b c w K θ) x v n ≠ 0) :
    ∃ u : Weighted.Triangle a b c K x θ v, IsTriangleMultiplicity (w 0) u.1.1 n := by
  simp only [coefficientsAt, secondCornerMap, Matrix.of_apply, Weighted.triangleSum,
    triangleWeight] at hne
  rw [twistedCoeff_finsum (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hT.finite x θ v)) hn]
    at hne
  have hcard : Nat.card _ ≠ 0 := fun h0 => hne (by rw [h0, Nat.cast_zero])
  obtain ⟨u, hu, -⟩ := (Nat.card_ne_zero.1 hcard).1
  obtain ⟨f, -, hf⟩ := Plus.exists_triangleDomain ha hb hc u.1.1
  have hoff : ∀ {e : Fin d → Circle → S}, (∀ k, w 0 ∉ range (e k)) → w 0 ∉ circleSet e :=
    fun h hm => (mem_iUnion.1 hm).elim h
  have hf0 := hf _ (hoff fun k => (hT.off 0 k).1) (hoff fun k => (hT.off 0 k).2.1)
    (hoff fun k => (hT.off 0 k).2.2)
  have h0 := hT.nonneg x θ v u 0 _ ((hf0 _).2 rfl)
  refine ⟨u, (hf0 n).2 ?_⟩
  rw [← hu, triangleExponent, exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply,
    show Classical.epsilon _ = f (w 0) from (hf0 _).1 (Classical.epsilon_spec ⟨_, (hf0 _).2 rfl⟩),
    Int.toNat_of_nonneg h0]

omit [Fintype (Gen a β₀)] [Fintype (Gen a β₃)] [Fintype (Gen β₀ β₁)] [Fintype (Gen β₁ β₂)]
  [Fintype (Gen β₂ β₃)] in
/-- **The counts of the composite.**  When the first two moves have label zero, a count of the
composite below `N` is carried by triangles of the three moves, its multiplicity the sum of
theirs, the first two at `wz 0` and the third at `ww 0`. -/
theorem SweepInputs.exists_triangles_of_coefficientsAt
    (h : SweepInputs N m a δ β₀ β₁ β₂ β₃ wz ww Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃
      K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ)
    (hT₁ : IsUntwisted (secondCornerMap N m a β₀ β₁ wz T₁ τ₁))
    (hT₂ : IsUntwisted (secondCornerMap N m a β₁ β₂ wz T₂ τ₂)) {x : Gen a β₀} {v : Gen a β₃}
    {n : ℤ} (hn : n < N)
    (hne : coefficientsAt (sweepMap N m a β₀ β₁ β₂ β₃ wz ww T₁ T₂ T₃ τ₁ τ₂ τ₃) x v n ≠ 0) :
    ∃ (y₁ : Gen a β₁) (y₂ : Gen a β₂) (u₁ : Weighted.Triangle a β₀ β₁ T₁ x τ₁ y₁)
      (u₂ : Weighted.Triangle a β₁ β₂ T₂ y₁ τ₂ y₂) (u₃ : Weighted.Triangle a β₂ β₃ T₃ y₂ τ₃ v)
      (n₁ n₂ n₃ : ℤ), IsTriangleMultiplicity (wz 0) u₁.1.1 n₁ ∧
        IsTriangleMultiplicity (wz 0) u₂.1.1 n₂ ∧ IsTriangleMultiplicity (ww 0) u₃.1.1 n₃ ∧
        n₁ + n₂ + n₃ = n := by
  rw [coefficientsAt, sweepMap, ← convolve_twistedCoeff_left (isUntwisted_mul hT₁ hT₂) _ 0 x v hn,
    convolve, finsum_eq_sum_of_fintype] at hne
  obtain ⟨y₂, -, hy₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨k, hk, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy₂
  rw [Finset.mem_Icc] at hk
  have hk₁ := left_ne_zero_of_mul hk₀
  rw [coefficientsAt, ← convolve_twistedCoeff_left hT₁ _ 0 x y₂ (by omega), convolve,
    finsum_eq_sum_of_fintype] at hk₁
  obtain ⟨y₁, -, hy₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk₁
  obtain ⟨j, hj, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy₁
  rw [Finset.mem_Icc] at hj
  obtain ⟨u₁, hu₁⟩ := exists_triangle_of_coefficientsAt h.third.familyA (h.first N).family
    (h.first N).family' (h.first N).triangles (by omega) (left_ne_zero_of_mul hj₀)
  obtain ⟨u₂, hu₂⟩ := exists_triangle_of_coefficientsAt h.third.familyA (h.second N).family
    (h.second N).family' (h.second N).triangles (by omega) (right_ne_zero_of_mul hj₀)
  obtain ⟨u₃, hu₃⟩ := exists_triangle_of_coefficientsAt h.third.familyA h.third.family
    h.third.family' h.third.triangles (by omega) (right_ne_zero_of_mul hk₀)
  exact ⟨y₁, y₂, u₁, u₂, u₃, j, k - j, n - k, hu₁, hu₂, hu₃, by ring⟩

omit [Fintype (Gen a β₀)] [Fintype (Gen a β₂)] [Fintype (Gen a β₃)] [Fintype (Gen β₀ β₁)]
  [Fintype (Gen β₁ β₂)] [Fintype (Gen β₂ β₃)] in
/-- The composite of the first two moves has the same counts below two bounds. -/
theorem SweepInputs.coefficientsAt_mul_bound {ℓ : ZMod 0}
    {x₀ : Gen δ β₀} {x₁ : Gen δ β₁} {x₂ : Gen δ β₂} {x₃ : Gen δ β₃}
    (h : SweepInputs N 0 a δ β₀ β₁ β₂ β₃ wz ww Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃
      K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ) {N' : ℕ}
    (hT₁ : ∀ N : ℕ, IsUntwisted (secondCornerMap N 0 a β₀ β₁ wz T₁ τ₁)) (x : Gen a β₀)
    (z : Gen a β₂) {n : ℤ} (hn : n < N) (hn' : n < N') :
    coefficientsAt (secondCornerMap N' 0 a β₀ β₁ wz T₁ τ₁ *
        secondCornerMap N' 0 a β₁ β₂ wz T₂ τ₂) x z n =
      coefficientsAt (secondCornerMap N 0 a β₀ β₁ wz T₁ τ₁ *
        secondCornerMap N 0 a β₁ β₂ wz T₂ τ₂) x z n := by
  simp only [coefficientsAt]
  rw [← convolve_twistedCoeff_left (hT₁ N') _ 0 x z hn',
    ← convolve_twistedCoeff_left (hT₁ N) _ 0 x z hn]
  exact convolve_congr_of_nonneg (fun x y k _ hk => twistedCoeff_secondCornerMap_bound
      (fun x v => (h.first N').triangles.finite x τ₁ v)
      (fun x v => (h.first N).triangles.finite x τ₁ v) x y (hk.trans_lt hn')
      (hk.trans_lt hn) 0)
    (fun x y k _ hk => twistedCoeff_secondCornerMap_bound
      (fun x v => (h.second N').triangles.finite x τ₂ v)
      (fun x v => (h.second N).triangles.finite x τ₂ v) x y (hk.trans_lt hn')
      (hk.trans_lt hn) 0) x z

/-- **The homotopy of a sweep on a class.**  The labels `l` of the generators in the part `good` of
the class grade the discs at both readings, and below `N` the counts at the first corner are read
at `wz` moved by the labels and those at the last at `ww`: their readings agree at the corner
between, so the composite after the first counts is homotopic to the last ones. -/
theorem SweepInputs.exists_null [Fintype (Gen a δ)] [Fintype (Gen δ β₀)] [Fintype (Gen δ β₁)]
    [Fintype (Gen δ β₂)] [Fintype (Gen δ β₃)]
    {x₀ : Gen δ β₀} {x₁ : Gen δ β₁} {x₂ : Gen δ β₂} {x₃ : Gen δ β₃} {ℓ : ZMod 0}
    (h : SweepInputs N 0 a δ β₀ β₁ β₂ β₃ wz ww Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃
      K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ x₀ x₁ x₂ x₃ τ₁ τ₂ τ₃ ℓ)
    (hw : wz 0 = wz 2) {N' : ℕ} (hN' : N ≤ N')
    (hT₁ : ∀ N : ℕ, IsUntwisted (secondCornerMap N 0 a β₀ β₁ wz T₁ τ₁))
    (hT₂ : ∀ N : ℕ, IsUntwisted (secondCornerMap N 0 a β₁ β₂ wz T₂ τ₂))
    (hT₃ : IsUntwisted (secondCornerMap N 0 a β₂ β₃ ww T₃ τ₃))
    (hE₂ : IsUntwisted (middleDifferential N' 0 a β₂ wz Ja₂))
    (hE₂' : IsUntwisted (middleDifferential N 0 a β₂ ww Ja₂))
    (hE₃ : IsUntwisted (middleDifferential N 0 a β₃ ww Ja₃))
    (hE : middleDifferential N 0 a β₂ wz Ja₂ = middleDifferential N 0 a β₂ ww Ja₂)
    {cls good : Gen a δ → Prop} {l : Gen a δ → ZMod 0}
    (hroom : ∀ x, cls x → good x → (N : ℤ) + labelShift (l x) ≤ N')
    (hD : ∀ x x' j, good x → (middleDifferential N' 0 a δ wz Ja x x').coeff j ≠ 0 →
      good x' ∧ j = l x - l x')
    (hD' : ∀ x x' j, good x → (middleDifferential N 0 a δ ww Ja x x').coeff j ≠ 0 →
      good x' ∧ j = l x - l x')
    {c : Gen a δ → Gen a δ → ℤ → ZMod 2}
    (hc : ∀ x x', cls x → good x → ∀ n < (N : ℤ),
      c x x' n = twistedCoeff N' (n + labelShift (l x - l x')) (l x - l x')
        (middleDifferential N' 0 a δ wz Ja x x'))
    (hc' : ∀ x x', cls x → good x → ∀ n < (N : ℤ),
      c x x' n = twistedCoeff N n (l x - l x') (middleDifferential N 0 a δ ww Ja x x'))
    (hgood : ∀ x x', ¬ good x → good x' → ∀ n < (N : ℤ), c x x' n = 0)
    (hcls : ∀ x x', cls x → ∀ n < (N : ℤ), c x x' n ≠ 0 → cls x')
    {f : Gen a δ → Gen a β₀ → ℤ → ZMod 2} {f' : Gen a δ → Gen a β₃ → ℤ → ZMod 2}
    (hf : ∀ x y, cls x → good x → ∀ n < (N : ℤ), f x y n =
      twistedCoeff N' (n + labelShift (l x)) (l x) (secondCornerMap N' 0 a δ β₀ wz K₀ x₀ x y))
    (hf₀ : ∀ x y, cls x → ¬ good x → ∀ n < (N : ℤ), f x y n = 0)
    (hmid : ∀ x y, good x → ∀ n < (N : ℤ),
      twistedCoeff N n (l x) (secondCornerMap N 0 a δ β₂ ww K₂ x₂ x y) =
        twistedCoeff N' (n + labelShift (l x)) (l x) (secondCornerMap N' 0 a δ β₂ wz K₂ x₂ x y))
    (hf' : ∀ x y, cls x → good x → ∀ n < (N : ℤ),
      f' x y n = twistedCoeff N n (l x - ℓ) (secondCornerMap N 0 a δ β₃ ww K₃ x₃ x y))
    (hf'₀ : ∀ x y, cls x → ¬ good x → ∀ n < (N : ℤ), f' x y n = 0) :
    ∃ K : {x // cls x} → Gen a β₃ → ℤ → ZMod 2, (∀ x z n, n < 0 → K x z n = 0) ∧
      ∀ (x : {x // cls x}) z, ∀ n < (N : ℤ),
        convolve (fun x : {x // cls x} => f x)
            (coefficientsAt (sweepMap N 0 a β₀ β₁ β₂ β₃ wz ww T₁ T₂ T₃ τ₁ τ₂ τ₃)) x z n +
          f' x z n =
          convolve (fun x x' : {x // cls x} => c x x') K x z n +
            convolve K (coefficientsAt (middleDifferential N 0 a β₃ ww Ja₃)) x z n := by
  classical
  obtain ⟨H, hH, hid⟩ := h.exists_identity₁₂ hw N' (hT₂ N')
  set g : Gen a δ → Gen a β₂ → ℤ → ZMod 2 := fun x y n =>
    if good x then twistedCoeff N n (l x) (secondCornerMap N 0 a δ β₂ ww K₂ x₂ x y) else 0 with hg
  obtain ⟨K, -, hK⟩ := exists_null_of_moves (isUntwisted_mul (hT₁ N') (hT₂ N')) hE₂ hid
    (isShifted_middleDifferential hw fun x x' => ((h.first N').rectangles.discs_ab x x').1)
    (isShifted_secondCornerMap hw fun x v => ((h.first N').rectangles.triangles₁ x x₀ v).1) hH
    hroom hD hc hgood hcls hf hf₀ (fh := g)
    (fun x y _ hx n hn => by rw [sub_zero, ← hmid x y hx n hn]; exact if_pos hx)
    (fun x y _ hx n _ => if_neg hx)
  have h0 : ∀ {X Y : Type _} [Fintype X] [Fintype Y] (M : Matrix X Y (TwistedRing N 0)),
      IsShifted (0 : ZMod 0 →+ ℤ) M := fun M x y n j _ hj =>
    twistedCoeff_of_neg (by simpa using hj) _ _
  obtain ⟨K', -, hK'⟩ := exists_null_of_moves (σ := (0 : ZMod 0 →+ ℤ)) (N₀ := (N : ℤ)) hT₃ hE₃
    h.third.identity (h0 _) (h0 _) (h0 _) (cls := cls) (good := good) (ℓ := l)
    (fun x _ _ => by simp) hD' (fun x x' hx hx' n hn => by
      simpa only [AddMonoidHom.zero_apply, add_zero] using hc' x x' hx hx' n hn) hgood hcls
    (fz := g) (fun x y _ hx n _ => by
      simp only [AddMonoidHom.zero_apply, add_zero, g, if_pos hx])
    (fun x y _ hx n _ => if_neg hx)
    (fun x y hx hx' n hn => by
      simpa only [AddMonoidHom.zero_apply, add_zero] using hf' x y hx hx' n hn) hf'₀
  have hbound : ∀ {n : ℤ}, n < N → n < (N' : ℤ) := fun hn => hn.trans_le (by exact_mod_cast hN')
  have hcomm : ∀ v v', ∀ n < (N : ℤ),
      convolve (coefficientsAt (middleDifferential N' 0 a β₂ wz Ja₂))
          (coefficientsAt (secondCornerMap N 0 a β₂ β₃ ww T₃ τ₃)) v v' n =
        convolve (coefficientsAt (secondCornerMap N 0 a β₂ β₃ ww T₃ τ₃))
          (coefficientsAt (middleDifferential N 0 a β₃ ww Ja₃)) v v' n := fun v v' n hn => by
    rw [convolve_congr_of_nonneg (a' := coefficientsAt (middleDifferential N 0 a β₂ ww Ja₂))
      (fun x y k _ hk => by
        rw [← hE]
        exact twistedCoeff_middleDifferential_bound
          (fun x y => (h.second N').triangles.finite_ac x y)
          (fun x y => (h.second N).triangles.finite_ac x y) x y (hbound (hk.trans_lt hn))
          (hk.trans_lt hn) 0)
      (fun _ _ _ _ _ => rfl) v v']
    exact (convolve_twistedCoeff_left hE₂' _ 0 v v' hn).trans
      ((congrArg (fun M => twistedCoeff N n 0 (M v v')) h.third.comm).trans
        (convolve_twistedCoeff_right _ hE₃ 0 v v' hn).symm)
  set L : {x // cls x} → Gen a β₃ → ℤ → ZMod 2 :=
    convolve K (coefficientsAt (secondCornerMap N 0 a β₂ β₃ ww T₃ τ₃)) + K'
  refine ⟨fun x z n => if n < 0 then 0 else L x z n, fun _ _ _ hn => if_pos hn,
    fun x z n hn => ?_⟩
  have hL : ∀ x z k, 0 ≤ k → L x z k = if k < 0 then 0 else L x z k :=
    fun x z k hk => (if_neg hk.not_gt).symm
  refine Eq.trans ?_ ((convolve_null_comp hK hK' hcomm x z hn).trans (congrArg₂ (· + ·)
    (convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl) (fun x v k hk _ => hL x v k hk) x z)
    (convolve_congr_of_nonneg (fun x v k hk _ => hL x v k hk) (fun _ _ _ _ _ => rfl) x z)))
  refine congrArg (· + _) (convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl) ?_ x z)
  intro v v' k _ hk
  refine (convolve_twistedCoeff_right _ hT₃ 0 v v' (hk.trans_lt hn)).symm.trans ?_
  exact convolve_congr_of_nonneg (fun x y j _ hj =>
      (h.coefficientsAt_mul_bound hT₁ x y (hj.trans_lt (hk.trans_lt hn))
        (hbound (hj.trans_lt (hk.trans_lt hn)))).symm)
    (fun _ _ _ _ _ => rfl) v v'

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
