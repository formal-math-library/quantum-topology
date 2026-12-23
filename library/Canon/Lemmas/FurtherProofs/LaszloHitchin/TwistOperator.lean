/-
The operators on the vacuum modules that give the twists by central characters.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.MovingFrames
import Canon.Lemmas.FurtherProofs.LaszloHitchin.MovingLoops
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio

/-!
# Twists on the vacuum modules

The bundle of a representation with values in the centre has a frame off the marked point.  An
automorphism of the vacuum module over the inverse of its expansion carries vacua to vacua, and the
values at the words that glue a bundle to those at the words that glue its twist.  It is flat for
the projective connection of the vacua.

## Main result

* `LaszloHitchin.exists_twistOperator`
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute Set
open CFT CFT.Propagation FarTopology.ConformalBlocks LieAlgebra LieAlgebra.AffineLaurent
  LieAlgebra.SpecialLinear LaszloLoops LaszloVacuum FurtherProofs.LaszloSection
open Matrix (SpecialLinearGroup)
open scoped ContDiff MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloHitchin

variable {g N : ℕ}

/-- There is a representation with given values in the centre at the generators. -/
theorem exists_rep_eq_specialUnitaryCentre [NeZero N] (χ : Fin g × Fin 2 → ZMod N) :
    ∃ ρ : Rep g N, ∀ x, ρ.1 (some x) = (specialUnitaryCentre N (χ x)).1 := by
  have h0 : specialUnitaryCentre N 0 = 1 := by
    have h1 := specialUnitaryCentre_add (n := N) 0 0
    rw [add_zero] at h1
    exact left_eq_mul.1 h1
  let a : Option (Fin g × Fin 2) → Subgroup.center (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    fun o => o.elim 1 fun x => specialUnitaryCentre N (χ x)
  have h1 : FreeGroup.lift (fun o => (a o).1) = (Subgroup.subtype _).comp (FreeGroup.lift a) :=
    FreeGroup.ext_hom _ _ fun o => by simp
  have h2 : (FreeGroup.lift a).comp (FreeGroup.map some) = FreeGroup.lift fun x => a (some x) :=
    FreeGroup.ext_hom _ _ fun x => by simp
  refine ⟨⟨fun o => (a o).1, fun r hr => ?_, congrArg Subtype.val h0.symm⟩, fun x => rfl⟩
  suffices FreeGroup.lift a r = 1 by rw [h1, MonoidHom.comp_apply, this, map_one]
  obtain rfl | ⟨x, rfl⟩ := hr
  · rw [map_mul, ← MonoidHom.comp_apply (FreeGroup.lift a), h2, lift_surfaceWord_comm fun a b =>
      Subtype.ext (Subgroup.mem_center_iff.1 b.2 a.1), one_mul, map_inv, FreeGroup.lift_apply_of,
      inv_eq_one]
    rfl
  · simp [a]

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
  {w : List (RootFactor N)} {r : ℝ} {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}
  {P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} {T : List (SeriesFactor N)}

/-- **The automorphisms over the inverse of the frame of a central representation carry vacua to
vacua.** -/
theorem comp_seriesOperator_mem_vacuaFibre [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hh : IsTeichmullerPoint h) (hR : ∀ x, ∃ e : ℂ, R x = e • 1)
    (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hP : IsMatrixExpansion P.1 fun s => A (Complex.I + s)) (hT : seriesMatrix T = P⁻¹) {K : ℕ}
    {φ : Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h)) :
    φ ∘ₗ (seriesOperator hN K T).toLinearMap ∈ vacuaFibre hN K (mirrorMarking h) := by
  refine (Submodule.mem_dualAnnihilator _).2 fun u hu => ?_
  induction hu using Submodule.span_induction with
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul a u _ hu => rw [map_smul, hu, smul_zero]
  | mem u hu =>
    obtain ⟨x, f, c, u, hf, hc, rfl⟩ := hu
    set X := x.1.map fun a => a • c
    have hX : (vacuumRep hN K).toLieHom (loop _ _ (c ⊗ₜ x)) = matrixAction (vacuumRep hN K) X := by
      rw [← matrixLoop_map]
      rfl
    have h1 := apply_matrixAction (isLoopOperator_seriesOperator hN K T) X u
    rw [hT, inv_inv] at h1
    let G : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => (A z).adjugate * f z • x.1 * A z
    have hG : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => G z i j := fun i j => by
      refine ⟨?_, fun y z hz => congrFun (congrFun ?_ i) j⟩
      · have h2 := differentiableOn_adjugate hAB.isHolomorphicOffOrbit
        simp only [G, IsHolomorphicOffOrbit, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun k _ =>
          (h2 i k).fun_mul (hf.1.mul_const _)).fun_mul (hAB.isHolomorphicOffOrbit l j)
      · have hz' : ((markedGenerator (mirrorMarking h) y • z : UpperHalfPlane) : ℂ) ∉
            markedOrbit (mirrorMarking h) := fun hm =>
          hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some y)) z).1 hm)
        have hR1 : (R y).adjugate * R y = 1 := by
          have h2 := hAB.det_eq_one _ hz'
          rw [hAB.map_generator y z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at h2
          rw [Matrix.adjugate_mul, h2, one_smul]
        obtain ⟨e, he⟩ := hR y
        have hR2 : f z • x.1 * R y = R y * f z • x.1 := by
          rw [he, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
        simp only [G]
        rw [hAB.map_generator y z hz, hf.2 y z hz, Matrix.adjugate_mul_distrib]
        calc _ = (A z).adjugate * (R y).adjugate * (f z • x.1 * R y) * A z := by
              simp only [mul_assoc]
          _ = (A z).adjugate * ((R y).adjugate * R y) * f z • x.1 * A z := by
              rw [hR2]
              simp only [mul_assoc]
          _ = _ := by rw [hR1, mul_one]
    have hGX : IsMatrixExpansion ((P⁻¹).1 * X * P.1) fun s => G (Complex.I + s) := by
      rw [show (P⁻¹).1 = P.1.adjugate from Matrix.SpecialLinearGroup.coe_inv P]
      refine (hP.adjugate.mul (F' := fun s => f (Complex.I + s) • x.1) fun i j =>
        (hc.smul_series (x.1 i j)).of_eventuallyEq (.of_forall fun s => ?_)).mul hP
      exact mul_comm _ _
    have h2 : conjugationResidue P⁻¹ X = 0 := by
      have h3 := conjugationResidue_mul P⁻¹ P ((P⁻¹).1 * X * P.1)
      have h4 : P.1 * (P⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel P)
      have h5 : P.1 * ((P⁻¹).1 * X * P.1) * (P⁻¹).1 = X := by
        rw [show P.1 * ((P⁻¹).1 * X * P.1) * (P⁻¹).1 = P.1 * (P⁻¹).1 * X * (P.1 * (P⁻¹).1) by
          simp only [mul_assoc], h4, one_mul, mul_one]
      rw [h5, conjugationResidue_eq_zero_of_isRegular hg hh hAB hP hG hGX, add_zero,
        inv_mul_cancel] at h3
      rw [← h3, conjugationResidue, show (1 : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)).1 = 1
        from rfl, eulerMatrix_one, mul_zero, zero_mul, Matrix.trace_zero, HahnSeries.coeff_zero]
    rw [LinearMap.comp_apply, hX, LinearEquiv.coe_coe, h1, h2, mul_zero, zero_smul, add_zero]
    exact apply_matrixAction_eq_zero hN hφ hG hGX _

/-- The frame of a gluing has an expansion at the marked point. -/
theorem exists_isFrameExpansion (hr : 0 < r) (hAB : IsGluingData (mirrorMarking h) R w r A B) :
    ∃ P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ), IsFrameExpansion h R w P ∧
      IsMatrixExpansion P.1 fun s => A (Complex.I + s) := by
  choose c hc _ using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    ((hAB.differentiableOn_disc i j).analyticAt (Metric.ball_mem_nhds 0 hr))
  have hexp : IsMatrixExpansion (Matrix.of c) B := hc
  have hdet : (Matrix.of c).det = 1 := by
    refine hexp.det.eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
      expansionPairs.one_mem ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)] with s hs
    exact (hAB.det_disc s hs).symm
  let D : SpecialLinearGroup (Fin N) (LaurentSeries ℂ) := ⟨Matrix.of c, hdet⟩
  have hP : IsMatrixExpansion (D * (wordSeries w)⁻¹).1 fun s => A (Complex.I + s) := by
    have h1 := hexp.mul (isMatrixExpansion_loopMatrix w).adjugate
    rw [← Matrix.SpecialLinearGroup.coe_inv] at h1
    refine fun i j => (h1 i j).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
      with s hs hs'
    rw [hAB.eq_mul s hs' hs, mul_assoc, Matrix.mul_adjugate, LaszloLoops.det_loopMatrix, one_smul,
      mul_one]
  exact ⟨_, ⟨r, A, B, hr, hAB, hP⟩, hP⟩

/-- **The values of the vacua at the words of a bundle and of its twist.** -/
theorem exists_forall_apply_twist [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    (hR : ∀ x, ∃ e : ℂ, R x = e • 1) (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hP : IsMatrixExpansion P.1 fun s => A (Complex.I + s)) (hT : seriesMatrix T = P⁻¹)
    {S S' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w₁ w₂ : List (RootFactor N)}
    (h₁ : IsGluingOf (mirrorMarking h) S w₁) (h₂ : IsGluingOf (mirrorMarking h) S' w₂)
    (hS : ∀ x, S' x = R x * S x) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
      φ (seriesOperator hN K T (loopOrbitVector hN K w₁)) =
        b ^ K * φ (loopOrbitVector hN K w₂) := by
  obtain ⟨r₁, hr₁, A₁, B₁, hAB₁⟩ := exists_isGluingData hg hh h₁
  obtain ⟨r₂, hr₂, A₂, B₂, hAB₂⟩ := exists_isGluingData hg hh h₂
  obtain ⟨P₁, hP₁, hA₁⟩ := exists_isFrameExpansion hr₁ hAB₁
  obtain ⟨P₂, hP₂, hA₂⟩ := exists_isFrameExpansion hr₂ hAB₂
  obtain ⟨X, _, _, Z, _, _, _, hZ⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨Q, hpt, hco⟩ := hZ.exists_insertionData Unit
  let G : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => (A z).adjugate * (A₁ z).adjugate * A₂ z
  have hG : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => G z i j := fun i j => by
    refine ⟨?_, fun x z hz => congrFun (congrFun ?_ i) j⟩
    · have h1 := differentiableOn_adjugate hAB.isHolomorphicOffOrbit
      have h2 := differentiableOn_adjugate hAB₁.isHolomorphicOffOrbit
      simp only [G, IsHolomorphicOffOrbit, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun k _ =>
        (h1 i k).fun_mul (h2 k l)).fun_mul (hAB₂.isHolomorphicOffOrbit l j)
    · have hz' : ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) ∉
          markedOrbit (mirrorMarking h) := fun hm =>
        hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
      have h1 : ∀ {R A : Matrix (Fin N) (Fin N) ℂ}, (R * A).det = 1 → A.det = 1 →
          R.adjugate * R = 1 := fun h1 h2 => by
        rw [Matrix.det_mul, h2, mul_one] at h1
        rw [Matrix.adjugate_mul, h1, one_smul]
      have hR1 := h1 (hAB.map_generator x z hz ▸ hAB.det_eq_one _ hz') (hAB.det_eq_one z hz)
      have hS1 := h1 (hAB₁.map_generator x z hz ▸ hAB₁.det_eq_one _ hz') (hAB₁.det_eq_one z hz)
      obtain ⟨e, he⟩ := hR x
      have hR2 : ∀ M : Matrix (Fin N) (Fin N) ℂ, M * R x = R x * M := fun M => by
        rw [he, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
      simp only [G]
      rw [hAB.map_generator x z hz, hAB₁.map_generator x z hz, hAB₂.map_generator x z hz, hS,
        Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
      calc _ = (A z).adjugate * (R x).adjugate * ((A₁ z).adjugate * (S x).adjugate * R x) *
            S x * A₂ z := by simp only [mul_assoc]
        _ = (A z).adjugate * ((R x).adjugate * R x) * (A₁ z).adjugate *
            ((S x).adjugate * S x) * A₂ z := by rw [hR2]; simp only [mul_assoc]
        _ = _ := by rw [hR1, hS1, mul_one, mul_one]
  have hGM : IsMatrixExpansion (P⁻¹ * P₁⁻¹ * P₂).1 fun s => G (Complex.I + s) := by
    have h1 := (hP.adjugate.mul hA₁.adjugate).mul hA₂
    rwa [← Matrix.SpecialLinearGroup.coe_inv, ← Matrix.SpecialLinearGroup.coe_inv] at h1
  obtain ⟨T', hT', a, ha, hφ⟩ := exists_forall_apply_seriesOperator hN Q fun i j =>
    (hZ.mem_expansions_iff (mirrorMarking_centre hh) hpt (.of_forall hco) _).2 ⟨_, hG i j, hGM i j⟩
  obtain ⟨a', ha', hv⟩ := exists_forall_seriesOperator_eq hN
    (w := T ++ w₁.map monomialFactor) (w' := T' ++ w₂.map monomialFactor) (by
      rw [seriesMatrix_append, seriesMatrix_append, hT, hT']
      have h1 : (P⁻¹ * seriesMatrix (w₁.map monomialFactor))⁻¹ *
          (P⁻¹ * P₁⁻¹ * P₂ * seriesMatrix (w₂.map monomialFactor)) =
            (P₁ * wordSeries w₁)⁻¹ * (P₂ * wordSeries w₂) := by
        simp only [wordSeries]
        group
      rw [h1]
      exact mul_mem (inv_mem hP₁.mul_wordSeries_mem) hP₂.mul_wordSeries_mem)
  simp only [seriesOperator_append, ← loopOrbitVector_eq] at hv
  refine ⟨(a * a')⁻¹, inv_ne_zero (mul_ne_zero ha ha'), fun K φ hφK => ?_⟩
  rw [hφ K φ ((hZ.mem_vacuaFibre_iff (mirrorMarking_centre hh) hpt (.of_forall hco) hN K φ).1 hφK)
    (loopOrbitVector hN K w₂), hv, map_smul, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow,
    ← mul_pow, mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha ha'), one_pow, one_mul]

/-- A family that agrees on the set of parameters with one family and off it with another one. -/
theorem isMatrixFamily_of_eq {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {n : WithTop ℕ∞}
    {J : Set T} {X Y Z : T → Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hY : IsMatrixFamily n J Y)
    (hZ : IsMatrixFamily n J Z) (hXY : ∀ s ∈ J, X s = Y s) (hXZ : ∀ s ∉ J, X s = Z s) :
    IsMatrixFamily n J X := fun i j => by
  obtain ⟨a, ha⟩ := (hY i j).2
  obtain ⟨b, hb⟩ := (hZ i j).2
  refine ⟨fun k => ((hY i j).1 k).congr fun s hs => congrArg (fun X => (X i j).coeff k) (hXY s hs),
    min a b, fun s k hk => ?_⟩
  by_cases hs : s ∈ J
  · exact (congrArg (fun X => (X i j).coeff k) (hXY s hs)).trans (ha s k (lt_min_iff.1 hk).1)
  · exact (congrArg (fun X => (X i j).coeff k) (hXZ s hs)).trans (hb s k (lt_min_iff.1 hk).2)

/-- The expansion of the derivative of the frames along a vector field. -/
theorem isMatrixExpansion_frameVelocity {A : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ} {t : ℝ}
    (hP : IsMatrixExpansion P.1 fun s => A t (Complex.I + s))
    (hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (A t) (Complex.I + s))
    (hd' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i j,
      DifferentiableAt ℝ (fun τ => A τ (Complex.I + s) i j) t)
    {P' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)} (hP' : ∀ i j, (P' i j).IsExpansionAtZero
      fun s => fderiv ℝ (fun τ => A τ (Complex.I + s) i j) t 1)
    {v : ℂ → ℂ} {ℓ : LaurentSeries ℂ} (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) :
    IsMatrixExpansion ((P⁻¹).1 * (P' + Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
      eulerMatrix P.1)) fun s => (A t (Complex.I + s)).adjugate *
        (deriv (fun τ => A τ (Complex.I + s)) t + v (Complex.I + s) •
          deriv (A t) (Complex.I + s)) := by
  rw [show (P⁻¹).1 = P.1.adjugate from Matrix.SpecialLinearGroup.coe_inv P]
  refine hP.adjugate.mul fun i j => ?_
  have h1 := ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series hℓ).mul_series
    (hP i j).eulerDerivation
  have h2 := (hP' i j).add_series h1
  rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
  refine h2.of_eventuallyEq ?_
  filter_upwards [hd, hd', self_mem_nhdsWithin] with s hs hs' hs0
  have h3 : HasDerivAt (fun τ => A τ (Complex.I + s))
      (Matrix.of fun i j => fderiv ℝ (fun τ => A τ (Complex.I + s) i j) t 1) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hs' i j).hasFDerivAt.hasDerivAt
  have h4 : ∀ i, HasDerivAt (fun z => A t z i) (deriv (A t) (Complex.I + s) i) (Complex.I + s) :=
    hasDerivAt_pi.1 hs.hasDerivAt
  have h5 : deriv (fun s => A t (Complex.I + s) i j) s = deriv (A t) (Complex.I + s) i j := by
    rw [deriv_comp_const_add (f := fun z => A t z i j), (hasDerivAt_pi.1 (h4 i) j).deriv]
  have h6 : deriv (fun τ => A τ (Complex.I + s)) t i j =
      fderiv ℝ (fun τ => A τ (Complex.I + s) i j) t 1 := congrFun (congrFun h3.deriv i) j
  change _ + 1 * s ^ (-1 : ℤ) * v (Complex.I + s) *
      (s * deriv (fun s => A t (Complex.I + s) i j) s) =
    deriv (fun τ => A τ (Complex.I + s)) t i j +
      v (Complex.I + s) * deriv (A t) (Complex.I + s) i j
  rw [h5, h6, one_mul, _root_.zpow_neg_one, mul_mul_mul_comm, inv_mul_cancel₀ hs0, one_mul]

/-- **Twists on the vacuum modules** along a path of curves. -/
theorem exists_twistOperator (hg : 2 ≤ g) (hN : 2 ≤ N)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (χ : Fin g × Fin 2 → ZMod N) (t : ℝ) :
    ∃ Θ : ∀ K : ℕ, ℝ → Module.End ℂ (vacuumModule hN K),
      (∀ᶠ τ in 𝓝 t, ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking (c τ)),
        φ ∘ₗ Θ K τ ∈ vacuaFibre hN K (mirrorMarking (c τ))) ∧
      (∀ᶠ τ in 𝓝 t, ∀ (ρ ρ' : Rep g N) (w w' : List (RootFactor N)), Glues (c τ) ρ w →
        Glues (c τ) ρ' w' → QuantumModuli.IsTwist χ ρ.toModuli ρ'.toModuli →
          ∃ b : ℂ, b ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking (c τ)),
            φ (Θ K τ (loopOrbitVector hN K w)) = b ^ K * φ (loopOrbitVector hN K w')) ∧
      ∀ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift (fun τ => mirrorMarking (c τ)) t v →
        ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) → ∃ b : ℂ, ∀ (K : ℕ)
          (Φ : ℝ → Dual ℂ (vacuumModule hN K)) (a : ℂ),
          (∀ᶠ τ in 𝓝 t, Φ τ ∈ vacuaFibre hN K (mirrorMarking (c τ))) →
          (∀ u, HasDerivAt (fun τ => Φ τ u)
            (Φ t (vectorFieldOperator hN K ℓ u) + a * Φ t u) t) →
          ∀ u, HasDerivAt (fun τ => Φ τ (Θ K τ u))
            (Φ t (Θ K t (vectorFieldOperator hN K ℓ u)) + (a + K * b) * Φ t (Θ K t u)) t := by
  classical
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_rep_eq_specialUnitaryCentre χ
  have hR : ∀ x, ∃ e : ℂ, ρ.value x = e • 1 := fun x => by
    obtain ⟨e, -, he⟩ := exists_centre_eq_smul (χ x)
    exact ⟨e, (congrArg Subtype.val (hρ x)).trans he⟩
  obtain ⟨L, r, A, B, hr, hL, hAB, hA, hB⟩ := exists_isGluingData_family (t₀ := t)
    (ρ := fun _ => ρ) hg (.of_forall hc.1) (fun x i k => (hc.2 x i k).contDiffAt)
    fun _ _ _ => contDiffAt_const
  obtain ⟨J, P, ht, hP, hJ, hAd, hP'⟩ := exists_frameFamily hr hL hAB hB 0
  -- loops with words, for all parameters
  let M : ℝ → SpecialLinearGroup (Fin N) (LaurentSeries ℂ) := fun s =>
    if s ∈ J then (P s)⁻¹ else wordSeries (wordAt L s)
  have hMJ : ∀ s ∈ J, M s = (P s)⁻¹ := fun s hs => if_pos hs
  have hM : IsMatrixFamily (0 + 1) J fun s => (M s).1 :=
    isMatrixFamily_of_eq hP.isMatrixFamily.inv (isMatrixFamily_wordSeries hP.contDiffOn)
      (fun s hs => congrArg Subtype.val (if_pos hs)) fun s hs => congrArg Subtype.val (if_neg hs)
  have hMw : ∀ s, (M s)⁻¹ * wordSeries (wordAt L s) ∈ regularLoops N := fun s => by
    by_cases hs : s ∈ J
    · rw [hMJ s hs, inv_inv]
      exact (hP.isFrameExpansion s hs).mul_wordSeries_mem
    · rw [show M s = _ from if_neg hs, inv_mul_cancel]
      exact one_mem _
  choose T _ hT using fun s => exists_word_of_forall_mem (F := ⊤) (M := M s) fun i j => trivial
  choose a ha hv using fun s => exists_forall_seriesOperator_eq hN (w := T s)
    (w' := (wordAt L s).map monomialFactor) (by rw [hT]; exact hMw s)
  refine ⟨fun K s => a s ^ K • (seriesOperator hN K (T s)).toLinearMap, ?_, ?_, ?_⟩
  · filter_upwards [hP.isOpen.mem_nhds ht] with τ hτ K φ hφ
    rw [LinearMap.comp_smul]
    exact Submodule.smul_mem _ _ (comp_seriesOperator_mem_vacuaFibre hg hN (hc.1 τ) hR (hJ τ hτ).1
      (hJ τ hτ).2 ((hT τ).trans (hMJ τ hτ)) hφ)
  · filter_upwards [hP.isOpen.mem_nhds ht] with τ hτ ρ₁ ρ₂ w₁ w₂ h₁ h₂ hχ
    obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hσ⟩ := hχ
    obtain ⟨b, hb, hφ⟩ := exists_forall_apply_twist hg hN (hc.1 τ) hR (hJ τ hτ).1 (hJ τ hτ).2
      ((hT τ).trans (hMJ τ hτ)) (glues_of_toModuli_eq hσ₁.symm h₁)
      (glues_of_toModuli_eq hσ₂.symm h₂) fun x => by
        rw [Rep.value, Rep.value, Rep.value, hσ, hρ]
        rfl
    refine ⟨a τ * b, mul_ne_zero (ha τ) hb, fun K φ hφK => ?_⟩
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, LinearEquiv.coe_coe, hφ K φ hφK, mul_pow,
      mul_assoc]
  · intro v ℓ hvl hℓ
    obtain ⟨b₁, hb₁⟩ := exists_vectorFieldOperator_seriesOperator hN (T t) ℓ
    have hn : ((0 : ℕ) : WithTop ℕ∞) + 1 ≠ 0 := by simp
    have hPP' : ((P t)⁻¹).1 * (P t).1 = 1 := congrArg Subtype.val (inv_mul_cancel (P t))
    have hMt : ((M t)⁻¹).1 = (P t).1 := by rw [hMJ t ht, inv_inv]
    obtain ⟨P', hPd⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen hn ht 1
    have hMd := (hPd.inv hP.isOpen hn ht hP.isMatrixFamily).congr_of_eventuallyEq
      (Q := fun s => (M s).1) (by
        filter_upwards [hP.isOpen.mem_nhds ht] with s hs using congrArg Subtype.val (hMJ s hs))
    refine ⟨conjugationResidue (P t) (((P t)⁻¹).1 * P') - transportForm t L (P t) 1 + b₁,
      fun K Φ α hΦ hΦd u => ?_⟩
    let Θ : ℝ → End ℂ (vacuumModule hN K) := fun s =>
      a s ^ K • (seriesOperator hN K (T s)).toLinearMap
    have h0 : ∀ s, Θ s (slHighestVector hN (vacuumWeight hN K)) =
        loopOrbitVector hN K (wordAt L s) := fun s =>
      (hv s K).symm.trans (loopOrbitVector_eq hN K _).symm
    have hΘ : ∀ s X u, Θ s (matrixAction (vacuumRep hN K) X u) =
        matrixAction (vacuumRep hN K) ((M s).1 * X * ((M s)⁻¹).1) (Θ s u) +
          (K * conjugationResidue (M s) X) • Θ s u := fun s X u => by
      have h1 := apply_matrixAction (isLoopOperator_seriesOperator hN K (T s)) X u
      rw [hT] at h1
      simp only [Θ, LinearMap.smul_apply, LinearEquiv.coe_coe, h1, smul_add, map_smul]
      rw [smul_comm (a s ^ K)]
    obtain ⟨h1, h2⟩ := hasWeakLineDerivAt_of_apply_matrixAction hN hP.isOpen hn ht hM hMd hΘ
      (b := K * (conjugationResidue (P t) (((P t)⁻¹).1 * P') - transportForm t L (P t) 1)) (by
        simp only [h0]
        exact loopOrbitVector_mem_finiteFamilies hN K hP.contDiffOn) (by
        simp only [h0]
        intro φ
        refine (congrArg (HasLineDerivAt ℝ _ · t 1) ?_).mp
          (hP.hasLineDerivAt_apply_mul hN hn ht hPd φ)
        change -(φ (matrixAction _ _ _) - K * conjugationResidue (P t) _ * _) - _ = _
        rw [hMt, Matrix.neg_mul, mul_assoc _ ((P t)⁻¹).1, hPP', mul_one, map_neg,
          LinearMap.neg_apply, map_add, map_neg, map_smul, smul_eq_mul]
        ring) u
    have h3 := hasLineDerivAt_apply_family hP.isOpen hn (φ := Φ)
      (φ' := fun v => Φ t (vectorFieldOperator hN K ℓ v) + α * Φ t v) ht
      (fun v => hasLineDerivAt_one_iff.2 (hΦd v)) h1 h2
    refine (hasLineDerivAt_one_iff.1 h3).congr_deriv ?_
    have h4 : vectorFieldOperator hN K ℓ (Θ t u) = Θ t (vectorFieldOperator hN K ℓ u) +
        matrixAction (vacuumRep hN K) (Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
          (eulerMatrix (M t).1 * ((M t)⁻¹).1)) (Θ t u) + (K * b₁) • Θ t u := by
      simp only [Θ, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul, hb₁, hT, smul_add]
      rw [smul_comm (a t ^ K)]
    have h5 : Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
        (eulerMatrix (M t).1 * ((M t)⁻¹).1) + -(((P t)⁻¹).1 * P' * ((P t)⁻¹).1) * ((M t)⁻¹).1 =
          -(((P t)⁻¹).1 * (P' + Matrix.scalar (Fin N) (HahnSeries.single (-1) 1 * ℓ) *
            eulerMatrix (P t).1)) := by
      have h6 : eulerMatrix ((P t)⁻¹).1 * (P t).1 = -(((P t)⁻¹).1 * eulerMatrix (P t).1) := by
        have h7 := eulerMatrix_mul ((P t)⁻¹).1 (P t).1
        rw [hPP', eulerMatrix_one] at h7
        exact eq_neg_of_add_eq_zero_left h7.symm
      have h7 := Matrix.scalar_commute (HahnSeries.single (-1) 1 * ℓ) (Commute.all _) ((P t)⁻¹).1
      rw [hMt, hMJ t ht, h6, Matrix.neg_mul, mul_assoc _ ((P t)⁻¹).1, hPP', mul_one, mul_add,
        ← mul_assoc ((P t)⁻¹).1 (Matrix.scalar _ _), ← h7.eq, Matrix.mul_neg, mul_assoc, neg_add,
        add_comm]
    have h6 : Φ t (matrixAction (vacuumRep hN K) (((P t)⁻¹).1 * (P' + Matrix.scalar (Fin N)
        (HahnSeries.single (-1) 1 * ℓ) * eulerMatrix (P t).1)) (Θ t u)) = 0 := by
      refine apply_matrixAction_eq_zero hN hΦ.self_of_nhds
        (isRegularOffOrbit_frameVelocity hg hc hAB hA hvl)
        (isMatrixExpansion_frameVelocity (hJ t ht).2 ?_ hAd (hP' 1 P' hPd) hℓ) _
      have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg (hc.1 t))
      rw [offMarked_mirrorHom hg (hc.1 t)] at hO
      obtain ⟨_, _, _, Z, _, _, _, hZ⟩ := exists_isUniformisation_mirrorMarking hg (hc.1 t)
      filter_upwards [hZ.eventually_notMem_markedOrbit] with s hs
      exact differentiableAt_of_entries fun i j =>
        ((hJ t ht).1.isHolomorphicOffOrbit i j).differentiableAt (hO.mem_nhds hs)
    have h7 := congrArg (fun X => Φ t (matrixAction (vacuumRep hN K) X (Θ t u))) h5
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, h6, neg_zero] at h7
    simp only [h4, map_add, map_smul, smul_eq_mul]
    linear_combination h7

end LaszloHitchin
