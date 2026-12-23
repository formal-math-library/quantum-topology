/-
Fields of linear maps of the fibres as operators of order zero.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Bounded
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended

/-!
# Fields of linear maps as operators of order zero

An operator on the smooth sections of a metric bundle over a closed manifold that is linear over the
smooth functions is a field of linear maps of the fibres, and it is bounded in every order of an
operator of Dirac type.  So is the commutator of an operator of first order with a field that
commutes with its symbol, such as the extended Hessian of the Chern-Simons function.

## Main definitions

* `FurtherProofs.InstantonKnot.IsFunctionLinear`: operators which are linear over the functions.
* `FurtherProofs.InstantonKnot.HasSymbol`: operators of order one with a given symbol.

## Main results

* `FurtherProofs.InstantonKnot.IsFunctionLinear.exists_field`: these are fields of linear maps.
* `FurtherProofs.InstantonKnot.IsFunctionLinear.isBoundedTerm`: they have order zero.
* `FurtherProofs.InstantonKnot.HasSymbol.isFunctionLinear_commutator`: commutators.
* `FurtherProofs.InstantonKnot.QuaternionBundle.hasSymbol_hessian`: the extended Hessian.
* `FurtherProofs.InstantonKnot.IsBoundedTerm.of_isDirac`: the order is the same for all operators
  of Dirac type.
-/

open Set Module Manifold Filter
open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {K : End ℝ (SmoothSection F)}

/-- The value of a smooth section at a point. -/
def SmoothSection.value (F : MetricBundle T V) (x : M) : SmoothSection F →ₗ[ℝ] V where
  toFun u := u x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator is linear over the smooth functions. -/
def IsFunctionLinear (K : End ℝ (SmoothSection F)) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ u v : SmoothSection F, (∀ x, v x = φ x • u x) →
    ∀ x, K v x = φ x • K u x

/-- **Operators which are linear over the functions** are fields of linear maps of the fibres. -/
theorem IsFunctionLinear.exists_field (hK : IsFunctionLinear K) :
    ∃ Y : M → V →ₗ[ℝ] V, ∀ u x, K u x = Y x (u x) := by
  have hloc (x : M) (v : SmoothSection F) (hv : ∀ᶠ y in 𝓝 x, v y = 0) : K v x = 0 := by
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hv
    have h := hK χ χ.contMDiff v 0 (fun y => by
      by_cases hy : y ∈ tsupport χ
      · rw [hχ hy, smul_zero]
        rfl
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
        rfl) x
    rw [map_zero, χ.eq_one, one_smul] at h
    exact h.symm
  set b := stdOrthonormalBasis ℝ V
  choose s hs hb using fun (x : M) j => F.exists_read_eventuallyEq (T.mem_source_index x) (b j)
  refine ⟨fun x => ∑ j, ((innerSL ℝ (s x j x)).toLinearMap).smulRight
    (K (.mk F (s x j) (hs x j)) x), fun u x => ?_⟩
  have hφ (j) : ContMDiff I 𝓘(ℝ) ∞ fun y => ⟪s x j y, u y⟫ := (hs x j).contMDiff_inner u.isSmooth
  let w (j) : SmoothSection F :=
    .mk F (fun y => ⟪s x j y, u y⟫ • s x j y) ((hs x j).smul (hφ j))
  have hw (y : M) : (∑ j, w j) y = ∑ j, ⟪s x j y, u y⟫ • s x j y :=
    map_sum (SmoothSection.value F y) w .univ
  have h := hloc x (u - ∑ j, w j) (by
    filter_upwards [eventually_all.2 fun j => hb x j] with y hy
    rw [SmoothSection.coe_sub, Pi.sub_apply, hw, sub_eq_zero]
    refine (F.turn (T.index x) y).injective ?_
    simp only [map_sum, map_smul]
    refine (b.sum_repr' (F.turn (T.index x) y (u y))).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_)
    have h1 : F.turn (T.index x) y (s x j y) = b j := hy j
    rw [← h1, LinearIsometryEquiv.inner_map_map])
  rw [map_sub, map_sum, SmoothSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h
  refine h.trans ((map_sum (SmoothSection.value F x) _ _).trans ?_)
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hK _ (hφ j) (.mk F (s x j) (hs x j)) (w j) (fun _ => rfl) x

/-- A field of linear maps of the fibres is linear over the functions. -/
theorem isFunctionLinear_of_field {Y : M → V →ₗ[ℝ] V} (hY : ∀ u x, K u x = Y x (u x)) :
    IsFunctionLinear K := fun φ _ u v hv x => by
  rw [hY, hY, hv, map_smul]

variable (F) in
/-- The operator `D` has order one with the symbol `σ`. -/
def HasSymbol (σ : Fin n → V →ₗ[ℝ] V) (D : End ℝ (SmoothSection F)) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∀ u v : SmoothSection F, (∀ x, v x = φ x • u x) →
    ∀ x, D v x = φ x • D u x + ∑ i, frameDeriv T.frame i φ x • σ i (u x)

/-- **Commutators** of an operator of order one with a field which commutes with its symbol are
linear over the functions. -/
theorem HasSymbol.isFunctionLinear_commutator {σ : Fin n → V →ₗ[ℝ] V}
    {D : End ℝ (SmoothSection F)} (hD : HasSymbol F σ D) {Y : M → V →ₗ[ℝ] V}
    (hY : ∀ u x, K u x = Y x (u x)) (hσ : ∀ i x p, Y x (σ i p) = σ i (Y x p)) :
    IsFunctionLinear (D ∘ₗ K - K ∘ₗ D) := fun φ hφ u v hv x => by
  have h1 := hD φ hφ (K u) (K v) (isFunctionLinear_of_field hY φ hφ u v hv) x
  have h2 := hD φ hφ u v hv x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, SmoothSection.coe_sub, Pi.sub_apply]
  rw [h1, hY (D v), h2, hY (D u), map_add, map_smul, map_sum]
  simp only [map_smul, hσ, hY u, smul_sub]
  abel

/-- **The symbol of the extended Hessian.** -/
theorem QuaternionBundle.hasSymbol_hessian {T : MetricFrame I M 3} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
    HasSymbol F.imaginaryPairs (fun i => (hessianMap i).restrict (hessianSymbol_mem i))
      (F.hessian hA) := fun φ hφ u v hv x => by
  refine Subtype.ext ?_
  have hu : (F.prod F.forms).IsDiffAt (fun y => (u y).1) x :=
    ((MetricBundle.isSmooth_restrict _).1 u.isSmooth).isDiffAt x
  have e : (fun y => (v y).1) = fun y => φ y • (u y).1 :=
    funext fun y => congrArg Subtype.val (hv y)
  have h1 (i : Fin 3) := MetricBundle.deriv_smul (i := i)
    (hφ.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ) φ x) hu
  have h2 : (φ x • F.hessian hA u x + ∑ i, frameDeriv T.frame i φ x •
      (hessianMap i).restrict (hessianSymbol_mem i) (u x)).1 = φ x • (F.hessian hA u x).1 +
        ∑ i, frameDeriv T.frame i φ x • hessianMap i (u x).1 := by
    rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h2, coe_hessian, coe_hessian, e]
  simp only [h1, map_add, map_smul, Finset.sum_add_distrib, hv, Submodule.coe_smul, smul_add,
    Finset.smul_sum]
  abel

section Readings

variable {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E} {D : End ℝ (SmoothSection F)} {a b}
  (h : F.readings.IsDirac bas D a b)

/-- **Operators which are linear over the functions** are bounded in every order. -/
theorem IsFunctionLinear.isBoundedTerm (hK : IsFunctionLinear K) :
    IsBoundedTerm h.solvableOperator K := by
  obtain ⟨Y, hY⟩ := hK.exists_field
  have hYs (u : M → V) (hu : F.IsSmooth u) : F.IsSmooth fun x => Y x (u x) :=
    (congrArg F.IsSmooth (funext fun x => hY (.mk F u hu) x)).mp (K (.mk F u hu)).isSmooth
  have key (m : ℕ) : h.solvableOperator.IsScaleBounded m m K := by
    refine h.isScaleBounded_of_zeroOrder K (β := fun c y => LinearMap.toContinuousLinearMap
      ((F.turn (T.index c.1) ((extChartAt I c.1).symm y)).toLinearEquiv.toLinearMap ∘ₗ
        Y ((extChartAt I c.1).symm y) ∘ₗ
          (F.turn (T.index c.1) ((extChartAt I c.1).symm y)).symm.toLinearEquiv.toLinearMap))
      (fun c => contDiffOn_clm_apply.2 fun p => ?_) (fun c u y hy => ?_) m
    · exact ((MetricBundle.contMDiffOn_turn_comp hYs (T.index (c : T.Base)) p).comp
        ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M) (Refined.toBase (c : T.Base))).mono
          (Refined.extChartAt_target_subset (c : T.Base)))
            fun y hy => Refined.toBase_symm_mem (c : T.Base) hy).contDiffOn
    · refine (congrArg (F.turn _ _) (hY u _)).trans (congrArg (fun p => F.turn _ _ (Y _ p)) ?_)
      exact ((F.turn _ _).symm_apply_apply _).symm
  exact ⟨key 0, 0, fun m _ => key m⟩

end Readings

section Dirac

open DiracSystem (Readings)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : MeasureTheory.Measure E} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {X : Readings V S κ μ} {T T' K : Module.End ℝ S} {a a' : κ → ι → E → V →L[ℝ] V}
  {b b' : κ → E → V →L[ℝ] V}

/-- The negative of an operator of Dirac type. -/
theorem isDirac_neg {v : ι → E} (h : X.IsDirac v T a b) : X.IsDirac v (-T) (-a) (-b) where
  isSymmetric u w := by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, h.isSymmetric u w]
  contDiffOn_symbol c i := (h.contDiffOn_symbol c i).neg
  contDiffOn_zeroOrder c := (h.contDiffOn_zeroOrder c).neg
  read_apply c p x hx := by
    simp only [LinearMap.neg_apply, map_neg, Pi.neg_apply, h.read_apply c p x hx, neg_add,
      Finset.sum_neg_distrib, _root_.neg_apply]
  exists_gram c := by
    simpa only [Pi.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right, neg_neg] using
      h.exists_gram c

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ V]
  {bas : Module.Basis ι ℝ E}

/-- The order of an operator is the same in the scales of all operators of Dirac type. -/
theorem IsBoundedTerm.of_isDirac (h : X.IsDirac bas T a b) (h' : X.IsDirac bas T' a' b')
    (hK : IsBoundedTerm h.solvableOperator K) : IsBoundedTerm h'.solvableOperator K := by
  have key (n : ℕ) (hn : h.solvableOperator.IsScaleBounded n n K) :
      h'.solvableOperator.IsScaleBounded n n K := by
    obtain ⟨C, hC⟩ := hn
    obtain ⟨R, hR⟩ := h.exists_norm_pow_le_of_read (h'.isBddSobolev_unitBall n)
    refine h'.isScaleBounded_of_read K fun p hp c => h.isBddSobolev_read ⟨|C| * R, fun u => ?_⟩ c
    rw [hp]
    exact (hC u.1).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hR u) (abs_nonneg C)))
  exact ⟨key 0 hK.1, hK.2.imp fun k hk n hn => key n (hk n hn)⟩

end Dirac

end FurtherProofs.InstantonKnot
