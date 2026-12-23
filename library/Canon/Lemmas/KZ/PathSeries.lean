/-
The transport of the Knizhnik–Zamolodchikov equations along continuous paths of configurations.
-/
import Canon.Lemmas.KZ.LegCalculus
import Canon.Lemmas.KZ.PathTransport
import Canon.Lemmas.KZ.TransportSum
import Canon.Lemmas.Links3.KZ.BraidMonodromy

/-!
# The formal transport along a continuous path of configurations

For formal `ℏ` the transport of the Knizhnik–Zamolodchikov equations on a tensor power makes sense
along every continuous path of configurations of distinct points.  It depends only on the homotopy
class of the path, it is the transport of the horizontal sections if the path is smooth, and the
permutations of the points and of the tensor factors carry it into itself.

## Main definitions

* `KZ.pathSeries V t γ`: the transport along `γ`.

## Main results

* `KZ.pathSeries_trans`, `KZ.pathSeries_congr`, `KZ.pathSeries_map_permute`.
* `KZ.isFormalTransportSeries_pathSeries`: the transport of the horizontal sections.
-/

open Set MulOpposite UnorderedConfigurationSpace
open scoped TensorProduct unitInterval ContDiff

noncomputable section

namespace KZ

variable {n : ℕ}

/-- A permutation of the points of a path changes its holonomy by a map of algebras that permutes
the coefficients. -/
theorem pathTransport_map_permute {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}
    (hflat : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2)
      (distinctTuples n)) (g : Equiv.Perm (Fin n)) (φ : A →ₐ[ℂ] A)
    (hφ : ∀ a b, φ (T a b) = T (g.symm a) (g.symm b))
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    pathTransport T (γ.map (continuous_permute g)) =
      PowerSeries.map φ.toRingHom (pathTransport T γ) := by
  have hX := isOpen_distinctTuples n
  obtain ⟨N, hN⟩ := FlatTransport.exists_isFine hX (continuous_pathPoints γ).continuousOn
    (mapsTo_pathPoints γ _)
  have hN' : FlatTransport.IsFine (distinctTuples n) (fun t => pathPoints γ t ∘ g) N := by
    refine ⟨hN.1, fun i hi => ?_⟩
    obtain ⟨U, ho, hc, hU, hm⟩ := hN.2 i hi
    let L := (LinearEquiv.funCongrLeft ℝ ℂ g.symm).toContinuousLinearEquiv
    refine ⟨L ⁻¹' U, ho.preimage L.continuous, hc.linear_preimage L.toLinearMap, fun z hz => ?_,
      fun t ht => ?_⟩
    · exact fun a b h => g.injective (hU hz ((congrArg z (g.symm_apply_apply a)).trans
        (h.trans (congrArg z (g.symm_apply_apply b)).symm)))
    · rw [Set.mem_preimage, show L (pathPoints γ t ∘ g) = pathPoints γ t from
        funext fun a => congrArg (pathPoints γ t) (g.apply_symm_apply a)]
      exact hm ht
  refine (hflat.algTransport_eq_algPolyProd hX hN').trans
    ((Published3.BraidIntegral.algPolyProd_comp _ g _ N).trans ?_)
  rw [show (fun p : Fin n × Fin n => T (g.symm p.1) (g.symm p.2)) =
    φ ∘ fun p : Fin n × Fin n => T p.1 p.2 from funext fun p => (hφ p.1 p.2).symm]
  exact ((hflat.map φ).algTransport_eq_algPolyProd hX hN).symm.trans
    (FlatTransport.map_algTransport φ _ _ _).symm

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The operators `t_ab` in the opposite algebra, whose products run with the time. -/
def opLeg (t : 𝔤 ⊗[ℂ] 𝔤) (a b : Fin n) : (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ := op (offDiagLeg V t a b)

/-- The transport of the equations along a path of configurations, for formal `ℏ`. -/
def pathSeries (t : 𝔤 ⊗[ℂ] 𝔤) {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    PowerSeries (Module.End ℂ (⨂[ℂ]^n V)) :=
  PowerSeries.mk fun m => unop (PowerSeries.coeff m (pathTransport (opLeg V t) γ))

variable {V} {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
include ht

/-- The operators make the form flat. -/
theorem isAlgFlat_opLeg :
    FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => opLeg V t p.1 p.2)
      (distinctTuples n) := by
  have hsw : ∀ a b : Fin n, offDiagLeg V t a b = offDiagLeg V t b a := fun a b => by
    by_cases h : a = b
    · rw [h]
    · rw [offDiagLeg, offDiagLeg, if_neg h, if_neg (Ne.symm h), leg_swap ht h]
  refine isAlgFlat_pairForm (fun i j => congrArg op (hsw i j))
    (fun i j k l hij hkl h1 h2 h3 h4 => ?_) fun i j k hij hik hjk => ?_
  · have h := (commute_leg_leg (V := V) t t h1.symm h3.symm h2.symm h4.symm).eq
    simp only [opLeg, offDiagLeg, if_neg hij, if_neg hkl, ← op_mul, h]
  · have h := (commute_leg_add_leg (V := V) ht t hij hik.symm hjk.symm).eq
    simp only [opLeg, offDiagLeg, if_neg hij, if_neg hik, if_neg hjk, ← op_add, ← op_mul, h]

/-- The transport along a path followed by a path is the product, the later one on the left. -/
theorem pathSeries_trans {x y z : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (δ : Path y z) : pathSeries V t (γ.trans δ) = pathSeries V t δ * pathSeries V t γ := by
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [pathSeries, PowerSeries.coeff_mk, pathTransport_trans (isAlgFlat_opLeg ht),
    PowerSeries.coeff_mul, Finset.unop_sum, unop_mul, Prod.fst_swap, Prod.snd_swap]

/-- Homotopic paths have the same transport. -/
theorem pathSeries_congr {x y : TopCat.configurationSpace (Fin n) ℂ} {γ δ : Path x y}
    (h : γ.Homotopic δ) : pathSeries V t γ = pathSeries V t δ := by
  simp only [pathSeries, pathTransport_congr (isAlgFlat_opLeg ht) h]

/-- The permutation `g` of the points of a path and of the tensor factors. -/
theorem pathSeries_map_permute (g : Equiv.Perm (Fin n))
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    PowerSeries.C (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap *
        pathSeries V t (γ.map (continuous_permute g)) =
      pathSeries V t γ *
        PowerSeries.C (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap := by
  let e : (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^n V := PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g
  let φ : (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ →ₐ[ℂ] (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ :=
    AlgHom.op (LinearEquiv.conjAlgEquiv ℂ e.symm).toAlgHom
  have hφ (a b : Fin n) : φ (opLeg V t a b) = opLeg V t (g.symm a) (g.symm b) := by
    refine congrArg op (LinearMap.ext fun x => ?_)
    change e.symm (offDiagLeg V t a b (e x)) = offDiagLeg V t (g.symm a) (g.symm b) x
    simp only [offDiagLeg, EmbeddingLike.apply_eq_iff_eq]
    split_ifs
    · exact map_zero e.symm
    · rw [LinearEquiv.symm_apply_eq, reindex_leg, g.apply_symm_apply, g.apply_symm_apply]
  have key := pathTransport_map_permute (isAlgFlat_opLeg ht) g φ hφ γ
  refine PowerSeries.ext fun m => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
  simp only [pathSeries, PowerSeries.coeff_mk, key, PowerSeries.coeff_map]
  exact LinearMap.ext fun x => e.apply_symm_apply _

section Smooth

variable {γ : ℝ → Fin n → ℂ} (hγ : ContDiff ℝ 1 γ) (hinj : ∀ s, Function.Injective (γ s))
include hγ hinj

omit ht in
/-- The scalar forms on the velocity of a motion of distinct points are continuous. -/
theorem continuous_pairForm_deriv (p : Fin n × Fin n) :
    Continuous fun s => pairForm p (γ s) (deriv γ s) := by
  have hd := hγ.continuous_deriv le_rfl
  simp only [pairForm_apply]
  rcases eq_or_ne p.1 p.2 with h | h
  · simpa only [h, sub_self, zero_div, mul_zero] using continuous_const
  · have hc := hγ.continuous
    exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun s =>
      sub_ne_zero.2 fun e => h (hinj s e))

omit ht in
/-- The iterated integrals along a motion of distinct points are primitives of each other. -/
theorem hasDerivAt_wordInt (k : ℕ) (w : Fin (k + 1) → Fin n × Fin n) (s : ℝ) :
    HasDerivAt (FlatTransport.wordInt pairForm γ 0 (k + 1) w)
      (FlatTransport.wordInt pairForm γ 0 k (Fin.init w) s *
        pairForm (w (Fin.last k)) (γ s) (deriv γ s)) s := by
  have hc : Continuous fun s => FlatTransport.wordInt pairForm γ 0 k (Fin.init w) s *
      pairForm (w (Fin.last k)) (γ s) (deriv γ s) := by
    refine Continuous.mul ?_ (continuous_pairForm_deriv hγ hinj _)
    cases k with
    | zero => exact continuous_const.congr fun s => (FlatTransport.wordInt_zero _ _ _ s _).symm
    | succ k => exact continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_wordInt k (Fin.init w) s).continuousAt
  rw [show FlatTransport.wordInt pairForm γ 0 (k + 1) w = fun t => ∫ s in (0 : ℝ)..t,
    FlatTransport.wordInt pairForm γ 0 k (Fin.init w) s *
      pairForm (w (Fin.last k)) (γ s) (deriv γ s) from
    funext fun t => FlatTransport.wordInt_succ pairForm γ 0 t k w]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- The transport up to the time `s` gives horizontal sections. -/
theorem isFormalHorizontal_algSeries (v : ⨂[ℂ]^n V) :
    IsFormalHorizontal V t γ fun m s => unop (PowerSeries.coeff m (FlatTransport.algSeries pairForm
      (fun p : Fin n × Fin n => opLeg V t p.1 p.2) γ 0 s)) v := by
  let T : Fin n × Fin n → (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ := fun p => opLeg V t p.1 p.2
  have e (m : ℕ) (φ : Module.Dual ℂ (⨂[ℂ]^n V)) (u : ℝ) :
      φ (unop (PowerSeries.coeff m (FlatTransport.algSeries pairForm T γ 0 u)) v) =
        ∑ w : Fin m → Fin n × Fin n, FlatTransport.wordInt pairForm γ 0 m w u *
          φ (unop (FlatTransport.wordProd T w) v) := by
    simp only [FlatTransport.algSeries, PowerSeries.coeff_mk, Finset.unop_sum, unop_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  refine fun φ s => ⟨?_, fun m => ?_⟩
  · simp only [T, e, FlatTransport.wordInt_zero]
    exact hasDerivAt_const _ _
  have h := HasDerivAt.fun_sum fun (w : Fin (m + 1) → Fin n × Fin n) (_ : w ∈ Finset.univ) =>
    (hasDerivAt_wordInt hγ hinj m w s).mul_const (φ (unop (FlatTransport.wordProd T w) v))
  simp only [← e] at h
  refine h.congr_deriv ?_
  have hd (a : Fin n) : deriv (γ · a) s = deriv γ s a :=
    (hasDerivAt_pi.1 (hγ.differentiable one_ne_zero s).hasDerivAt a).deriv
  rw [pathOperator_eq_connectionForm ht, connectionForm,
    ← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n × Fin n).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, hd]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hb := e m (φ.comp (offDiagLeg V t a b)) s
  simp only [LinearMap.comp_apply] at hb
  rw [hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : unop (FlatTransport.wordProd T (Fin.snoc (α := fun _ => Fin n × Fin n) w (a, b))) v =
      offDiagLeg V t a b (unop (FlatTransport.wordProd T w) v) := by
    rw [FlatTransport.wordProd_succ, Fin.init_snoc, Fin.snoc_last]
    rfl
  have hs : Fin.snocEquiv (fun _ : Fin (m + 1) => Fin n × Fin n) ((a, b), w) =
      Fin.snoc (α := fun _ => Fin n × Fin n) w (a, b) := rfl
  rw [hs, hw, Fin.init_snoc, Fin.snoc_last, pairForm_apply, formCoeff]
  ring

end Smooth

omit ht in
/-- The iterated integrals depend only on the motion between the two times. -/
theorem wordInt_congr {γ δ : ℝ → Fin n → ℂ} (h : EqOn γ δ (Icc 0 1)) (k : ℕ)
    (w : Fin k → Fin n × Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    FlatTransport.wordInt pairForm γ 0 k w u = FlatTransport.wordInt pairForm δ 0 k w u := by
  induction k generalizing u with
  | zero => simp only [FlatTransport.wordInt_zero]
  | succ k ih =>
    rw [FlatTransport.wordInt_succ, FlatTransport.wordInt_succ]
    refine intervalIntegral.integral_congr_Ioo_of_le hu.1 fun s hs => ?_
    have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hu.2⟩
    have hd : deriv γ s = deriv δ s :=
      (h.eventuallyEq_of_mem (Icc_mem_nhds hs'.1 hs'.2)).deriv_eq
    simp only [ih (Fin.init w) ⟨hs'.1.le, hs'.2.le⟩, hd, h ⟨hs'.1.le, hs'.2.le⟩]

omit ht in
/-- The transport carries a vector to the end series of the horizontal section through it. -/
theorem IsFormalTransportSeries.coeff_apply {γ : ℝ → Fin n → ℂ}
    {A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))} (hA : IsFormalTransportSeries t γ A)
    {G : ℕ → ℝ → ⨂[ℂ]^n V} (hG : IsFormalHorizontal V t γ G) (h0 : ∀ m, G (m + 1) 0 = 0) (m : ℕ) :
    PowerSeries.coeff m A (G 0 0) = G m 1 := by
  rw [hA.2 G hG m, Finset.sum_eq_single (m, 0)]
  · rintro ⟨i, j⟩ hij hne
    cases j with
    | zero => exact absurd (congrArg (·, 0) (Finset.HasAntidiagonal.mem_antidiagonal.1 hij)) hne
    | succ j => rw [h0, map_zero]
  · simp

/-- **The transport along a smooth motion of distinct points** carries the initial series of its
horizontal sections to their end series. -/
theorem isFormalTransportSeries_pathSeries [FiniteDimensional ℂ V] {γ : ℝ → Fin n → ℂ}
    (hγ : ∀ a, ContDiff ℝ 2 fun s => γ s a) (hinj : ∀ s, Function.Injective (γ s))
    {x y : TopCat.configurationSpace (Fin n) ℂ} (δ : Path x y) (hδ : ∀ s : I, (δ s).1 = γ s) :
    IsFormalTransportSeries t γ (pathSeries V t δ) := by
  let T : Fin n × Fin n → (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ := fun p => opLeg V t p.1 p.2
  have hγ' : ContDiff ℝ 2 γ := contDiff_pi.2 hγ
  have hγ1 : ContDiff ℝ 1 γ := hγ'.of_le one_le_two
  have hp : EqOn (pathPoints δ) γ (Icc 0 1) := fun s hs =>
    (congrArg Subtype.val (Path.extend_apply δ hs)).trans (hδ ⟨s, hs⟩)
  have hc : FlatTransport.IsCurve (pathPoints δ) 0 1 := by
    have he : ∀ s ∈ Ioo (0 : ℝ) 1, pathPoints δ =ᶠ[nhds s] γ := fun s hs =>
      hp.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2)
    refine ⟨zero_le_one, (continuous_pathPoints δ).continuousOn, ⟨∅, countable_empty, fun s hs =>
      (hγ1.differentiable one_ne_zero s).congr_of_eventuallyEq (he s hs.1)⟩,
      ((hγ1.continuous_deriv le_rfl).intervalIntegrable 0 1).congr_uIoo fun s hs => ?_⟩
    rw [uIoo_of_le zero_le_one] at hs
    exact (he s hs).deriv_eq.symm
  have hA : pathTransport (opLeg V t) δ = FlatTransport.algSeries pairForm T γ 0 1 := by
    refine ((isAlgFlat_opLeg ht).algTransport_eq_algSeries (isOpen_distinctTuples n) hc
      (mapsTo_pathPoints δ _)).trans (PowerSeries.ext fun m => ?_)
    simp only [FlatTransport.algSeries, PowerSeries.coeff_mk,
      wordInt_congr hp _ _ (right_mem_Icc.2 zero_le_one), T]
  obtain ⟨A, hA', -⟩ := exists_formalTransport (V := V) ht hγ hinj
  suffices h : pathSeries V t δ = A.val from h ▸ hA'
  refine PowerSeries.ext fun m => LinearMap.ext fun v => ?_
  have h := hA'.coeff_apply (isFormalHorizontal_algSeries ht hγ1 hinj v)
    (fun m => by simp [FlatTransport.algSeries, FlatTransport.wordInt_succ]) m
  rw [pathSeries, PowerSeries.coeff_mk, hA, ← h]
  simp [FlatTransport.algSeries, FlatTransport.wordProd]

end KZ

end
