/-
The weighted spaces of the half-space in the classes of the model system.
-/
import Canon.Lemmas.MeasureTheory.LpHilbertEquiv
import Canon.Lemmas.FurtherTheorems.NahmPole.ModelSolution
import Canon.FurtherTheorems.NahmPole.EllipticWeight

/-!
# The weighted spaces of the half-space and the model system

Multiplication by `s ^ (-λ)` is an isometry from `s ^ λ L²` to `L²`.  With a linear change of the
values and a basis of the coordinates it takes the functions in `s ^ λ H¹₀` to the families of
classes of the model system.

## Main definitions

* `FurtherTheorems.NahmPole.weightIsometry E lam`: the multiplication.

## Main results

* `FurtherTheorems.NahmPole.jetEquiv`: the functions in `s ^ λ H¹₀` as families of classes.
-/

open MeasureTheory Set Filter Topology KapustinWitten
open scoped ENNReal RealInnerProductSpace Distributions LineDeriv

noncomputable section

namespace FurtherTheorems.NahmPole

/-- The normal coordinate of the half-space. -/
abbrev normalCoord : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of a function in `s ^ λ L²` is that of its multiple by `s ^ (-λ)` in `L²`. -/
theorem eLpNorm_weight (lam : ℝ) (f : Coord → E) :
    eLpNorm (fun z => z 3 ^ (-lam) • f z) 2 (volume.restrict {z | 0 < normalCoord z}) =
      eLpNorm f 2 (halfSpaceMeasure lam) := by
  have hm : Measurable fun z : Coord => ENNReal.ofReal (z 3 ^ (-2 * lam)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, halfSpaceMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm (ae_of_all _ fun z =>
      ENNReal.ofReal_lt_top)]
  congr 1
  refine setLIntegral_congr_fun openHalfSpace.isOpen.measurableSet fun z hz => ?_
  have hz : 0 < z 3 := hz
  simp only [Pi.mul_apply, enorm_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hz.le _)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hz.le _) ENNReal.toReal_nonneg,
    ← Real.rpow_mul hz.le, ENNReal.toReal_ofNat, show -lam * 2 = -2 * lam by ring]

/-- The weighted measure has the null sets of the volume. -/
theorem ae_halfSpaceMeasure_iff {lam : ℝ} {p : Coord → Prop} :
    (∀ᵐ z ∂halfSpaceMeasure lam, p z) ↔ ∀ᵐ z ∂volume.restrict openHalfSpace, p z :=
  ⟨ae_restrict_of_ae_halfSpaceMeasure, fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

/-- The multiple by `s ^ (-λ)` of a function in `s ^ λ L²` lies in `L²`. -/
theorem memLp_weight {lam : ℝ} {f : Coord → E} (hf : MemLp f 2 (halfSpaceMeasure lam)) :
    MemLp (fun z => z 3 ^ (-lam) • f z) 2 (volume.restrict {z | 0 < normalCoord z}) := by
  refine ⟨AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
    (hf.1.mono_ac fun s hs => ?_), (eLpNorm_weight lam f).trans_lt hf.2⟩
  have h := ae_restrict_of_ae_halfSpaceMeasure (p := (· ∉ s)) (by simpa [ae_iff] using hs)
  show (volume.restrict openHalfSpace) s = 0
  simpa [ae_iff] using h

/-- The multiple by `s ^ λ` of a function in `L²` lies in `s ^ λ L²`. -/
theorem memLp_of_weight {lam : ℝ} {f : Coord → E}
    (hf : MemLp f 2 (volume.restrict {z | 0 < normalCoord z})) :
    MemLp (fun z => z 3 ^ lam • f z) 2 (halfSpaceMeasure lam) := by
  refine ⟨AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
    (hf.1.mono_ac (withDensity_absolutelyContinuous _ _)), ?_⟩
  rw [← eLpNorm_weight]
  refine (eLpNorm_congr_ae ?_).trans_lt hf.2
  filter_upwards [ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z hz
  have hz : 0 < z 3 := hz
  rw [smul_smul, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_smul]

variable (E) in
/-- Multiplication by `s ^ (-λ)`, an isometry from `s ^ λ L²` to `L²`. -/
def weightIsometry (lam : ℝ) : HalfSpaceLebesgue E lam ≃ₗᵢ[ℝ] HalfLp volume normalCoord E where
  toFun f := (memLp_weight (Lp.memLp f)).toLp _
  invFun f := (memLp_of_weight (Lp.memLp f)).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_of_ae_halfSpaceMeasure (Lp.coeFn_add f g)] with z hz
    rw [hz]
    exact smul_add _ _ _
  map_smul' r f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [ae_restrict_of_ae_halfSpaceMeasure (Lp.coeFn_smul r f)] with z hz
    rw [hz]
    exact smul_comm _ _ _
  left_inv f := by
    refine Lp.ext ((memLp_of_weight (Lp.memLp _)).coeFn_toLp.trans (ae_halfSpaceMeasure_iff.2 ?_))
    filter_upwards [(memLp_weight (Lp.memLp f)).coeFn_toLp,
      ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z h hz
    have hz : 0 < z 3 := hz
    rw [h, smul_smul, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, one_smul]
  right_inv f := by
    refine Lp.ext ((memLp_weight (Lp.memLp _)).coeFn_toLp.trans ?_)
    filter_upwards [ae_restrict_of_ae_halfSpaceMeasure (memLp_of_weight (lam := lam)
      (Lp.memLp f)).coeFn_toLp, ae_restrict_mem openHalfSpace.isOpen.measurableSet] with z h hz
    have hz : 0 < z 3 := hz
    rw [h, smul_smul, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_smul]
  norm_map' f := by
    show ‖(memLp_weight (Lp.memLp f)).toLp _‖ = _
    rw [Lp.norm_toLp, eLpNorm_weight, Lp.norm_def]

theorem coeFn_weightIsometry (lam : ℝ) (f : HalfSpaceLebesgue E lam) :
    weightIsometry E lam f =ᵐ[volume.restrict openHalfSpace] fun z => z 3 ^ (-lam) • f z :=
  (memLp_weight (Lp.memLp f)).coeFn_toLp

section Jets

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type*} [NormedAddCommGroup B]
  [InnerProductSpace ℝ B] {ι : Type*} [Fintype ι]

/-- The value of a jet, and its derivatives along the vectors of a basis, after a change of the
values. -/
def jetPart (M : B ≃L[ℝ] F) (bas : Module.Basis (Option ι) ℝ Coord) :
    Option (Option ι) → F × (Fin 4 → F) →L[ℝ] B
  | none => (M.symm : F →L[ℝ] B).comp (ContinuousLinearMap.fst ℝ F _)
  | some o => ∑ μ, bas o μ • (M.symm : F →L[ℝ] B).comp ((ContinuousLinearMap.proj μ).comp
      (ContinuousLinearMap.snd ℝ F _))

/-- The jet with one given part. -/
def jetJoin (M : B ≃L[ℝ] F) (bas : Module.Basis (Option ι) ℝ Coord) :
    Option (Option ι) → B →L[ℝ] F × (Fin 4 → F)
  | none => (ContinuousLinearMap.inl ℝ F _).comp (M : B →L[ℝ] F)
  | some o => (ContinuousLinearMap.inr ℝ F _).comp (ContinuousLinearMap.pi fun μ =>
      bas.coord o (Pi.single μ 1) • (M : B →L[ℝ] F))

variable (M : B ≃L[ℝ] F) (bas : Module.Basis (Option ι) ℝ Coord)

omit [Fintype ι] in
theorem jetPart_some (o : Option ι) (x : F × (Fin 4 → F)) :
    jetPart M bas (some o) x = ∑ μ, bas o μ • M.symm (x.2 μ) := by
  simp [jetPart]

theorem sum_jetJoin_jetPart (x : F × (Fin 4 → F)) :
    ∑ o, jetJoin M bas o (jetPart M bas o x) = x := by
  have h : ∀ μ ν, ∑ o, bas.repr (Pi.single μ 1) o * bas o ν = (Pi.single μ 1 : Coord) ν :=
    fun μ ν => by simpa using congrFun (bas.sum_repr (Pi.single μ 1)) ν
  have e : ∀ o μ, (jetJoin M bas (some o) (jetPart M bas (some o) x)).2 μ =
      ∑ ν, (bas.repr (Pi.single μ 1) o * bas o ν) • x.2 ν := fun o μ => by
    show bas.repr (Pi.single μ 1) o • M (jetPart M bas (some o) x) = _
    simp only [jetPart_some, map_sum, map_smul, M.apply_symm_apply, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_option]
  refine Prod.ext ?_ (funext fun μ => ?_)
  · simp [jetJoin, jetPart, Prod.fst_sum]
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_congr rfl fun o _ =>
      e o μ, Finset.sum_comm]
    simp [← Finset.sum_smul, h, Pi.single_apply, jetJoin]

omit [Fintype ι] in
theorem jetPart_jetJoin [DecidableEq ι] (o o' : Option (Option ι)) (y : B) :
    jetPart M bas o (jetJoin M bas o' y) = if o = o' then y else 0 := by
  rcases o with _ | o <;> rcases o' with _ | o' <;> simp [jetPart, jetJoin]
  have h : ∑ μ, bas o μ * bas.repr (Pi.single μ 1) o' = if o = o' then 1 else 0 := by
    have h1 := DFunLike.congr_fun (congrArg bas.repr (pi_eq_sum_univ' (bas o))) o'
    rw [bas.repr_self, Finsupp.single_apply] at h1
    simpa using h1.symm
  simp only [smul_smul, ← Finset.sum_smul, h]
  split <;> simp

/-- A sum of operators on classes. -/
theorem coeFn_sum_compLpL {κ X : Type*} [Fintype κ] [MeasurableSpace X] {μ : Measure X}
    (L : κ → B →L[ℝ] E) (z : κ → Lp B 2 μ) :
    (∑ o, ((L o).compLpL 2 μ).comp (ContinuousLinearMap.proj (R := ℝ) o)) z =ᵐ[μ]
      fun x => ∑ o, L o (z o x) := by
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun o => (((L o).compLpL 2 μ).comp
    (ContinuousLinearMap.proj (R := ℝ) o)) z, eventually_all.2 fun o =>
      (L o).coeFn_compLpL (z o)] with x h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun o _ => h2 o

/-- The functions in `s ^ λ L²` with values in the jets as families of classes. -/
def jetEquiv (lam : ℝ) : HalfSpaceLebesgue (F × (Fin 4 → F)) lam ≃L[ℝ]
    (Option (Option ι) → HalfLp volume normalCoord B) :=
  (weightIsometry (F × (Fin 4 → F)) lam).toContinuousLinearEquiv.trans <|
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.pi fun o => (jetPart M bas o).compLpL 2 _)
      (∑ o, ((jetJoin M bas o).compLpL 2 _).comp (ContinuousLinearMap.proj o))
      (fun f => Lp.ext <| by
        filter_upwards [coeFn_sum_compLpL (jetJoin M bas) fun o => (jetPart M bas o).compLpL 2 _ f,
          eventually_all.2 fun o => (jetPart M bas o).coeFn_compLpL f] with x h1 h2
        refine h1.trans ?_
        simp only [h2, sum_jetJoin_jetPart])
      fun z => funext fun o => Lp.ext <| by
        classical
        filter_upwards [coeFn_sum_compLpL (jetJoin M bas) z, (jetPart M bas o).coeFn_compLpL
          ((∑ o, ((jetJoin M bas o).compLpL 2 _).comp (ContinuousLinearMap.proj o)) z)] with x h1 h2
        refine h2.trans ?_
        rw [h1, map_sum]
        simp [jetPart_jetJoin]

theorem coeFn_jetEquiv (lam : ℝ) (f : HalfSpaceLebesgue (F × (Fin 4 → F)) lam)
    (o : Option (Option ι)) : jetEquiv M bas lam f o =ᵐ[volume.restrict openHalfSpace]
      fun z => z 3 ^ (-lam) • jetPart M bas o (f z) := by
  filter_upwards [(jetPart M bas o).coeFn_compLpL (weightIsometry (F × (Fin 4 → F)) lam f),
    coeFn_weightIsometry lam f] with z h1 h2
  exact h1.trans (by rw [h2, map_smul])

/-- The two integrands of the weak derivative condition along a vector are integrable. -/
theorem integrableOn_jetPairing {lam : ℝ} {f : Coord → F × (Fin 4 → F)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) (χ : 𝓓(openHalfSpace, ℝ)) (ℓ : F →L[ℝ] ℝ) (v : Coord) :
    IntegrableOn (fun z => fderiv ℝ χ z v * ℓ (f z).1) openHalfSpace ∧
      IntegrableOn (fun z => χ z / z 3 * ℓ (∑ μ, v μ • (f z).2 μ)) openHalfSpace := by
  let L : (F × (Fin 4 → F)) →L[ℝ] ℝ := ℓ.comp
    (∑ μ, v μ • (ContinuousLinearMap.proj μ).comp (ContinuousLinearMap.snd ℝ F (Fin 4 → F)))
  have hL : ∀ x, ℓ (∑ μ, v μ • x.2 μ) = L x := fun x => by simp [L]
  simp only [hL]
  exact ⟨integrableOn_mul_of_memLp hf (K := tsupport χ) (χ.contDiff.continuous_fderiv
      (by simp) |>.clm_apply continuous_const).continuousOn χ.hasCompactSupport.isCompact
      χ.tsupport_subset (fun z hz => by simp [fderiv_of_notMem_tsupport ℝ hz])
      (ℓ.comp (ContinuousLinearMap.fst ℝ F (Fin 4 → F))),
    integrableOn_mul_of_memLp hf (K := tsupport χ) (χ.continuous.continuousOn.div
      (continuous_apply 3).continuousOn fun z hz => ne_of_gt hz) χ.hasCompactSupport.isCompact
      χ.tsupport_subset (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) L⟩

omit [Fintype ι] in
/-- The weak derivatives can be tested along the vectors of any basis. -/
theorem isEdgeJet_iff {lam : ℝ} {f : Coord → F × (Fin 4 → F)}
    (hf : MemLp f 2 (halfSpaceMeasure lam)) :
    IsEdgeJet f ↔ ∀ (χ : 𝓓(openHalfSpace, ℝ)) (ℓ : F →L[ℝ] ℝ) (o : Option ι),
      ∫ z in openHalfSpace, fderiv ℝ χ z (bas o) * ℓ (f z).1 =
        -∫ z in openHalfSpace, χ z / z 3 * ℓ (∑ μ, bas o μ • (f z).2 μ) := by
  refine forall₂_congr fun χ ℓ => ?_
  have h := integrableOn_jetPairing hf χ ℓ
  let I : Coord →ₗ[ℝ] ℝ :=
    { toFun := fun v => (∫ z in openHalfSpace, fderiv ℝ χ z v * ℓ (f z).1) +
        ∫ z in openHalfSpace, χ z / z 3 * ℓ (∑ μ, v μ • (f z).2 μ)
      map_add' := fun v w => by
        simp only [map_add, add_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add]
        rw [integral_add (h v).1 (h w).1, integral_add (h v).2 (h w).2]
        ring
      map_smul' := fun r v => by
        simp only [map_smul, smul_eq_mul, mul_assoc, Pi.smul_apply, mul_smul, ← Finset.smul_sum,
          mul_left_comm _ r, integral_const_mul, RingHom.id_apply]
        ring }
  have hI : ∀ v : Coord, (∫ z in openHalfSpace, fderiv ℝ χ z v * ℓ (f z).1 =
      -∫ z in openHalfSpace, χ z / z 3 * ℓ (∑ μ, v μ • (f z).2 μ)) ↔ I v = 0 := fun v =>
    eq_neg_iff_add_eq_zero
  have he : ∀ (μ : Fin 4) (x : Fin 4 → F), ∑ ν, (Pi.single μ 1 : Coord) ν • x ν = x μ :=
    fun μ x => by simp [Pi.single_apply]
  have h3 := fun μ => hI (Pi.single μ 1)
  simp only [he] at h3
  rw [forall_congr' h3, forall_congr' fun o => hI (bas o)]
  constructor <;> intro h
  · rw [show I = 0 from (Pi.basisFun ℝ (Fin 4)).ext fun μ => by simpa using h μ]
    exact fun _ => rfl
  · rw [show I = 0 from bas.ext h]
    exact fun _ => rfl

omit [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Fintype ι] in
/-- The derivative of a test function after a linear map. -/
theorem fderiv_postcompCLM {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (T : E →L[ℝ] E') (χ : 𝓓(openHalfSpace, E)) (x v : Coord) :
    fderiv ℝ (TestFunction.postcompCLM T χ) x v = T (fderiv ℝ χ x v) :=
  DFunLike.congr_fun (T.hasFDerivAt.comp x
    (χ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv v

/-- **The functions in `s ^ λ H¹₀` are the families of classes of the model system.** -/
theorem mem_halfSpaceSobolev_iff [FiniteDimensional ℝ B] {lam : ℝ}
    (f : HalfSpaceLebesgue (F × (Fin 4 → F)) (lam + 1 / 2)) :
    f ∈ HalfSpaceSobolev F (lam + 1 / 2) ↔
      IsModelJet volume normalCoord bas lam (jetEquiv M bas (lam + 1 / 2) f) := by
  set z := jetEquiv M bas (lam + 1 / 2) f
  have hz : ∀ o, z o =ᵐ[volume.restrict openHalfSpace] _ := coeFn_jetEquiv M bas (lam + 1 / 2) f
  have h1 : ∀ (o : Option ι) (ψ : 𝓓(halfSpace normalCoord, B)),
      ∫ x in {x | 0 < normalCoord x}, ⟪fderiv ℝ ψ x (bas o),
        normalCoord x ^ (lam + 1 / 2) • z none x⟫ =
      ∫ x in openHalfSpace, ⟪fderiv ℝ ψ x (bas o), M.symm (f x).1⟫ := fun o ψ => by
    refine integral_congr_ae ?_
    filter_upwards [hz none, ae_restrict_mem openHalfSpace.isOpen.measurableSet] with x hx h
    have h : 0 < x 3 := h
    rw [hx, ContinuousLinearMap.proj_apply, smul_smul, ← Real.rpow_add h, add_neg_cancel,
      Real.rpow_zero, one_smul]
    rfl
  have h2 : ∀ (o : Option ι) (ψ : 𝓓(halfSpace normalCoord, B)),
      ∫ x in {x | 0 < normalCoord x}, ⟪ψ x, normalCoord x ^ (lam - 1 / 2) • z (some o) x⟫ =
      ∫ x in openHalfSpace, ⟪ψ x, (x 3)⁻¹ • M.symm (∑ μ, bas o μ • (f x).2 μ)⟫ := fun o ψ => by
    refine integral_congr_ae ?_
    filter_upwards [hz (some o), ae_restrict_mem openHalfSpace.isOpen.measurableSet] with x hx h
    have h : 0 < x 3 := h
    rw [hx, ContinuousLinearMap.proj_apply, smul_smul, ← Real.rpow_add h, jetPart_some,
      show lam - 1 / 2 + -(lam + 1 / 2) = -1 by ring, Real.rpow_neg_one]
    simp only [map_sum, map_smul]
  refine (isEdgeJet_iff bas (Lp.memLp f)).trans ⟨fun h o ψ => ?_, fun h χ ℓ o => ?_⟩
  · rw [h1, h2]
    let e := stdOrthonormalBasis ℝ B
    let χ : _ → 𝓓(openHalfSpace, ℝ) := fun k => TestFunction.postcompCLM (innerSL ℝ (e k)) ψ
    let ℓ := fun k => (innerSL ℝ (e k)).comp (M.symm : F →L[ℝ] B)
    have hχ := fun k => integrableOn_jetPairing (Lp.memLp f) (χ k) (ℓ k) (bas o)
    have hχ1 : ∀ k x, fderiv ℝ (χ k) x (bas o) = ⟪fderiv ℝ ψ x (bas o), e k⟫ := fun k x =>
      (fderiv_postcompCLM (innerSL ℝ (e k)) ψ x _).trans (real_inner_comm _ _)
    have hχ0 : ∀ k x, χ k x = ⟪ψ x, e k⟫ := fun k x => real_inner_comm _ _
    have e1 : ∀ x, ⟪fderiv ℝ ψ x (bas o), M.symm (f x).1⟫ =
        ∑ k, fderiv ℝ (χ k) x (bas o) * ℓ k (f x).1 := fun x => by
      simp only [hχ1]
      exact (e.sum_inner_mul_inner _ _).symm
    have e2 : ∀ x, ⟪ψ x, (x 3)⁻¹ • M.symm (∑ μ, bas o μ • (f x).2 μ)⟫ =
        ∑ k, χ k x / x 3 * ℓ k (∑ μ, bas o μ • (f x).2 μ) := fun x => by
      rw [real_inner_smul_right, ← e.sum_inner_mul_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hχ0, ← mul_assoc, inv_mul_eq_div]
      rfl
    simp only [e1, e2]
    refine (integral_finsetSum _ fun k _ => (hχ k).1).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg (integral_finsetSum _ fun k _ => (hχ k).2).symm)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => h (χ k) (ℓ k) o
  · let q := (InnerProductSpace.toDual ℝ B).symm (ℓ.comp (M : B →L[ℝ] F))
    let ψ : 𝓓(halfSpace normalCoord, B) :=
      TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ q) χ
    have hq : ∀ y, ⟪q, M.symm y⟫ = ℓ y := fun y => by
      simp [q, InnerProductSpace.toDual_symm_apply]
    have hψ : ∀ x v, fderiv ℝ ψ x v = fderiv ℝ χ x v • q :=
      fderiv_postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ q) χ
    have hψ' : ∀ x, ψ x = χ x • q := fun x => rfl
    have key := h o ψ
    rw [h1, h2] at key
    simp only [hψ, hψ', real_inner_smul_left, real_inner_smul_right, hq] at key
    simpa only [div_eq_inv_mul, mul_assoc] using key

section Operator

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Y' : Submodule ℝ Y} (N : B ≃L[ℝ] Y')
  {A : B →L[ℝ] B} {S : ι → B →L[ℝ] B} {a : Fin 4 → F →L[ℝ] Y} {b : F →L[ℝ] Y}

/-- The functions in `s ^ λ L²` with values in the equations as classes. -/
def valueEquiv (lam : ℝ) : HalfSpaceLebesgue Y' lam ≃L[ℝ] HalfLp volume normalCoord B :=
  (weightIsometry Y' lam).toContinuousLinearEquiv.trans (N.symm.compLpL _ 2)

theorem coeFn_valueEquiv (lam : ℝ) (k : HalfSpaceLebesgue Y' lam) :
    valueEquiv N lam k =ᵐ[volume.restrict openHalfSpace] fun z => z 3 ^ (-lam) • N.symm (k z) := by
  filter_upwards [N.symm.coeFn_compLpL _ 2 (weightIsometry Y' lam k), coeFn_weightIsometry lam k]
    with z h1 h2
  exact h1.trans (by rw [h2, map_smul])

/-- The operator on functions is the model system on the families of classes. -/
theorem modelMap_jetEquiv_iff
    (h : ∀ (w : B) (D : Fin 4 → B), ∑ μ, a μ (M (D μ)) + b (M w) =
      N (∑ μ, bas none μ • D μ + A w + ∑ i, S i (∑ μ, bas (some i) μ • D μ))) {lam : ℝ}
    (f : HalfSpaceLebesgue (F × (Fin 4 → F)) (lam + 1 / 2))
    (k : HalfSpaceLebesgue Y' (lam - 1 / 2)) :
    modelMap volume normalCoord A S (jetEquiv M bas (lam + 1 / 2) f) =
        valueEquiv N (lam - 1 / 2) k ↔
      ∀ᵐ z ∂volume.restrict openHalfSpace,
        (k z : Y) = (z 3)⁻¹ • (∑ μ, a μ ((f z).2 μ) + b (f z).1) := by
  have hS : MeasurableSet (openHalfSpace : Set Coord) := openHalfSpace.isOpen.measurableSet
  refine Lp.ext_iff.trans (eventually_congr ?_)
  filter_upwards [coeFn_modelMap volume normalCoord A S (jetEquiv M bas (lam + 1 / 2) f),
    eventually_all.2 fun o => coeFn_jetEquiv M bas (lam + 1 / 2) f o,
    coeFn_valueEquiv N (lam - 1 / 2) k, ae_restrict_mem hS] with z h1 h2 h3 hz
  have hz : 0 < z 3 := hz
  have key := h (M.symm (f z).1) fun μ => M.symm ((f z).2 μ)
  simp only [M.apply_symm_apply, ← jetPart_some] at key
  set Q : B := jetPart M bas (some none) (f z) + A (M.symm (f z).1) +
    ∑ i, S i (jetPart M bas (some (some i)) (f z))
  have e1 : modelMap volume normalCoord A S (jetEquiv M bas (lam + 1 / 2) f) z =
      z 3 ^ (-(lam + 1 / 2)) • Q := by
    rw [h1]
    simp only [h2, map_smul, ← smul_add, ← Finset.smul_sum]
    rfl
  have e2 : z 3 ^ (-(lam + 1 / 2)) = z 3 ^ (-(lam - 1 / 2)) * (z 3)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hz]
    ring_nf
  rw [e1, h3, key, e2, mul_smul, smul_right_inj (Real.rpow_pos_of_pos hz _).ne',
    ← Submodule.coe_smul, Subtype.coe_inj, ← map_smul, ← N.symm_apply_eq, eq_comm]

/-- **The operator on functions is an isomorphism exactly if the model system is one.** -/
theorem exists_equiv_iff [FiniteDimensional ℝ B]
    (h : ∀ (w : B) (D : Fin 4 → B), ∑ μ, a μ (M (D μ)) + b (M w) =
      N (∑ μ, bas none μ • D μ + A w + ∑ i, S i (∑ μ, bas (some i) μ • D μ))) {lam : ℝ} :
    (∃ T : HalfSpaceSobolev F (lam + 1 / 2) ≃L[ℝ] HalfSpaceLebesgue Y' (lam - 1 / 2),
      ∀ f, ∀ᵐ z ∂volume.restrict openHalfSpace,
        (T f z : Y) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)) ↔
    (∃ C : ℝ, ∀ z, IsModelJet volume normalCoord bas lam z → ∀ o,
        ‖z o‖ ≤ C * ‖modelMap volume normalCoord A S z‖) ∧
      ∀ k, ∃ z, IsModelJet volume normalCoord bas lam z ∧
        modelMap volume normalCoord A S z = k := by
  set J := jetEquiv M bas (lam + 1 / 2)
  set R := valueEquiv N (lam - 1 / 2)
  set P := modelMap volume normalCoord A S
  have hJ : ∀ f, f ∈ HalfSpaceSobolev F (lam + 1 / 2) ↔
      IsModelJet volume normalCoord bas lam (J f) := mem_halfSpaceSobolev_iff M bas
  have hP : ∀ f k, P (J f) = R k ↔ _ := modelMap_jetEquiv_iff M bas N h
  constructor
  · rintro ⟨T, hT⟩
    have hPT : ∀ f : HalfSpaceSobolev F (lam + 1 / 2), P (J f) = R (T f) := fun f =>
      (hP f (T f)).2 (hT f)
    let Λ := J.toContinuousLinearMap.comp ((HalfSpaceSobolev F (lam + 1 / 2)).subtypeL.comp
      (T.symm.toContinuousLinearMap.comp R.symm.toContinuousLinearMap))
    refine ⟨⟨‖Λ‖, fun z hz o => ?_⟩,
      fun k => ⟨J (T.symm (R.symm k)), (hJ _).1 (T.symm (R.symm k)).2, by rw [hPT]; simp⟩⟩
    have hz' : z = Λ (P z) := by
      have h1 := hPT ⟨J.symm z, (hJ _).2 (by simpa using hz)⟩
      have h2 : T.symm (R.symm (P z)) = ⟨J.symm z, (hJ _).2 (by simpa using hz)⟩ := by
        rw [T.symm_apply_eq, R.symm_apply_eq, ← h1]
        simp
      show z = J (T.symm (R.symm (P z)) : HalfSpaceSobolev F (lam + 1 / 2))
      rw [h2, J.apply_symm_apply]
    calc ‖z o‖ ≤ ‖z‖ := norm_le_pi_norm z o
      _ = ‖Λ (P z)‖ := congrArg _ hz'
      _ ≤ ‖Λ‖ * ‖P z‖ := Λ.le_opNorm _
  · rintro ⟨⟨C, hC⟩, hsurj⟩
    let T₀ : HalfSpaceSobolev F (lam + 1 / 2) →L[ℝ] HalfSpaceLebesgue Y' (lam - 1 / 2) :=
      R.symm.toContinuousLinearMap.comp (P.comp (J.toContinuousLinearMap.comp
        (HalfSpaceSobolev F (lam + 1 / 2)).subtypeL))
    have hT₀ : ∀ f : HalfSpaceSobolev F (lam + 1 / 2), P (J f) = R (T₀ f) := fun f =>
      (R.apply_symm_apply _).symm
    set K := ‖J.symm.toContinuousLinearMap‖ * (|C| * ‖R.toContinuousLinearMap‖)
    have hbound : ∀ f, ‖f‖ ≤ K * ‖T₀ f‖ := fun f => by
      have h1 : ‖J f‖ ≤ |C| * ‖P (J f)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o =>
        (hC _ ((hJ f).1 f.2) o).trans (by gcongr; exact le_abs_self C)
      calc ‖f‖ = ‖J.symm (J f)‖ := by rw [J.symm_apply_apply]; rfl
        _ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖J f‖ := J.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖J.symm.toContinuousLinearMap‖ * (|C| * (‖R.toContinuousLinearMap‖ * ‖T₀ f‖)) := by
          gcongr
          refine h1.trans ?_
          rw [hT₀]
          gcongr
          exact R.toContinuousLinearMap.le_opNorm _
        _ = K * ‖T₀ f‖ := by ring
    have hinj : Function.Injective T₀ := (injective_iff_map_eq_zero T₀).2 fun f hf =>
      norm_le_zero_iff.1 (by simpa [hf] using hbound f)
    have hsurj : Function.Surjective T₀ := fun k => by
      obtain ⟨z, hz, hzk⟩ := hsurj (R k)
      refine ⟨⟨J.symm z, (hJ _).2 (by simpa using hz)⟩, R.injective ?_⟩
      rw [← hT₀, ← hzk, J.apply_symm_apply]
    let T := LinearEquiv.ofBijective T₀.toLinearMap ⟨hinj, hsurj⟩
    exact ⟨T.toContinuousLinearEquivOfBounds _ K T₀.le_opNorm fun k =>
      (hbound _).trans_eq (by rw [show T₀ (T.symm k) = k from T.apply_symm_apply k]),
      fun f => (hP f (T₀ f)).1 (hT₀ f)⟩

end Operator

end Jets

end FurtherTheorems.NahmPole
