/-
The product of a graded Lagrangian submanifold with lines in planes.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Frames
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Planes

/-!
# Products with lines

The product of a graded Lagrangian submanifold with the lines `x + y = 0` of `N` planes is graded
for the product of the volume forms, and it is framed if the submanifold is.

## Main definitions and results

* `SymplecticKhovanov.withLines N T`: the product of `T` with the lines.
* `SymplecticKhovanov.planeVolume_append`: the product of volume forms on vectors of the factors.
* `SymplecticKhovanov.continuousOn_planeVolume`: it is continuous.
* `SymplecticKhovanov.isVolumeFormOn_planeVolume`: it does not vanish.
* `SymplecticKhovanov.mem_tangent_withLines_iff`: the tangent spaces of the product.
* `SymplecticKhovanov.isGradedLagrangian_withLines`, `SymplecticKhovanov.isStablyFramed_withLines`.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Set
open SeidelSmith (IsStablyFramed)
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y T : Set E} {g : E → ℝ}

/-- The product of a subset with the lines `x + y = 0`. -/
def withLines (N : ℕ) (T : Set E) : Set (PlaneSpace E N) :=
  {p | p.fst ∈ T ∧ ⇑p.snd ∈ antidiagonal N}

/-- The tangent vectors of a product. -/
theorem mem_tangent_hermitianProd_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : Set E} {S : Set V} {z v : WithLp 2 (E × V)} (hz : z ∈ hermitianProd A S) :
    v ∈ tangent (hermitianProd A S) z ↔ v.fst ∈ tangent A z.fst ∧ v.snd ∈ tangent S z.snd := by
  refine ⟨tangent_hermitianProd, fun ⟨h1, h2⟩ => ?_⟩
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E V).symm.toContinuousLinearMap
  have h3 : HasFDerivAt (fun y => WithLp.toLp 2 (y, z.snd)) (e.comp (.inl ℝ E V)) z.fst :=
    e.hasFDerivAt.comp z.fst (hasFDerivAt_prodMk_left z.fst z.snd)
  have h4 : HasFDerivAt (fun y => WithLp.toLp 2 (z.fst, y)) (e.comp (.inr ℝ E V)) z.snd :=
    e.hasFDerivAt.comp z.snd (hasFDerivAt_prodMk_right z.fst z.snd)
  have h5 := fderiv_mem_tangent (B := hermitianProd A S) h3.differentiableAt
    (fun y hy => ⟨hy, hz.2⟩) h1
  have h6 := fderiv_mem_tangent (B := hermitianProd A S) h4.differentiableAt
    (fun y hy => ⟨hz.1, hy⟩) h2
  rw [h3.fderiv] at h5
  rw [h4.fderiv] at h6
  have h7 : v = e (v.fst, 0) + e (0, v.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [h7]
  exact add_mem h5 h6

/-- A term of the product of volume forms. -/
theorem mul_summand_mk {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup M] [Module ℂ M] (a : M [⋀^ι]→ₗ[ℂ] ℂ) (b : M [⋀^κ]→ₗ[ℂ] ℂ)
    (σ : Equiv.Perm (ι ⊕ κ)) (v : ι ⊕ κ → M) :
    LinearMap.mul' ℂ ℂ (AlternatingMap.domCoprod.summand a b (Quotient.mk'' σ) v) =
      Equiv.Perm.sign σ • (a (fun i => v (σ (.inl i))) * b fun k => v (σ (.inr k))) := by
  rw [AlternatingMap.domCoprod.summand_mk'']
  simp only [_root_.smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The product of volume forms as a sum. -/
theorem planeVolume_apply (p : PlaneSpace E N) (v : Fin (d + N) → PlaneSpace E N) :
    planeVolume N η p v = ∑ σ : Equiv.Perm.ModSumCongr (Fin d) (Fin N),
      Equiv.Perm.sign σ.out • (η p.fst (fun i => (v (finSumFinEquiv (σ.out (.inl i)))).fst) *
        (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.det
          fun k => (v (finSumFinEquiv (σ.out (.inr k)))).snd) := by
  change LinearMap.mul' ℂ ℂ (AlternatingMap.domCoprod _ _ fun i => v (finSumFinEquiv i)) = _
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => rw [← σ.out_eq']
  exact mul_summand_mk _ _ _ _

/-- The product of volume forms on vectors of the factors. -/
theorem planeVolume_append (p : PlaneSpace E N) (b : Fin d → E) (c : ℂ) :
    planeVolume N η p (Fin.append (fun i => WithLp.toLp 2 (b i, 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k c)) = c ^ N * η p.fst b := by
  change LinearMap.mul' ℂ ℂ (AlternatingMap.domCoprod _ _ fun i =>
    Fin.append _ _ (finSumFinEquiv i)) = _
  let o : Equiv.Perm.ModSumCongr (Fin d) (Fin N) := Quotient.mk'' 1
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.sum_eq_single o]
  · have h : (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.det (fun k => EuclideanSpace.single k c) =
        c ^ N := by
      have h1 := (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.det.map_smul_univ (fun _ => c)
        (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
      rw [Basis.det_self] at h1
      simpa [← PiLp.toLp_single, ← WithLp.toLp_smul, ← Pi.single_smul] using h1
    rw [mul_summand_mk, mul_comm]
    simp [h]
  · intro σ _ hσ
    obtain ⟨σ, rfl⟩ := Quotient.mk''_surjective σ
    rw [mul_summand_mk]
    by_cases h : MapsTo σ (range Sum.inl) (range Sum.inl)
    · refine (hσ (Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_))).elim
      rw [mul_one]
      exact inv_mem (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl h)
    · simp only [MapsTo, mem_range, forall_exists_index, forall_apply_eq_imp_iff, not_forall,
        not_exists] at h
      obtain ⟨i, hi⟩ := h
      rcases hk : σ (.inl i) with j | k
      · exact (hi j hk.symm).elim
      rw [AlternatingMap.compLinearMap_apply, AlternatingMap.map_coord_zero _ i (by simp [hk]),
        zero_mul, smul_zero]
  · simp

/-- The product of volume forms is continuous where they are. -/
theorem continuousOn_planeVolume {S : Set (E × (Fin d → E))}
    (hη : ContinuousOn (fun q : E × (Fin d → E) => η q.1 q.2) S)
    {S' : Set (PlaneSpace E N × (Fin (d + N) → PlaneSpace E N))} (hS : ∀ q ∈ S',
      ∀ i : Fin d → Fin (d + N), (q.1.fst, fun j => (q.2 (i j)).fst) ∈ S) :
    ContinuousOn (fun q => planeVolume N η q.1 q.2) S' := by
  have h1 : Continuous fun w => (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.det w := by
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    fun_prop
  simp only [planeVolume_apply]
  exact continuousOn_finsetSum _ fun σ _ => ((hη.comp (f := fun q : PlaneSpace E N ×
    (Fin (d + N) → PlaneSpace E N) => (q.1.fst, fun i => (q.2 (finSumFinEquiv
      (σ.out (.inl i)))).fst)) (by fun_prop) fun q hq => hS q hq _).mul
        (h1.comp (by fun_prop)).continuousOn).const_smul _

/-- The volume forms of the product. -/
theorem isVolumeFormOn_planeVolume (hη : IsVolumeFormOn Y η) :
    IsVolumeFormOn (overPlanes Y N) (planeVolume N η) := by
  have h0 : overPlanes Y N = hermitianProd Y univ := by simp [overPlanes, hermitianProd]
  have h1 (v : EuclideanSpace ℂ (Fin N)) (p : PlaneSpace E N) : v ∈ tangent univ p.snd := by
    simp [tangent]
  refine ⟨continuousOn_planeVolume hη.1 fun q hq i => ⟨hq.1, fun j => ?_⟩, fun p hp => ?_⟩
  · have h3 := hq.2 (i j)
    rw [h0] at h3
    exact (tangent_hermitianProd h3).1
  · obtain ⟨v, hv, h⟩ := hη.2 p.fst hp
    refine ⟨Fin.append (fun i => WithLp.toLp 2 (v i, 0)) fun k =>
      WithLp.toLp 2 (0, EuclideanSpace.single k 1), ?_, ?_⟩
    · rw [h0] at hp ⊢
      refine Fin.addCases (fun i => ?_) fun k => ?_
      · rw [Fin.append_left]
        exact (mem_tangent_hermitianProd_iff hp).2 ⟨hv i, h1 _ _⟩
      · rw [Fin.append_right]
        exact (mem_tangent_hermitianProd_iff hp).2 ⟨zero_mem _, h1 _ _⟩
    · rwa [planeVolume_append, one_pow, one_mul]

/-- The sums of the real and imaginary parts of the coordinates. -/
def lineEquation (N : ℕ) : EuclideanSpace ℂ (Fin N) →L[ℝ] Fin N → ℝ :=
  .pi fun k => (Complex.reCLM + Complex.imCLM).comp ((EuclideanSpace.proj k).restrictScalars ℝ)

/-- The lines are given by their equation. -/
theorem isLocalEquation_lineEquation (w : EuclideanSpace ℂ (Fin N)) :
    HigherBord.IsLocalEquation (WithLp.ofLp ⁻¹' antidiagonal N) w (lineEquation N) := by
  refine ⟨(lineEquation N).contDiff, ?_, univ, isOpen_univ, trivial, ?_⟩
  · rw [ContinuousLinearMap.fderiv]
    exact fun t => ⟨WithLp.toLp 2 fun k => (t k : ℂ), funext fun k => by simp [lineEquation]⟩
  · ext w
    simp [lineEquation, antidiagonal, funext_iff]

/-- The tangent vectors of the product with the lines. -/
theorem mem_tangent_withLines_iff {p v : PlaneSpace E N} (hp : p ∈ withLines N T) :
    v ∈ tangent (withLines N T) p ↔ v.fst ∈ tangent T p.fst ∧ ⇑v.snd ∈ antidiagonal N := by
  refine (mem_tangent_hermitianProd_iff (S := WithLp.ofLp ⁻¹' antidiagonal N) hp).trans
    (and_congr_right fun _ => ?_)
  have h : p.snd ∈ WithLp.ofLp ⁻¹' antidiagonal N := hp.2
  rw [tangent_eq_ker h (isLocalEquation_lineEquation p.snd), ContinuousLinearMap.fderiv]
  simp [lineEquation, antidiagonal, funext_iff]

/-- Vectors of the lines with given real parts. -/
def lineVector (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin N) where
  toFun t := WithLp.toLp 2 fun k => t k * (1 - Complex.I)
  map_add' s t := by ext k; simp [add_mul]
  map_smul' c t := by ext k; simp [mul_assoc]

/-- The vectors of the lines. -/
theorem lineVector_re {w : EuclideanSpace ℂ (Fin N)} (hw : ⇑w ∈ antidiagonal N) :
    lineVector N (fun k => (w k).re) = w := by
  ext k
  refine Complex.ext (by simp [lineVector]) ?_
  simp [lineVector, neg_eq_of_add_eq_zero_right (hw k)]

/-- The vectors with given real parts are in the lines. -/
theorem lineVector_mem (t : Fin N → ℝ) : ⇑(lineVector N t) ∈ antidiagonal N := fun k => by
  simp [lineVector]

/-- The basis of the lines. -/
theorem lineVector_single (k : Fin N) :
    lineVector N (Pi.single k 1) = EuclideanSpace.single k (1 - Complex.I) := by
  ext j
  by_cases h : j = k <;> simp [lineVector, h]

/-- The tangent spaces of the product with the lines are products. -/
def tangentWithLines {p : PlaneSpace E N} (hp : p ∈ withLines N T) :
    tangent (withLines N T) p ≃ₗ[ℝ] tangent T p.fst × (Fin N → ℝ) where
  toFun v := (⟨v.1.fst, ((mem_tangent_withLines_iff hp).1 v.2).1⟩, fun k => (v.1.snd k).re)
  invFun u := ⟨WithLp.toLp 2 (u.1, lineVector N u.2),
    (mem_tangent_withLines_iff hp).2 ⟨u.1.2, lineVector_mem u.2⟩⟩
  map_add' _ _ := rfl
  map_smul' c v := Prod.ext rfl (funext fun k => by simp)
  left_inv v := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl
    (lineVector_re ((mem_tangent_withLines_iff hp).1 v.2).2)))
  right_inv u := Prod.ext rfl (funext fun k => by simp [lineVector])

/-- The symplectic form of a product. -/
theorem symplecticForm_withLp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v w : WithLp 2 (E × V)) :
    symplecticForm v w = symplecticForm v.fst w.fst + symplecticForm v.snd w.snd := by
  simp only [symplecticForm, WithLp.prod_inner_apply, Complex.add_im]
  rfl

/-- The lines are isotropic. -/
theorem symplecticForm_eq_zero {v w : EuclideanSpace ℂ (Fin N)} (hv : ⇑v ∈ antidiagonal N)
    (hw : ⇑w ∈ antidiagonal N) : symplecticForm v w = 0 := by
  rw [symplecticForm, PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination (w k).im * hv k - (v k).im * hw k

/-- The squared phases of the product with the lines. -/
theorem hasSquaredPhase_withLines {p : PlaneSpace E N} (hp : p ∈ withLines N T) {a : ℝ}
    (h : HasSquaredPhase (η p.fst) (tangent T p.fst) (Circle.exp (2 * Real.pi * a))) :
    HasSquaredPhase (planeVolume N η p) (tangent (withLines N T) p)
      (Circle.exp (2 * Real.pi * (a - N / 4))) := by
  obtain ⟨b, hb, hz⟩ := h
  let B := ((b.prod (Pi.basisFun ℝ (Fin N))).map (tangentWithLines hp).symm).reindex finSumFinEquiv
  have h1 : (fun i => (B i : PlaneSpace E N)) = Fin.append (fun i => WithLp.toLp 2 ((b i : E), 0))
      fun k => WithLp.toLp 2 (0, EuclideanSpace.single k (1 - Complex.I)) := by
    refine funext (Fin.addCases (fun i => ?_) fun k => ?_)
    · rw [Fin.append_left]
      simp [B, tangentWithLines]
    · rw [Fin.append_right]
      simp [B, tangentWithLines, lineVector_single]
  have h2 : (1 - Complex.I) ^ 2 / (‖1 - Complex.I‖ : ℂ) ^ 2 = -Complex.I := by
    have h3 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by linear_combination Complex.I_sq
    have h4 : (‖1 - Complex.I‖ : ℂ) ^ 2 = 2 := by
      rw [← Complex.conj_mul', map_sub, map_one, Complex.conj_I]
      linear_combination -Complex.I_sq
    rw [h3, h4]
    ring
  refine ⟨B, ?_, ?_⟩
  · rw [h1, planeVolume_append]
    refine mul_ne_zero (pow_ne_zero _ fun h3 => ?_) hb
    simpa using congrArg Complex.re h3
  · rw [h1, planeVolume_append, norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      mul_pow, mul_pow, mul_div_mul_comm, ← hz, ← pow_mul, ← pow_mul, mul_comm N, pow_mul, pow_mul,
      ← div_pow, h2, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg_pi_div_two_mul_I,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **The product with the lines is graded.** -/
theorem isGradedLagrangian_withLines [FiniteDimensional ℂ E] (hT : IsGradedLagrangian Y η T g) :
    IsGradedLagrangian (overPlanes Y N) (planeVolume N η) (withLines N T)
      fun p => g p.fst - N / 4 := by
  obtain ⟨h1, h2, h3, ⟨U, f, hU, hTU, hf, h4⟩, h5, h6⟩ := hT
  refine ⟨fun p hp => h1 hp.1, isSubmanifold_hermitianProd h2 fun w _ => ⟨N, lineEquation N, ?_,
    isLocalEquation_lineEquation w⟩, fun p hp v hv w hw => ?_, ⟨WithLp.fst ⁻¹' U, fun p => f p.fst,
      hU.preimage (by fun_prop), fun p hp => hTU hp.1, hf.comp contDiff_withLp_fst.contDiffOn
        fun _ hp => hp, fun p hp v hv => ?_⟩, (h5.comp (by fun_prop) fun p hp => hp.1).sub
          continuousOn_const, fun p hp => hasSquaredPhase_withLines hp (h6 _ hp.1)⟩
  · rw [finrank_real_of_complex, finrank_euclideanSpace_fin, two_mul]
  · rw [mem_tangent_withLines_iff hp] at hv hw
    rw [symplecticForm_withLp, h3 _ hp.1 _ hv.1 _ hw.1, symplecticForm_eq_zero hv.2 hw.2, add_zero]
  · rw [mem_tangent_withLines_iff hp] at hv
    have h7 := (((hf.contDiffAt (hU.mem_nhds (hTU hp.1))).differentiableAt
      (by simp)).hasFDerivAt).comp p (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt
    rw [liouvilleForm_withLp, ← h4 _ hp.1 _ hv.1, liouvilleForm, symplecticForm_eq_zero hp.2 hv.2,
      zero_div, add_zero]
    exact DFunLike.congr_fun h7.fderiv v

/-- **The product with the lines is framed.** -/
theorem isStablyFramed_withLines (hT : IsStablyFramed d T) :
    IsStablyFramed (d + N) (withLines N T) := by
  obtain ⟨f, hf, h⟩ := hT
  let e : (Fin (d + N + 2) → ℝ) ≃L[ℝ] (Fin (d + 2) → ℝ) × (Fin N → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [add_right_comm])
  let c := (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm
  let A : E × (Fin 2 → ℝ) →L[ℝ] PlaneSpace E N × (Fin 2 → ℝ) :=
    (c.toContinuousLinearMap.comp (.inl ℝ _ _)).prodMap (.id ℝ _)
  let B : (Fin N → ℝ) →L[ℝ] PlaneSpace E N × (Fin 2 → ℝ) :=
    (ContinuousLinearMap.inl ℝ _ _).comp (c.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (lineVector N).toContinuousLinearMap))
  let F (p : PlaneSpace E N) : (Fin (d + N + 2) → ℝ) →L[ℝ] PlaneSpace E N × (Fin 2 → ℝ) :=
    (A.comp ((f p.fst).comp (.fst ℝ _ _)) + B.comp (.snd ℝ _ _)).comp e.toContinuousLinearMap
  have hF p x : F p (e.symm x) =
      (WithLp.toLp 2 ((f p.fst x.1).1, lineVector N x.2), (f p.fst x.1).2) := by
    change A (f p.fst (e (e.symm x)).1) + B (e (e.symm x)).2 = _
    rw [e.apply_symm_apply]
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))) (add_zero _)
  refine ⟨F, ?_, fun p hp => ⟨fun x _ => ?_, fun x _ y _ hxy => ?_, fun v hv => ?_⟩⟩
  · exact ((contDiff_const.clm_comp ((hf.comp contDiff_withLp_fst).clm_comp contDiff_const)).add
      contDiff_const).clm_comp contDiff_const
  · obtain ⟨x, rfl⟩ := e.symm.surjective x
    rw [hF]
    exact (mem_tangent_withLines_iff hp).2 ⟨(h _ hp.1).mapsTo trivial, lineVector_mem _⟩
  · obtain ⟨x, rfl⟩ := e.symm.surjective x
    obtain ⟨y, rfl⟩ := e.symm.surjective y
    rw [hF, hF] at hxy
    have h1 : f p.fst x.1 = f p.fst y.1 :=
      Prod.ext (congrArg (fun q => q.1.fst) hxy) (congrArg (fun q => q.2) hxy)
    have h2 (k : Fin N) := congrArg (fun q => (q.1.snd k).re) hxy
    exact congrArg _ (Prod.ext ((h _ hp.1).injOn trivial trivial h1)
      (funext fun k => by simpa [lineVector] using h2 k))
  · obtain ⟨h1, h2⟩ := (mem_tangent_withLines_iff hp).1 hv
    obtain ⟨x, -, hx⟩ := (h _ hp.1).surjOn (show (v.1.fst, v.2) ∈ _ from h1)
    refine ⟨e.symm (x, fun k => (v.1.snd k).re), trivial, ?_⟩
    rw [hF, hx, lineVector_re h2]
    rfl

end SymplecticKhovanov
