/-
Sections with values in the homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HypersurfacePoles
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LinearField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveTwist

/-!
# Vector fields in homogeneous coordinates

In homogeneous coordinates that separate the points of the moduli space, the norm on the prequantum
line bundle is a continuous function, and the connection is its derivative.  So a holomorphic vector
field along the coordinates that is the sum of a continuous one and of quadratic forms applied to
the connection has no poles: up to multiples of the position it is linear.  If it is invariant under
matrices that span all matrices it is a multiple of the position.

## Main definitions and results

* `FurtherTheory.Faithful.evalMatrix`: the values of a matrix of polynomials.
* `FurtherTheory.Faithful.ProjectiveFrame.exists_potential`: the norm in the coordinates.
* `FurtherTheory.Faithful.ProjectiveFrame.exists_eq_smul_of_isHolomorphicAt`: invariant vector
  fields are multiples of the position.
-/

open FlatConnection Matrix QuantumRep.SUn Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

open MvPolynomial in
/-- A skew matrix of quadratic forms whose exterior product with the position is zero is the
exterior product of the position and of a linear vector field. -/
theorem exists_linearField_of_cyclic {m : ℕ} (hm : m ≠ 0)
    {E : Fin m → Fin m → MvPolynomial (Fin m) ℂ} (hE : ∀ a e, (E a e).IsHomogeneous 2)
    (hs : ∀ a e, E e a = -E a e)
    (h : ∀ a e c, X c * E a e + X a * E e c + X e * E c a = 0) :
    ∃ N : Matrix (Fin m) (Fin m) ℂ, ∀ a e z,
      eval z (E a e) = z a * (N *ᵥ z) e - z e * (N *ᵥ z) a := by
  choose b hb using fun e => exists_eq_sum_of_isHomogeneous_one
    (IsHomogeneous.sum Finset.univ (fun c => pderiv c (E c e)) 1 fun c _ => (hE c e).pderiv)
  refine ⟨Matrix.of fun e j => (m : ℂ)⁻¹ * b e j, fun a e z => ?_⟩
  have hN : ∀ e, (Matrix.of (fun e j => (m : ℂ)⁻¹ * b e j) *ᵥ z) e =
      (m : ℂ)⁻¹ * eval z (∑ c, pderiv c (E c e)) := fun e => by
    rw [hb, Finset.mul_sum]
    simp only [mulVec, dotProduct, Matrix.of_apply, mul_assoc]
  have h1 : (m : MvPolynomial (Fin m) ℂ) * E a e =
      X a * ∑ c, pderiv c (E c e) - X e * ∑ c, pderiv c (E c a) := by
    have h2 : ∑ c, pderiv c (X c * E a e + X a * E e c + X e * E c a) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [h, map_zero]
    have h3 : ∑ c, pderiv c (E e c) = -∑ c, pderiv c (E c e) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [hs c e, map_neg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h3, hs a e,
      (hE a e).sum_X_mul_pderiv, nsmul_eq_mul] at h2
    linear_combination h2
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h4 := congrArg (eval z) h1
  rw [map_sub, map_mul, map_mul, map_mul, map_natCast, eval_X, eval_X] at h4
  rw [hN, hN]
  field_simp
  linear_combination h4

/-- A function is smooth if it is along a local parametrisation. -/
theorem contDiffAt_of_comp {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : X → Y} {G' : X →L[ℝ] Y} {x₀ : X} {n : ℕ∞ω}
    (hG : ContDiffAt ℝ n G x₀) (hG' : HasFDerivAt G G' x₀) (hinj : Function.Injective G')
    (hdim : finrank ℝ X = 2 * finrank ℂ Y) (hn : n ≠ 0) {f : Y → W}
    (hf : ContDiffAt ℝ n (f ∘ G) x₀) : ContDiffAt ℝ n f (G x₀) := by
  obtain ⟨e, rfl⟩ := exists_equiv_of_injective hinj hdim
  have := FiniteDimensional.complete ℝ X
  refine ((hG.localInverse_apply_image hG' hn).symm ▸ hf).comp (G x₀)
    (hG.to_localInverse hG' hn) |>.congr_of_eventuallyEq ?_
  filter_upwards [(hG.hasStrictFDerivAt' hG' hn).eventually_right_inverse] with y hy
  exact congrArg f hy.symm

/-- The matrix of the values at `z` of a matrix of polynomials. -/
def evalMatrix {m : ℕ} (q : Fin m → Fin m → MvPolynomial (Fin m) ℂ) (z : Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a e => MvPolynomial.eval z (q a e)

namespace ProjectiveFrame

variable {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  (F : ProjectiveFrame Q h hh m)

section Cone

variable (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]
  (hF : ∀ p q (a : ℂ), F.toFun q = a • F.toFun p → Q.proj q = Q.proj p)

include hm hF

/-- If the coordinates separate the points of the moduli space, points with proportional coordinates
differ by a rotation. -/
theorem exists_circle_of_smul {a b : ℂ} (ha : a ≠ 0) {p q : Q.Total}
    (hpq : a • F.toFun p = b • F.toFun q) : ∃ c : Circle, c • p = q ∧ b = a * c := by
  obtain ⟨c, rfl⟩ := (Q.proj_eq_iff p q).1 (hF q p (a⁻¹ * b) (by
    rw [mul_smul, ← hpq, smul_smul, inv_mul_cancel₀ ha, one_smul]))
  refine ⟨c, rfl, ?_⟩
  rw [F.toFun_smul hm c p, smul_smul] at hpq
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (F.ne_zero (c • p))
  exact (mul_right_cancel₀ hi (congrFun hpq i)).symm

/-- Functions on the affine cone over the moduli space. -/
theorem exists_of_rotation {X : Type*} [TopologicalSpace X] {Φ : ℂ × Q.Total → X}
    (h0 : ∀ p q, Φ (0, p) = Φ (0, q)) (hc : ∀ (a : ℂ) (c : Circle) p, Φ (a * c, c • p) = Φ (a, p)) :
    ∃ f : (Fin m → ℂ) → X, (Continuous Φ → Continuous f) ∧ ∀ a p, f (a • F.toFun p) = Φ (a, p) := by
  let π : ℂ × Q.Total → Fin m → ℂ := fun q => q.1 • F.toFun q.2
  have hf : Function.FactorsThrough Φ π := by
    rintro ⟨a, p⟩ ⟨b, q⟩ (hpq : a • F.toFun p = b • F.toFun q)
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul, eq_comm, smul_eq_zero] at hpq
      rw [hpq.resolve_right (F.ne_zero _)]
      exact h0 _ _
    · obtain ⟨c, rfl, rfl⟩ := F.exists_circle_of_smul hm hF ha hpq
      exact (hc a c p).symm
  have hπ : IsQuotientMap π := (isClosedMap_smul F.continuous_toFun F.ne_zero).isQuotientMap
    (continuous_fst.smul (F.continuous_toFun.comp continuous_snd)) fun z => by
      obtain ⟨b, q, h⟩ := F.exists_eq_smul hm z
      exact ⟨(b, q), h.symm⟩
  have p₀ : IrrTotal Q := Classical.arbitrary _
  have e := hf.extend_apply fun _ => Φ (0, p₀.1)
  exact ⟨Function.extend π Φ fun _ => Φ (0, p₀.1),
    fun hΦ => hπ.continuous_iff.2 (hΦ.congr fun q => (e q).symm), fun a p => e (a, p)⟩

/-- The logarithm of the norm on the prequantum line bundle as a function of the coordinates. -/
theorem exists_potential : ∃ u : (Fin m → ℂ) → ℝ, ContinuousOn u {0}ᶜ ∧
    ∀ (a : ℂ) p, u (a • F.toFun p) = 2 * Real.log ‖a‖ := by
  obtain ⟨N, hN, hNF⟩ := F.exists_of_rotation hm hF (Φ := fun q : ℂ × Q.Total => ‖q.1‖)
    (fun _ _ => rfl) fun a c p => by
      rw [norm_mul, Circle.norm_coe, mul_one]
  refine ⟨fun z => 2 * Real.log (N z), fun z hz => ?_, fun a p =>
    congrArg (fun t => 2 * Real.log t) (hNF a p)⟩
  obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
  refine (continuousAt_const.mul ((hN (by fun_prop)).continuousAt.log ?_)).continuousWithinAt
  rw [hNF, norm_ne_zero_iff]
  rintro rfl
  exact hz (zero_smul _ _)

/-- A section as a function on the affine cone over the moduli space. -/
theorem exists_coneFunction_of_mem {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    ∃ f : (Fin m → ℂ) → ℂ, (∀ (a : ℂ) z, f (a • z) = a ^ (k : ℕ) * f z) ∧
      ∀ p, f (F.restrict p) = s p := by
  classical
  let S : Q.Total → ℂ := fun q => if hq : Q.proj q ∈ irreducibleModuli g n d then s ⟨q, hq⟩ else 0
  have hS : ∀ (c : Circle) q, S (c • q) * (c : ℂ) ^ (k : ℕ) = S q := fun c q => by
    have h1 : Q.proj q = Q.proj (c • q) := (Q.proj_eq_iff q (c • q)).2 ⟨c, rfl⟩
    by_cases hq : Q.proj q ∈ irreducibleModuli g n d
    · have hq' : Q.proj (c • q) ∈ irreducibleModuli g n d := h1 ▸ hq
      simpa only [S, hq, hq', dite_true] using hs.2 c ⟨q, hq⟩ ⟨c • q, hq'⟩ rfl
    · have hq' : Q.proj (c • q) ∉ irreducibleModuli g n d := h1 ▸ hq
      simp only [S, hq, hq', dite_false, zero_mul]
  obtain ⟨f, -, hf⟩ := F.exists_of_rotation hm hF (Φ := fun q => q.1 ^ (k : ℕ) * S q.2)
    (fun p q => by simp) fun a c p => by
      rw [mul_pow, mul_assoc, mul_comm _ (S _), hS]
  refine ⟨f, fun a z => ?_, fun p => ?_⟩
  · obtain ⟨b, p, rfl⟩ := F.exists_eq_smul hm z
    rw [smul_smul, hf, hf, mul_pow, mul_assoc]
  · have := hf 1 p.1
    rw [one_smul, one_pow, one_mul] at this
    exact this.trans (dif_pos p.2)

end Cone

section Derivative

variable (hm : moduliDim g n + 2 = 2 * m) {u : (Fin m → ℂ) → ℝ}
  (hu : ∀ (a : ℂ) p, u (a • F.toFun p) = 2 * Real.log ‖a‖) {p : IrrTotal Q}
  (hp : F.toFun p.1 F.base ≠ 0)

include hm hu hp

/-- The logarithm of the norm has derivatives at the coordinates of the points over the irreducible
locus. -/
theorem contDiffAt_potential : ContDiffAt ℝ ∞ u (F.restrict p) ∧
    ∀ x, fderiv ℝ u (F.restrict p) (F.coneDeriv p x) = 2 * x.1 := by
  set x₀ : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    (1, extChartAt (𝓡 (moduliDim g n + 1)) p p) with hx₀
  have h0 : F.coneMap p x₀ = F.restrict p := by
    rw [coneMap, Function.comp_apply, extChartAt_to_inv, one_smul]
  have h1 : ContDiffAt ℝ ∞ (F.coneMap p) x₀ := by
    have h2 := (contMDiffAt_iff.1 (F.contMDiff_restrict p)).2
    simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h2
    exact contDiffAt_fst.smul (ContDiffAt.comp (g := F.restrict ∘ (extChartAt _ p).symm) x₀
      h2 contDiffAt_snd)
  have h2 : u ∘ F.coneMap p = fun x => 2 * Real.log x.1 := funext fun x => by
    rw [Function.comp_apply, coneMap, Function.comp_apply, ← Complex.coe_smul, restrict, hu,
      Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  have h3 : ContDiffAt ℝ ∞ u (F.coneMap p x₀) := contDiffAt_of_comp h1
    (F.hasStrictFDerivAt_coneMap p).hasFDerivAt (F.injective_coneDeriv hp) (by
      rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega) (by simp) (by
      rw [h2]
      exact contDiffAt_const.mul (contDiffAt_fst.log one_ne_zero))
  have h4 := (h3.differentiableAt (by simp)).hasFDerivAt.comp x₀
    (F.hasStrictFDerivAt_coneMap p).hasFDerivAt
  have h5 : HasFDerivAt (fun x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
      2 * Real.log x.1) _ x₀ := (HasFDerivAt.log (x := x₀) hasFDerivAt_fst one_ne_zero).const_mul 2
  rw [h2] at h4
  rw [h0] at h3 h4
  refine ⟨h3, fun x => (DFunLike.congr_fun (h4.unique h5) x).trans ?_⟩
  simp [hx₀]

/-- The derivative of the logarithm of the norm in terms of the connection. -/
theorem fderiv_potential {b : Fin m → ℂ} (hb : b ⬝ᵥ F.restrict p = 1)
    (hb' : ∀ v, b ⬝ᵥ F.differential p v = -(Q.θ p v : ℝ) * Complex.I) {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ u (a • F.restrict p) ∧
      ∀ w, fderiv ℝ u (a • F.restrict p) w = 2 * (a⁻¹ * (b ⬝ᵥ w)).re := by
  obtain ⟨h1, h2⟩ := F.contDiffAt_potential hm hu hp
  obtain ⟨e, he⟩ := exists_equiv_of_injective (F.injective_coneDeriv hp) (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega)
  have h3 : ∀ w, fderiv ℝ u (F.restrict p) w = 2 * (b ⬝ᵥ w).re := fun w => by
    obtain ⟨x, rfl⟩ := e.surjective w
    have h4 : e x = F.coneDeriv p x := DFunLike.congr_fun he x
    have h5 : F.coneDeriv p x = x.1 • F.restrict p + F.differential p x.2 := rfl
    rw [h4, h2, h5, dotProduct_add, dotProduct_smul, hb, hb']
    simp
  have : Nonempty (IrrTotal Q) := ⟨p⟩
  have h6 : u =ᶠ[𝓝 (a • F.restrict p)] fun z => u (a⁻¹ • z) + 2 * Real.log ‖a‖ := by
    filter_upwards [isOpen_ne.mem_nhds (smul_ne_zero ha (F.ne_zero p.1))] with z hz
    obtain ⟨c, q, rfl⟩ := F.exists_eq_smul hm z
    have hc : c ≠ 0 := fun hc => hz (by rw [hc, zero_smul])
    rw [smul_smul, hu, hu, norm_mul, norm_inv, Real.log_mul (by simpa) (by simpa), Real.log_inv]
    ring
  have h7 : a⁻¹ • a • F.restrict p = F.restrict p := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have h8 : ContDiffAt ℝ ∞ (fun z : Fin m → ℂ => a⁻¹ • z) (a • F.restrict p) := by fun_prop
  refine ⟨(((h7.symm ▸ h1 : ContDiffAt ℝ ∞ u _).comp (a • F.restrict p) h8).add
    contDiffAt_const).congr_of_eventuallyEq h6, fun w => ?_⟩
  have h9 : HasFDerivAt u (fderiv ℝ u (F.restrict p)) (a⁻¹ • a • F.restrict p) := by
    rw [h7]
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  have h10 := ((h9.comp (a • F.restrict p)
    (a⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℂ)).hasFDerivAt).add_const
    (2 * Real.log ‖a‖)).congr_of_eventuallyEq h6
  rw [h10.fderiv]
  refine (h3 (a⁻¹ • w)).trans ?_
  rw [dotProduct_smul, smul_eq_mul]

end Derivative

section Frame

variable (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]
  (hF : ∀ p q (a : ℂ), F.toFun q = a • F.toFun p → Q.proj q = Q.proj p)
  {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ} (hq : ∀ a e, (q a e).IsHomogeneous 2)
  {ξ b η : IrrTotal Q → Fin m → ℂ}
  (hξ : ∀ a, HasContinuousExtension (fun p : IrrTotal Q => p.1) fun p => ξ p a)
  (hb : ∀ p, b p ⬝ᵥ F.restrict p = 1)
  (hb' : ∀ p v, b p ⬝ᵥ F.differential p v = -(Q.θ p v : ℝ) * Complex.I)
  (hη : ∀ p, η p = ξ p - evalMatrix q (F.restrict p) *ᵥ b p)

include hm hF hq hξ hb hb' hη

/-- The exterior product of the position and of a holomorphic vector field that is the sum of a
continuous one and of quadratic forms applied to the connection is quadratic. -/
theorem exists_eval_eq {a e : Fin m}
    (hs : (fun p => F.restrict p a * η p e - F.restrict p e * η p a) ∈ Q.smoothSections 2)
    (hol : ∀ p, Q.IsHolomorphicAt h hh 2
      (fun p => F.restrict p a * η p e - F.restrict p e * η p a) p) :
    ∃ E : MvPolynomial (Fin m) ℂ, E.IsHomogeneous 2 ∧ ∀ p,
      F.restrict p a * η p e - F.restrict p e * η p a = MvPolynomial.eval (F.restrict p) E := by
  obtain ⟨u, huc, hu⟩ := F.exists_potential hm hF
  obtain ⟨l, R, hR, hRl, hR0⟩ := F.exists_equation
  -- the linear forms as derivatives of the potential
  let D : (Fin m → ℂ) → Fin m → ℂ := fun z c => ((fderiv ℝ u z (Pi.single c 1) : ℝ) -
    Complex.I * (fderiv ℝ u z (Pi.single c Complex.I) : ℝ)) / 2
  have hD : ∀ (p : IrrTotal Q) (t : ℂ), F.toFun p.1 F.base ≠ 0 → t ≠ 0 →
      D (t • F.restrict p) = t⁻¹ • b p := fun p t hp ht => funext fun c => by
    obtain ⟨-, h1⟩ := F.fderiv_potential hm hu hp (hb p) (hb' p) ht
    simp only [D, h1, dotProduct_single, mul_one, ← mul_assoc, Complex.mul_I_re, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    linear_combination Complex.re_add_im (t⁻¹ * b p c)
  let r : Fin m → MvPolynomial (Fin m) ℂ := fun c =>
    MvPolynomial.X a * q e c - MvPolynomial.X e * q a c
  have hr : ∀ (t : ℂ) z c, MvPolynomial.eval (t • z) (r c) = t ^ 3 * MvPolynomial.eval z (r c) := by
    intro t z c
    simp only [r, map_sub, map_mul, MvPolynomial.eval_X, eval_smul_of_isHomogeneous (hq _ _),
      Pi.smul_apply, smul_eq_mul]
    ring
  choose G hG hGξ using hξ
  let S : Q.Total → ℂ := fun p => F.toFun p a * G e p - F.toFun p e * G a p
  have hZ : ∀ i, Continuous fun p => F.toFun p i := fun i =>
    (continuous_apply i).comp F.continuous_toFun
  have hSc : Continuous S := ((hZ a).mul (hG e)).sub ((hZ e).mul (hG a))
  have hSs : ∀ p : IrrTotal Q, F.restrict p a * η p e - F.restrict p e * η p a =
      S p.1 - ∑ c, MvPolynomial.eval (F.restrict p) (r c) * b p c := fun p => by
    have h1 : ∀ i, η p i = G i p.1 - ∑ c, MvPolynomial.eval (F.restrict p) (q i c) * b p c :=
      fun i => by rw [hη, hGξ]; rfl
    simp only [h1, r, map_sub, map_mul, MvPolynomial.eval_X, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, S, restrict]
    ring
  simp only [hSs] at hs hol ⊢
  have hSrot : ∀ (c : Circle) p, S (c • p) * (c : ℂ) ^ 2 = S p := fun c => by
    refine congrFun (Continuous.ext_on ((F.dense_irreducible hm).inter_of_isOpen_right F.dense_base
      (isOpen_ne.preimage (hZ F.base))) ((hSc.comp (continuous_const_smul c)).mul continuous_const)
      hSc fun p ⟨hp, hp'⟩ => ?_)
    have h1 := F.toFun_smul hm c p
    have hcp : Q.proj (c • p) ∈ irreducibleModuli g n d := by
      rwa [← (Q.proj_eq_iff p (c • p)).2 ⟨c, rfl⟩]
    have h2 : (S (c • p) - ∑ i, MvPolynomial.eval (F.toFun (c • p)) (r i) * b ⟨c • p, hcp⟩ i) *
        (c : ℂ) ^ 2 = S p - ∑ i, MvPolynomial.eval (F.toFun p) (r i) * b ⟨p, hp⟩ i :=
      hs.2 c ⟨p, hp⟩ ⟨c • p, hcp⟩ rfl
    have hc : (c : ℂ) ≠ 0 := c.coe_ne_zero
    have h3 := hD ⟨c • p, hcp⟩ c (fun h0 => hp' (by rw [h1, Pi.smul_apply, h0, smul_zero])) hc
    have h4 := hD ⟨p, hp⟩ 1 hp' one_ne_zero
    rw [one_smul, inv_one, one_smul] at h4
    have h5 : b ⟨p, hp⟩ = (c : ℂ)⁻¹ • b ⟨c • p, hcp⟩ := by
      rw [← h3, ← h4]
      exact congrArg D h1
    have h6 : ∑ i, MvPolynomial.eval (F.toFun p) (r i) * b ⟨p, hp⟩ i =
        (∑ i, MvPolynomial.eval (F.toFun (c • p)) (r i) * b ⟨c • p, hcp⟩ i) * (c : ℂ) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1, hr, h5, Pi.smul_apply, smul_eq_mul]
      field_simp
    linear_combination h2 - h6
  obtain ⟨f, hf, hfs⟩ := F.exists_coneFunction_of_mem hm hF hs
  obtain ⟨G', hG', hGs⟩ := F.exists_of_rotation hm hF (Φ := fun q => q.1 ^ 2 * S q.2)
    (fun p q => by simp) fun a c p => by
      rw [mul_pow, mul_assoc, mul_comm _ (S _), hSrot]
  have hdiff : ∀ z, MvPolynomial.eval z R ≠ 0 → DifferentiableAt ℂ f z := fun z hz => by
    obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
    obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
    have h1 : f = fun w => t ^ 2 * f (t⁻¹ • w) := funext fun w => by
      rw [← PNat.val_ofNat 2, ← hf, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [h1]
    refine DifferentiableAt.const_mul (DifferentiableAt.comp _ ?_ (by fun_prop)) _
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    exact F.differentiableAt_coneFunction hm hs hf hfs (hol ⟨p, hp⟩) hp'
  have hsum : ∀ z, ∑ j : Fin m ⊕ Fin m, MvPolynomial.eval z (Sum.elim
      (fun c => MvPolynomial.C (-1 / 2) * r c) (fun c => MvPolynomial.C (Complex.I / 2) * r c) j) *
      (fderiv ℝ u z (Sum.elim (fun c => Pi.single c 1) (fun c => Pi.single c Complex.I) j) : ℝ) =
      -∑ c, MvPolynomial.eval z (r c) * D z c := fun z => by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, map_mul, MvPolynomial.eval_C, D]
    ring
  obtain ⟨E, hE, hEf⟩ := exists_isHomogeneous_of_fderiv (k := 2) hR hRl huc (fun z hz => by
      obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
      obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
      exact (F.fderiv_potential hm hu (p := ⟨p, hp⟩) hp' (hb _) (hb' _) ht).1.of_le (by simp))
    (hG' (by fun_prop)).continuousOn hdiff (fun z hz => by
      rw [hsum]
      obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
      obtain ⟨ht, hp, hp'⟩ := hR0 t p hz
      have h1 : f (F.toFun p) = S p - ∑ c, MvPolynomial.eval (F.toFun p) (r c) * b ⟨p, hp⟩ c :=
        hfs ⟨p, hp⟩
      have h2 : D (t • F.toFun p) = t⁻¹ • b ⟨p, hp⟩ := hD ⟨p, hp⟩ t hp' ht
      rw [hf, hGs, h1, h2, mul_sub, sub_eq_add_neg, Finset.mul_sum]
      refine congrArg₂ _ rfl (congrArg _ (Finset.sum_congr rfl fun c _ => ?_))
      rw [hr, Pi.smul_apply, smul_eq_mul, PNat.val_ofNat]
      field_simp) fun t _ z => hf t z
  refine ⟨E, hE, fun p => ?_⟩
  have hE' := MvPolynomial.continuous_eval E
  refine congrFun (Continuous.ext_on (F.dense_base.preimage
    (isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous).isOpenMap_subtype_val)
    hs.1.continuous (hE'.comp F.contMDiff_restrict.continuous) fun p hp => ?_) p
  have h1 := F.differentiableAt_coneFunction hm hs hf hfs (hol p) hp
  refine (hfs p).symm.trans (tendsto_nhds_unique_of_frequently_eq h1.continuousAt.tendsto
    (hE'.tendsto _) ?_)
  exact (mem_closure_iff_frequently.1 (dense_eval_ne_zero hR (F.restrict p))).mono hEf

/-- **Holomorphic vector fields that are invariant under all matrices** are multiples of the
position, if they are the sum of a continuous one and of quadratic forms applied to the
connection. -/
theorem exists_eq_smul_of_isHolomorphicAt
    (hs : ∀ a e, (fun p => F.restrict p a * η p e - F.restrict p e * η p a) ∈ Q.smoothSections 2)
    (hol : ∀ a e p, Q.IsHolomorphicAt h hh 2
      (fun p => F.restrict p a * η p e - F.restrict p e * η p a) p)
    {ι : Type*} {A : ι → Matrix (Fin m) (Fin m) ℂ} (hA : ∀ χ, IsUnit (A χ))
    (hspan : Submodule.span ℂ (Set.range A) = ⊤) {φ : ι → IrrTotal Q → IrrTotal Q}
    (hφ : ∀ χ p, F.restrict (φ χ p) = A χ *ᵥ F.restrict p)
    (hφη : ∀ χ p, η (φ χ p) = A χ *ᵥ η p) (p : IrrTotal Q) :
    ∃ μ : ℂ, η p = μ • F.restrict p := by
  have hm0 : m ≠ 0 := fun h0 => (h0 ▸ F.base).elim0
  choose E hE hEs using fun a e => F.exists_eval_eq hm hF hq hξ hb hb' hη (hs a e) (hol a e)
  -- what holds at the coordinates of the points holds everywhere
  obtain ⟨l, R, hR, -, hR0⟩ := F.exists_equation
  have hzero : ∀ {k} {P : MvPolynomial (Fin m) ℂ}, P.IsHomogeneous k →
      (∀ p, MvPolynomial.eval (F.restrict p) P = 0) → P = 0 := fun hP h0 =>
    eq_of_eval_eq hR fun z hz => by
      obtain ⟨t, p, rfl⟩ := F.exists_eq_smul hm z
      have h1 := h0 ⟨p, (hR0 t p hz).2.1⟩
      rw [restrict] at h1
      rw [eval_smul_of_isHomogeneous hP, h1, mul_zero, map_zero]
  obtain ⟨N, hN⟩ := exists_linearField_of_cyclic hm0 hE (fun a e => by
      refine eq_neg_of_add_eq_zero_left (hzero ((hE e a).add (hE a e)) fun p => ?_)
      rw [map_add, ← hEs, ← hEs]
      ring) fun a e c => by
      refine hzero ((((MvPolynomial.isHomogeneous_X ℂ c).mul (hE a e)).add
        ((MvPolynomial.isHomogeneous_X ℂ a).mul (hE e c))).add
        ((MvPolynomial.isHomogeneous_X ℂ e).mul (hE c a))) fun p => ?_
      simp only [map_add, map_mul, MvPolynomial.eval_X, ← hEs]
      ring
  -- the field is linear up to multiples of the position
  have hNp : ∀ p, ∃ μ : ℂ, η p = N *ᵥ F.restrict p + μ • F.restrict p := fun p => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (F.ne_zero p.1)
    refine ⟨(η p a - (N *ᵥ F.restrict p) a) / F.restrict p a, funext fun e => ?_⟩
    have h1 := (hEs a e p).trans (hN a e _)
    have ha' : F.restrict p a ≠ 0 := ha
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  have hcomm : ∀ χ, N * A χ = A χ * N := fun χ => by
    obtain ⟨c, hc⟩ := F.exists_eq_smul_of_forall hm (A := N * A χ - A χ * N) (hA χ) fun p => by
      obtain ⟨μ, hμ⟩ := hNp p
      obtain ⟨μ', hμ'⟩ := hNp (φ χ p)
      rw [hφη, hφ, hμ, mulVec_add, mulVec_smul] at hμ'
      refine ⟨μ - μ', ?_⟩
      change _ *ᵥ F.restrict p = _ • (_ *ᵥ F.restrict p)
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_smul, sub_eq_sub_iff_add_eq_add, ← hμ',
        add_comm]
    obtain ⟨B, hB⟩ := hA χ
    rw [← hB] at hc ⊢
    have h1 := congrArg (fun X => Matrix.trace (X * (B⁻¹).1)) hc
    simp only [sub_mul, mul_assoc N, smul_mul_assoc, Units.mul_inv, mul_one, trace_sub,
      trace_units_conj, sub_self, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h1
    rw [(mul_eq_zero.1 h1.symm).resolve_right (Nat.cast_ne_zero.2 hm0), zero_smul] at hc
    exact sub_eq_zero.1 hc
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_span hspan hcomm
  obtain ⟨μ, hμ⟩ := hNp p
  exact ⟨c + μ, by rw [hμ, smul_mulVec, one_mulVec, add_smul]⟩

end Frame

end ProjectiveFrame

end FurtherTheory.Faithful

end
