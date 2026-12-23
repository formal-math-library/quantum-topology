import Canon.Lemmas.Analysis.WeylSystem.StoneVonNeumann
import Canon.Lemmas.SharedLemmasB.ClusterIntertwiner
import Canon.Published.Cluster.XMutationIntertwiner

/-!
# Mutation intertwiners of quantum cluster X-varieties

The intertwiner of a mutation of feeds for the quantum `X`-varieties, written out on the spaces of
square-integrable functions of the logarithms `a_p`, is the general one for the representations of
the Heisenberg algebras by the operators `x_p = 2πi ħ_p ∂/∂a_p - ∑ [ε_pq]₊ a_q`.

## Main results

* `Published.Links.XMutationIntertwiner.isHeisenbergRepresentation_heisenberg`,
  `Published.Links.XMutationIntertwiner.heisenberg_smul_single`: the representations.
* `Published.Links.XMutationIntertwiner.isMonomialIntertwiner_mutationIntertwinerPrime`: the
  monomial parts.
* `Published.Links.XMutationIntertwiner.xMutationIntertwiner_eq`: the intertwiners.
-/

open MeasureTheory Schrodinger ClusterAlgebra SharedLemmasB QuantumTeichmuller
open _root_.Cluster.RationalFeed
open scoped BoundedContinuousFunction

namespace Published.Links.XMutationIntertwiner

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The mutation of a feed with integral multipliers is the mutation of the feed with rational
multipliers. -/
theorem rationalFeed_mutate (i : Feed I) (k : I) :
    rationalFeed (i.mutate k) = ClusterTransformation.mutation (rationalFeed i) k := by
  have h : ∀ a b : ℤ, max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = (|a| * b + a * |b|) / 2 := by
    intro a b
    have : |a| * b + a * |b| = 2 * (max a 0 * max b 0 - max (-a) 0 * max (-b) 0) := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> ring
    rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hε : (i.mutate k).ε = ClusterTransformation.mutationMatrix i.ε k := by
    ext a b
    simp only [Feed.mutate, ClusterTransformation.mutationMatrix, Matrix.of_apply, ← h]
    split_ifs <;> ring
  simp only [rationalFeed, ClusterTransformation.mutation, hε]
  rfl

/-- The mutation of a feed, along the identity of its index set. -/
theorem isMutation_rationalFeed (i : Feed I) (k : I) :
    (rationalFeed i).IsMutation (rationalFeed (i.mutate k)) k (Equiv.refl I) := by
  refine ⟨fun _ => rfl, fun a b h => ?_, fun a b ha hb h => ?_, fun a b ha hb h => ?_⟩
  · simp [rationalFeed, Feed.mutate, h]
  · have h' : i.ε a k * i.ε k b ≤ 0 := h
    simp only [rationalFeed, Feed.mutate, Matrix.of_apply, Equiv.refl_apply, ha, hb, or_self,
      if_false]
    rcases le_total 0 (i.ε a k) with h1 | h1 <;> rcases le_total 0 (i.ε k b) with h2 | h2
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h' (mul_nonneg h1 h2)
      simp [h1, h2, this]
    · simp [h1, h2]
    · simp [h1, h2]
    · have : i.ε a k * i.ε k b = 0 := le_antisymm h' (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      simp [h1, h2, this]
  · have h' : 0 < i.ε a k * i.ε k b := h
    simp only [rationalFeed, Feed.mutate, Matrix.of_apply, Equiv.refl_apply, ha, hb, or_self,
      if_false]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1.le, h2.le, abs_of_pos h1]
    · simp [h1.le, h2.le, abs_of_neg h1]
      ring

/-- The operators `exp (i ∑ v_p x_p)` of the generators `x_p = πi ħ_p ∂/∂a_p - ∑ ε_pq a_q` are a
representation of the Heisenberg algebra. -/
theorem isHeisenbergRepresentation_doubleSystem (f : _root_.Cluster.RationalFeed I) {ħ : ℝ}
    (hħ : 0 < ħ) : Cluster.IsHeisenbergRepresentation f ħ fun v => f.doubleSystem ħ (v, 0) where
  hbar_pos := hħ
  norm_map v x := (f.weylSystem_doubleSystem ħ).norm_map _ x
  map_mul u v := by
    have h : doubleForm ħ f.ε (fun q => (f.d q : ℝ)) (u, 0) (v, 0) =
        2 * (Real.pi * ħ * ∑ p, ∑ q, u p * v q * (f.ε p q / f.d q)) := by
      simp only [doubleForm, xForm, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.compl₁₂_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, Matrix.toBilin'_apply, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [(f.weylSystem_doubleSystem ħ).map_mul, h, Prod.mk_add_mk, add_zero, neg_div,
      mul_div_cancel_left₀ _ two_ne_zero]
  continuous x := ((f.weylSystem_doubleSystem ħ).continuous_apply x).comp
    (continuous_id.prodMk continuous_const)

omit [DecidableEq I] in
/-- A unitary operator carries representations of the Heisenberg algebra along. -/
theorem isHeisenbergRepresentation_conj {f : _root_.Cluster.RationalFeed I} {ħ : ℝ}
    {W : (I → ℝ) → L2 I →L[ℂ] L2 I} (hW : Cluster.IsHeisenbergRepresentation f ħ W)
    (R : L2 I ≃ₗᵢ[ℂ] L2 I) : Cluster.IsHeisenbergRepresentation f ħ fun v =>
      (R.symm : L2 I →L[ℂ] L2 I) ∘L W v ∘L (R : L2 I →L[ℂ] L2 I) where
  hbar_pos := hW.hbar_pos
  norm_map v x := by
    change ‖R.symm (W v (R x))‖ = ‖x‖
    rw [R.symm.norm_map, hW.norm_map, R.norm_map]
  map_mul u v := by
    ext1 x
    exact (congrArg R.symm ((congrArg (W u) (R.apply_symm_apply _)).trans
      (DFunLike.congr_fun (hW.map_mul u v) (R x)))).trans (map_smul R.symm _ _)
  continuous x := R.symm.continuous.comp (hW.continuous (R x))

/-- The operators `exp (i ∑ v_p x_p)` of the generators `x_p = 2πi ħ_p ∂/∂a_p - ∑ [ε_pq]₊ a_q`. -/
noncomputable def heisenberg (i : Feed I) (ħ : ℝ) (v : I → ℝ) : L2 I →L[ℂ] L2 I :=
  ((realisation i ħ).symm : L2 I →L[ℂ] L2 I) ∘L (rationalFeed i).doubleSystem ħ (v, 0) ∘L
    (realisation i ħ : L2 I →L[ℂ] L2 I)

/-- These operators are a representation of the Heisenberg algebra. -/
theorem isHeisenbergRepresentation_heisenberg (i : Feed I) {ħ : ℝ} (hħ : 0 < ħ) :
    Cluster.IsHeisenbergRepresentation (rationalFeed i) ħ (heisenberg i ħ) :=
  isHeisenbergRepresentation_conj (isHeisenbergRepresentation_doubleSystem (rationalFeed i) hħ) _

/-- The group of the generator `x_p` in the first realisation. -/
theorem doubleSystem_smul_single (f : _root_.Cluster.RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    f.doubleSystem ħ (t • Pi.single p 1, 0) = f.xGroup ħ p t := by
  simp [f.xGroup_eq, doubleX, xFrame]

/-- The operator `exp (i t x_p)` takes `h` to
`a ↦ exp (-i t ∑ [ε_pq]₊ a_q) h (a - 2π ħ_p t e_p)`, so `x_p = 2πi ħ_p ∂/∂a_p - ∑ [ε_pq]₊ a_q`. -/
theorem heisenberg_smul_single (i : Feed I) {ħ : ℝ} (hħ : ħ ≠ 0) (p : I) (t : ℝ) :
    heisenberg i ħ (t • Pi.single p 1) =
      phase ⟨fun a => -t * ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * a q, by fun_prop⟩ *
        translation (Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) := by
  refine ContinuousLinearMap.ext fun x => (realisation i ħ).injective ?_
  change realisation i ħ ((realisation i ħ).symm ((rationalFeed i).doubleSystem ħ
    (t • Pi.single p 1, 0) (realisation i ħ x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, doubleSystem_smul_single]
  set u : I → ℝ := Pi.single p (-t * (Real.pi * (ħ / i.d p))) with hu
  have hd : ((rationalFeed i).d p : ℝ) = i.d p := by simp [rationalFeed]
  have hφ (a : I → ℝ) := two_mul_sum_max (i.ε p) a
  have huv (a : I → ℝ) : (2 : ℝ) • (a + u) =
      (2 : ℝ) • a + Pi.single p (-t * (2 * Real.pi * (ħ / i.d p))) := by
    rw [smul_add, hu, ← Pi.single_smul]
    congr 2
    simp only [smul_eq_mul]
    ring
  have hT : ((phase ⟨fun a => -t * ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * a q, by fun_prop⟩ *
      translation (Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) : L2 I →L[ℂ] L2 I) x :
        (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      Complex.exp (((-t * ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * a q : ℝ) : ℂ) * Complex.I) *
        x (a + Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) := by
    filter_upwards [coeFn_phase ⟨fun a => -t * ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * a q, by fun_prop⟩
      (translation (Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) x),
      coeFn_translation (Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) x] with a h1 h2
    rw [mul_apply_eq_comp, h1, h2]
    rfl
  refine Lp.ext ?_
  rw [xGroup, hd, mul_apply_eq_comp]
  filter_upwards [coeFn_phase ⟨fun a => -t * (rationalFeed i).logMonomial p a, by fun_prop⟩
      (translation u (realisation i ħ x)), coeFn_translation u (realisation i ħ x),
    (measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp
      (coeFn_realisation i ħ (h := x) .rfl), coeFn_realisation i ħ hT] with a h1 h2 h3 h4
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, h4, huv, Circle.coe_exp, Circle.coe_exp]
  have hE : -t * (rationalFeed i).logMonomial p a + (2 * Real.pi * ħ)⁻¹ * gaugeForm i (a + u) =
      (2 * Real.pi * ħ)⁻¹ * gaugeForm i a +
        -t * ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * ((2 : ℝ) • a) q := by
    have h5 : ∑ q, ((max (i.ε p q) 0 : ℤ) : ℝ) * ((2 : ℝ) • a) q =
        ∑ j, |(i.ε p j : ℝ)| * a j + (rationalFeed i).logMonomial p a := by
      rw [← show ∑ q, (i.ε p q : ℝ) * a q = (rationalFeed i).logMonomial p a by
        simp [logMonomial, rationalFeed], ← hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp; ring
    have hd0 : (i.d p : ℝ) ≠ 0 := by exact_mod_cast (i.d_pos p).ne'
    rw [h5, hu, gaugeForm_add_single]
    field_simp
    ring
  have hC := congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) hE
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add] at hC
  change Complex.exp (((-t * (rationalFeed i).logMonomial p a : ℝ) : ℂ) * Complex.I) * _ = _
  linear_combination (√|2 ^ Fintype.card I| : ℂ) *
    x ((2 : ℝ) • a + Pi.single p (-t * (2 * Real.pi * (ħ / i.d p)))) * hC

/-- The monomial map of the double on the combinations of the generators `x_p`. -/
theorem doubleMap_smul_single (f : _root_.Cluster.RationalFeed I) (k p : I) (t : ℝ) :
    doubleMap f.ε k (t • Pi.single p 1, 0) = (t • Cluster.monomialImage f k p, 0) := by
  have h : Cluster.monomialImage f k p = frameMutation f.ε k xFrame p := by
    unfold Cluster.monomialImage frameMutation
    split_ifs
    · rfl
    · rw [← Int.cast_smul_eq_zsmul ℝ]
      rfl
  have h1 : ((t • Pi.single p 1, 0) : (I → ℝ) × (I → ℝ)) = t • doubleX p := by
    simp [doubleX, xFrame]
  rw [h1, map_smul, doubleMap_doubleX, h]
  exact (congrArg (t • ·) (map_frameMutation (LinearMap.inl ℝ (I → ℝ) (I → ℝ)) f.ε k xFrame
    p).symm).trans (map_smul _ _ _).symm

/-- The monomial part of the operator of a mutation carries each generator of the mutated feed to
its monomial image. -/
theorem isMonomialIntertwiner_mutationIntertwinerPrime (i : Feed I) (ħ : ℝ) (k : I) :
    Cluster.IsMonomialIntertwiner (rationalFeed i) k (Equiv.refl I) (heisenberg i ħ)
      (heisenberg (i.mutate k) ħ) (i.mutationIntertwinerPrime ħ k) := by
  intro p t x
  refine (realisation i ħ).injective ?_
  rw [← mutationPullback_realisation]
  change (rationalFeed i).mutationPullback k (Equiv.refl I) (realisation (i.mutate k) ħ
    ((realisation (i.mutate k) ħ).symm ((rationalFeed (i.mutate k)).doubleSystem ħ
      (t • Pi.single p 1, 0) (realisation (i.mutate k) ħ x)))) =
    realisation i ħ ((realisation i ħ).symm ((rationalFeed i).doubleSystem ħ
      (t • Cluster.monomialImage (rationalFeed i) k p, 0)
        (realisation i ħ (i.mutationIntertwinerPrime ħ k x))))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    ← mutationPullback_realisation, ← doubleMap_smul_single, rationalFeed_mutate]
  exact (rationalFeed i).intertwines_mutationPullback ħ k (t • Pi.single p 1, 0) _

/-- The functions of the generator `x_k` are the operators `dilogOperator` of a feed. -/
theorem functionalCalculus_heisenberg (i : Feed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    {Φ : ℝ → C(ℝ, Circle)} {F : ℝ →ᵇ ℂ} (hF : ∀ x, (Φ (ħ / i.d k) x : ℂ) = F x) (h : L2 I) :
    ((isHeisenbergRepresentation_heisenberg i hħ).unitaryGroup k).functionalCalculus F h =
      i.dilogOperator ħ Φ k (fun j => max (i.ε k j) 0) h := by
  have h0 : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hd : ((rationalFeed i).d k : ℝ) = i.d k := by simp [rationalFeed]
  refine (realisation i ħ).injective ?_
  rw [← functionalCalculus_realisation i hħ.ne' k (by simp [h0])
    (φ := (rationalFeed i).logMonomial k)
    (fun a => by simpa [logMonomial, rationalFeed] using two_mul_sum_max (i.ε k) a)
    ((rationalFeed i).unitaryGroup_xGroup ħ k) (fun t => by rw [xGroup, hd]) hF h,
    UnitaryGroup.functionalCalculus_eq_calculus, UnitaryGroup.functionalCalculus_eq_calculus]
  refine UnitaryGroup.intertwine_calculus _ _ (realisation i ħ : L2 I →L[ℂ] L2 I)
    (fun t x => ?_) F h
  change realisation i ħ ((realisation i ħ).symm ((rationalFeed i).doubleSystem ħ
    (t • Pi.single k 1, 0) (realisation i ħ x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply, doubleSystem_smul_single]
  rfl

/-- For every family `Φ` of functions on the line the operator of a mutation is the function
`Φ (ħ / d_k)` of the generator `x_k` after the monomial part. -/
theorem xMutationIntertwiner_apply (i : Feed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    {Φ : ℝ → C(ℝ, Circle)} {F : ℝ →ᵇ ℂ} (hF : ∀ x, (Φ (ħ / i.d k) x : ℂ) = F x) (h : L2 I) :
    i.xMutationIntertwiner ħ Φ k h =
      ((isHeisenbergRepresentation_heisenberg i hħ).unitaryGroup k).functionalCalculus F
        (i.mutationIntertwinerPrime ħ k h) :=
  (functionalCalculus_heisenberg i hħ k hF _).symm

/-- **Mutation intertwiners.** For every feed and `ħ > 0`, the operator
`ClusterAlgebra.Feed.xMutationIntertwiner` for the quantum dilogarithm of Fock and Goncharov is
`Published.Cluster.xMutationIntertwiner` for the representations by the operators
`x_p = 2πi ħ_p ∂/∂a_p - ∑ [ε_pq]₊ a_q` of the feed and of its mutation, and for the intertwiner
`ClusterAlgebra.Feed.mutationIntertwinerPrime` of the monomial part. -/
theorem xMutationIntertwiner_eq (i : Feed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I) :
    (i.xMutationIntertwiner ħ Complex.fockGoncharovDilog k : L2 I →L[ℂ] L2 I) =
      Cluster.xMutationIntertwiner (isMutation_rationalFeed i k)
        (isHeisenbergRepresentation_heisenberg i hħ)
        (isHeisenbergRepresentation_heisenberg (i.mutate k) hħ)
        (isMonomialIntertwiner_mutationIntertwinerPrime i ħ k) := by
  have hd : ((rationalFeed i).d k : ℝ) = i.d k := by simp [rationalFeed]
  exact ContinuousLinearMap.ext fun h => xMutationIntertwiner_apply i hħ k
    (fun x => by rw [hd, fockGoncharovDilog_eq_fockGoncharovPhiLine]) h

end Published.Links.XMutationIntertwiner
