import Canon.Lemmas.LieSuper.Duflo.FilteredSum
import Canon.Lemmas.LieSuper.Duflo.DufloMap

/-!
# Integration along a coderivation

Let `s` be a Lie superalgebra with zero bracket over a field of characteristic zero, so that
`U(s)` is the symmetric algebra of a super vector space, and let `D` be an even coderivation of
`U(s)` that lowers the degree. If `δ` is an even functional without constant term and `P` is an
element with `D P = ∑ δ(P') P''` (Sweedler notation), then for every linear map `ψ` on `U(s)`

`ψ P = (exp⋆ j * (ψ ∘ exp D)) P`, where `j = -∑ₘ δ ∘ D ^ m / (m + 1)!`

(`LieSuper.UniversalEnveloping.apply_eq_cexp_mul_comp_exp`); equivalently
`exp D (∑ E(P') P'') = P` for `E = exp⋆ j`.

For the proof, composition with `D` is a derivation `d` of the convolution algebra
(`convPrecomp_mul`), the operator `d - δ * ·` kills every map at `P`, and its exponential is
computed by the exponential formula `PowerSeries.flow_add_mulLeft_one`, summed at `t = 1` with
`convSum`.
-/

open Finset

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Precomp

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L) {A : Type*} [Ring A] [Algebra R A]

/-- Composition with an operator `D` on `U(g)`, as a linear map of the convolution algebra. -/
noncomputable def convPrecomp (D : Module.End R (UniversalEnveloping g)) :
    WithConv (UniversalEnveloping g →ₗ[R] A) →ₗ[R]
      WithConv (UniversalEnveloping g →ₗ[R] A) where
  toFun ψ := WithConv.toConv (ψ.ofConv ∘ₗ D)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `convPrecomp g D`. -/
theorem convPrecomp_apply (D : Module.End R (UniversalEnveloping g))
    (ψ : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    convPrecomp g D ψ = WithConv.toConv (ψ.ofConv ∘ₗ D) :=
  rfl

/-- The iterates of `convPrecomp g D` are the compositions with the powers of `D`. -/
theorem convPrecomp_pow_apply (D : Module.End R (UniversalEnveloping g)) (m : ℕ)
    (ψ : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    (convPrecomp g D ^ m) ψ = WithConv.toConv (ψ.ofConv ∘ₗ D ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, convPrecomp_apply, WithConv.ofConv_toConv,
      LinearMap.comp_assoc, pow_succ]
    rfl

/-- For a coderivation `D`, composition with `D` has the Leibniz rule for the convolution. -/
theorem convPrecomp_mul {D : Module.End R (UniversalEnveloping g)}
    (hD : ∀ c, comul g (D c) = TensorProduct.map D LinearMap.id (comul g c) +
      TensorProduct.map LinearMap.id D (comul g c))
    (f h : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    convPrecomp g D (f * h) = convPrecomp g D f * h + f * convPrecomp g D h := by
  apply WithConv.ofConv_injective
  ext c
  change convolve g f.ofConv h.ofConv (D c) =
    convolve g (f.ofConv ∘ₗ D) h.ofConv c + convolve g f.ofConv (h.ofConv ∘ₗ D) c
  rw [convolve_apply, convolve_apply, convolve_apply, hD, map_add, map_add,
    TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_id, LinearMap.comp_id]

/-- The cap product with a functional `δ`, followed by a linear map `φ`, is the convolution of
`δ` and `φ`. -/
theorem apply_convolve_counit_id (δ : UniversalEnveloping g →ₗ[R] R)
    (φ : UniversalEnveloping g →ₗ[R] A) (c : UniversalEnveloping g) :
    φ (convolve g (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ δ) LinearMap.id c) =
      convolve g (Algebra.linearMap R A ∘ₗ δ) φ c := by
  rw [convolve_apply, convolve_apply]
  induction comul g c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [← Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A functional that vanishes on the odd part is invariant under the parity automorphism. -/
theorem apply_parityHom_of_even (δ : UniversalEnveloping g →ₗ[R] R)
    (hδ : ∀ c ∈ part g 1, δ c = 0) (c : UniversalEnveloping g) :
    δ (parityHom g c) = δ c := by
  have key : ∀ (i : ZMod 2) (m : UniversalEnveloping g), m ∈ part g i →
      δ (parityHom g m) = δ m := by
    intro i m hm
    rw [parityHom_of_mem hm, map_smul]
    rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) i with rfl | rfl
    · rw [ZMod.val_zero, pow_zero, one_smul]
    · rw [hδ m hm, smul_zero]
  induction c using DirectSum.Decomposition.inductionOn (part g) with
  | zero => simp
  | @homogeneous i m => exact key i m m.2
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For an operator `D` that commutes with the parity automorphism and a functional `δ` that
vanishes on the odd part, `δ ∘ D ^ m` vanishes on the odd part. -/
theorem apply_pow_eq_zero_of_mem_part_one [Invertible (2 : R)]
    {D : Module.End R (UniversalEnveloping g)}
    (hpar : ∀ c, D (parityHom g c) = parityHom g (D c)) (δ : UniversalEnveloping g →ₗ[R] R)
    (hδ : ∀ c ∈ part g 1, δ c = 0) (m : ℕ) {c : UniversalEnveloping g}
    (hc : c ∈ part g 1) :
    δ ((D ^ m) c) = 0 := by
  have h1 : ∀ (m : ℕ) (c : UniversalEnveloping g),
      (D ^ m) (parityHom g c) = parityHom g ((D ^ m) c) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hpar, ih]
  have h2 := apply_parityHom_of_even g δ hδ ((D ^ m) c)
  have h3 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [← h1, parityHom_of_mem hc, h3, pow_one, map_smul, map_smul, neg_smul, one_smul] at h2
  have h4 : (2 : R) * δ ((D ^ m) c) = 0 := by
    rw [two_mul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  have h5 := congrArg (fun x => ⅟(2 : R) * x) h4
  simpa using h5

/-- An operator that lowers the degree raises the filtration of the convolution algebra. -/
theorem convPrecomp_mem_convGE (hg : g.bracket = 0) {D : Module.End R (UniversalEnveloping g)}
    (hlow : ∀ n m, n ≤ m → ∀ c, degreeComp g hg m (D (degreeComp g hg n c)) = 0) {n : ℕ}
    {ψ : WithConv (UniversalEnveloping g →ₗ[R] A)} (hψ : ψ ∈ convGE g hg A n) :
    convPrecomp g D ψ ∈ convGE g hg A (n + 1) := by
  intro d hd
  apply WithConv.ofConv_injective
  ext c
  change ψ.ofConv (D (degreeComp g hg d c)) = 0
  exact apply_eq_zero_of_mem_convGE g hg hψ fun m hm => hlow d m (by omega) c

/-- The `m`-th iterate of the composition with an operator that lowers the degree raises the
filtration of the convolution algebra by `m`. -/
theorem convPrecomp_pow_mem_convGE (hg : g.bracket = 0)
    {D : Module.End R (UniversalEnveloping g)}
    (hlow : ∀ n m, n ≤ m → ∀ c, degreeComp g hg m (D (degreeComp g hg n c)) = 0) {n : ℕ}
    {ψ : WithConv (UniversalEnveloping g →ₗ[R] A)} (hψ : ψ ∈ convGE g hg A n) (m : ℕ) :
    (convPrecomp g D ^ m) ψ ∈ convGE g hg A (n + m) := by
  induction m with
  | zero => exact hψ
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ← add_assoc]
    exact convPrecomp_mem_convGE g hg hlow ih

end Precomp

section Integration

variable {k : Type*} [Field k] [CharZero k] {W : Type*} [AddCommGroup W] [Module k W]
  (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {A : Type*} [Ring A] [Algebra k A]

/-- **Integration along a coderivation.** Let `D` be an even coderivation of `U(s)`, for a zero
bracket, that lowers the degree, `δ` an even functional without constant term and `P` an element
with `D P = ∑ δ(P') P''`. Then every linear map `ψ` satisfies
`ψ P = (exp⋆ j * (ψ ∘ exp D)) P` with `j = -∑ₘ δ ∘ D ^ m / (m + 1)!`. -/
theorem apply_eq_cexp_mul_comp_exp (D : Module.End k (UniversalEnveloping s))
    (hD : ∀ c, comul s (D c) = TensorProduct.map D LinearMap.id (comul s c) +
      TensorProduct.map LinearMap.id D (comul s c))
    (hpar : ∀ c, D (parityHom s c) = parityHom s (D c))
    (hlow : LowersDegree s hs D)
    (δ : UniversalEnveloping s →ₗ[k] k) (hδ : ∀ c ∈ part s 1, δ c = 0) (hδ1 : δ 1 = 0)
    (P : UniversalEnveloping s)
    (hP : D P = convolve s (Algebra.linearMap k (UniversalEnveloping s) ∘ₗ δ) LinearMap.id P)
    (ψ : UniversalEnveloping s →ₗ[k] A) :
    ψ P = (cexp s hs (WithConv.toConv (Algebra.linearMap k A ∘ₗ Duflo.jacOf s hs D δ)) *
        WithConv.toConv (ψ ∘ₗ expOf s hs D)).ofConv P := by
  change ψ P = (cexp s hs (WithConv.toConv (Algebra.linearMap k A ∘ₗ byDegree s hs fun n =>
      ∑ m ∈ Finset.Iic n, ((m + 1).factorial : k)⁻¹ • ((-δ) ∘ₗ D ^ m))) *
    WithConv.toConv (ψ ∘ₗ byDegree s hs fun n =>
      ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ • D ^ m)).ofConv P
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  set d : WithConv (UniversalEnveloping s →ₗ[k] A) →ₗ[k]
    WithConv (UniversalEnveloping s →ₗ[k] A) := convPrecomp s D with hd_def
  set f : WithConv (UniversalEnveloping s →ₗ[k] A) :=
    WithConv.toConv (Algebra.linearMap k A ∘ₗ (-δ)) with hf_def
  have hd : ∀ a b, d (a * b) = d a * b + a * d b := convPrecomp_mul s hD
  have hdf : ∀ m, (d ^ m) f =
      WithConv.toConv (Algebra.linearMap k A ∘ₗ ((-δ) ∘ₗ D ^ m)) := by
    intro m
    rw [hd_def, convPrecomp_pow_apply, hf_def, WithConv.ofConv_toConv, LinearMap.comp_assoc]
  have hcomm : ∀ i j, Commute ((d ^ i) f) ((d ^ j) f) := by
    intro i j
    rw [hdf i]
    refine commute_toConv_of_even s _ (fun u hu => ?_) _
    rw [LinearMap.comp_apply, LinearMap.neg_apply,
      apply_pow_eq_zero_of_mem_part_one s hpar δ hδ i hu, neg_zero]
  have hf1 : f ∈ convGE s hs A 1 := by
    intro e he
    obtain rfl : e = 0 := by omega
    apply WithConv.ofConv_injective
    ext u
    rw [piece_zero_apply, hf_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
      LinearMap.neg_apply, hδ1, neg_zero, map_zero, smul_zero]
    rfl
  have hfm : ∀ m, (d ^ m) f ∈ convGE s hs A (m + 1) := by
    intro m
    have h := convPrecomp_pow_mem_convGE s hs hlow hf1 m
    rwa [add_comm] at h
  have hH : PowerSeries.flowIntegral d f ∈ filteredSeries s hs := by
    intro n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_flowIntegral]
      exact Submodule.zero_mem _
    | succ m =>
      rw [PowerSeries.coeff_succ_flowIntegral]
      exact Submodule.smul_mem _ _ (hfm m)
  have hH0 : PowerSeries.constantCoeff (PowerSeries.flowIntegral d f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_flowIntegral]
  have hW : PowerSeries.flow (d + LinearMap.mulLeft k f) 1 =
      GradedCompletion.evalSeries k (PowerSeries.flowIntegral d f) (PowerSeries.exp ℚ) :=
    PowerSeries.flow_add_mulLeft_one d hd f hcomm
  have hWf : PowerSeries.flow (d + LinearMap.mulLeft k f) 1 ∈ filteredSeries s hs := by
    intro n
    rw [hW, GradedCompletion.coeff_evalSeries]
    refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
    exact (Subalgebra.pow_mem _ hH q) n
  have hΨf : PowerSeries.flow d (WithConv.toConv ψ) ∈ filteredSeries s hs := by
    intro n
    rw [PowerSeries.coeff_flow]
    refine Submodule.smul_mem _ _ ?_
    have h := convPrecomp_pow_mem_convGE s hs hlow (mem_convGE_zero s hs (WithConv.toConv ψ)) n
    rwa [zero_add] at h
  have key : ∀ φ : WithConv (UniversalEnveloping s →ₗ[k] A),
      ((d + LinearMap.mulLeft k f) φ).ofConv P = 0 := by
    intro φ
    have h1 : (d φ).ofConv P =
        (WithConv.toConv (Algebra.linearMap k A ∘ₗ δ) * φ).ofConv P := by
      change φ.ofConv (D P) = convolve s (Algebra.linearMap k A ∘ₗ δ) φ.ofConv P
      rw [hP, apply_convolve_counit_id]
    have h2 : f = -WithConv.toConv (Algebra.linearMap k A ∘ₗ δ) := by
      rw [hf_def, LinearMap.comp_neg]
      rfl
    rw [LinearMap.add_apply, LinearMap.mulLeft_apply, WithConv.ofConv_add, LinearMap.add_apply,
      h1, h2, neg_mul, WithConv.ofConv_neg, LinearMap.neg_apply, add_neg_cancel]
  have hΩ : (convSum s hs (PowerSeries.flow (d + LinearMap.mulLeft k f)
      (WithConv.toConv ψ))).ofConv P = ψ P := by
    obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero s hs P
    have hΩf : PowerSeries.flow (d + LinearMap.mulLeft k f) (WithConv.toConv ψ) ∈
        filteredSeries s hs := by
      rw [PowerSeries.flow_add_mulLeft d hd f]
      exact Subalgebra.mul_mem _ hWf hΨf
    rw [convSum_apply s hs hΩf hN, Finset.sum_eq_single 0]
    · rw [PowerSeries.coeff_flow]
      simp
    · intro n _ hn
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [PowerSeries.coeff_flow, pow_succ', Module.End.mul_apply, WithConv.ofConv_smul,
        LinearMap.smul_apply, key, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  have hJ : convSum s hs (PowerSeries.flowIntegral d f) =
      WithConv.toConv (Algebra.linearMap k A ∘ₗ byDegree s hs fun n =>
        ∑ m ∈ Finset.Iic n, ((m + 1).factorial : k)⁻¹ • ((-δ) ∘ₗ D ^ m)) := by
    apply conv_ext s hs
    intro n
    have e1 : piece s hs n (WithConv.toConv (Algebra.linearMap k A ∘ₗ byDegree s hs fun n =>
        ∑ m ∈ Finset.Iic n, ((m + 1).factorial : k)⁻¹ • ((-δ) ∘ₗ D ^ m))) =
        ∑ m ∈ range (n + 1), ((m + 1).factorial : k)⁻¹ • piece s hs n ((d ^ m) f) := by
      apply WithConv.ofConv_injective
      ext u
      rw [piece_apply, WithConv.ofConv_toConv, LinearMap.comp_apply, byDegree_degreeComp,
        ← Nat.range_succ_eq_Iic, LinearMap.sum_apply, map_sum, WithConv.ofConv_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hdf m, WithConv.ofConv_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        piece_apply, WithConv.ofConv_toConv, LinearMap.comp_apply]
      rfl
    rw [piece_convSum, e1, Finset.sum_range_succ', Finset.sum_range_succ,
      PowerSeries.coeff_zero_flowIntegral, map_zero, add_zero, hfm n n (Nat.lt_succ_self n),
      smul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_succ_flowIntegral, map_smul]
  have hT : convSum s hs (PowerSeries.flow d (WithConv.toConv ψ)) =
      WithConv.toConv (ψ ∘ₗ byDegree s hs fun n =>
        ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ • D ^ m) := by
    rw [convSum]
    congr 1
    ext u
    rw [LinearMap.comp_apply, ← byDegree_comp_left]
    congr 2
    funext n
    ext v
    rw [← Nat.range_succ_eq_Iic]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_flow, hd_def, convPrecomp_pow_apply, WithConv.ofConv_smul,
      WithConv.ofConv_toConv, WithConv.ofConv_toConv, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  rw [PowerSeries.flow_add_mulLeft d hd f, convSum_mul s hs hWf hΨf, hW,
    ← cexp_convSum s hs hH hH0, hJ, hT] at hΩ
  exact hΩ.symm

end Integration

end UniversalEnveloping

end LieSuper
