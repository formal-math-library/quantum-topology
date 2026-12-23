/-
The pairing of `K₀(R)` is adjoint to the product through `[Res]`.
-/
import Canon.Lemmas.KLR.Gamma.Form
import Canon.Lemmas.KLR.K0.Bialgebra
import Canon.Lemmas.QuantumGroup.LusztigComul

/-!
# The pairing is adjoint to the product

For a symmetric form with `i · i = 2` and a symmetric matrix `Q` with nonzero entries off the
diagonal over a field, the pairing satisfies `(x, y y') = ([Res] x, y ⊗ y')`
(Khovanov–Lauda I, Proposition 3.3). On the classes of words both sides are the expansions of
values of Lusztig's form, for which the product is adjoint to `r`
(`QuantumGroup.LusztigFree.form_contract_comul`), and the classes of words span `K₀(R)` up to
nonzero scalars.

## Main results

* `KLRAlgebra.K0.IsGdimPairing.apply_mul_of_symm`: the adjunction.
-/

universe u v

open scoped TensorProduct DirectSum RatFunc

open LaurentPolynomial

namespace KLRAlgebra.K0

open QuantumGroup

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- The expansion at `q = 0` of a Laurent polynomial, as a series with rational coefficients. -/
noncomputable def expansion : ℤ[T;T⁻¹] →+* LaurentSeries ℚ :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).comp
    ((laurentSubalgebra ℤ ℚ).val.toRingHom.comp laurentEquiv.toRingHom)

/-- The expansion is injective. -/
theorem expansion_injective : Function.Injective expansion :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective.comp
    (Subtype.coe_injective.comp laurentEquiv.injective)

/-- The expansion of a power of `q`. -/
theorem expansion_T (n : ℤ) :
    expansion (T n) = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (RatFunc.X ^ n) :=
  congrArg (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)) (coe_laurentEquiv_T n)

/-- A map of `K₀(R)` to `ℚ((q))` that is semilinear for the expansion is determined by the classes
of the words. -/
theorem eq_of_simpleWord (f g : (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℚ)
    (hf : ∀ r x, f (r • x) = expansion r * f x) (hg : ∀ r x, g (r • x) = expansion r * g x)
    (h : ∀ w : List I, f (K0.divClass c Q (simpleWord w)) = g (K0.divClass c Q (simpleWord w)))
    (x : ⨁ ν, K₀ c Q ν) : f x = g x := by
  have hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (K0.divClass c Q)) := by
    rw [K0.span_divClass]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨r, u, hr, hu⟩ := exists_smul_divClass_eq_simpleWord c Q w
    refine mul_left_cancel₀ ((map_ne_zero_iff expansion expansion_injective).2 hr) ?_
    rw [← hf, ← hg, hu, h]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [hf, hg, hx]

omit hc hd in
/-- The pairing is semilinear in each variable for the expansion. -/
theorem IsGdimPairing.map_smul_expansion
    {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (r : ℤ[T;T⁻¹]) (x y : ⨁ ν, K₀ c Q ν) :
    HahnSeries.mapRingHom (Int.castRingHom ℚ) (B (r • x) y) =
        expansion r * HahnSeries.mapRingHom (Int.castRingHom ℚ) (B x y) ∧
      HahnSeries.mapRingHom (Int.castRingHom ℚ) (B x (r • y)) =
        expansion r * HahnSeries.mapRingHom (Int.castRingHom ℚ) (B x y) := by
  have hT : ∀ n : ℤ, HahnSeries.mapRingHom (Int.castRingHom ℚ)
      (HahnSeries.single n 1 : LaurentSeries ℤ) = expansion (T n) := fun n => by
    rw [expansion_T, map_zpow₀, show algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X =
      HahnSeries.single 1 1 from RatFunc.coe_X, ← RatFunc.single_zpow]
    simp
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    constructor
    · rw [add_smul, map_add, AddMonoidHom.add_apply, map_add, hp.1, hq.1, map_add, add_mul]
    · rw [add_smul, map_add, map_add, hp.2, hq.2, map_add, add_mul]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    constructor
    · rw [smul_assoc, map_zsmul, AddMonoidHom.zsmul_apply, IsGdimPairing.map_T_smul_left c Q hB,
        map_zsmul, map_mul, hT, map_zsmul, smul_mul_assoc]
    · rw [smul_assoc, map_zsmul, IsGdimPairing.map_T_smul_right c Q hB, map_zsmul, map_mul, hT,
        map_zsmul, smul_mul_assoc]

/-- **The pairing is adjoint to the product through `[Res]`** (Khovanov–Lauda I,
Proposition 3.3): `(x, y y') = ([Res] x, y ⊗ y')`. -/
theorem IsGdimPairing.apply_mul_of_symm
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (hΔ : K0.IsComul c Q Δ) {B : (⨁ ν, K₀ c Q ν) →+ (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing c Q B) (x y y' : ⨁ ν, K₀ c Q ν)
    (l : List ((⨁ ν, K₀ c Q ν) × ⨁ ν, K₀ c Q ν))
    (hl : Δ x = (l.map fun p => p.1 ⊗ₜ[ℤ[T;T⁻¹]] p.2).sum) :
    B x (y * y') = (l.map fun p => B y p.1 * B y' p.2).sum := by
  obtain ⟨C, hC⟩ := exists_cartanDatum c Q hc.out hd.out fun i j h => (hQ i j h).1
  let ψ : LaurentSeries ℤ →+* LaurentSeries ℚ := HahnSeries.mapRingHom (Int.castRingHom ℚ)
  have hψ : Function.Injective ψ := fun a b h => HahnSeries.ext (funext fun N =>
    Int.cast_injective (congrArg (fun f : LaurentSeries ℚ => f.coeff N) h))
  have hsl := fun r a b => (IsGdimPairing.map_smul_expansion c Q hB r a b).1
  have hsr := fun r a b => (IsGdimPairing.map_smul_expansion c Q hB r a b).2
  have hword : ∀ u v : List I, ψ (B (K0.divClass c Q (simpleWord u))
      (K0.divClass c Q (simpleWord v))) = algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)) :=
    IsGdimPairing.map_apply_simpleWord_eq_form c Q hQ C hC hB
  -- first: `y` and `y'` classes of words, `x` arbitrary
  have step : ∀ (u v : List I) (x : ⨁ ν, K₀ c Q ν)
      (l : List ((⨁ ν, K₀ c Q ν) × ⨁ ν, K₀ c Q ν)),
      Δ x = (l.map fun p => p.1 ⊗ₜ[ℤ[T;T⁻¹]] p.2).sum →
      ψ (B x (K0.divClass c Q (simpleWord u) * K0.divClass c Q (simpleWord v))) =
        (l.map fun p => ψ (B (K0.divClass c Q (simpleWord u)) p.1) *
          ψ (B (K0.divClass c Q (simpleWord v)) p.2)).sum := by
    intro u v x l hl
    let φ : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℚ :=
      TensorProduct.liftAddHom
        ((AddMonoidHom.mul.comp (ψ.toAddMonoidHom.comp (B (K0.divClass c Q (simpleWord u))))).compl₂
          (ψ.toAddMonoidHom.comp (B (K0.divClass c Q (simpleWord v)))))
        fun r a b => by
          show ψ (B _ (r • a)) * ψ (B _ b) = ψ (B _ a) * ψ (B _ (r • b))
          rw [hsr, hsr]
          ring
    have hφ : ∀ a b, φ (a ⊗ₜ[ℤ[T;T⁻¹]] b) = ψ (B (K0.divClass c Q (simpleWord u)) a) *
        ψ (B (K0.divClass c Q (simpleWord v)) b) := fun a b => rfl
    have hφs : ∀ (r : ℤ[T;T⁻¹]) t, φ (r • t) = expansion r * φ t := fun r t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', mul_add]
      | tmul a b => rw [TensorProduct.smul_tmul', hφ, hφ, hsr, mul_assoc]
    have h := eq_of_simpleWord c Q
      (ψ.toAddMonoidHom.comp (B.flip (K0.divClass c Q (simpleWord u) *
        K0.divClass c Q (simpleWord v))))
      (φ.comp Δ.toAddMonoidHom) (fun r a => hsl r a _)
      (fun r a => by
        show φ (Δ (r • a)) = expansion r * φ (Δ a)
        rw [map_smul, hφs])
      (fun w => by
        show ψ (B _ (_ * _)) = φ (Δ _)
        rw [← divClass_append, show simpleWord u ++ simpleWord v = simpleWord (u ++ v) from
          (List.map_append).symm, hword, LusztigFree.word_append,
          ← LusztigFree.form_contract_comul, ← List.ofFn_get w,
          IsComul.map_simpleWord_of_symm c Q hQ hΔ C hC, LusztigFree.comul_word_ofFn]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          LusztigFree.contract_tmul, smul_smul, smul_eq_mul, hφs, hφ, hword, expansion_T, map_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [LusztigFree.form_symm C (LusztigFree.word u),
          LusztigFree.form_symm C (LusztigFree.word v)]
        ring) x
    refine h.trans ?_
    show φ (Δ x) = _
    rw [hl, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => hφ p.1 p.2)
  -- then: `y` and `y'` arbitrary
  apply hψ
  rw [map_list_sum, List.map_map]
  let g : (⨁ ν, K₀ c Q ν) → (⨁ ν, K₀ c Q ν) → LaurentSeries ℚ := fun a b =>
    (l.map fun p => ψ (B a p.1) * ψ (B b p.2)).sum
  have gl : ∀ b, ∃ f : (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℚ, ∀ a, f a = g a b := fun b =>
    ⟨AddMonoidHom.mk' (fun a => g a b) fun a a' => by
      simp only [g, map_add, AddMonoidHom.add_apply, add_mul, List.sum_map_add], fun _ => rfl⟩
  have gr : ∀ a, ∃ f : (⨁ ν, K₀ c Q ν) →+ LaurentSeries ℚ, ∀ b, f b = g a b := fun a =>
    ⟨AddMonoidHom.mk' (fun b => g a b) fun b b' => by
      simp only [g, map_add, AddMonoidHom.add_apply, mul_add, List.sum_map_add], fun _ => rfl⟩
  have sl : ∀ r a b, g (r • a) b = expansion r * g a b := fun r a b => by
    simp only [g, ψ, hsl, mul_assoc, List.sum_map_mul_left]
  have sr : ∀ r a b, g a (r • b) = expansion r * g a b := fun r a b => by
    simp only [g, ψ, hsl, mul_left_comm (_ : LaurentSeries ℚ) (expansion r), List.sum_map_mul_left]
  have h1 : ∀ (v : List I) (a : ⨁ ν, K₀ c Q ν),
      ψ (B x (a * K0.divClass c Q (simpleWord v))) = g a (K0.divClass c Q (simpleWord v)) := by
    intro v a
    obtain ⟨f, hf⟩ := gl (K0.divClass c Q (simpleWord v))
    rw [← hf]
    refine eq_of_simpleWord c Q (ψ.toAddMonoidHom.comp ((B x).comp
      (AddMonoidHom.mulRight (K0.divClass c Q (simpleWord v))))) f (fun r a => ?_)
      (fun r a => by rw [hf, hf, sl]) (fun u => (step u v x l hl).trans (hf _).symm) a
    show ψ (B x (r • a * _)) = expansion r * ψ (B x (a * _))
    rw [smul_mul_assoc, hsr]
  obtain ⟨f, hf⟩ := gr y
  show ψ (B x (y * y')) = _
  refine Eq.trans ?_ ((hf y').trans (congrArg List.sum (List.map_congr_left fun p _ =>
    (map_mul ψ (B y p.1) (B y' p.2)).symm)))
  exact eq_of_simpleWord c Q (ψ.toAddMonoidHom.comp ((B x).comp (AddMonoidHom.mulLeft y))) f
    (fun r b => by
      show ψ (B x (y * r • b)) = expansion r * ψ (B x (y * b))
      rw [mul_smul_comm, hsr])
    (fun r b => by rw [hf, hf, sr]) (fun v => (h1 v y).trans (hf _).symm) y'

end KLRAlgebra.K0
