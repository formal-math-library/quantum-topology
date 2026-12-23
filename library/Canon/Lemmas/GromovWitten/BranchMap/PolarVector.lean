/-
Vectors that describe polar parts at the marks of a stable curve.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.BranchMap.Laws
import Canon.Lemmas.GromovWitten.Functions.PolarParts
import Canon.Lemmas.GromovWitten.Tangent.Basic

/-!
# Vectors of polar parts

The polar parts at the marks of a stable curve are described by a number `u` and the coefficients of
a monic polynomial `Q` without constant term for every mark: the polar part is `Q (u / z)` with a
coordinate `z`.  The centred power sums of the branch divisor of the function with these polar parts
are homogeneous in the vector, do not change under isomorphisms of curves, and vanish only for the
zero vector.

## Main definitions

* `GromovWitten.polarPolynomial`, `GromovWitten.polarParts`, `GromovWitten.polarBranch`.
* `GromovWitten.dilatePolar`: the action of the scalars.
* `GromovWitten.branchPowerSum`: the centred power sums of the branch divisor.

## Main results

* `GromovWitten.branchPowerSum_dilatePolar`: homogeneity.
* `GromovWitten.branchPowerSum_map`: isomorphisms of curves.
* `GromovWitten.eq_zero_of_branchPowerSum`: they vanish only for the zero vector.
-/

open Set Filter Topology Polynomial
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Polynomial

variable {d : ℕ}

/-- The monic polynomial of degree `d` without constant term in which `a j` is the coefficient of
`X ^ (j + 1)`. -/
def polarPolynomial (d : ℕ) (a : Fin (d - 1) → ℂ) : ℂ[X] :=
  X ^ d + ∑ j : Fin (d - 1), C (a j) * X ^ (j.1 + 1)

/-- The coefficients of the polynomial. -/
theorem coeff_polarPolynomial (a : Fin (d - 1) → ℂ) (l : ℕ) :
    (polarPolynomial d a).coeff l =
      if l = d then 1 else if h : 0 < l ∧ l < d then a ⟨l - 1, by omega⟩ else 0 := by
  rw [polarPolynomial, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hl : l = d
  · rw [if_pos hl, if_pos hl, Finset.sum_eq_zero, add_zero]
    exact fun j _ => if_neg (by omega)
  · rw [if_neg hl, if_neg hl, zero_add]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l - 1, by omega⟩]
      · exact if_pos (by simp; omega)
      · exact fun j _ hj => if_neg fun h' => hj (Fin.ext (by simp; omega))
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

/-- The degree of the polynomial. -/
theorem natDegree_polarPolynomial (a : Fin (d - 1) → ℂ) : (polarPolynomial d a).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun l hl => ?_) ?_
  · rw [coeff_polarPolynomial, if_neg (by omega), dif_neg (by omega)]
  · rw [coeff_polarPolynomial, if_pos rfl]
    exact one_ne_zero

/-- The polynomial is monic. -/
theorem monic_polarPolynomial (a : Fin (d - 1) → ℂ) : (polarPolynomial d a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polarPolynomial, coeff_polarPolynomial, if_pos rfl]

/-- The polynomial has no constant term. -/
theorem eval_zero_polarPolynomial (hd : 0 < d) (a : Fin (d - 1) → ℂ) :
    (polarPolynomial d a).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_polarPolynomial, if_neg (by omega), dif_neg (by omega)]

/-- The polynomial with scaled roots. -/
theorem scaleRoots_polarPolynomial (a : Fin (d - 1) → ℂ) (s : ℂ) :
    (polarPolynomial d a).scaleRoots s =
      polarPolynomial d fun j => s ^ (d - (j.1 + 1)) * a j := by
  ext l
  rw [coeff_scaleRoots, natDegree_polarPolynomial, coeff_polarPolynomial, coeff_polarPolynomial]
  split_ifs with h h'
  · simp [h]
  · rw [mul_comm]
    congr 2
    simp only
    omega
  · exact zero_mul _

/-- The polynomial determines the coefficients. -/
theorem polarPolynomial_injective : Function.Injective (polarPolynomial d) := fun a b h => by
  funext j
  have := congrArg (fun Q => Q.coeff (j.1 + 1)) h
  simp only [coeff_polarPolynomial] at this
  rwa [if_neg (by omega), dif_pos (by omega), if_neg (by omega), dif_pos (by omega)] at this

/-- The polynomial with the coefficients zero. -/
theorem polarPolynomial_zero : polarPolynomial d 0 = X ^ d := by
  simp [polarPolynomial]

end Polynomial

section Coordinates

open StableMappingClass.Recon Asymptotics

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The derivative of a function in the preferred chart. -/
theorem curveDeriv_eq_deriv {z : X → ℂ} {x : X} (hz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z x) :
    curveDeriv z x 1 = deriv (z ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [curveDeriv, hz.mfderiv]
  simp [writtenInExtChartAt, extChartAt, fderivWithin_univ, fderiv_eq_smul_deriv, chartAt_self_eq]

variable [RiemannSurface X]

/-- Polar parts in two coordinates which agree to high order differ by a holomorphic function. -/
theorem mdifferentiableAt_polarPart_sub {z z' : X → ℂ} {x : X}
    (hz : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z y)
    (hz' : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z' y) (h0 : z x = 0) (h0' : z' x = 0)
    (h1 : curveDeriv z x 1 ≠ 0) (h1' : curveDeriv z' x 1 ≠ 0) {m : ℕ}
    (h : (fun y => z y - z' y) =O[𝓝 x] fun y => (chartAt ℂ x y - chartAt ℂ x x) ^ (m + 2))
    {Q : ℂ[X]} (hQ : Q.natDegree ≤ m) (v : ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => polarPart Q v z y - polarPart Q v z' y) x := by
  set φ := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have hφ : φ.symm (φ x) = x := φ.left_inv hx
  have hd : ∀ {y : X → ℂ}, (∀ᶠ w in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) y w) →
      ∀ᶠ ζ in 𝓝 (φ x), DifferentiableAt ℂ (y ∘ φ.symm) ζ := fun hy =>
    Complex.analyticAt_iff_eventually_differentiableAt.1 (analyticAt_chart hx hy)
  have hc : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have := φ.continuousAt_symm (φ.map_source hx)
    rwa [ContinuousAt, hφ] at this
  have key := differentiableAt_polarPart_sub (z := z ∘ φ.symm) (z' := z' ∘ φ.symm) (hd hz) (hd hz')
    (by rw [Function.comp_apply, hφ, h0]) (by rw [Function.comp_apply, hφ, h0'])
    (by rwa [← curveDeriv_eq_deriv hz.self_of_nhds])
    (by rwa [← curveDeriv_eq_deriv hz'.self_of_nhds])
    ((h.comp_tendsto hc).congr' (Eventually.of_forall fun _ => rfl) ?_) hQ v
  · refine ((mdifferentiableAt_iff_differentiableAt.2 key).comp x
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hx)).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, polarPart]
    rw [φ.left_inv hy]
  · filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with ζ hζ
    simp only [Function.comp_apply]
    rw [φ.right_inv hζ]

end Coordinates

variable {g n : ℕ} {C D : StableNodalCurve g n}

/-- An isomorphism of curves carries functions with polar parts to such functions. -/
theorem IsPolarFunction.comp {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) {R : Fin n → C.carrier → ℂ} {R' : Fin n → D.carrier → ℂ}
    {f : D.carrier → ℂ} (h : IsPolarFunction D R' f)
    (hR : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => R' i (e.toEquiv y) - R i y) (C.mark i)) :
    IsPolarFunction C R fun y => f (e.toEquiv y) where
  mdifferentiableAt y hy := (h.mdifferentiableAt (e.toEquiv y) fun i hi => hy i
    (e.toEquiv.injective ((he.2 i).symm.trans hi))).comp y (e.mdifferentiable_toFun y)
  node_eq k := by
    obtain ⟨σ, hσ⟩ := he.exists_equiv
    rcases hσ k with hk | hk
    · simpa [hk] using h.node_eq (σ k)
    · simpa [hk] using (h.node_eq (σ k)).symm
  sub i := by
    have h1 := h.sub i
    rw [he.2] at h1
    refine ((h1.comp _ (e.mdifferentiable_toFun _)).add (hR i)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp

variable {μ : Fin n → ℕ} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {z : Fin n → C.carrier → ℂ}
  {f : C.carrier → ℂ}

/-- The polar parts described by a vector: at the mark `i` the polynomial with the coefficients
`(x i).2` in `(x i).1 / z i`. -/
def polarParts {X : Type*} (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (z : Fin n → X → ℂ) (i : Fin n) :
    X → ℂ :=
  polarPart (polarPolynomial (μ i) (x i).2) (x i).1 (z i)

/-- The vector with the number `(x i).1` multiplied by `t ^ k i`, and the polynomials scaled
accordingly. -/
def dilatePolar (k : Fin n → ℕ) (t : ℂ) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) :
    ∀ i, ℂ × (Fin (μ i - 1) → ℂ) :=
  fun i => (t ^ k i * (x i).1, fun j => t ^ (k i * (μ i - (j.1 + 1))) * (x i).2 j)

/-- The polynomials of the dilated vector. -/
theorem polarPolynomial_dilatePolar (k : Fin n → ℕ) (t : ℂ) (i : Fin n) :
    polarPolynomial (μ i) (dilatePolar k t x i).2 =
      (polarPolynomial (μ i) (x i).2).scaleRoots (t ^ k i) := by
  rw [scaleRoots_polarPolynomial]
  simp only [dilatePolar, pow_mul]

/-- The polar parts of the dilated vector are multiples. -/
theorem polarParts_dilatePolar {X : Type*} {k : Fin n → ℕ} {m : ℕ} (hk : ∀ i, k i * μ i = m) (t : ℂ)
    (z : Fin n → X → ℂ) (i : Fin n) (y : X) :
    polarParts (dilatePolar k t x) z i y = t ^ m * polarParts x z i y := by
  rw [polarParts, polarPolynomial_dilatePolar, polarPart, dilatePolar, mul_div_assoc,
    Polynomial.scaleRoots_eval_mul, natDegree_polarPolynomial, ← pow_mul, hk]
  rfl

/-- The branch divisor of a function with the polar parts described by a vector. -/
def polarBranch (C : StableNodalCurve g n) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : C.carrier → ℂ) :
    Multiset ℂ :=
  branchDivisor C (fun i => polarPolynomial (μ i) (x i).2) (fun i => (x i).1) f

open scoped Classical in
/-- The centred power sums of the branch divisor of the function with the polar parts described by a
vector, zero if there is no such function. -/
def branchPowerSum (C : StableNodalCurve g n) (z : Fin n → C.carrier → ℂ)
    (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (l : ℕ) : ℂ :=
  if h : ∃ f, IsPolarFunction C (polarParts x z) f then
    centredPowerSum l (polarBranch C x h.choose)
  else 0

/-- The branch values move with the function. -/
theorem polarBranch_add (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : C.carrier → ℂ) (c : ℂ) :
    polarBranch C x (fun y => f y + c) = (polarBranch C x f).map (· + c) := by
  have := branchDivisor_affine (C := C) (Q := fun i => polarPolynomial (μ i) (x i).2)
    (u := fun i => (x i).1) (fun _ => Iff.rfl) one_ne_zero (s := fun _ => 1)
    (fun _ => ⟨one_ne_zero, one_pow _⟩) c f
  simp only [one_mul, Polynomial.scaleRoots_one] at this
  exact this

/-- The centred power sums do not depend on the function. -/
theorem IsPolarFunction.branchPowerSum_eq (h : IsPolarFunction C (polarParts x z) f) (l : ℕ) :
    branchPowerSum C z x l = centredPowerSum l (polarBranch C x f) := by
  have hex : ∃ f, IsPolarFunction C (polarParts x z) f := ⟨f, h⟩
  obtain ⟨c, hc⟩ := hex.choose_spec.exists_eq_add h
  rw [branchPowerSum, dif_pos hex, funext hc, polarBranch_add]
  simpa using centredPowerSum_map_affine l (polarBranch C x f) 1 c

variable {k : Fin n → ℕ} {m : ℕ} (hk : ∀ i, k i * μ i = m)
include hk

/-- Multiples of a function have the dilated polar parts. -/
theorem IsPolarFunction.dilatePolar (h : IsPolarFunction C (polarParts x z) f) (t : ℂ) :
    IsPolarFunction C (polarParts (dilatePolar k t x) z) fun y => t ^ m * f y := by
  have := h.const_mul (t ^ m)
  rwa [← funext fun i => funext fun y => polarParts_dilatePolar hk t z i y] at this

/-- The branch values of a multiple. -/
theorem polarBranch_dilatePolar {t : ℂ} (ht : t ≠ 0) (f : C.carrier → ℂ) :
    polarBranch C (dilatePolar k t x) (fun y => t ^ m * f y) =
      (polarBranch C x f).map (t ^ m * ·) := by
  have := branchDivisor_affine (C := C) (Q := fun i => polarPolynomial (μ i) (x i).2)
    (u := fun i => (x i).1) (u' := fun i => (GromovWitten.dilatePolar k t x i).1)
    (fun i => by simp [GromovWitten.dilatePolar, ht]) (pow_ne_zero m ht) (s := fun i => t ^ k i)
    (fun i => ⟨pow_ne_zero _ ht, by rw [natDegree_polarPolynomial, ← pow_mul, hk]⟩) 0 f
  simp only [add_zero, ← polarPolynomial_dilatePolar] at this
  exact this

/-- Homogeneity, for scalars that are not zero. -/
private theorem branchPowerSum_dilatePolar_of_ne_zero {t : ℂ} (ht : t ≠ 0) (l : ℕ) :
    branchPowerSum C z (dilatePolar k t x) l = t ^ (m * l) * branchPowerSum C z x l := by
  by_cases hex : ∃ f, IsPolarFunction C (polarParts x z) f
  · obtain ⟨f, hf⟩ := hex
    rw [hf.branchPowerSum_eq, (hf.dilatePolar hk t).branchPowerSum_eq,
      polarBranch_dilatePolar hk ht, pow_mul]
    simpa using centredPowerSum_map_affine l (polarBranch C x f) (t ^ m) 0
  · rw [branchPowerSum, branchPowerSum, dif_neg hex, dif_neg, mul_zero]
    rintro ⟨f, hf⟩
    have h := hf.dilatePolar hk t⁻¹
    refine hex ⟨fun y => t⁻¹ ^ m * f y, ?_⟩
    rwa [show dilatePolar k t⁻¹ (dilatePolar k t x) = x from funext fun i => Prod.ext
      (by simp [dilatePolar, ht]) (funext fun j => by simp [dilatePolar, ht])] at h

/-- **Scaling**: the centred power sums are homogeneous. -/
theorem branchPowerSum_dilatePolar (hm : 0 < m) {l : ℕ} (hl : 0 < l) (t : ℂ) :
    branchPowerSum C z (dilatePolar k t x) l = t ^ (m * l) * branchPowerSum C z x l := by
  rcases eq_or_ne t 0 with rfl | ht
  swap
  · exact branchPowerSum_dilatePolar_of_ne_zero hk ht l
  have hml : m * l ≠ 0 := (Nat.mul_pos hm hl).ne'
  have hki : ∀ i, k i ≠ 0 := fun i h => by
    have := hk i
    rw [h, zero_mul] at this
    omega
  have h0 : branchPowerSum C z (0 : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) l = 0 := by
    have h := branchPowerSum_dilatePolar_of_ne_zero (C := C) (z := z) (x := 0) hk two_ne_zero l
    rw [show dilatePolar k 2 (0 : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) = 0 from funext fun i => Prod.ext
      (by simp [dilatePolar]) (funext fun j => by simp [dilatePolar])] at h
    by_contra hne
    have h2 := mul_right_cancel₀ hne ((one_mul _).trans h)
    exact absurd h2.symm (by exact_mod_cast (Nat.one_lt_two_pow hml).ne')
  have hx : dilatePolar k 0 x = 0 := funext fun i => Prod.ext (by simp [dilatePolar, hki])
    (funext fun j => by
      have : μ i - (j.1 + 1) ≠ 0 := by omega
      simp [dilatePolar, hki, this])
  rw [hx, h0, zero_pow hml, zero_mul]

omit hk

/-- A function with the polar parts described by a vector has poles at the marks where the number
is not zero. -/
theorem IsPolarFunction.hasMarkPoles_polarParts (h : IsPolarFunction C (polarParts x z) f)
    (hμ : ∀ i, 0 < μ i) (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1) :
    HasMarkPoles C μ (fun i => (x i).1) f := by
  have := IsPolarFunction.hasMarkPoles h (fun i => ⟨monic_polarPolynomial _, by
    rw [natDegree_polarPolynomial]; exact hμ i⟩) hz
  simpa only [natDegree_polarPolynomial] using this

/-- **Only at the zero vector** do the centred power sums vanish, as far as there are functions with
the polar parts. -/
theorem eq_zero_of_branchPowerSum (hμ : ∀ i, 0 < μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    (h : IsPolarFunction C (polarParts x z) f)
    (h0 : ∀ l, 2 ≤ l → l + 2 ≤ 2 * g + n + ∑ i, μ i → branchPowerSum C z x l = 0) : x = 0 := by
  have hf := h.hasMarkPoles_polarParts hμ hz
  have hcard := hf.card_branchDivisor (Q := fun i => polarPolynomial (μ i) (x i).2)
    fun i _ => natDegree_polarPolynomial _
  obtain ⟨c, hc⟩ := eq_replicate_of_centredPowerSum_eq_zero (B := polarBranch C x f)
    fun l h1 h2 => by
      rw [← h.branchPowerSum_eq]
      exact h0 l h1 (by rw [← hcard]; exact Nat.add_le_add_right h2 2)
  have h' : IsPolarFunction C (polarParts x z) fun y => f y + -c :=
    ⟨fun y hy => (h.mdifferentiableAt y hy).add mdifferentiableAt_const, fun k => by
      rw [h.node_eq], fun i => ((h.sub i).add mdifferentiableAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (add_sub_right_comm _ _ _))⟩
  have hB := polarBranch_add x f (-c)
  rw [hc, Multiset.map_replicate, add_neg_cancel] at hB
  obtain ⟨-, h2⟩ := (h'.hasMarkPoles_polarParts hμ hz).eq_zero_of_branchDivisor
    (Q := fun i => polarPolynomial (μ i) (x i).2)
    (fun i => ⟨monic_polarPolynomial _, eval_zero_polarPolynomial (hμ i) _⟩)
    fun b (hb : b ∈ polarBranch C x _) => Multiset.eq_of_mem_replicate (hB ▸ hb)
  refine funext fun i => Prod.ext (h2 i).1 (polarPolynomial_injective ?_)
  have := (h2 i).2
  rw [natDegree_polarPolynomial] at this
  exact this.trans polarPolynomial_zero.symm

/-- **Isomorphisms** of curves keep the centred power sums, if the polar parts correspond. -/
theorem branchPowerSum_map {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) {z' : Fin n → D.carrier → ℂ} {x' : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    (hμ : ∀ i, 0 < μ i) (hz' : ∀ i, RiemannSurface.order (z' i) (D.mark i) = 1)
    (h1 : ∀ i, (x' i).1 = 0 ↔ (x i).1 = 0) (h2 : ∀ i, (x' i).2 = (x i).2)
    (hR : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => polarParts x' z' i (e.toEquiv y) - polarParts x z i y) (C.mark i)) (l : ℕ) :
    branchPowerSum D z' x' l = branchPowerSum C z x l := by
  by_cases hex : ∃ f, IsPolarFunction D (polarParts x' z') f
  · obtain ⟨f, hf⟩ := hex
    rw [hf.branchPowerSum_eq, (hf.comp he hR).branchPowerSum_eq]
    have := branchDivisor_comp he (u := fun i => (x i).1) h1
      (fun i => polarPolynomial (μ i) (x i).2) (hf.hasMarkPoles_polarParts hμ hz')
    exact congrArg _ ((congrArg (branchDivisor D · _ f) (funext fun i => by rw [h2])).trans
      this.symm)
  · rw [branchPowerSum, branchPowerSum, dif_neg hex, dif_neg]
    rintro ⟨f, hf⟩
    refine hex ⟨_, hf.comp he.symm fun i => ?_⟩
    have h := hR i
    rw [he.symm.2] at h
    refine (h.comp (D.mark i) ((biholSymm e).mdifferentiable_toFun _)).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    have hy : e.toEquiv ((biholSymm e).toEquiv y) = y := e.toEquiv.apply_symm_apply y
    simp only [Pi.neg_apply, Function.comp_apply, hy, neg_sub]

end GromovWitten
