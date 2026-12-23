import Canon.Lemmas.Jacobi.DiffOpMul
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# The wheeling map as an exponential of operators

Since the operator of a product of open diagrams is the composite of the operators, the wheeling
map, the operator of the wheels element `Ω = exp (∑ b_m w_m)`, is the exponential of the operator
`∑ b_m ∂_{w_m}`, and the operator of the inverse of `Ω` is its inverse. Both sums are finite on
any element: the operator of a wheel with `m` spokes lowers the number of legs by `m`.

## Main definitions

* `Jacobi.diffOpUpTo k s hs N c`: the operator of the terms of degree at most `N` of a series `c`
  of open diagrams.

## Main statements

* `Jacobi.diffOpUpTo_mul`: on the combinations of diagrams with at most `N` legs at the site, the
  operator of the terms of degree at most `N` of a product of two series is the composite of
  those of the factors, when the term of each degree `d` of the series is made of diagrams with
  `d` legs and `d` trivalent vertices.
* `Jacobi.wheelingMap_eq_sum_pow`: the wheeling map is the exponential of `∑ b_m ∂_{w_m}`.
* `Jacobi.exists_wheelsElement_inverse`: the operator of the inverse of the wheels element is
  inverse to the wheeling map.
-/

/-- A sum over the pairs `(a, b)` with `a + b ≤ N`, arranged by the value of `a + b`, is the sum
over the square `a, b ≤ N` of a function that vanishes on the pairs with `a + b > N`. -/
theorem Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → M) (N : ℕ) (h : ∀ a b, b ≤ N → N < a + b → g a b = 0) :
    ∑ d ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal d, g p.1 p.2
      = ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), g a b := by
  rw [Finset.sum_sigma', ← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 ≤ N)]
  · refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · rintro ⟨d, a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      simp only [hx.2]
    · rintro ⟨a, b⟩ _
      rfl
    · rintro ⟨d, a, b⟩ _
      rfl
  · rintro ⟨a, b⟩ hx hne
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_contra hab
    exact hne (h a b (by omega) (by omega))

namespace GradedCompletion

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- If all terms of `x` lie in the pieces of a second multiplicative family, so do the terms of
the powers of `x`. -/
theorem component_pow_mem {ℬ : ℕ → Submodule R A} [SetLike.GradedMonoid ℬ]
    (x : GradedCompletion 𝒜) (hx : ∀ d, component 𝒜 d x ∈ ℬ d) (n d : ℕ) :
    component 𝒜 d (x ^ n) ∈ ℬ d := by
  have h0 : (x : PowerSeries A) ∈ GradedCompletion ℬ := fun d => hx d
  have h : (x : PowerSeries A) ^ n ∈ GradedCompletion ℬ := pow_mem h0 n
  rw [component_apply, SubmonoidClass.coe_pow]
  exact h d

variable [Algebra ℚ R]

/-- For `x` without a term of degree `0`, the term of degree `d` of `exp x` is the sum of the
terms of degree `d` of `x ^ n / n!` over any range of exponents that reaches `d`. -/
theorem component_exp_of_le {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) {d N : ℕ}
    (h : d ≤ N) :
    component 𝒜 d (exp x) =
      ∑ n ∈ Finset.range (N + 1),
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • component 𝒜 d (x ^ n) := by
  rw [component_exp]
  simp only [component_apply, SubmonoidClass.coe_pow]
  exact (sum_range_coeff_pow (constantCoeff_coe_of_component_zero hx) _ h).symm

end GradedCompletion

namespace Jacobi

section Operators

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The operator of the unit of the algebra of open diagrams is the identity. -/
theorem diffOp_one_eq_id :
    diffOp k s hs (1 : OpenSpace k) = (LinearMap.id : TangleSpace k κ →ₗ[k] TangleSpace k κ) :=
  TangleSpace.hom_ext fun D => by
    have : IsEmpty (TangleDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
    rw [OpenSpace.one_def, diffOp_of_of, TangleDiagram.diffOp_of_isEmpty]
    rfl

/-- The operator of a combination of diagrams with `d` legs and `d` trivalent vertices vanishes
on the combinations of diagrams with fewer than `d` legs at the site. -/
theorem diffOp_apply_eq_zero_of_mem_legsLE {d n : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k d) {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ s n) (h : n < d) : diffOp k s hs c x = 0 := by
  have h1 : TangleSpace.legsLE k κ s n ≤ LinearMap.ker (diffOp k s hs c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D)) ⊥ d
      (fun C _ hL => ?_) hc
    rw [LinearMap.flip_apply, diffOp_of_of, Submodule.mem_bot]
    exact TangleDiagram.diffOp_eq_zero_of_numLegs_lt C D k κ s (by omega)
  exact LinearMap.mem_ker.mp (h1 hx)

/-- The operator of a combination of diagrams with `d` legs and `d` trivalent vertices lowers
the number of legs at the site by `d`. -/
theorem diffOp_apply_mem_legsLE {d n : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.balancedPart k d) {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ s (n + d)) :
    diffOp k s hs c x ∈ TangleSpace.legsLE k κ s n := by
  have h1 : TangleSpace.legsLE k κ s (n + d)
      ≤ (TangleSpace.legsLE k κ s n).comap (diffOp k s hs c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D))
      (TangleSpace.legsLE k κ s n) d (fun C _ hL => ?_) hc
    rw [LinearMap.flip_apply, diffOp_of_of]
    exact TangleDiagram.diffOp_mem_legsLE C D k κ s (hL ▸ hD)
  exact h1 hx

/-- The operator of the terms of degree at most `N` of a series of open diagrams, acting on the
diagrams with sites `S` through the legs at the site `s`: the sum of the operators `∂_{c_d}` of
the terms `c_d` of degree `d ≤ N` of the series `c`. -/
noncomputable def diffOpUpTo (N : ℕ) :
    GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk))
      →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  ∑ d ∈ Finset.range (N + 1), (diffOp k s hs).comp (GradedCompletion.component _ d)

variable {N : ℕ}
  {c c' : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- The operator of the terms of degree at most `N` is the sum of the operators of the terms. -/
theorem diffOpUpTo_apply (N : ℕ)
    (c : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    (diffOpUpTo k s hs N c : TangleSpace k κ →ₗ[k] TangleSpace k κ)
      = ∑ d ∈ Finset.range (N + 1), diffOp k s hs (GradedCompletion.component _ d c) := by
  rw [diffOpUpTo, LinearMap.sum_apply]
  rfl

/-- The operator of the terms of degree at most `N` of the unit series is the identity. -/
theorem diffOpUpTo_one (N : ℕ) (x : TangleSpace k κ) : diffOpUpTo k s hs N 1 x = x := by
  rw [diffOpUpTo_apply, LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_eq_zero,
    GradedCompletion.component_zero_one, diffOp_one_eq_id, zero_add, LinearMap.id_apply]
  intro d _
  rw [GradedCompletion.component_one, if_neg (Nat.succ_ne_zero d), map_zero,
    LinearMap.zero_apply]

/-- The operator of the terms of degree at most `N` of a series whose term of each degree `d` is
a combination of diagrams with `d` legs and `d` trivalent vertices does not raise the number of
legs at the site. -/
theorem diffOpUpTo_mem_legsLE
    (hc : ∀ d, GradedCompletion.component _ d c ∈ OpenSpace.balancedPart k d)
    {x : TangleSpace k κ} (hx : x ∈ TangleSpace.legsLE k κ s N) :
    diffOpUpTo k s hs N c x ∈ TangleSpace.legsLE k κ s N := by
  rw [diffOpUpTo_apply, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hd' : d ≤ N := by simpa [Nat.lt_succ_iff] using hd
  refine TangleSpace.legsLE_mono k κ s (Nat.sub_le N d)
    (diffOp_apply_mem_legsLE k s hs (hc d) ?_)
  rwa [Nat.sub_add_cancel hd']

/-- On the combinations of diagrams with at most `N` legs at the site, the operator of the terms
of degree at most `N` of a product of two series is the composite of the operators of the terms
of degree at most `N` of the factors, when the term of each degree `d` of either series is a
combination of diagrams with `d` legs and `d` trivalent vertices: the products of terms of total
degree above `N` act by zero. -/
theorem diffOpUpTo_mul
    (hc : ∀ d, GradedCompletion.component _ d c ∈ OpenSpace.balancedPart k d)
    (hc' : ∀ d, GradedCompletion.component _ d c' ∈ OpenSpace.balancedPart k d)
    {x : TangleSpace k κ} (hx : x ∈ TangleSpace.legsLE k κ s N) :
    diffOpUpTo k s hs N (c * c') x = diffOpUpTo k s hs N c (diffOpUpTo k s hs N c' x) := by
  have hg : ∀ a b, b ≤ N → N < a + b →
      diffOp k s hs (GradedCompletion.component _ a c)
        (diffOp k s hs (GradedCompletion.component _ b c') x) = 0 := by
    intro a b hb hab
    have h1 : diffOp k s hs (GradedCompletion.component _ b c') x
        ∈ TangleSpace.legsLE k κ s (N - b) :=
      diffOp_apply_mem_legsLE k s hs (hc' b) (by rwa [Nat.sub_add_cancel hb])
    exact diffOp_apply_eq_zero_of_mem_legsLE k s hs (hc a) h1 (by omega)
  simp only [diffOpUpTo_apply, LinearMap.sum_apply, map_sum, GradedCompletion.component_mul,
    diffOp_mul, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
    (fun a b => diffOp k s hs (GradedCompletion.component _ a c)
      (diffOp k s hs (GradedCompletion.component _ b c') x)) N hg

/-- On the combinations of diagrams with at most `N` legs at the site, the operator of the terms
of degree at most `N` of a power of a series is the power of the operator of the terms of degree
at most `N` of the series, when the term of each degree `d` of the series is a combination of
diagrams with `d` legs and `d` trivalent vertices. -/
theorem diffOpUpTo_pow
    (hc : ∀ d, GradedCompletion.component _ d c ∈ OpenSpace.balancedPart k d)
    {x : TangleSpace k κ} (hx : x ∈ TangleSpace.legsLE k κ s N) (j : ℕ) :
    diffOpUpTo k s hs N (c ^ j) x
      = ((diffOpUpTo k s hs N c : Module.End k (TangleSpace k κ)) ^ j) x := by
  induction j with
  | zero => rw [pow_zero, pow_zero, diffOpUpTo_one, Module.End.one_apply]
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ← ih]
    exact diffOpUpTo_mul k s hs hc (GradedCompletion.component_pow_mem c hc j) hx

end Operators

section Wheeling

variable (k : Type*) [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The wheels element is the exponential of a series without a term of degree `0` whose term of
degree `d` is `b_d w_d`, a multiple of a diagram with `d` legs and `d` trivalent vertices. -/
theorem exists_wheelsElement_eq_exp :
    ∃ P : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k = GradedCompletion.exp P ∧ GradedCompletion.component _ 0 P = 0 ∧
        (∀ d, GradedCompletion.component _ d P ∈ OpenSpace.balancedPart k d) ∧
        ∀ d, GradedCompletion.component _ d P
          = algebraMap ℚ k (modifiedBernoulli d) • wheel k d := by
  have h : ∀ d, GradedCompletion.component _ d
      (⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
        rw [PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩ :
        GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)))
      = algebraMap ℚ k (modifiedBernoulli d) • wheel k d := fun d =>
    PowerSeries.coeff_mk d fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m
  refine ⟨_, rfl, ?_, fun d => ?_, h⟩
  · rw [h, modifiedBernoulli_zero, map_zero, zero_smul]
  · rw [h]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨wheelDiagram d, Fintype.card_fin d, Fintype.card_fin d, rfl⟩)

/-- On the combinations of diagrams with at most `N` legs at the site, the wheeling map is the
operator of the terms of degree at most `N` of the wheels element. -/
theorem wheelingMap_eq_diffOpUpTo {N : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ s N) :
    wheelingMap k s hs x = diffOpUpTo k s hs N (wheelsElement k) x := by
  obtain ⟨P, hΩ, -, hPb, -⟩ := exists_wheelsElement_eq_exp k
  have h1 : TangleSpace.legsLE k κ s N
      ≤ LinearMap.eqLocus (wheelingMap k s hs) (diffOpUpTo k s hs N (wheelsElement k)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, wheelingMap, TangleSpace.lift_of, wheelsOperator,
      diffOpUpTo_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
    refine diffOp_apply_eq_zero_of_mem_legsLE k s hs ?_
      (TangleSpace.of_mem_legsLE k κ s D le_rfl) (by simpa using hd)
    rw [hΩ]
    exact GradedCompletion.component_exp_mem P hPb d
  exact h1 hx

/-- The wheeling map is the exponential of the operator `∑ b_m ∂_{w_m}`: on a combination of
diagrams with at most `N` legs at the site, `∂_Ω = ∑_{j ≤ N} (∑_{m ≤ N} b_m ∂_{w_m}) ^ j / j!`,
the further terms of both sums acting by zero. -/
theorem wheelingMap_eq_sum_pow {N : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.legsLE k κ s N) :
    wheelingMap k s hs x
      = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
          ((∑ m ∈ Finset.range (N + 1),
            algebraMap ℚ k (modifiedBernoulli m) • diffOp k s hs (wheel k m)) ^ j) x := by
  obtain ⟨P, hΩ, hP0, hPb, hP⟩ := exists_wheelsElement_eq_exp k
  have hop : (diffOpUpTo k s hs N P : TangleSpace k κ →ₗ[k] TangleSpace k κ)
      = ∑ m ∈ Finset.range (N + 1),
          algebraMap ℚ k (modifiedBernoulli m) • diffOp k s hs (wheel k m) := by
    rw [diffOpUpTo_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hP, map_smul]
  have h2 : ∀ d ∈ Finset.range (N + 1),
      diffOp k s hs (GradedCompletion.component _ d (GradedCompletion.exp P)) x
        = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
            diffOp k s hs (GradedCompletion.component _ d (P ^ j)) x := by
    intro d hd
    rw [GradedCompletion.component_exp_of_le hP0 (by simpa [Nat.lt_succ_iff] using hd), map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_inv₀, map_natCast]
  rw [wheelingMap_eq_diffOpUpTo k s hs hx, hΩ, ← hop,
    diffOpUpTo_apply k s hs N (GradedCompletion.exp P), LinearMap.sum_apply,
    Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, ← diffOpUpTo_pow k s hs hPb hx j, diffOpUpTo_apply, LinearMap.sum_apply]

/-- The wheels element has an inverse in the completed algebra of open diagrams, and the
operator of this inverse is inverse to the wheeling map: on a combination of diagrams with at
most `N` legs at the site, the operator of the inverse is the sum of the operators of its terms
of degree at most `N`. -/
theorem exists_wheelsElement_inverse :
    ∃ Ω' : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k * Ω' = 1 ∧
        ∀ (N : ℕ) (x : TangleSpace k κ), x ∈ TangleSpace.legsLE k κ s N →
          (∑ d ∈ Finset.range (N + 1), diffOp k s hs (GradedCompletion.component _ d Ω'))
              (wheelingMap k s hs x) = x ∧
            wheelingMap k s hs
              ((∑ d ∈ Finset.range (N + 1), diffOp k s hs (GradedCompletion.component _ d Ω'))
                x) = x := by
  obtain ⟨P, hΩ, hP0, hPb, -⟩ := exists_wheelsElement_eq_exp k
  have hP0' : GradedCompletion.component _ 0 (-P) = 0 := by
    rw [map_neg (GradedCompletion.component _ 0) P, hP0, neg_zero]
  have hPb' : ∀ d, GradedCompletion.component _ d (-P) ∈ OpenSpace.balancedPart k d :=
    fun d => by
      rw [map_neg (GradedCompletion.component _ d) P]
      exact neg_mem (hPb d)
  have hb : ∀ d, GradedCompletion.component _ d (wheelsElement k)
      ∈ OpenSpace.balancedPart k d := fun d => by
    rw [hΩ]
    exact GradedCompletion.component_exp_mem P hPb d
  have hb' : ∀ d, GradedCompletion.component _ d (GradedCompletion.exp (-P))
      ∈ OpenSpace.balancedPart k d := fun d => GradedCompletion.component_exp_mem (-P) hPb' d
  have h1 : wheelsElement k * GradedCompletion.exp (-P) = 1 := by
    rw [hΩ]
    exact GradedCompletion.exp_mul_exp_neg hP0
  have h2 : GradedCompletion.exp (-P) * wheelsElement k = 1 := by
    have h := GradedCompletion.exp_mul_exp_neg hP0'
    rwa [neg_neg P, ← hΩ] at h
  refine ⟨GradedCompletion.exp (-P), h1, fun N x hx => ?_⟩
  rw [← diffOpUpTo_apply, wheelingMap_eq_diffOpUpTo k s hs hx,
    wheelingMap_eq_diffOpUpTo k s hs (diffOpUpTo_mem_legsLE k s hs hb' hx),
    ← diffOpUpTo_mul k s hs hb' hb hx, ← diffOpUpTo_mul k s hs hb hb' hx, h1, h2,
    diffOpUpTo_one]
  exact ⟨rfl, rfl⟩

end Wheeling

end Jacobi
