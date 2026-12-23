import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Wheeling.TwoStruts

/-!
# The operator of the exponential of a series of wheels

The wheels element is the exponential of the series `∑ b_m w_m` of the wheels with the modified
Bernoulli numbers as coefficients, and the wheeling map is its operator. What is proved about the
wheeling map from this description holds for the exponential of any series `∑ c_m w_m` of wheels
without a constant term: a linear map `f` of the space of open diagrams which sends every diagram
`D` to the sum of the operators of the terms of the exponential of degree at most the number of
legs of `D`, applied to `D`, keeps the degree and is bijective, also on the degree completion;
it is the exponential of the operator `∑ c_m ∂_{w_m}`; and it sends two struts side by side to
themselves plus `8 c₂ w₂` when `c₁ = c₃ = 0`.

## Main definitions

* `Jacobi.wheelsSeries k c`: the series `∑ c_m w_m`.

## Main statements

* `Jacobi.wheelsElement_eq_exp_wheelsSeries`: the wheels element is the exponential of the
  series of the wheels with the modified Bernoulli numbers as coefficients.
* `Jacobi.mem_degreePart_of_apply_of_eq`: the operator of a series with balanced terms keeps the
  degree.
* `Jacobi.mapL_bijective_of_apply_of_eq_exp`: the operator of the exponential of a series with
  balanced terms and no constant term is a bijection of the degree completion.
* `Jacobi.mapL_bijective_of_apply_of_eq_exp_wheelsSeries`: the same for `exp (∑ c_m w_m)`
  with `c₀ = 0`.
* `Jacobi.apply_eq_sum_pow_of_apply_of_eq_exp`: the operator of `exp (∑ c_m w_m)` is the
  exponential of the operator `∑ c_m ∂_{w_m}`.
* `Jacobi.apply_parallelChords_of_apply_of_eq_exp`: its value on two struts side by side.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- The series `∑ c_m w_m` of the wheels with the coefficients `c`, in the degree completion of
the space of open diagrams: its term of degree `m` is `c_m w_m`. -/
def wheelsSeries (c : ℕ → k) :
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  ⟨PowerSeries.mk fun m => c m • wheel k m, fun m => by
    rw [PowerSeries.coeff_mk]
    exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩

/-- The term of degree `d` of the series of wheels with the coefficients `c` is `c_d w_d`. -/
theorem component_wheelsSeries (c : ℕ → k) (d : ℕ) :
    component _ d (wheelsSeries k c) = c d • wheel k d :=
  PowerSeries.coeff_mk d fun m => c m • wheel k m

/-- The term of degree `d` of a series of wheels is a multiple of a diagram with `d` legs and `d`
trivalent vertices. -/
theorem component_wheelsSeries_mem_balancedPart (c : ℕ → k) (d : ℕ) :
    component _ d (wheelsSeries k c) ∈ OpenSpace.balancedPart k d := by
  rw [component_wheelsSeries]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨wheelDiagram d, Fintype.card_fin d, Fintype.card_fin d, rfl⟩)

/-- The wheels element is the exponential of the series of the wheels with the modified
Bernoulli numbers as coefficients. -/
theorem wheelsElement_eq_exp_wheelsSeries :
    wheelsElement k = exp (wheelsSeries k fun m => algebraMap ℚ k (modifiedBernoulli m)) :=
  rfl

variable {k}
variable {Ω' P : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
  {f : TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Unit => SiteKind.asterisk)}

/-- A linear map that sends every open diagram `D` to the sum of the operators of the terms of
a series of degree at most the number of legs of `D`, applied to `D`, is on the combinations of
diagrams with at most `N` legs the operator of the terms of degree at most `N`, when the term of
each degree `d` of the series is a combination of diagrams with `d` legs and `d` trivalent
vertices: the further terms act by zero. -/
theorem apply_eq_diffOpUpTo_of_apply_of_eq
    (hb : ∀ d, component _ d Ω' ∈ OpenSpace.balancedPart k d)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d Ω')) (of k _ D))
    {N : ℕ} {x : TangleSpace k (fun _ : Unit => SiteKind.asterisk)}
    (hx : x ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) :
    f x = diffOpUpTo k () (Or.inl rfl) N Ω' x := by
  have h1 : legsLE k (fun _ : Unit => SiteKind.asterisk) () N
      ≤ LinearMap.eqLocus f (diffOpUpTo k () (Or.inl rfl) N Ω') := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hf, diffOpUpTo_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
    exact diffOp_apply_eq_zero_of_mem_legsLE k () (Or.inl rfl) (hb d)
      (of_mem_legsLE k _ () D le_rfl) (by simpa using hd)
  exact h1 hx

/-- Such a linear map keeps the degree of diagrams. -/
theorem mem_degreePart_of_apply_of_eq
    (hb : ∀ d, component _ d Ω' ∈ OpenSpace.balancedPart k d)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d Ω')) (of k _ D))
    {n : ℕ} {x : TangleSpace k (fun _ : Unit => SiteKind.asterisk)}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n) :
    f x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n := by
  have h1 : degreePart k (fun _ : Unit => SiteKind.asterisk) n
      ≤ (degreePart k (fun _ : Unit => SiteKind.asterisk) n).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun d _ => ?_
    exact diffOp_apply_mem_degreePart k () (Or.inl rfl) (hb d)
      (hD ▸ of_mem_degreePart k _ D)
  exact h1 hx

/-- When the series is the exponential of a series `P` without a constant term, whose term of
each degree `d` is a combination of diagrams with `d` legs and `d` trivalent vertices, such a
linear map is bijective: the operator of the exponential of `-P` undoes it. -/
theorem bijective_of_apply_of_eq_exp (hP0 : component _ 0 P = 0)
    (hPb : ∀ d, component _ d P ∈ OpenSpace.balancedPart k d)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp P))) (of k _ D)) :
    Function.Bijective f := by
  have hP0' : component _ 0 (-P) = 0 := by
    rw [map_neg (component _ 0) P, hP0, neg_zero]
  have hPb' : ∀ d, component _ d (-P) ∈ OpenSpace.balancedPart k d := fun d => by
    rw [map_neg (component _ d) P]
    exact neg_mem (hPb d)
  have hb : ∀ d, component _ d (exp P) ∈ OpenSpace.balancedPart k d :=
    fun d => component_exp_mem P hPb d
  have hb' : ∀ d, component _ d (exp (-P)) ∈ OpenSpace.balancedPart k d :=
    fun d => component_exp_mem (-P) hPb' d
  have h1 : exp P * exp (-P) = 1 := exp_mul_exp_neg hP0
  have h2 : exp (-P) * exp P = 1 := by
    have h := exp_mul_exp_neg hP0'
    rwa [neg_neg P] at h
  have key : ∀ (N : ℕ) (x : TangleSpace k (fun _ : Unit => SiteKind.asterisk)),
      x ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N →
        diffOpUpTo k () (Or.inl rfl) N (exp (-P)) (f x) = x ∧
          f (diffOpUpTo k () (Or.inl rfl) N (exp (-P)) x) = x := by
    intro N x hx
    rw [apply_eq_diffOpUpTo_of_apply_of_eq hb hf hx,
      apply_eq_diffOpUpTo_of_apply_of_eq hb hf (diffOpUpTo_mem_legsLE k () (Or.inl rfl) hb' hx),
      ← diffOpUpTo_mul k () (Or.inl rfl) hb' hb hx,
      ← diffOpUpTo_mul k () (Or.inl rfl) hb hb' hx,
      h1, h2, diffOpUpTo_one]
    exact ⟨rfl, rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨N, hN⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () x
    rw [← (key N x hN).1, hx, map_zero]
  · obtain ⟨N, hN⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () x
    exact ⟨_, (key N x hN).2⟩

/-- Applied to every term of a series of open diagrams, such a linear map is a bijection of the
degree completion: it is bijective on the space of diagrams, keeps the degree and so reflects
it. -/
theorem mapL_bijective_of_apply_of_eq_exp (hP0 : component _ 0 P = 0)
    (hPb : ∀ d, component _ d P ∈ OpenSpace.balancedPart k d)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp P))) (of k _ D))
    (hdeg : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    Function.Bijective
      (mapL f hdeg :
        GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
          GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) := by
  have hbij := bijective_of_apply_of_eq_exp hP0 hPb hf
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · ext d
    have h1 := congrArg (component _ d) h
    rw [component_mapL, component_mapL] at h1
    exact hbij.1 h1
  · choose a ha using fun d => hbij.2 (component _ d y)
    have hmem : ∀ d, a d ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := fun d =>
      mem_degreePart_of_map_mem _ hdeg hbij.1 (by rw [ha d]; exact component_mem d y)
    refine ⟨GradedCompletion.mk _ fun d => ⟨a d, hmem d⟩, ?_⟩
    ext d
    rw [component_mapL, component_mk, ha]

/-- A linear bijection of the degree completion that applies a degree-preserving linear map `f`
to every term of a series sends the series with the one term `a`, in degree `d`, to a series
whose term of degree `d` is `f a`. -/
theorem component_ofBijective_mapL_ofHomogeneous
    (hdeg : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d)
    (hbij : Function.Bijective
      (mapL f hdeg :
        GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
          GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))))
    (d : ℕ) (a : degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    component _ d (LinearEquiv.ofBijective (mapL f hdeg) hbij (ofHomogeneous _ d a)) = f a := by
  rw [LinearEquiv.ofBijective_apply, component_mapL, component_ofHomogeneous_self]

variable {c : ℕ → k}

/-- The operator of the exponential of a series of wheels keeps the degree of diagrams. -/
theorem mem_degreePart_of_apply_of_eq_exp_wheelsSeries
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp (wheelsSeries k c)))) (of k _ D))
    {n : ℕ} {x : TangleSpace k (fun _ : Unit => SiteKind.asterisk)}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n) :
    f x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) n :=
  mem_degreePart_of_apply_of_eq
    (fun d => component_exp_mem _ (component_wheelsSeries_mem_balancedPart k c) d) hf hx

/-- The operator of the exponential of a series of wheels `∑ c_m w_m` without a constant term,
applied to every term of a series of open diagrams, is a bijection of the degree completion. -/
theorem mapL_bijective_of_apply_of_eq_exp_wheelsSeries (hc : c 0 = 0)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp (wheelsSeries k c)))) (of k _ D))
    (hdeg : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    Function.Bijective
      (mapL f hdeg :
        GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
          GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :=
  mapL_bijective_of_apply_of_eq_exp (by rw [component_wheelsSeries, hc, zero_smul])
    (component_wheelsSeries_mem_balancedPart k c) hf hdeg

/-- The operator of the exponential of a series of wheels `∑ c_m w_m` without a constant term
is the exponential of the operator `∑ c_m ∂_{w_m}`: on a combination of diagrams with at most
`N` legs it is `∑_{j ≤ N} (∑_{m ≤ N} c_m ∂_{w_m}) ^ j / j!`, the further terms of both
sums acting by zero. -/
theorem apply_eq_sum_pow_of_apply_of_eq_exp (hc : c 0 = 0)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp (wheelsSeries k c)))) (of k _ D))
    {N : ℕ} {x : TangleSpace k (fun _ : Unit => SiteKind.asterisk)}
    (hx : x ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () N) :
    f x = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
      ((∑ m ∈ Finset.range (N + 1), c m • diffOp k () (Or.inl rfl) (wheel k m)) ^ j) x := by
  have hP0 : component _ 0 (wheelsSeries k c) = 0 := by
    rw [component_wheelsSeries, hc, zero_smul]
  have hPb := component_wheelsSeries_mem_balancedPart k c
  have hop : (diffOpUpTo k () (Or.inl rfl) N (wheelsSeries k c) :
      TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k]
        TangleSpace k (fun _ : Unit => SiteKind.asterisk))
      = ∑ m ∈ Finset.range (N + 1), c m • diffOp k () (Or.inl rfl) (wheel k m) := by
    rw [diffOpUpTo_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [component_wheelsSeries, map_smul]
  have h2 : ∀ d ∈ Finset.range (N + 1),
      diffOp k () (Or.inl rfl) (component _ d (exp (wheelsSeries k c))) x
        = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
            diffOp k () (Or.inl rfl) (component _ d (wheelsSeries k c ^ j)) x := by
    intro d hd
    rw [component_exp_of_le hP0 (by simpa [Nat.lt_succ_iff] using hd), map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_inv₀, map_natCast]
  rw [apply_eq_diffOpUpTo_of_apply_of_eq (fun d => component_exp_mem _ hPb d) hf hx, ← hop,
    diffOpUpTo_apply k () (Or.inl rfl) N (exp (wheelsSeries k c)), LinearMap.sum_apply,
    Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, ← diffOpUpTo_pow k () (Or.inl rfl) hPb hx j, diffOpUpTo_apply,
    LinearMap.sum_apply]

/-- The operator of the wheel with two spokes sends two struts side by side to `8 w₂`: the two
legs of the wheel are glued to one leg of each strut, in eight ways. -/
theorem diffOp_wheel_two_of_parallelChords :
    diffOp k () (Or.inl rfl) (wheel k 2)
        (of k (fun _ : Unit => SiteKind.asterisk) parallelChords) = (8 : k) • wheel k 2 := by
  have h := diffOp_component_wheelsElement_strut_pow k 2 2
  rw [component_two_wheelsElement, pow_two, OpenSpace.of_strut_mul_of_strut, map_smul,
    LinearMap.smul_apply, Nat.sub_self, pow_zero, one_mul] at h
  have h48 : (48 : k) • ((1 / 48 : k) • diffOp k () (Or.inl rfl) (wheel k 2)
      (of k (fun _ : Unit => SiteKind.asterisk) parallelChords))
      = diffOp k () (Or.inl rfl) (wheel k 2)
        (of k (fun _ : Unit => SiteKind.asterisk) parallelChords) := by
    rw [smul_smul]
    norm_num
  rw [← h48, h, smul_smul, smul_smul]
  norm_num [Nat.choose, Nat.factorial]

/-- The operator of a wheel with at least one spoke vanishes on a diagram with at most as many
legs as the wheel has spokes: a gluing would leave no leg. -/
theorem diffOp_wheel_of_eq_zero {m : ℕ} (hm : 0 < m) (D : TangleDiagram Unit)
    (h : Fintype.card D.L ≤ m) :
    diffOp k () (Or.inl rfl) (wheel k m) (of k (fun _ : Unit => SiteKind.asterisk) D) = 0 := by
  have hne : Nonempty ((wheelDiagram m).V ⊕ D.V) := ⟨Sum.inl (⟨0, hm⟩ : Fin m)⟩
  rw [wheel, diffOp_of_of]
  refine TangleDiagram.diffOp_eq_zero_of_card_le (wheelDiagram m) D k _ () ?_
  exact h.trans (Fintype.card_fin m).ge

/-- The operator of the exponential of a series of wheels `∑ c_m w_m` with
`c₀ = c₁ = c₃ = 0` sends two struts side by side to themselves plus `8 c₂ w₂`: only the wheel
with two spokes can be glued to the four legs so as to leave a leg. -/
theorem apply_parallelChords_of_apply_of_eq_exp (hc0 : c 0 = 0) (hc1 : c 1 = 0) (hc3 : c 3 = 0)
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D)
      = (∑ d ∈ Finset.range (D.numLegs () + 1),
          diffOp k () (Or.inl rfl) (component _ d (exp (wheelsSeries k c)))) (of k _ D)) :
    f (of k _ parallelChords)
      = of k (fun _ : Unit => SiteKind.asterisk) parallelChords + (8 * c 2) • wheel k 2 := by
  have hx : of k (fun _ : Unit => SiteKind.asterisk) parallelChords
      ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () 4 :=
    of_mem_legsLE k _ () parallelChords (le_of_eq rfl)
  obtain ⟨A, hAdef⟩ : ∃ A : TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : Unit => SiteKind.asterisk),
      A = ∑ m ∈ Finset.range (4 + 1), c m • diffOp k () (Or.inl rfl) (wheel k m) :=
    ⟨_, rfl⟩
  have hA : A (of k (fun _ : Unit => SiteKind.asterisk) parallelChords)
      = (8 * c 2) • wheel k 2 := by
    rw [hAdef, LinearMap.sum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, LinearMap.smul_apply, hc0, hc1, hc3,
      zero_smul, zero_add, add_zero]
    rw [diffOp_wheel_two_of_parallelChords,
      diffOp_wheel_of_eq_zero (m := 4) (by norm_num) parallelChords (Fintype.card_fin 4).le,
      smul_zero, add_zero, smul_smul, mul_comm]
  have hA2 : A (wheel k 2) = 0 := by
    rw [hAdef, LinearMap.sum_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, LinearMap.smul_apply, hc0, hc1, hc3,
      zero_smul, zero_add, add_zero]
    have h2 : diffOp k () (Or.inl rfl) (wheel k 2) (wheel k 2) = 0 :=
      diffOp_wheel_of_eq_zero (by norm_num) (wheelDiagram 2) (Fintype.card_fin 2).le
    have h4 : diffOp k () (Or.inl rfl) (wheel k 4) (wheel k 2) = 0 :=
      diffOp_wheel_of_eq_zero (by norm_num) (wheelDiagram 2)
        ((Fintype.card_fin 2).le.trans (by norm_num))
    rw [h2, h4, smul_zero, smul_zero, add_zero]
  have hpow : ∀ j : ℕ, 2 ≤ j →
      (A ^ j) (of k (fun _ : Unit => SiteKind.asterisk) parallelChords) = 0 := fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_add, Module.End.mul_apply, pow_two, Module.End.mul_apply, hA, map_smul, hA2,
      smul_zero, map_zero]
  rw [apply_eq_sum_pow_of_apply_of_eq_exp hc0 hf hx, ← hAdef]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hpow 2 le_rfl, hpow 3 (by norm_num), hpow 4 (by norm_num), pow_zero, pow_one, hA,
    Module.End.one_apply]
  simp

end Jacobi

end
