/-
Centralisers in the complexification of a compact group.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RealPoints
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Centralisers in a complexification

If only finitely many elements of a compact group commute with a family of elements, no other
element of the complexification does: the functions of the conjugates of the family are dense among
the functions on the cosets of the centraliser, and they do not distinguish elements that commute
with the family.

## Main results

* `HopfAlgebra.IsComplexification.exists_eq_of_forall_mul_eq`
-/

open MeasureTheory Set TensorProduct WithConv Topology

namespace HopfAlgebra.IsComplexification

variable {A : Type*} [CommRing A] [HopfAlgebra ℂ A] {K : Type*} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)}
  (hι : IsComplexification ι)
include hι

/-- A regular function that is approximated on the group by functions that are invariant under an
element of the complexification is invariant itself. -/
theorem apply_eq_of_forall_exists {g : WithConv (A →ₐ[ℂ] ℂ)} {f : A}
    (hf : ∀ ε > 0, ∃ b : A, (∀ h : WithConv (A →ₐ[ℂ] ℂ), (h * g).ofConv b = h.ofConv b) ∧
      ∀ k, ‖(ι k).ofConv (f - b)‖ ≤ ε) :
    g.ofConv f = (1 : WithConv (A →ₐ[ℂ] ℂ)).ofConv f := by
  borelize K
  let μ : Measure K := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hint : ∀ a : A, Integrable (fun k => (ι k⁻¹).ofConv a) μ := fun a =>
    ((hι.continuous_apply a).comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the difference `u` of `f` and its translate, its conjugate `v`
  obtain ⟨-, f', hf'⟩ := exists_apply_eq_mul g f
  let u := f' - f
  obtain ⟨v, hv⟩ := hι.range_eq.ge (hι.range_eq.le ⟨u, rfl⟩).star
  have hv' : ∀ k, (ι k).ofConv v = star ((ι k).ofConv u) := congrFun hv
  obtain ⟨-, v', hv''⟩ := exists_apply_eq_mul g⁻¹ v
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ‖(ι k).ofConv (v' - v)‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hι.continuous_apply (v' - v)).continuousOn
    exact ⟨M, fun k => hM k (mem_univ k)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have key : ∀ ε > 0, ‖∫ k, (ι k⁻¹).ofConv (v * u) ∂μ‖ ≤ M * ε := fun ε hε => by
    obtain ⟨b, hb, hb'⟩ := hf ε hε
    have h1 : ∫ k, (ι k⁻¹).ofConv (v * u) ∂μ = ∫ k, (ι k⁻¹).ofConv ((v' - v) * (f - b)) ∂μ := by
      have h2 := hι.integral_inv_mul_apply μ g (v' * (f - b))
      have h3 : ∀ k, (ι k⁻¹ * g).ofConv (v' * (f - b)) =
          (ι k⁻¹).ofConv (v * u) + (ι k⁻¹).ofConv (v * (f - b)) := fun k => by
        have h4 : (ι k⁻¹ * g).ofConv v' = (ι k⁻¹).ofConv v := by rw [hv'', mul_inv_cancel_right]
        simp only [map_mul, map_sub, h4, hb, u, hf']
        ring
      simp only [h3] at h2
      rw [integral_add (hint _) (hint _)] at h2
      rw [eq_sub_of_add_eq h2, ← integral_sub (hint _) (hint _)]
      simp only [sub_mul, map_sub]
    rw [h1]
    refine (norm_integral_le_of_norm_le_const (C := M * ε) (.of_forall fun k => ?_)).trans_eq
      (by simp)
    rw [map_mul, norm_mul]
    exact mul_le_mul (hM _) (hb' _) (norm_nonneg _) hM0
  have h0 : ∫ k, (ι k⁻¹).ofConv (v * u) ∂μ = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
    refine (key (δ / (M + 1)) (by positivity)).trans ?_
    rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h1 : ∀ k, (ι k).ofConv (v * u) = ((‖(ι k).ofConv u‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [map_mul, hv', Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  simp only [h1, integral_complex_ofReal] at h0
  have hc : Continuous fun k => ‖(ι k⁻¹).ofConv u‖ ^ 2 :=
    ((hι.continuous_apply u).comp continuous_inv).norm.pow 2
  by_contra hne
  refine (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1)
    (HasCompactSupport.of_compactSpace _) (fun k => sq_nonneg _) ?_).ne' (by exact_mod_cast h0)
  rw [inv_one, map_one, map_sub, hf', one_mul]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))

/-- **Centralisers.** If finitely many elements of a compact group commute with a family, these are
all the elements of the complexification that do. -/
theorem exists_eq_of_forall_mul_eq (hi : Function.Injective ι) {Γ : Type*} {x : Γ → K}
    [Finite (Subgroup.centralizer (range x))] {g : WithConv (A →ₐ[ℂ] ℂ)}
    (hg : ∀ γ, g * ι (x γ) = ι (x γ) * g) : ∃ k ∈ Subgroup.centralizer (range x), ι k = g := by
  classical
  cases nonempty_fintype (Subgroup.centralizer (range x))
  let Z := Subgroup.centralizer (range x)
  by_contra! hne
  -- a function that vanishes at `g` and not at the elements of the centraliser
  obtain ⟨f₀, hf₀, hf₀'⟩ : ∃ f₀, g.ofConv f₀ = 0 ∧ ∀ c : Z, (ι c).ofConv f₀ ≠ 0 := by
    by_contra! h
    obtain ⟨c, -, hc⟩ := (Ideal.subset_union_prime (s := (Finset.univ : Finset Z))
      (f := fun c : Z => RingHom.ker (ι c).ofConv) (I := RingHom.ker g.ofConv) 1 1
      fun _ _ _ _ => RingHom.ker_isPrime _).1 fun a ha => by
        obtain ⟨c, hc⟩ := h a ha
        exact mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_univ c), hc⟩
    refine hne c c.2 (WithConv.ext (AlgHom.ext fun a => ?_))
    have h1 : a - algebraMap ℂ A (g.ofConv a) ∈ RingHom.ker g.ofConv := by
      simp [RingHom.mem_ker]
    simpa [RingHom.mem_ker, sub_eq_zero] using hc h1
  -- its product over the centraliser
  choose t ht using fun c : Z => (exists_apply_eq_mul (ι c) f₀).2
  let f := ∏ c, t c
  have hf : ∀ h : WithConv (A →ₐ[ℂ] ℂ), h.ofConv f = ∏ c : Z, (h * ι c).ofConv f₀ := fun h => by
    simp only [f, map_prod, ht]
  have hinv : ∀ (k : K) (c : Z), (ι (k * c)).ofConv f = (ι k).ofConv f := fun k c => by
    rw [hf, hf]
    refine Fintype.prod_equiv (Equiv.mulLeft c) _ _ fun c' => ?_
    rw [← map_mul, ← map_mul, mul_assoc]
    rfl
  have hg0 : g.ofConv f = 0 := by
    rw [hf]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using hf₀)
  have h10 : (1 : WithConv (A →ₐ[ℂ] ℂ)).ofConv f ≠ 0 := by
    rw [hf]
    exact Finset.prod_ne_zero_iff.2 fun c _ => by simpa only [one_mul] using hf₀' c
  refine h10 (Eq.trans (hι.apply_eq_of_forall_exists fun ε hε => ?_).symm hg0)
  -- functions of the conjugates of the family
  have hrel : ∀ {u : K → ℂ}, (∀ (k : K) (c : Z), u (k * c) = u k) →
      ∀ k k', QuotientGroup.leftRel Z k k' → u k = u k' := fun hu k k' h => by
    rw [← hu k ⟨_, QuotientGroup.leftRel_apply.1 h⟩, mul_inv_cancel_left]
  let F : A → Γ → C(K ⧸ Z, ℂ) := fun a γ =>
    ⟨Quotient.lift (fun k => (ι (k * x γ * k⁻¹)).ofConv a) (hrel fun k c => by
      have := c.2 (x γ) ⟨γ, rfl⟩
      rw [mul_inv_rev, mul_assoc k, ← this, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]),
      Continuous.quotient_lift ((hι.continuous_apply a).comp (by fun_prop)) _⟩
  have hstar : ∀ p ∈ Algebra.adjoin ℂ (range fun q : A × Γ => F q.1 q.2),
      star p ∈ Algebra.adjoin ℂ (range fun q : A × Γ => F q.1 q.2) := fun p hp => by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨⟨a, γ⟩, rfl⟩ := hp
      obtain ⟨b, hb⟩ := hι.range_eq.ge (hι.range_eq.le ⟨a, rfl⟩).star
      refine Algebra.subset_adjoin ⟨(b, γ), ContinuousMap.ext fun z => ?_⟩
      induction z using Quotient.inductionOn with
      | h k => exact congrFun hb _
    | algebraMap r =>
      rw [← algebraMap_star_comm]
      exact Subalgebra.algebraMap_mem _ _
    | add f f' _ _ h h' =>
      rw [star_add]
      exact add_mem h h'
    | mul f f' _ _ h h' =>
      rw [star_mul]
      exact mul_mem h' h
  let B : StarSubalgebra ℂ C(K ⧸ Z, ℂ) :=
    { Algebra.adjoin ℂ (range fun q : A × Γ => F q.1 q.2) with star_mem' := fun h => hstar _ h }
  have hsep : B.SeparatesPoints := fun z z' hz => by
    induction z using Quotient.inductionOn with
    | h k =>
    induction z' using Quotient.inductionOn with
    | h k' =>
    obtain ⟨γ, hγ⟩ : ∃ γ, k * x γ * k⁻¹ ≠ k' * x γ * k'⁻¹ := by
      by_contra! h
      refine hz (Quotient.sound (QuotientGroup.leftRel_apply.2 ?_))
      rintro _ ⟨γ, rfl⟩
      simpa [mul_assoc] using congrArg (k⁻¹ * · * k') (h γ)
    obtain ⟨a, ha⟩ : ∃ a, (ι (k * x γ * k⁻¹)).ofConv a ≠ (ι (k' * x γ * k'⁻¹)).ofConv a := by
      by_contra! h
      exact hγ (hi (WithConv.ext (AlgHom.ext h)))
    exact ⟨_, ⟨F a γ, Algebra.subset_adjoin ⟨(a, γ), rfl⟩, rfl⟩, ha⟩
  have hreg : ∀ p ∈ Algebra.adjoin ℂ (range fun q : A × Γ => F q.1 q.2), ∃ b : A,
      (∀ h : WithConv (A →ₐ[ℂ] ℂ), (h * g).ofConv b = h.ofConv b) ∧
        ∀ k : K, (ι k).ofConv b = p k := fun p hp => by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      obtain ⟨⟨a, γ⟩, rfl⟩ := hp
      obtain ⟨b, hb⟩ := exists_apply_eq_conj (ι (x γ)) a
      refine ⟨b, fun h => ?_, fun k => ?_⟩
      · rw [hb, hb, mul_assoc h, hg, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
      · rw [hb, ← map_inv, ← map_mul, ← map_mul]
        rfl
    | algebraMap r =>
      exact ⟨algebraMap ℂ A r, fun h => by rw [AlgHom.commutes, AlgHom.commutes],
        fun k => AlgHom.commutes _ _⟩
    | add p p' _ _ h h' =>
      obtain ⟨b, hb, hb'⟩ := h
      obtain ⟨c, hc, hc'⟩ := h'
      exact ⟨b + c, fun h => by rw [map_add, map_add, hb, hc], fun k => by
        rw [map_add, hb', hc']
        rfl⟩
    | mul p p' _ _ h h' =>
      obtain ⟨b, hb, hb'⟩ := h
      obtain ⟨c, hc, hc'⟩ := h'
      exact ⟨b * c, fun h => by rw [map_mul, map_mul, hb, hc], fun k => by
        rw [map_mul, hb', hc']
        rfl⟩
  let v : C(K ⧸ Z, ℂ) := ⟨Quotient.lift (fun k => (ι k).ofConv f) (hrel hinv),
    Continuous.quotient_lift (hι.continuous_apply f) _⟩
  obtain ⟨p, hp, hvp⟩ := Metric.mem_closure_iff.1 (show v ∈ closure (B : Set C(K ⧸ Z, ℂ)) by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep]
    exact mem_univ _) ε hε
  obtain ⟨b, hb, hb'⟩ := hreg p hp
  refine ⟨b, hb, fun k => ?_⟩
  rw [map_sub, hb', ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := v) (k : K ⧸ Z)).trans hvp.le

end HopfAlgebra.IsComplexification
