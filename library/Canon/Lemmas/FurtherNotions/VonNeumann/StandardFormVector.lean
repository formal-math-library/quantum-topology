import Canon.Lemmas.VonNeumann.Modular.StandardForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Vectors of a standard form

A von Neumann algebra on a separable Hilbert space acts on it as on its standard space if and only
if it has a cyclic and separating vector. The standard space of a finite-dimensional algebra has the
dimension of the algebra.

## Main results

* `FurtherNotions.StandardFormVector.isCyclicSeparating`: a vector of the cone which is separating for
  the algebra is cyclic too.
* `FurtherNotions.StandardFormVector.exists_isCarried_one`: there is such a vector if the standard space
  is separable.
* `FurtherNotions.StandardFormVector.exists_unitary_iff`: the criterion.
* `FurtherNotions.StandardFormVector.finrank_eq`: the equality of dimensions.
-/

universe u

open VonNeumannAlgebra TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace ComplexOrder

namespace FurtherNotions.StandardFormVector

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A vector of the cone which is separating for the algebra is cyclic and separating. -/
theorem isCyclicSeparating (S : StandardForm M) {ξ : S.space} (hξ : S.IsCarried 1 ξ) :
    IsCyclicSeparating S.algebra ξ := by
  refine IsCyclicSeparating.of_separating
    (dense_apply_of_commutant_separating S.algebra fun b hb h0 => ?_) fun a ha h0 => ?_
  · obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hb
    have h1 : S.rep (star y) ξ = 0 := S.J.injective (by
      rw [map_zero, ← h0, S.right_apply, S.J_of_mem_cone ξ hξ.mem_cone])
    have h2 : star y = 0 := by simpa using hξ.mul_eq_zero _ h1
    rw [star_eq_zero.1 h2, map_zero, MulOpposite.unop_zero]
  · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    have h2 : x = 0 := by simpa using hξ.mul_eq_zero x h0
    rw [h2, map_zero]

/-- If every orthogonal set of projections of the algebra is countable, the cone of a standard form
contains a separating vector. -/
theorem exists_isCarried_of_forall_countable (S : StandardForm M)
    (h : ∀ P : Set M.toStarSubalgebra, (∀ p ∈ P, IsStarProjection p) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) → 0 ∉ P → P.Countable) :
    ∃ ξ, S.IsCarried 1 ξ := by
  obtain ⟨P, hP, horth, hsup⟩ := S.exists_carried_family S
  have hc : (P \ {0}).Countable := h _ (fun p hp => (hP p hp.1).1.choose_spec.isStarProjection)
    (fun p hp q hq => horth p hp.1 q hq.1) fun h => h.2 rfl
  refine S.exists_isCarried_of_countable (P := P) ((hc.insert 0).mono fun p hp => ?_)
    (fun p hp => (hP p hp).1) horth hsup
  by_cases h : p = 0
  · exact Or.inl h
  · exact Or.inr ⟨hp, h⟩

/-- The cone of a separable standard space contains a vector which is separating for the
algebra. -/
theorem exists_isCarried_one (S : StandardForm M) [SeparableSpace S.space] :
    ∃ ξ, S.IsCarried 1 ξ := by
  refine exists_isCarried_of_forall_countable S fun P hP horth h0 => ?_
  have hsub : P ⊆ ⋃ n, {p ∈ P | S.rep p (denseSeq S.space n) ≠ 0} := fun p hp => by
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_sep_iff, not_exists, not_and, not_not] at hc
    suffices hp0 : p = 0 from h0 (hp0 ▸ hp)
    refine S.rep_injective (ContinuousLinearMap.ext fun v => ?_)
    rw [map_zero, zero_apply]
    exact congrFun (Continuous.ext_on (denseRange_denseSeq S.space) (S.rep p).continuous
      (continuous_const (y := (0 : S.space))) (by rintro _ ⟨n, rfl⟩; exact hc n hp)) v
  refine (Set.countable_iUnion fun n => ?_).mono hsub
  exact S.countable_of_orthogonal (fun p hp => hP p hp.1) (fun p hp q hq => horth p hp.1 q hq.1)
    (denseSeq S.space n) fun p hp => hp.2

/-- **An algebra on a separable space is in standard form if and only if it has a cyclic and
separating vector.** -/
theorem exists_unitary_iff [SeparableSpace H] (M : VonNeumannAlgebra H) :
    (∃ (S : StandardForm M) (U : H ≃ₗᵢ[ℂ] S.space),
      ∀ (x : M.toStarSubalgebra) v, U ((x : H →L[ℂ] H) v) = S.rep x (U v)) ↔
      ∃ Ω, IsCyclicSeparating M Ω := by
  refine ⟨fun ⟨S, U, hU⟩ => ?_, fun ⟨Ω, hΩ⟩ => ⟨hΩ.standardForm, LinearIsometryEquiv.refl ℂ H,
    fun _ _ => rfl⟩⟩
  have : SeparableSpace S.space := U.surjective.denseRange.separableSpace U.continuous
  obtain ⟨ξ, hξ⟩ := exists_isCarried_one S
  have h := isCyclicSeparating S hξ
  have hx : ∀ (x : M.toStarSubalgebra) v, (x : H →L[ℂ] H) (U.symm v) = U.symm (S.rep x v) :=
    fun x v => U.injective (by rw [hU, U.apply_symm_apply, U.apply_symm_apply])
  refine ⟨U.symm ξ, IsCyclicSeparating.of_separating ?_ fun x hM h0 => ?_⟩
  · have hd := (U.symm.surjective.denseRange).dense_image U.symm.continuous h.dense
    refine hd.mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
    exact ⟨x, x.2, hx x ξ⟩
  · have h1 : S.rep ⟨x, hM⟩ ξ = 0 := U.symm.injective (by rw [← hx, map_zero]; exact h0)
    have h2 : (⟨x, hM⟩ : M.toStarSubalgebra) = 0 := by simpa using hξ.mul_eq_zero _ h1
    exact congrArg Subtype.val h2

/-- A set of pairwise orthogonal nonzero projections of a finite-dimensional algebra is finite. -/
theorem finite_of_orthogonal [FiniteDimensional ℂ M.toStarSubalgebra]
    {P : Set M.toStarSubalgebra} (hP : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) (h0 : (0 : M.toStarSubalgebra) ∉ P) :
    P.Finite := by
  have hli : LinearIndependent ℂ (fun p : P => (p : M.toStarSubalgebra)) := by
    classical
    rw [linearIndependent_iff']
    intro F g hg q hq
    have h := congrArg (fun x => x * (q : M.toStarSubalgebra)) hg
    simp only [Finset.sum_mul, zero_mul, smul_mul_assoc] at h
    rw [Finset.sum_eq_single q (fun p _ hpq => by
      rw [horth p p.2 q q.2 (fun h => hpq (Subtype.ext h)), smul_zero]) (fun h => absurd hq h),
      (hP q q.2).isIdempotentElem.eq] at h
    exact (smul_eq_zero.1 h).resolve_right fun h => h0 (h ▸ q.2)
  have := hli.finite
  exact P.toFinite

/-- **A finite-dimensional algebra and its standard space have the same dimension.** -/
theorem finrank_eq [FiniteDimensional ℂ M.toStarSubalgebra] (S : StandardForm M) :
    Module.finrank ℂ S.space = Module.finrank ℂ M.toStarSubalgebra := by
  obtain ⟨ξ, hξ⟩ := exists_isCarried_of_forall_countable S fun P hP horth h0 =>
    (finite_of_orthogonal hP horth h0).countable
  let f : M.toStarSubalgebra →ₗ[ℂ] S.space :=
    { toFun := fun x => S.rep x ξ
      map_add' := fun x y => by rw [map_add, add_apply]
      map_smul' := fun c x => by rw [map_smul, smul_apply]; rfl }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    simpa using hξ.mul_eq_zero x hx
  have hdense := (isCyclicSeparating S hξ).dense
  have hrange : (fun a : S.space →L[ℂ] S.space => a ξ) '' (S.algebra : Set _) =
      (LinearMap.range f : Set S.space) := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, S.rep_mem_algebra x, rfl⟩
  rw [hrange] at hdense
  have hsurj : Function.Surjective f := fun v => by
    have hv : v ∈ closure (LinearMap.range f : Set S.space) := hdense v
    rwa [(LinearMap.range f).closed_of_finiteDimensional.closure_eq] at hv
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm

end FurtherNotions.StandardFormVector
