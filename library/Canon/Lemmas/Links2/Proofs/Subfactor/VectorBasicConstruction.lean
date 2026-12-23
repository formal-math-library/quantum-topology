/-
The basic construction in the standard form of a von Neumann algebra with a tracial vector.
-/
import Canon.Lemmas.Links2.GNS.BasicConstruction
import Canon.Lemmas.Subfactor.BasicConstructionFactor
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The basic construction of a tracial vector

Let `M` be a von Neumann algebra on a Hilbert space `K` and `Ω` a unit vector that is cyclic for `M`
and whose vector functional is a trace. Then `K` is the official Hilbert space `L²(M, τ)` of this
trace `τ`, and for a von Neumann subalgebra `N` of `M` the basic construction on `K`,
`TracialVector.basicConstruction`, is the official one.

## Main results

* `Published2.Links.TracialVector.vectorState`: the trace.
* `Published2.Links.TracialVector.spaceEquiv`, `spaceEquiv_toL2`: the isomorphism of Hilbert spaces.
* `Published2.Links.TracialVector.conj_mem_basicConstruction_iff`: the basic constructions.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace Published2.Links.TracialVector

open _root_.TracialVector

/-- An isomorphism of star algebras carries centralisers to centralisers. -/
theorem map_mem_centralizer_iff {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (F : A ≃⋆ₐ[ℂ] B) {S : Set A} {S' : Set B}
    (h : ∀ x, F x ∈ S' ↔ x ∈ S) (T : A) :
    F T ∈ StarSubalgebra.centralizer ℂ S' ↔ T ∈ StarSubalgebra.centralizer ℂ S := by
  rw [StarSubalgebra.mem_centralizer_iff, StarSubalgebra.mem_centralizer_iff]
  refine (EquivLike.surjective F).forall.trans (forall_congr' fun x ↦ ?_)
  simp only [h, ← map_mul, ← map_star, (EquivLike.injective F).eq_iff]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra K} {Ω : K}

/-- The basic construction on `K` is the double commutant of `M` and the projection. -/
theorem mem_basicConstruction_iff_mem_centralizer {T : K →L[ℂ] K} :
    T ∈ _root_.TracialVector.basicConstruction N M Ω ↔ T ∈ StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ ((M : Set (K →L[ℂ] K)) ∪ {expProj N Ω}) : Set (K →L[ℂ] K)) :=
  VonNeumannAlgebra.mem_commutant_iff.trans
    ⟨fun h ↦ (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg ↦ ⟨h g hg, h _ (star_mem hg)⟩,
      fun h g hg ↦ ((StarSubalgebra.mem_centralizer_iff ℂ).1 h g hg).1⟩

/-- The inner products of the vectors `x Ω`. -/
theorem inner_evalAt (x y : M.toStarSubalgebra) :
    ⟪evalAt M Ω x, evalAt M Ω y⟫_ℂ = ⟪Ω, evalAt M Ω (star x * y)⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (x : K →L[ℂ] K) Ω ((y : K →L[ℂ] K) Ω)).symm

/-- The squares of the norms of the vectors `x Ω`. -/
theorem norm_evalAt_sq (x : M.toStarSubalgebra) :
    ((‖evalAt M Ω x‖ ^ 2 : ℝ) : ℂ) = ⟪Ω, evalAt M Ω (star x * x)⟫_ℂ := by
  rw [← inner_evalAt, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (evalAt M Ω x)).symm

/-- The vector functional of a tracial unit vector, as an official tracial state. -/
def vectorState (h1 : ‖Ω‖ = 1) (htr : IsTracial M Ω) : TracialState M.toStarSubalgebra where
  toLinearMap := (innerSL ℂ Ω).toLinearMap ∘ₗ evalAt M Ω
  nonneg a := by
    refine le_of_le_of_eq ?_ (norm_evalAt_sq a)
    exact_mod_cast sq_nonneg ‖evalAt M Ω a‖
  bounded a := ⟨‖(a : K →L[ℂ] K)‖ ^ 2, fun b ↦ by
    refine (norm_evalAt_sq (a * b)).symm.trans_le (le_of_le_of_eq ?_
      (congrArg (((‖(a : K →L[ℂ] K)‖ ^ 2 : ℝ) : ℂ) * ·) (norm_evalAt_sq b)))
    rw [← Complex.ofReal_mul, Complex.real_le_real, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((a : K →L[ℂ] K).le_opNorm _) 2⟩
  map_one := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ω).trans (by simp [h1])
  map_mul_comm a b := htr a a.2 b b.2

variable (h1 : ‖Ω‖ = 1) (htr : IsTracial M Ω) (hcyc : IsCyclic M Ω)

/-- **The Hilbert space of a cyclic tracial vector** is the official space of its trace. -/
def spaceEquiv : (vectorState h1 htr).L2 ≃ₗᵢ[ℂ] K :=
  (LinearEquiv.refl ℂ M.toStarSubalgebra).extendOfIsometry (vectorState h1 htr).toL2 (evalAt M Ω)
    (vectorState h1 htr).denseRange_toL2 hcyc.denseRange fun x ↦ by
      rw [LinearEquiv.refl_apply, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
        norm_evalAt_sq, AdmissibleFunctional.norm_toL2_sq]
      rfl

/-- The vector of an element `x` is `x Ω`. -/
@[simp]
theorem spaceEquiv_toL2 (x : M.toStarSubalgebra) :
    spaceEquiv h1 htr hcyc ((vectorState h1 htr).toL2 x) = (x : K →L[ℂ] K) Ω :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

section Equiv

variable {τ : TracialState M.toStarSubalgebra} (e : τ.L2 ≃ₗᵢ[ℂ] K)
  (he : ∀ x, e (τ.toL2 x) = (x : K →L[ℂ] K) Ω)
include he

/-- Left multiplication by `x` is `x`. -/
theorem equiv_leftMul (x : M.toStarSubalgebra) (ξ : τ.L2) :
    e (τ.leftMul x ξ) = (x : K →L[ℂ] K) (e ξ) :=
  τ.denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ by simp [he]

/-- The Jones projection of `N` is the projection onto the closure of the vectors `n Ω`. -/
theorem equiv_jonesProjection (hNM : N ≤ M) (ξ : τ.L2) :
    e (τ.jonesProjection (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype) ξ) =
      expProj N Ω (e ξ) := by
  have hmem : ∀ n ∈ N.toStarSubalgebra.comap M.toStarSubalgebra.subtype,
      e (τ.toL2 n) ∈ Bicommutant.orbitClosure N.toStarSubalgebra Ω := fun n hn ↦ by
    rw [he]
    exact Bicommutant.apply_mem_orbitClosure _ _ hn
  have hclosed : IsClosed (Bicommutant.orbitClosure N.toStarSubalgebra Ω : Set K) :=
    Submodule.isClosed_topologicalClosure _
  rw [expProj]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_).symm
  · exact τ.l2Subspace_induction (p := fun ξ ↦ e ξ ∈ Bicommutant.orbitClosure N.toStarSubalgebra Ω)
      (hclosed.preimage e.continuous) hmem (Submodule.starProjection_apply_mem _ ξ)
  · rw [← map_sub]
    refine closure_minimal (t := {w | ⟪e _, w⟫_ℂ = 0}) ?_
      (isClosed_eq (by fun_prop) continuous_const) hw
    rintro _ ⟨n, hn, rfl⟩
    refine (congrArg _ (he ⟨n, hNM hn⟩)).symm.trans ((e.inner_map_map _ _).trans ?_)
    exact τ.inner_sub_jonesProjection ξ (τ.toL2_mem_l2Subspace hn)

/-- The isomorphism carries the official basic construction to that on `K`. -/
theorem equiv_mem_basicConstruction_iff (hNM : N ≤ M) {T : τ.L2 →L[ℂ] τ.L2} :
    e.conjStarAlgEquiv T ∈ _root_.TracialVector.basicConstruction N M Ω ↔
      T ∈ τ.basicConstruction (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype) := by
  have hL : ∀ x, e.conjStarAlgEquiv (τ.leftMul x) = x := fun x ↦
    ContinuousLinearMap.ext fun v ↦ by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, equiv_leftMul e he, e.apply_symm_apply]
  have hJ : e.conjStarAlgEquiv (τ.jonesProjection
      (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype)) = expProj N Ω :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, equiv_jonesProjection e he hNM,
        e.apply_symm_apply]
  have hS : ∀ x, e.conjStarAlgEquiv x ∈ (M : Set (K →L[ℂ] K)) ∪ {expProj N Ω} ↔
      x ∈ Set.range τ.leftMul ∪ {τ.jonesProjection
        (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype)} := fun x ↦ by
    refine or_congr ⟨fun hx ↦ ⟨⟨_, hx⟩, ?_⟩, ?_⟩ ?_
    · exact EquivLike.injective e.conjStarAlgEquiv (hL _)
    · rintro ⟨y, rfl⟩
      exact (hL y).symm ▸ y.2
    · exact (congrArg (_ = ·) hJ).to_iff.symm.trans (EquivLike.injective e.conjStarAlgEquiv).eq_iff
  exact mem_basicConstruction_iff_mem_centralizer.trans
    (map_mem_centralizer_iff e.conjStarAlgEquiv (map_mem_centralizer_iff e.conjStarAlgEquiv hS) T)

end Equiv

/-- **The basic construction** of `N` on `K` is the official one, carried over by the isomorphism of
the Hilbert spaces. -/
theorem conj_mem_basicConstruction_iff (hNM : N ≤ M)
    {T : (vectorState h1 htr).L2 →L[ℂ] (vectorState h1 htr).L2} :
    (spaceEquiv h1 htr hcyc).conjStarAlgEquiv T ∈ _root_.TracialVector.basicConstruction N M Ω ↔
      T ∈ (vectorState h1 htr).basicConstruction
        (N.toStarSubalgebra.comap M.toStarSubalgebra.subtype) :=
  equiv_mem_basicConstruction_iff _ (spaceEquiv_toL2 h1 htr hcyc) hNM

end Published2.Links.TracialVector

end
