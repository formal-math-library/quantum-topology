/-
Coframes and Plücker coordinates of points of a Grassmannian.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Coframes and Plücker coordinates

Every point of the Grassmannian has a coframe, two coframes differ by a matrix, and incidence
conditions between subspaces are bilinear equations in their Plücker coordinates.

## Main results

* `Module.Grassmannian.exists_isCoframe`.
* `Module.Grassmannian.IsCoframe.pluckerCoord_proportional`.
* `Module.Grassmannian.forall_mem_imp_iff_pluckerCoord`: `T` maps `W` into `W'` exactly when
  bilinear equations in the two families of Plücker coordinates hold.
* `Module.Grassmannian.isRegularPairMap_of_comap`: taking inverse images under a linear map is
  regular.
-/

open Module MvPolynomial

namespace Module.Grassmannian

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b l : ℕ}

/-- A subspace of codimension `l` is a point of the Grassmannian. -/
theorem exists_toSubmodule_eq (W : Submodule K V) (h : Module.rank K (V ⧸ W) = l) :
    ∃ P : Grassmannian K V l, P.toSubmodule = W := by
  have : Module.Finite K (V ⧸ W) := Module.rank_lt_aleph0_iff.1 (h ▸ Cardinal.natCast_lt_aleph0)
  refine ⟨⟨W, this, Module.Projective.of_free, fun p => ?_⟩, rfl⟩
  rw [rankAtStalk_eq_finrank_of_free]
  exact finrank_eq_of_rank_eq h

/-- The quotient by a point of the Grassmannian has dimension `l`. -/
theorem finrank_quotient (W : Grassmannian K V l) : finrank K (V ⧸ W.toSubmodule) = l := by
  have h := W.rankAtStalk_eq ⊥
  rwa [rankAtStalk_eq_finrank_of_free] at h

theorem rank_quotient (W : Grassmannian K V l) : Module.rank K (V ⧸ W.toSubmodule) = l := by
  rw [← finrank_eq_rank, finrank_quotient]

/-- Every point of the Grassmannian has a coframe. -/
theorem exists_isCoframe (W : Grassmannian K V l) : ∃ φ, W.IsCoframe φ := by
  let B := Module.finBasisOfFinrankEq K (V ⧸ W.toSubmodule) (finrank_quotient W)
  refine ⟨fun i => (B.coord i).comp W.toSubmodule.mkQ, ?_⟩
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  rw [← Submodule.Quotient.mk_eq_zero (p := W.toSubmodule) (x := x)]
  exact B.forall_coord_eq_zero_iff

namespace IsCoframe

variable {W : Grassmannian K V l} {φ ψ : Fin l → Dual K V}

theorem mem_iff (h : W.IsCoframe φ) {x : V} : x ∈ W.toSubmodule ↔ ∀ i, φ i x = 0 := by
  rw [← show _ = W.toSubmodule from h]
  simp

theorem ker_pi (h : W.IsCoframe φ) : LinearMap.ker (LinearMap.pi φ) = W.toSubmodule := by
  rw [LinearMap.ker_pi]
  exact h

theorem pi_surjective (h : W.IsCoframe φ) : Function.Surjective (LinearMap.pi φ) := by
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← (LinearMap.pi φ).quotKerEquivRange.finrank_eq,
    (Submodule.quotEquivOfEq _ _ h.ker_pi).finrank_eq, finrank_quotient, finrank_fin_fun]

/-- A coframe takes every value, so some family of vectors is dual to it. -/
theorem exists_dual (h : W.IsCoframe φ) :
    ∃ v : Fin l → V, ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  choose v hv using fun j => h.pi_surjective fun i => if i = j then 1 else 0
  exact ⟨v, fun i j => congrFun (hv j) i⟩

theorem exists_pluckerCoord_ne_zero (h : W.IsCoframe φ) : ∃ v, pluckerCoord φ v ≠ 0 := by
  obtain ⟨v, hv⟩ := h.exists_dual
  refine ⟨v, ?_⟩
  have : (Matrix.of fun i j => φ i (v j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hv, Matrix.one_apply]
  rw [pluckerCoord, this, Matrix.det_one]
  exact one_ne_zero

/-- The Plücker coordinates of two coframes of the same point are proportional. -/
theorem pluckerCoord_proportional (h : W.IsCoframe φ) (h' : W.IsCoframe ψ) :
    ∃ c : K, ∀ v, pluckerCoord ψ v = c * pluckerCoord φ v := by
  obtain ⟨v, hv⟩ := h.exists_dual
  have key : ∀ i x, ψ i x = ∑ k, ψ i (v k) * φ k x := by
    intro i x
    have hx : x - ∑ k, φ k x • v k ∈ W.toSubmodule := by
      rw [h.mem_iff]
      intro j
      simp [hv]
    have := h'.mem_iff.1 hx i
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨pluckerCoord ψ v, fun w => ?_⟩
  rw [pluckerCoord, pluckerCoord, pluckerCoord, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, ← key]

end IsCoframe

/-- Replacing the `j`-th vector, the Plücker coordinate is given by Cramer's rule. -/
theorem pluckerCoord_update (φ : Fin l → Dual K V) (v : Fin l → V) (j : Fin l) (u : V) :
    pluckerCoord φ (Function.update v j u) =
      (Matrix.of fun i k => φ i (v k)).cramer (LinearMap.pi φ u) j := by
  rw [pluckerCoord, Matrix.cramer_apply]
  congr 1
  ext i k
  by_cases hk : k = j <;> simp [hk]

/-- `T` maps the point `W` into the point `W'` exactly when the bilinear equations in their Plücker
coordinates hold. -/
theorem forall_mem_imp_iff_pluckerCoord {W : Grassmannian K V a} {W' : Grassmannian K V b}
    {φ : Fin a → Dual K V} {ψ : Fin b → Dual K V} (hφ : W.IsCoframe φ) (hψ : W'.IsCoframe ψ)
    (T : V →ₗ[K] V) :
    (∀ x ∈ W.toSubmodule, T x ∈ W'.toSubmodule) ↔
      ∀ (v : Fin a → V) (u : V) (w : Fin b → V) (j : Fin b),
        pluckerCoord φ v * pluckerCoord ψ (Function.update w j (T u)) =
          ∑ i, pluckerCoord φ (Function.update v i u) *
            pluckerCoord ψ (Function.update w j (T (v i))) := by
  -- the vector `z` below lies in `W`, and the equation says that `T z` lies in `W'`
  set z : (Fin a → V) → V → V := fun v u =>
    pluckerCoord φ v • u - ∑ i, pluckerCoord φ (Function.update v i u) • v i with hz
  have hlin : ∀ (w : Fin b → V) (j : Fin b) (v : Fin a → V) (u : V),
      pluckerCoord ψ (Function.update w j (T (z v u))) =
        pluckerCoord φ v * pluckerCoord ψ (Function.update w j (T u)) -
          ∑ i, pluckerCoord φ (Function.update v i u) *
            pluckerCoord ψ (Function.update w j (T (v i))) := fun w j v u => by
    simp only [pluckerCoord_update, hz, map_sub, map_sum, map_smul, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  constructor
  · intro h v u w j
    rw [← sub_eq_zero, ← hlin, pluckerCoord_update]
    have hmem : z v u ∈ W.toSubmodule := by
      rw [hφ.mem_iff]
      intro k
      simp only [hz, map_sub, map_sum, map_smul, smul_eq_mul, pluckerCoord_update, sub_eq_zero]
      have := congrFun (Matrix.mulVec_cramer (Matrix.of fun i c => φ i (v c)) (LinearMap.pi φ u)) k
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.pi_apply] at this
      rw [pluckerCoord, ← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h0 : LinearMap.pi ψ (T (z v u)) = 0 := funext (hψ.mem_iff.1 (h _ hmem))
    rw [h0, map_zero, Pi.zero_apply]
  · intro h x hx
    obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
    obtain ⟨w, hw⟩ := hψ.exists_dual
    rw [hψ.mem_iff]
    intro j
    have hzx : z v x = pluckerCoord φ v • x := by
      rw [hz]
      refine sub_eq_self.2 (Finset.sum_eq_zero fun i _ => ?_)
      rw [pluckerCoord_update, show LinearMap.pi φ x = 0 from funext (hφ.mem_iff.1 hx), map_zero,
        Pi.zero_apply, zero_smul]
    have hone : (Matrix.of fun i k => ψ i (w k)) = 1 := by
      ext i k
      rw [Matrix.of_apply, hw, Matrix.one_apply]
    have h1 := hlin w j v x
    rw [sub_eq_zero.2 (h v x w j), hzx, pluckerCoord_update, hone] at h1
    simpa [Matrix.cramer_one, hv] using h1

variable {V' : Type*} [AddCommGroup V'] [Module K V']

/-- A map given by inverse images under a linear map is regular. -/
theorem isRegularPairMap_of_comap {S : Set (Grassmannian K V a × Grassmannian K V b)}
    {T : Set (Grassmannian K V' a × Grassmannian K V' b)} (g : S → T) (s : V' →ₗ[K] V)
    (h₁ : ∀ y, (g y).1.1.toSubmodule = y.1.1.toSubmodule.comap s)
    (h₂ : ∀ y, (g y).1.2.toSubmodule = y.1.2.toSubmodule.comap s) :
    IsRegularPairMap S T g := by
  have hco : ∀ {c : ℕ} {W : Grassmannian K V c} {W' : Grassmannian K V' c}
      {φ : Fin c → Dual K V}, W.IsCoframe φ → W'.toSubmodule = W.toSubmodule.comap s →
      W'.IsCoframe fun i => (φ i).comp s := by
    intro c W W' φ hφ hW
    ext x
    simp [hW, hφ.mem_iff]
  intro x
  refine ⟨fun v => MvPolynomial.X (Sum.inl (s ∘ v)), fun w => MvPolynomial.X (Sum.inr (s ∘ w)),
    fun φ ψ hφ hψ => ?_, fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ?_⟩
  · simp only [eval_X, pairCoord, Sum.elim_inl, Sum.elim_inr]
    exact ⟨(hco hφ (h₁ x)).exists_pluckerCoord_ne_zero, (hco hψ (h₂ x)).exists_pluckerCoord_ne_zero⟩
  · simp only [eval_X, pairCoord, Sum.elim_inl, Sum.elim_inr]
    obtain ⟨c, hc⟩ := (hco hφ (h₁ y)).pluckerCoord_proportional hφ'
    obtain ⟨d, hd⟩ := (hco hψ (h₂ y)).pluckerCoord_proportional hψ'
    refine ⟨fun v v' => ?_, fun w w' => ?_⟩
    · rw [hc v, hc v']
      show c * pluckerCoord φ (s ∘ v) * pluckerCoord φ (s ∘ v') =
        c * pluckerCoord φ (s ∘ v') * pluckerCoord φ (s ∘ v)
      ring
    · rw [hd w, hd w']
      show d * pluckerCoord ψ (s ∘ w) * pluckerCoord ψ (s ∘ w') =
        d * pluckerCoord ψ (s ∘ w') * pluckerCoord ψ (s ∘ w)
      ring

end Module.Grassmannian
