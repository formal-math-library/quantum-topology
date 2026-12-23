import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.FusionTheory.Duality
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.BigOperators.Fin

/-!
# The dimension of the ground space as a trace

The common fixed space of finitely many commuting idempotents has as dimension the trace of their
product. If the loop operators of one plaquette fuse by the fusion rules on the admissible
configurations, those of different plaquettes commute there, and all of them keep admissibility,
then the plaquette operators give such idempotents, and the dimension of the ground space is
`D^(-2P)` times the sum over labels `s` of the plaquettes of `∏ d_(s p)` times the trace of the
product of the loop operators.

## Main definitions

* `LatticeConjectures.Modular.admissibleProjection`: the projection onto admissible configurations.

## Main results

* `LatticeConjectures.Modular.trace_list_prod_eq_finrank`: commuting idempotents.
* `LatticeConjectures.Modular.list_prod_ofFn_sum`: expanding a product of sums.
* `LatticeConjectures.Modular.finrank_groundSpace_eq_trace`: the ground space.
-/

namespace LatticeConjectures.Modular

open FusionTheory LinearMap

section Idempotents

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The dimension of the common fixed space of commuting idempotents is the trace of their
product, in any order. -/
theorem trace_list_prod_eq_finrank {ι : Type*} {Q : ι → Module.End K W}
    (hQ : ∀ i, IsIdempotentElem (Q i)) (hc : ∀ i j, Commute (Q i) (Q j)) (l : List ι)
    (hl : ∀ i, i ∈ l) :
    (Module.finrank K (⨅ i, ker (Q i - 1) : Submodule K W) : K) =
      LinearMap.trace K W (l.map Q).prod := by
  have key : ∀ l : List ι, (∀ i ∈ l, Q i * (l.map Q).prod = (l.map Q).prod) ∧
      ∀ x, (∀ i ∈ l, Q i x = x) → (l.map Q).prod x = x := by
    intro l
    induction l with
    | nil => exact ⟨by simp, fun x _ => rfl⟩
    | cons j l ih =>
      refine ⟨fun i hi => ?_, fun x hx => ?_⟩
      · rw [List.map_cons, List.prod_cons]
        rcases List.mem_cons.1 hi with rfl | hi
        · rw [← mul_assoc, hQ i]
        · rw [← mul_assoc, (hc i j).eq, mul_assoc, ih.1 i hi]
      · rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
          ih.2 x fun i hi => hx i (List.mem_cons_of_mem _ hi), hx j List.mem_cons_self]
  refine (IsProj.trace ⟨fun x => ?_, fun x hx => (key l).2 x fun i _ => ?_⟩).symm
  · simpa [Submodule.mem_iInf, sub_eq_zero] using
      fun i => LinearMap.congr_fun ((key l).1 i (hl i)) x
  · simpa [sub_eq_zero] using (Submodule.mem_iInf _).1 hx i

end Idempotents

section Products

/-- A product of sums is the sum over choices of the products. -/
theorem list_prod_ofFn_sum {K R S : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    [Fintype S] : ∀ {n : ℕ} (w : Fin n → S → K) (X : Fin n → S → R),
    (List.ofFn fun i => ∑ s, w i s • X i s).prod =
      ∑ σ : Fin n → S, (∏ i, w i (σ i)) • (List.ofFn fun i => X i (σ i)).prod
  | 0, w, X => by simp
  | n + 1, w, X => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_sum, ← (Fin.consEquiv fun _ => S).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Fin.prod_univ_succ, List.ofFn_succ, smul_smul, mul_comm]

/-- If the factors `x` satisfy `q x q = x q`, then `q` times the product of the `x q` is the
product of the `x` times `q`. -/
theorem mul_list_prod_map_mul {R : Type*} [Monoid R] {q : R} (hq : q * q = q) (l : List R)
    (h : ∀ x ∈ l, q * x * q = x * q) :
    q * (l.map (· * q)).prod = l.prod * q ∧ q * l.prod * q = l.prod * q := by
  induction l with
  | nil => simp [hq]
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    constructor
    · rw [List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, ha, mul_assoc,
        h₁, mul_assoc]
    · calc q * (a :: l).prod * q = q * a * (q * l.prod * q) := by
            rw [h₂, List.prod_cons]; simp only [mul_assoc]
        _ = q * a * q * (l.prod * q) := by simp only [mul_assoc]
        _ = a * (q * l.prod * q) := by rw [ha]; simp only [mul_assoc]
        _ = (a :: l).prod * q := by rw [h₂, List.prod_cons, mul_assoc]

end Products

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M)

/-- The projection onto the configurations that are admissible at every vertex. -/
noncomputable def admissibleProjection (b : {dir : E → D // Γ.IsBranching dir}) :
    Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if ∀ v, T.IsAdmissibleAt Γ b.1 c v then 1 else 0)).toLinearMap

variable (b : {dir : E → D // Γ.IsBranching dir})

/-- The projection onto admissible configurations is idempotent. -/
theorem admissibleProjection_mul_self :
    admissibleProjection T b * admissibleProjection T b = admissibleProjection T b := by
  simp only [admissibleProjection, ← ContinuousLinearMap.toLinearMap_mul, ← map_mul,
    Matrix.diagonal_mul_diagonal]
  congr 3
  funext c
  split_ifs <;> simp

/-- A vector is fixed by the projection exactly when every vertex projection fixes it. -/
theorem admissibleProjection_apply_eq_iff
    (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    admissibleProjection T b w = w ↔ ∀ v, T.vertexProj Γ b v w = w := by
  simp only [admissibleProjection, FusionTheory.vertexProj, ContinuousLinearMap.coe_coe,
    PiLp.ext_iff, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  refine ⟨fun h v c => ?_, fun h c => ?_⟩
  · by_cases hv : T.IsAdmissibleAt Γ b.1 c v
    · simp [hv]
    · have := h c
      rw [if_neg fun h' => hv (h' v), zero_mul] at this
      simp [← this]
  · by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · simp [hc]
    · obtain ⟨v, hv⟩ := not_forall.1 hc
      have := h v c
      rw [if_neg hv, zero_mul] at this
      simp [← this]

variable {P : Type*} [Fintype P] [DecidableEq P] (L : PlaquetteCurves Γ P) (B : T.Braiding)

omit [Fintype P] [DecidableEq P] in
/-- A plaquette operator as a linear combination of loop operators. -/
theorem toLinearMap_plaquetteOp (p : P) :
    (L.plaquetteOp T B b p).toLinearMap =
      ∑ s, (((∑ t : M, T.qdim t * T.qdim t : ℝ) : ℂ)⁻¹ * (T.qdim s : ℂ)) •
        (L.loopOp T B b p s).toLinearMap := by
  simp only [PlaquetteCurves.plaquetteOp, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sum, Finset.smul_sum, smul_smul]

omit [Fintype P] [DecidableEq P] in
/-- If the loops of a plaquette fuse by the fusion rules on admissible configurations, its
plaquette operator is idempotent there. -/
theorem plaquetteOp_mul_self_mul (p : P)
    (hfuse : ∀ s t, (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b p t).toLinearMap *
      admissibleProjection T b = (∑ u, (Fintype.card (T.V s t u) : ℂ) •
        (L.loopOp T B b p u).toLinearMap) * admissibleProjection T b) :
    (L.plaquetteOp T B b p).toLinearMap * (L.plaquetteOp T B b p).toLinearMap *
        admissibleProjection T b =
      (L.plaquetteOp T B b p).toLinearMap * admissibleProjection T b := by
  have hD : (((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)) ≠ 0 := by
    have hpos : 0 < ∑ t : M, T.qdim t * T.qdim t :=
      Finset.sum_pos (fun t _ => mul_pos (T.qdim_pos t) (T.qdim_pos t)) ⟨T.one, Finset.mem_univ _⟩
    exact_mod_cast hpos.ne'
  rw [toLinearMap_plaquetteOp T b L B]
  set c := ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ with hc_def
  have h : ∀ u, ∑ s, ∑ t, c * (T.qdim s : ℂ) * (c * (T.qdim t : ℂ)) *
      (Fintype.card (T.V s t u) : ℂ) = c * (T.qdim u : ℂ) := fun u => by
    have h0 := congrArg (fun x : ℝ => (x : ℂ)) (T.sum_qdim_mul_qdim_mul_card_V u)
    push_cast at h0
    have h1 : ∑ s, ∑ t, c * (T.qdim s : ℂ) * (c * (T.qdim t : ℂ)) *
        (Fintype.card (T.V s t u) : ℂ) =
        c * c * ∑ s, ∑ t, (T.qdim s : ℂ) * T.qdim t * (Fintype.card (T.V s t u) : ℂ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h1, h0, hc_def]
    push_cast at hD ⊢
    field_simp
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
  simp only [hfuse, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← Finset.sum_smul]
  rw [← h u]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

omit [Fintype P] [DecidableEq P] in
/-- If the loops of two plaquettes commute on admissible configurations, so do their plaquette
operators. -/
theorem plaquetteOp_mul_comm_mul (p r : P)
    (hcomm : ∀ s t, (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b r t).toLinearMap *
        admissibleProjection T b =
      (L.loopOp T B b r t).toLinearMap * (L.loopOp T B b p s).toLinearMap *
        admissibleProjection T b) :
    (L.plaquetteOp T B b p).toLinearMap * (L.plaquetteOp T B b r).toLinearMap *
        admissibleProjection T b =
      (L.plaquetteOp T B b r).toLinearMap * (L.plaquetteOp T B b p).toLinearMap *
        admissibleProjection T b := by
  rw [toLinearMap_plaquetteOp T b L B, toLinearMap_plaquetteOp T b L B, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  simp only [Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_smul, hcomm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm]

/-- **The dimension of the ground space as a trace.** If the loop operators keep admissibility,
fuse for one plaquette and commute for different plaquettes on admissible configurations, then
`D^(2P)` times the dimension of the ground space is the sum over labels of the plaquettes of the
product of their quantum dimensions times the trace of the product of their loop operators on
admissible configurations. -/
theorem finrank_groundSpace_eq_trace
    (hadm : ∀ p s, admissibleProjection T b * (L.loopOp T B b p s).toLinearMap *
      admissibleProjection T b = (L.loopOp T B b p s).toLinearMap * admissibleProjection T b)
    (hfuse : ∀ p s t, (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b p t).toLinearMap *
      admissibleProjection T b = (∑ u, (Fintype.card (T.V s t u) : ℂ) •
        (L.loopOp T B b p u).toLinearMap) * admissibleProjection T b)
    (hcomm : ∀ p q, p ≠ q → ∀ s t,
      (L.loopOp T B b p s).toLinearMap * (L.loopOp T B b q t).toLinearMap *
          admissibleProjection T b =
        (L.loopOp T B b q t).toLinearMap * (L.loopOp T B b p s).toLinearMap *
          admissibleProjection T b)
    {n : ℕ} (e : Fin n ≃ P) :
    (Module.finrank ℂ (L.groundSpace T B b) : ℂ) =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ Fintype.card P *
        ∑ σ : P → M, (∏ p, (T.qdim (σ p) : ℂ)) *
          LinearMap.trace ℂ _
            ((List.ofFn fun i => (L.loopOp T B b (e i) (σ (e i))).toLinearMap).prod *
              admissibleProjection T b) := by
  classical
  set q := admissibleProjection T b with hq_def
  set c := ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ with hc_def
  let X : P → M → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun p s => (L.loopOp T B b p s).toLinearMap
  let Bp : P → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun p => (L.plaquetteOp T B b p).toLinearMap
  have hB : ∀ p, Bp p = ∑ s, (c * (T.qdim s : ℂ)) • X p s := fun p =>
    toLinearMap_plaquetteOp T b L B p
  have hqq : q * q = q := admissibleProjection_mul_self T b
  have hqB : ∀ p, q * Bp p * q = Bp p * q := fun p => by
    simp only [hB, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, X]
    exact Finset.sum_congr rfl fun s _ => by rw [hadm]
  have hBB : ∀ p r, Bp p * q * (Bp r * q) = Bp p * Bp r * q := fun p r => by
    rw [mul_assoc, ← mul_assoc q, hqB, ← mul_assoc]
  let Q : Option P → Module.End ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    fun i => i.elim q fun p => Bp p * q
  have hQ : ∀ i, IsIdempotentElem (Q i) := by
    rintro (_ | p)
    · exact hqq
    · exact (hBB p p).trans (plaquetteOp_mul_self_mul T b L B p (hfuse p))
  have hc : ∀ i j, Commute (Q i) (Q j) := by
    rintro (_ | p) (_ | r)
    · exact Commute.refl _
    · change q * (Bp r * q) = Bp r * q * q
      rw [← mul_assoc, hqB, mul_assoc, hqq]
    · change Bp p * q * q = q * (Bp p * q)
      rw [← mul_assoc q, hqB, mul_assoc, hqq]
    · change Bp p * q * (Bp r * q) = Bp r * q * (Bp p * q)
      rcases eq_or_ne p r with rfl | hne
      · rfl
      rw [hBB, hBB]
      exact plaquetteOp_mul_comm_mul T b L B p r (hcomm p r hne)
  have hG : L.groundSpace T B b = ⨅ i, ker (Q i - 1) := by
    ext w
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, Option.forall,
      Q, Option.elim, ContinuousLinearMap.coe_coe, Module.End.mul_apply, Bp, hq_def,
      ← admissibleProjection_apply_eq_iff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun p => by rw [h₁]; exact h₂ p⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁, fun p => by simpa [h₁] using h₂ p⟩⟩
  rw [hG, trace_list_prod_eq_finrank hQ hc (none :: (List.ofFn e).map some)
    (by
      rintro (_ | p)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (List.mem_map.2 ⟨p, List.mem_ofFn.2 ⟨e.symm p, e.apply_symm_apply p⟩, rfl⟩))]
  have hlist : (List.map Q (none :: (List.ofFn e).map some)).prod =
      (List.ofFn fun i => ∑ s, (c * (T.qdim s : ℂ)) • X (e i) s).prod * q := by
    rw [← (mul_list_prod_map_mul hqq _ fun x hx => ?_).1]
    · simp only [List.map_cons, List.prod_cons, List.map_ofFn, Q, Option.elim]
      congr 2
      exact List.ofFn_inj.2 (funext fun i => by simp [hB])
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      rw [← hB]
      exact hqB _
  rw [hlist, list_prod_ofFn_sum, Finset.sum_mul, map_sum, Finset.mul_sum,
    ← (Equiv.arrowCongr e (Equiv.refl M)).symm.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_congr e, ← mul_assoc]
  congr 2
  exact e.prod_comp fun p => (T.qdim (σ p) : ℂ)

end LatticeConjectures.Modular
