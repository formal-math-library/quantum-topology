/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TwistProjection
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding

/-!
# Representations that a function identifies

An algebra `R` over `ℂ` with an augmentation is given by its values at the points of a space on
which a group acts.  An invertible function `S` of matrices on this space that intertwines two
representations of the group multiplies the kernel of the augmentation, not the scalars.  So the
two representations are not equal, but they act in the same way on the equivariant classes of rank
zero: if `e` is an idempotent with the scalar part `z`, then `S ⊗ e` and `1 ⊗ z` are joined in
blocks to an equivalence of `(ρ₁ ⊗ e) ⊕ (ρ₀ ⊗ z)` with `(ρ₀ ⊗ e) ⊕ (ρ₁ ⊗ z)`.

## Main results

* `KTheory.idemEquiv_of_transport`: the equivalence.
* `KTheory.repAct_eq_of_transport`: the equality on classes of rank zero.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace KTheory

variable {Γ R B ι κ Ω : Type*} [Group Γ] [Ring R] [Algebra ℂ R] [Ring B] [Algebra ℂ B]
  {σ : Γ →* (R →ₐ[ℂ] R)} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [MulAction Γ Ω]

/-- The product of a complex matrix and a matrix over an algebra. -/
abbrev scaledMatrix (S : Matrix ι ι ℂ) (m : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) S m

omit [DecidableEq ι] [DecidableEq κ] in
/-- Products of such products. -/
theorem scaledMatrix_mul (S S' : Matrix ι ι ℂ) (m m' : Matrix κ κ R) :
    scaledMatrix S m * scaledMatrix S' m' = scaledMatrix (S * S') (m * m') :=
  tensorMatrix_mul (fun a b => Algebra.commute_algebraMap_left a b) S S' m m'

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Their images under maps of algebras. -/
theorem scaledMatrix_map (f : R →ₐ[ℂ] B) (S : Matrix ι ι ℂ) (m : Matrix κ κ R) :
    (scaledMatrix S m).map f = scaledMatrix S (m.map f) := by
  ext p q
  simp [Algebra.ofId_apply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- They are additive in the second factor. -/
theorem scaledMatrix_add (S : Matrix ι ι ℂ) (m m' : Matrix κ κ R) :
    scaledMatrix S m + scaledMatrix S m' = scaledMatrix S (m + m') := by
  ext p q
  simp [mul_add]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- They vanish with the second factor. -/
theorem scaledMatrix_zero (S : Matrix ι ι ℂ) : scaledMatrix S (0 : Matrix κ κ R) = 0 := by
  ext p q
  simp

section Evaluation

variable {ev : Ω → R →ₐ[ℂ] B} (hev : ∀ r s, (∀ ω, ev ω r = ev ω s) → r = s)

include hev in
/-- A matrix is determined by its values. -/
theorem matrix_eq_of_values {μ ν : Type*} {X Y : Matrix μ ν R}
    (h : ∀ ω, X.map (ev ω) = Y.map (ev ω)) : X = Y :=
  Matrix.ext fun i j => hev _ _ fun ω => congrFun (congrFun (h ω) i) j

include hev in
/-- A matrix with the values of an intertwiner times an equivariant function is an intertwiner. -/
theorem intertwines_of_scaled (hevσ : ∀ u ω r, ev ω (σ u r) = ev (u⁻¹ • ω) r)
    {T : Ω → Matrix ι ι ℂ} {θ θ' : Γ →* Matrix ι ι ℂ} (hT : ∀ u ω, θ u * T (u⁻¹ • ω) = T ω * θ' u)
    {π : Γ →* Matrix κ κ ℂ} {m : Matrix κ κ R} (hm : Intertwines σ π π m)
    {A : Matrix (ι × κ) (ι × κ) R} (hA : ∀ ω, A.map (ev ω) = scaledMatrix (T ω) (m.map (ev ω))) :
    Intertwines σ (tensorRep θ π) (tensorRep θ' π) A := fun u => matrix_eq_of_values hev fun ω => by
  have h1 : ∀ θ : Γ →* Matrix ι ι ℂ, ((tensorRep θ π u).map (algebraMap ℂ R)).map (ev ω) =
      scaledMatrix (θ u) ((π u).map (algebraMap ℂ B)) := fun θ => by
    ext p q
    simp [Algebra.ofId_apply]
  have h2 : (A.map (σ u)).map (ev ω) = A.map (ev (u⁻¹ • ω)) := by
    ext p q
    exact hevσ _ _ _
  have h3 : (m.map (σ u)).map (ev ω) = m.map (ev (u⁻¹ • ω)) := by
    ext p q
    exact hevσ _ _ _
  have h4 : ((π u).map (algebraMap ℂ R)).map (ev ω) = (π u).map (algebraMap ℂ B) := by
    ext p q
    simp
  have h5 := congrArg (fun M : Matrix κ κ R => M.map (ev ω)) (hm u)
  simp only [Matrix.map_mul, h3, h4] at h5
  rw [Matrix.map_mul, Matrix.map_mul, h1, h1, h2, hA, hA, scaledMatrix_mul, scaledMatrix_mul, hT,
    h5]

include hev in
/-- **Two representations that an invertible function identifies** have equivalent products with an
idempotent, after adding those with its scalar part. -/
theorem idemEquiv_of_transport (hevσ : ∀ u ω r, ev ω (σ u r) = ev (u⁻¹ • ω) r)
    {ρ₀ ρ₁ : Γ →* Matrix ι ι ℂ} {π : Γ →* Matrix κ κ ℂ}
    {e : Matrix κ κ R} (he : IsIdempotentElem e) (heq : Intertwines σ π π e) {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ u r, ε (σ u r) = ε r) {S S' : Ω → Matrix ι ι ℂ}
    (hmul : ∀ i j r, ε r = 0 → ∃ s, ∀ ω, ev ω s = S ω i j • ev ω r)
    (hmul' : ∀ i j r, ε r = 0 → ∃ s, ∀ ω, ev ω s = S' ω i j • ev ω r)
    (hS : ∀ ω, (S' ω * S ω = 1 ∧ S ω * S' ω = 1) ∨ ∀ r, ε r = 0 → ev ω r = 0)
    (hρ : ∀ u ω, ρ₀ u * S (u⁻¹ • ω) = S ω * ρ₁ u) (hρ' : ∀ u ω, ρ₁ u * S' (u⁻¹ • ω) = S' ω * ρ₀ u) :
    IdemEquiv σ (blockRep (tensorRep ρ₁ π) (tensorRep ρ₀ π))
      (fromBlocks (scaledMatrix 1 e) 0 0 (scaledMatrix 1 ((e.map ε).map (algebraMap ℂ R))))
      (blockRep (tensorRep ρ₀ π) (tensorRep ρ₁ π))
      (fromBlocks (scaledMatrix 1 e) 0 0 (scaledMatrix 1 ((e.map ε).map (algebraMap ℂ R)))) := by
  set z := (e.map ε).map (algebraMap ℂ R)
  have hz : IsIdempotentElem z := by
    rw [IsIdempotentElem, ← Matrix.map_mul, ← Matrix.map_mul, he.eq]
  have hzq : Intertwines σ π π z := by
    refine intertwines_map_algebraMap fun u => ?_
    have h := congrArg (fun m : Matrix κ κ R => m.map ε) (heq u)
    have h1 : (e.map (σ u)).map ε = e.map ε := by
      ext i j
      exact hε _ _
    have h2 : ((π u).map (algebraMap ℂ R)).map ε = π u := by
      ext i j
      simp
    simpa only [Matrix.map_mul, h1, h2] using h
  have hzε : z.map ε = e.map ε := by
    ext i j
    simp [z]
  set a := e - e * z * e
  set b := e * z * e * z - e * z - e * z
  set c := z * e
  set d := z - z * e * z
  have he' : ∀ m, e * (e * m) = e * m := fun m => by rw [← Matrix.mul_assoc, he.eq]
  have hz' : ∀ m, z * (z * m) = z * m := fun m => by rw [← Matrix.mul_assoc, hz.eq]
  have h1 : a * a - b * c = e := by
    simp only [a, b, c, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, he.eq, he', hz']
    abel
  have h2 : a * b - b * d = 0 := by
    simp only [a, b, d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hz.eq, he', hz']
    abel
  have h3 : d * c - c * a = 0 := by
    simp only [a, c, d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, he.eq, he', hz']
    abel
  have h4 : d * d - c * b = z := by
    simp only [b, c, d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hz.eq, he', hz']
    abel
  have hei : (e.map ε) * (e.map ε) = e.map ε := by rw [← Matrix.map_mul, he.eq]
  have hsub : ∀ m m' : Matrix κ κ R, (m - m').map ε = m.map ε - m'.map ε := fun m m' => by
    ext i j
    simp
  have haε : a.map ε = 0 := by
    rw [hsub, Matrix.map_mul, Matrix.map_mul, hzε, hei, hei, sub_self]
  have hdε : d.map ε = 0 := by
    rw [hsub, Matrix.map_mul, Matrix.map_mul, hzε, hei, hei, sub_self]
  have ha0 : ∀ i j, ε (a i j) = 0 := fun i j => congrFun (congrFun haε i) j
  have hd0 : ∀ i j, ε (d i j) = 0 := fun i j => congrFun (congrFun hdε i) j
  -- the blocks that vanish at infinity
  have hex : ∀ {T : Ω → Matrix ι ι ℂ}
      (_ : ∀ i j r, ε r = 0 → ∃ s, ∀ ω, ev ω s = T ω i j • ev ω r) {m : Matrix κ κ R}
      (_ : ∀ i j, ε (m i j) = 0), ∃ A : Matrix (ι × κ) (ι × κ) R,
        ∀ ω, A.map (ev ω) = scaledMatrix (T ω) (m.map (ev ω)) := fun {T} hT {m} hm => by
    choose f hf using hT
    refine ⟨Matrix.of fun p q => f p.1 q.1 (m p.2 q.2) (hm _ _), fun ω => ?_⟩
    ext p q
    simp [hf, Algebra.ofId_apply, Algebra.smul_def]
  obtain ⟨A, hA⟩ := hex hmul ha0
  obtain ⟨A', hA'⟩ := hex hmul' ha0
  obtain ⟨D, hD⟩ := hex hmul hd0
  obtain ⟨D', hD'⟩ := hex hmul' hd0
  have hrel : ∀ {T T' : Ω → Matrix ι ι ℂ}
      (_ : ∀ ω, T' ω * T ω = 1 ∧ T ω * T' ω = 1 ∨ ∀ r, ε r = 0 → ev ω r = 0)
      {A A' D D' : Matrix (ι × κ) (ι × κ) R} {b c : Matrix κ κ R}
      (_ : ∀ ω, A.map (ev ω) = scaledMatrix (T ω) (a.map (ev ω)))
      (_ : ∀ ω, A'.map (ev ω) = scaledMatrix (T' ω) (a.map (ev ω)))
      (_ : ∀ ω, D.map (ev ω) = scaledMatrix (T ω) (d.map (ev ω)))
      (_ : ∀ ω, D'.map (ev ω) = scaledMatrix (T' ω) (d.map (ev ω)))
      (_ : a * a - b * c = e) (_ : a * b - b * d = 0) (_ : d * c - c * a = 0)
      (_ : d * d - c * b = z),
      fromBlocks A' (scaledMatrix 1 (-b)) (scaledMatrix 1 (-c)) D *
          fromBlocks A (scaledMatrix 1 b) (scaledMatrix 1 c) D' =
        fromBlocks (scaledMatrix 1 e) 0 0 (scaledMatrix 1 z) := by
    intro T T' hT A A' D D' b c hA hA' hD hD' h1 h2 h3 h4
    have hmul : ∀ {X Y : Matrix (ι × κ) (ι × κ) R} {U W : Ω → Matrix ι ι ℂ} {x y : Matrix κ κ R}
        (_ : ∀ ω, X.map (ev ω) = scaledMatrix (U ω) (x.map (ev ω)))
        (_ : ∀ ω, Y.map (ev ω) = scaledMatrix (W ω) (y.map (ev ω))) (ω : Ω),
        (X * Y).map (ev ω) = scaledMatrix (U ω * W ω) ((x * y).map (ev ω)) :=
      fun {X Y U W x y} hX hY ω => by
        rw [Matrix.map_mul, hX, hY, scaledMatrix_mul, Matrix.map_mul]
    have hone : ∀ (x : Matrix κ κ R) ω, (scaledMatrix (1 : Matrix ι ι ℂ) x).map (ev ω) =
        scaledMatrix 1 (x.map (ev ω)) := fun x ω => scaledMatrix_map _ _ _
    have hadd : ∀ {X Y : Matrix (ι × κ) (ι × κ) R} {U : Ω → Matrix ι ι ℂ} {x y : Matrix κ κ R}
        (_ : ∀ ω, X.map (ev ω) = scaledMatrix (U ω) (x.map (ev ω)))
        (_ : ∀ ω, Y.map (ev ω) = scaledMatrix (U ω) (y.map (ev ω))) (ω : Ω),
        (X + Y).map (ev ω) = scaledMatrix (U ω) ((x + y).map (ev ω)) :=
      fun {X Y U x y} hX hY ω => by
        rw [Matrix.map_add _ (map_add (ev ω)), hX, hY, scaledMatrix_add,
          Matrix.map_add _ (map_add (ev ω))]
    have hunit : ∀ {X : Matrix (ι × κ) (ι × κ) R} {U : Ω → Matrix ι ι ℂ} {x : Matrix κ κ R}
        (_ : ∀ ω, X.map (ev ω) = scaledMatrix (U ω) (x.map (ev ω)))
        (_ : x.map ε = 0) (_ : ∀ ω, U ω = 1 ∨ ∀ r, ε r = 0 → ev ω r = 0) (ω : Ω),
        X.map (ev ω) = scaledMatrix 1 (x.map (ev ω)) := fun {X U x} hX hx hU ω => by
      rw [hX]
      rcases hU ω with h | h
      · rw [h]
      · have h0 : x.map (ev ω) = 0 := Matrix.ext fun i j => h _ (congrFun (congrFun hx i) j)
        rw [h0, scaledMatrix_zero, scaledMatrix_zero]
    rw [fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.2 ⟨matrix_eq_of_values hev fun ω => ?_,
      matrix_eq_of_values hev fun ω => ?_, matrix_eq_of_values hev fun ω => ?_,
      matrix_eq_of_values hev fun ω => ?_⟩
    · rw [hadd (hunit (hmul hA' hA) (by rw [Matrix.map_mul, haε, Matrix.zero_mul])
        fun ω => (hT ω).imp_left And.left)
          (by simpa only [one_mul] using hmul (hone (-b)) (hone c)), hone, ← h1, Matrix.neg_mul,
        ← sub_eq_add_neg]
    · rw [hadd (by simpa only [mul_one] using hmul hA' (hone b))
        (by simpa only [one_mul] using hmul (hone (-b)) hD'), Matrix.neg_mul, ← sub_eq_add_neg, h2,
        Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), scaledMatrix_zero]
    · rw [hadd (by simpa only [one_mul] using hmul (hone (-c)) hA)
        (by simpa only [mul_one] using hmul hD (hone c)), Matrix.neg_mul, neg_add_eq_sub, h3,
        Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), scaledMatrix_zero]
    · rw [hadd (by simpa only [one_mul] using hmul (hone (-c)) (hone b))
        (hunit (hmul hD hD') (by rw [Matrix.map_mul, hdε, Matrix.zero_mul])
          fun ω => (hT ω).imp_left And.right), hone, ← h4, Matrix.neg_mul, neg_add_eq_sub]
  have hsubq : ∀ {m m' : Matrix κ κ R} (_ : Intertwines σ π π m) (_ : Intertwines σ π π m'),
      Intertwines σ π π (m - m') := fun {m m'} hm hm' => by
    rw [sub_eq_add_neg]
    exact hm.add hm'.neg
  have haq : Intertwines σ π π a := hsubq heq ((heq.mul hzq).mul heq)
  have hcq : Intertwines σ π π c := hzq.mul heq
  have hbq : Intertwines σ π π b :=
    hsubq (hsubq (((heq.mul hzq).mul heq).mul hzq) (heq.mul hzq)) (heq.mul hzq)
  have hdq : Intertwines σ π π d := hsubq hzq ((hzq.mul heq).mul hzq)
  have hone : ∀ {θ : Γ →* Matrix ι ι ℂ} {m : Matrix κ κ R} (_ : Intertwines σ π π m),
      Intertwines σ (tensorRep θ π) (tensorRep θ π) (scaledMatrix 1 m) := fun hm =>
    Intertwines.tensor (isCommutingPair_numbers σ) intertwines_one hm
  refine ⟨fromBlocks A (scaledMatrix 1 b) (scaledMatrix 1 c) D',
    fromBlocks A' (scaledMatrix 1 (-b)) (scaledMatrix 1 (-c)) D,
    hrel hS hA hA' hD hD' h1 h2 h3 h4, ?_, ?_, ?_⟩
  · have h := hrel (fun ω => (hS ω).imp_left And.symm) hA' hA hD' hD (b := -b) (c := -c)
      (by rw [neg_mul_neg, h1])
      (by rw [Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg, ← neg_sub, h2, neg_zero])
      (by rw [Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg, ← neg_sub, h3, neg_zero])
      (by rw [neg_mul_neg, h4])
    rwa [neg_neg, neg_neg] at h
  · exact (intertwines_of_scaled hev hevσ hρ haq hA).fromBlocks (hone hbq) (hone hcq)
      (intertwines_of_scaled hev hevσ hρ' hdq hD')
  · exact (intertwines_of_scaled hev hevσ hρ' haq hA').fromBlocks (hone hbq.neg) (hone hcq.neg)
      (intertwines_of_scaled hev hevσ hρ hdq hD)

include hev in
/-- **Two representations that an invertible function identifies** act in the same way on the
classes of rank zero. -/
theorem repAct_eq_of_transport [TopologicalSpace Γ]
    (hevσ : ∀ u ω r, ev ω (σ u r) = ev (u⁻¹ • ω) r)
    {ρ₀ ρ₁ : Γ →* Matrix ι ι ℂ} (hρ₀ : Continuous ρ₀) (hρ₁ : Continuous ρ₁) {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ u r, ε (σ u r) = (1 : Γ →* (ℂ →ₐ[ℂ] ℂ)) u (ε r)) {S S' : Ω → Matrix ι ι ℂ}
    (hmul : ∀ i j r, ε r = 0 → ∃ s, ∀ ω, ev ω s = S ω i j • ev ω r)
    (hmul' : ∀ i j r, ε r = 0 → ∃ s, ∀ ω, ev ω s = S' ω i j • ev ω r)
    (hS : ∀ ω, (S' ω * S ω = 1 ∧ S ω * S' ω = 1) ∨ ∀ r, ε r = 0 → ev ω r = 0)
    (hρ : ∀ u ω, ρ₀ u * S (u⁻¹ • ω) = S ω * ρ₁ u) (hρ' : ∀ u ω, ρ₁ u * S' (u⁻¹ • ω) = S' ω * ρ₀ u)
    {c : equivariantK0 σ} (hc : equivariantK0.map ε hε c = 0) :
    repAct (idemClass _ ρ₁ hρ₁ 1 IsIdempotentElem.one intertwines_one) c =
      repAct (idemClass _ ρ₀ hρ₀ 1 IsIdempotentElem.one intertwines_one) c := by
  obtain ⟨n, m, π, hπ, e, he, heq, θ, hθ, rfl⟩ := exists_eq_idemClass_sub_free c
  have hofId : ∀ u r, Algebra.ofId ℂ R ((1 : Γ →* (ℂ →ₐ[ℂ] ℂ)) u r) = σ u (Algebra.ofId ℂ _ r) :=
    fun u r => ((σ u).commutes r).symm
  have hfree := congrArg (equivariantK0.map (Algebra.ofId ℂ _) hofId)
    (sub_eq_zero.1 ((map_sub (equivariantK0.map ε hε) _ _).symm.trans hc))
  rw [map_idemClass, map_idemClass, map_idemClass, map_idemClass] at hfree
  have hone : ((1 : Matrix (Fin m) (Fin m) R).map ε).map (Algebra.ofId ℂ R) = 1 := by
    rw [Matrix.map_one _ (map_zero ε) (map_one ε), Matrix.map_one _ (map_zero _) (map_one _)]
  have hfree' := hfree.trans (idemClass_of_eq hθ _ IsIdempotentElem.one _ intertwines_one hone)
  rw [← hfree', map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
  simp only [repAct, k0Product_idemClass]
  rw [← idemClass_fromBlocks, ← idemClass_fromBlocks]
  exact idemClass_congr _ _ _ _ _ _
    (idemEquiv_of_transport hev hevσ he heq (fun u r => hε u r) hmul hmul' hS hρ hρ')

end Evaluation

end KTheory
