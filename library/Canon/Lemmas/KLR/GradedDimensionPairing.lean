import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Spanning
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Existence of the graded dimension pairing

The graded dimension pairing `([P], [P']) = gdim (P^ψ ⊗_{R(ν)} P')` on `K₀(R(ν))` exists when
the homogeneous components of `R(ν)` are finite-dimensional and vanish in low degrees, and the
flip `ψ` preserves degrees: the spaces `KLRAlgebra.pairSpace` of isomorphic modules are
isomorphic, and the space of a direct sum is the product of the spaces. For `ν = 0`, where
`R(0) = k`, the pairing exists and `([R(0){a}], [R(0){b}]) = q ^ (a + b)`. For a vertex `i`
with `i · i > 0`, where `R(i) = k[x]` with `x` of degree `i · i`, the pairing exists and
`([R(i)], [R(i)]) = gdim R(i) = 1 / (1 - q ^ (i · i))`. The spaces of `(P, P')` and of
`(P', P)` are isomorphic through `w ↦ ψ(w)ᵀ`, and the space of `(R(ν) 1_i, R(ν) 1_j)` is
`1_i R(ν) 1_j`. For a symmetric form with `i · i > 0` for the vertices `i` of `ν`, as the form
of a graph, the pairing exists on `K₀(R(ν))` for every `ν`
(`KLRAlgebra.K0.exists_isPairing_of_pos`).
-/

universe u v

open scoped DirectSum

open KTheory.GradedK0 IdemModule

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

section PairSpace

variable {ν : Multiset I} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

omit [Fact (IsHomogeneous c Q)] in
/-- A matrix `w` lies in `pairSpace c Q ν d p d' p' N` exactly when `ψ(p)ᵀ w p' = w` and each entry
`w i j` is homogeneous of degree `N - d i - d' j`. -/
theorem mem_pairSpace {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {N : ℤ} {w : Matrix ι ι' (KLRAlgebra Q ν)} :
    w ∈ pairSpace c Q ν d p d' p' N ↔
      IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p' = w ∧
        ∀ i j, w i j ∈ grading c Q ν (N - d i - d' j) :=
  Iff.rfl

omit [Fact (IsHomogeneous c Q)] in
/-- A matrix of the space `P^ψ ⊗ P'` is fixed by `ψ(p)ᵀ` on the left. -/
theorem dual_mul_eq_self {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} (hp : p * p = p)
    {d' : ι' → ℤ} {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {N : ℤ}
    {w : Matrix ι ι' (KLRAlgebra Q ν)} (hw : w ∈ pairSpace c Q ν d p d' p' N) :
    IdemModule.dual (psi Q ν).toAddMonoidHom p * w = w := by
  have h := ((mem_pairSpace c Q).1 hw).1
  have h2 : IdemModule.dual (psi Q ν).toAddMonoidHom p *
      IdemModule.dual (psi Q ν).toAddMonoidHom p = IdemModule.dual (psi Q ν).toAddMonoidHom p := by
    rw [← dual_mul _ (psi_mul Q), hp]
  calc IdemModule.dual (psi Q ν).toAddMonoidHom p * w
      = IdemModule.dual (psi Q ν).toAddMonoidHom p *
          (IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p') := by rw [h]
    _ = IdemModule.dual (psi Q ν).toAddMonoidHom p *
          IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p' := by
        simp only [Matrix.mul_assoc]
    _ = w := by rw [h2, h]

omit [Fact (IsHomogeneous c Q)] in
/-- A matrix of the space `P^ψ ⊗ P'` is fixed by `p'` on the right. -/
theorem mul_eq_self {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)}
    {d' : ι' → ℤ} {p' : Matrix ι' ι' (KLRAlgebra Q ν)} (hp' : p' * p' = p') {N : ℤ}
    {w : Matrix ι ι' (KLRAlgebra Q ν)} (hw : w ∈ pairSpace c Q ν d p d' p' N) :
    w * p' = w := by
  have h := ((mem_pairSpace c Q).1 hw).1
  calc w * p' = IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p' * p' := by rw [h]
    _ = IdemModule.dual (psi Q ν).toAddMonoidHom p * w * (p' * p') := by
        simp only [Matrix.mul_assoc]
    _ = w := by rw [hp', h]

omit [Fact (IsHomogeneous c Q)] in
/-- Multiplication on the left by `ψ(u)ᵀ` maps the space of `(p, p')` to the space of
`(q, p')`, for a homogeneous matrix `u` with `p u = u q`. -/
theorem dual_mul_mem_pairSpace
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {e : κ → ℤ}
    {q : Matrix κ κ (KLRAlgebra Q ν)} {u : Matrix ι κ (KLRAlgebra Q ν)}
    (hu : IsHomog (grading c Q ν) d e u) (hpu : p * u = u * q) {d' : ι' → ℤ}
    {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {N : ℤ} {w : Matrix ι ι' (KLRAlgebra Q ν)}
    (hw : w ∈ pairSpace c Q ν d p d' p' N) :
    IdemModule.dual (psi Q ν).toAddMonoidHom u * w ∈ pairSpace c Q ν e q d' p' N := by
  obtain ⟨h1, h2⟩ := (mem_pairSpace c Q).1 hw
  refine (mem_pairSpace c Q).2 ⟨?_, fun j l => ?_⟩
  · calc IdemModule.dual (psi Q ν).toAddMonoidHom q *
          (IdemModule.dual (psi Q ν).toAddMonoidHom u * w) * p'
        = IdemModule.dual (psi Q ν).toAddMonoidHom q *
            IdemModule.dual (psi Q ν).toAddMonoidHom u * w * p' := by
          simp only [Matrix.mul_assoc]
      _ = IdemModule.dual (psi Q ν).toAddMonoidHom u *
            (IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p') := by
          rw [← dual_mul _ (psi_mul Q), ← hpu, dual_mul _ (psi_mul Q)]
          simp only [Matrix.mul_assoc]
      _ = IdemModule.dual (psi Q ν).toAddMonoidHom u * w := by rw [h1]
  · rw [Matrix.mul_apply]
    refine sum_mem fun i _ => ?_
    have h3 : N - e j - d' l = (d i - e j) + (N - d i - d' l) := by ring
    rw [h3]
    exact SetLike.mul_mem_graded (hψ _ _ (hu i j)) (h2 i l)

omit [Fact (IsHomogeneous c Q)] in
/-- Multiplication on the right by `u'` maps the space of `(p, p')` to the space of
`(p, q')`, for a homogeneous matrix `u'` with `p' u' = u' q'`. -/
theorem mul_mem_pairSpace {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {e' : κ' → ℤ} {q' : Matrix κ' κ' (KLRAlgebra Q ν)}
    {u' : Matrix ι' κ' (KLRAlgebra Q ν)} (hu' : IsHomog (grading c Q ν) d' e' u')
    (hpu : p' * u' = u' * q') {N : ℤ} {w : Matrix ι ι' (KLRAlgebra Q ν)}
    (hw : w ∈ pairSpace c Q ν d p d' p' N) : w * u' ∈ pairSpace c Q ν d p e' q' N := by
  obtain ⟨h1, h2⟩ := (mem_pairSpace c Q).1 hw
  refine (mem_pairSpace c Q).2 ⟨?_, fun i l => ?_⟩
  · calc IdemModule.dual (psi Q ν).toAddMonoidHom p * (w * u') * q'
        = IdemModule.dual (psi Q ν).toAddMonoidHom p * w * (u' * q') := by
          simp only [Matrix.mul_assoc]
      _ = IdemModule.dual (psi Q ν).toAddMonoidHom p * w * p' * u' := by
          rw [← hpu]
          simp only [Matrix.mul_assoc]
      _ = w * u' := by rw [h1]
  · rw [Matrix.mul_apply]
    refine sum_mem fun j _ => ?_
    have h3 : N - d i - e' l = (N - d i - d' j) + (d' j - e' l) := by ring
    rw [h3]
    exact SetLike.mul_mem_graded (h2 i j) (hu' j l)

omit [Fact (IsHomogeneous c Q)] in
/-- The twisted transpose `ψ(w)ᵀ` of a matrix of the space `P^ψ ⊗ P'` lies in the space
`P'^ψ ⊗ P`. -/
theorem dual_mem_pairSpace
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {N : ℤ} {w : Matrix ι ι' (KLRAlgebra Q ν)}
    (hw : w ∈ pairSpace c Q ν d p d' p' N) :
    IdemModule.dual (psi Q ν).toAddMonoidHom w ∈ pairSpace c Q ν d' p' d p N := by
  obtain ⟨h1, h2⟩ := (mem_pairSpace c Q).1 hw
  refine (mem_pairSpace c Q).2 ⟨?_, fun j i => ?_⟩
  · have hdd : IdemModule.dual (psi Q ν).toAddMonoidHom
        (IdemModule.dual (psi Q ν).toAddMonoidHom p) = p := by
      ext a b
      exact psi_psi Q _
    conv_rhs => rw [← h1]
    rw [dual_mul _ (psi_mul Q), dual_mul _ (psi_mul Q), hdd, Matrix.mul_assoc]
  · have h3 : N - d' j - d i = N - d i - d' j := by ring
    rw [h3]
    exact hψ _ _ (h2 i j)

omit [Fact (IsHomogeneous c Q)] in
/-- The spaces `P^ψ ⊗ P'` and `P'^ψ ⊗ P` have the same dimension in each degree, through the
twisted transpose `w ↦ ψ(w)ᵀ`. -/
theorem finrank_pairSpace_symm
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (N : ℤ) :
    Module.finrank k (pairSpace c Q ν d p d' p' N) =
      Module.finrank k (pairSpace c Q ν d' p' d p N) :=
  LinearEquiv.finrank_eq
    { toFun := fun w =>
        ⟨IdemModule.dual (psi Q ν).toAddMonoidHom w.1, dual_mem_pairSpace c Q hψ w.2⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.ext fun _ _ => map_add (psi Q ν) _ _)
      map_smul' := fun r _ => Subtype.ext (Matrix.ext fun _ _ => map_smul (psi Q ν) r _)
      invFun := fun w =>
        ⟨IdemModule.dual (psi Q ν).toAddMonoidHom w.1, dual_mem_pairSpace c Q hψ w.2⟩
      left_inv := fun _ => Subtype.ext (Matrix.ext fun _ _ => psi_psi Q _)
      right_inv := fun _ => Subtype.ext (Matrix.ext fun _ _ => psi_psi Q _) }

omit [Fact (IsHomogeneous c Q)] in
/-- Equivalent matrices in the first variable have isomorphic spaces `P^ψ ⊗ P'`. -/
theorem finrank_pairSpace_congr_left
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} (hp : p * p = p) {e : κ → ℤ}
    {q : Matrix κ κ (KLRAlgebra Q ν)} (hq : q * q = q)
    (h : Equivalent (grading c Q ν) d p e q) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (N : ℤ) :
    Module.finrank k (pairSpace c Q ν d p d' p' N) =
      Module.finrank k (pairSpace c Q ν e q d' p' N) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  have hpu : p * u = u * q := by rw [← huv, ← hvu, Matrix.mul_assoc]
  have hqv : q * v = v * p := by rw [← huv, ← hvu, Matrix.mul_assoc]
  refine LinearEquiv.finrank_eq
    { toFun := fun w => ⟨IdemModule.dual (psi Q ν).toAddMonoidHom u * w.1,
        dual_mul_mem_pairSpace c Q hψ hu hpu w.2⟩
      map_add' := fun w w' => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun a w => Subtype.ext (Matrix.mul_smul _ _ _)
      invFun := fun w => ⟨IdemModule.dual (psi Q ν).toAddMonoidHom v * w.1,
        dual_mul_mem_pairSpace c Q hψ hv hqv w.2⟩
      left_inv := fun w => Subtype.ext ?_
      right_inv := fun w => Subtype.ext ?_ }
  · change IdemModule.dual (psi Q ν).toAddMonoidHom v *
      (IdemModule.dual (psi Q ν).toAddMonoidHom u * w.1) = w.1
    rw [← Matrix.mul_assoc, ← dual_mul _ (psi_mul Q), huv, dual_mul_eq_self c Q hp w.2]
  · change IdemModule.dual (psi Q ν).toAddMonoidHom u *
      (IdemModule.dual (psi Q ν).toAddMonoidHom v * w.1) = w.1
    rw [← Matrix.mul_assoc, ← dual_mul _ (psi_mul Q), hvu, dual_mul_eq_self c Q hq w.2]

omit [Fact (IsHomogeneous c Q)] in
/-- Equivalent matrices in the second variable have isomorphic spaces `P^ψ ⊗ P'`. -/
theorem finrank_pairSpace_congr_right (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν))
    {d' : ι' → ℤ} {p' : Matrix ι' ι' (KLRAlgebra Q ν)} (hp' : p' * p' = p') {e' : κ' → ℤ}
    {q' : Matrix κ' κ' (KLRAlgebra Q ν)} (hq' : q' * q' = q')
    (h : Equivalent (grading c Q ν) d' p' e' q') (N : ℤ) :
    Module.finrank k (pairSpace c Q ν d p d' p' N) =
      Module.finrank k (pairSpace c Q ν d p e' q' N) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  have hpu : p' * u = u * q' := by rw [← huv, ← hvu, Matrix.mul_assoc]
  have hqv : q' * v = v * p' := by rw [← huv, ← hvu, Matrix.mul_assoc]
  refine LinearEquiv.finrank_eq
    { toFun := fun w => ⟨w.1 * u, mul_mem_pairSpace c Q hu hpu w.2⟩
      map_add' := fun w w' => Subtype.ext (Matrix.add_mul _ _ _)
      map_smul' := fun a w => Subtype.ext (Matrix.smul_mul _ _ _)
      invFun := fun w => ⟨w.1 * v, mul_mem_pairSpace c Q hv hqv w.2⟩
      left_inv := fun w => Subtype.ext ?_
      right_inv := fun w => Subtype.ext ?_ }
  · change w.1 * u * v = w.1
    rw [Matrix.mul_assoc, huv, mul_eq_self c Q hp' w.2]
  · change w.1 * v * u = w.1
    rw [Matrix.mul_assoc, hvu, mul_eq_self c Q hq' w.2]

omit [Fact (IsHomogeneous c Q)] in
/-- The spaces `P^ψ ⊗ P'` are finite-dimensional when the homogeneous components of `R(ν)`
are. -/
theorem finite_pairSpace (hfin : ∀ m, Module.Finite k (grading c Q ν m)) (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    (N : ℤ) : Module.Finite k (pairSpace c Q ν d p d' p' N) := by
  have : ∀ m, Module.Finite k (grading c Q ν m) := hfin
  let f : pairSpace c Q ν d p d' p' N →ₗ[k]
      (∀ i : ι, ∀ j : ι', grading c Q ν (N - d i - d' j)) :=
    { toFun := fun w i j => ⟨w.1 i j, w.2.2 i j⟩
      map_add' := fun w w' => rfl
      map_smul' := fun a w => rfl }
  refine Module.Finite.of_injective f fun w w' h => Subtype.ext (Matrix.ext fun i j => ?_)
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

omit [Fact (IsHomogeneous c Q)] in
/-- A matrix with two blocks of rows lies in the space of a block sum in the first variable
exactly when its blocks lie in the spaces of the summands. -/
theorem fromRows_mem_pairSpace_iff {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {e : κ → ℤ}
    {q : Matrix κ κ (KLRAlgebra Q ν)} {d' : ι' → ℤ} {p' : Matrix ι' ι' (KLRAlgebra Q ν)}
    {N : ℤ} {w₁ : Matrix ι ι' (KLRAlgebra Q ν)} {w₂ : Matrix κ ι' (KLRAlgebra Q ν)} :
    Matrix.fromRows w₁ w₂ ∈
        pairSpace c Q ν (Sum.elim d e) (Matrix.fromBlocks p 0 0 q) d' p' N ↔
      w₁ ∈ pairSpace c Q ν d p d' p' N ∧ w₂ ∈ pairSpace c Q ν e q d' p' N := by
  simp only [mem_pairSpace, dual_fromBlocks, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul,
    add_zero, zero_add, Matrix.fromRows_mul, Matrix.fromRows_inj.eq_iff, Sum.forall,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Sum.elim_inl, Sum.elim_inr]
  tauto

omit [Fact (IsHomogeneous c Q)] in
/-- A matrix with two blocks of columns lies in the space of a block sum in the second
variable exactly when its blocks lie in the spaces of the summands. -/
theorem fromCols_mem_pairSpace_iff {d : ι → ℤ} {p : Matrix ι ι (KLRAlgebra Q ν)} {d' : ι' → ℤ}
    {p' : Matrix ι' ι' (KLRAlgebra Q ν)} {e' : κ' → ℤ} {q' : Matrix κ' κ' (KLRAlgebra Q ν)}
    {N : ℤ} {w₁ : Matrix ι ι' (KLRAlgebra Q ν)} {w₂ : Matrix ι κ' (KLRAlgebra Q ν)} :
    Matrix.fromCols w₁ w₂ ∈
        pairSpace c Q ν d p (Sum.elim d' e') (Matrix.fromBlocks p' 0 0 q') N ↔
      w₁ ∈ pairSpace c Q ν d p d' p' N ∧ w₂ ∈ pairSpace c Q ν d p e' q' N := by
  simp only [mem_pairSpace, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, zero_add, Matrix.fromCols_inj.eq_iff, Sum.forall,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun i j => (h3 i).1 j⟩, h2, fun i j => (h3 i).2 j⟩,
    fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, fun i => ⟨h3 i, h4 i⟩⟩⟩

omit [Fact (IsHomogeneous c Q)] in
/-- The space of a block sum in the first variable is the product of the spaces of the
summands. -/
theorem finrank_pairSpace_sum_left (hfin : ∀ m, Module.Finite k (grading c Q ν m)) (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (e : κ → ℤ) (q : Matrix κ κ (KLRAlgebra Q ν))
    (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (N : ℤ) :
    Module.finrank k (pairSpace c Q ν (Sum.elim d e) (Matrix.fromBlocks p 0 0 q) d' p' N) =
      Module.finrank k (pairSpace c Q ν d p d' p' N) +
        Module.finrank k (pairSpace c Q ν e q d' p' N) := by
  have := finite_pairSpace c Q hfin d p d' p' N
  have := finite_pairSpace c Q hfin e q d' p' N
  rw [← Module.finrank_prod]
  refine LinearEquiv.finrank_eq
    { toFun := fun w =>
        (⟨w.1.toRows₁, ((fromRows_mem_pairSpace_iff c Q).1
          (by rw [Matrix.fromRows_toRows]; exact w.2)).1⟩,
         ⟨w.1.toRows₂, ((fromRows_mem_pairSpace_iff c Q).1
          (by rw [Matrix.fromRows_toRows]; exact w.2)).2⟩)
      map_add' := fun w w' => rfl
      map_smul' := fun a w => rfl
      invFun := fun x => ⟨Matrix.fromRows x.1.1 x.2.1,
        (fromRows_mem_pairSpace_iff c Q).2 ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun w => Subtype.ext (Matrix.fromRows_toRows _)
      right_inv := fun x => Prod.ext (Subtype.ext (Matrix.toRows₁_fromRows _ _))
        (Subtype.ext (Matrix.toRows₂_fromRows _ _)) }

omit [Fact (IsHomogeneous c Q)] in
/-- The space of a block sum in the second variable is the product of the spaces of the
summands. -/
theorem finrank_pairSpace_sum_right (hfin : ∀ m, Module.Finite k (grading c Q ν m)) (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    (e' : κ' → ℤ) (q' : Matrix κ' κ' (KLRAlgebra Q ν)) (N : ℤ) :
    Module.finrank k (pairSpace c Q ν d p (Sum.elim d' e') (Matrix.fromBlocks p' 0 0 q') N) =
      Module.finrank k (pairSpace c Q ν d p d' p' N) +
        Module.finrank k (pairSpace c Q ν d p e' q' N) := by
  have := finite_pairSpace c Q hfin d p d' p' N
  have := finite_pairSpace c Q hfin d p e' q' N
  rw [← Module.finrank_prod]
  refine LinearEquiv.finrank_eq
    { toFun := fun w =>
        (⟨w.1.toCols₁, ((fromCols_mem_pairSpace_iff c Q).1
          (by rw [Matrix.fromCols_toCols]; exact w.2)).1⟩,
         ⟨w.1.toCols₂, ((fromCols_mem_pairSpace_iff c Q).1
          (by rw [Matrix.fromCols_toCols]; exact w.2)).2⟩)
      map_add' := fun w w' => rfl
      map_smul' := fun a w => rfl
      invFun := fun x => ⟨Matrix.fromCols x.1.1 x.2.1,
        (fromCols_mem_pairSpace_iff c Q).2 ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun w => Subtype.ext (Matrix.fromCols_toCols _)
      right_inv := fun x => Prod.ext (Subtype.ext (Matrix.toCols₁_fromCols _ _))
        (Subtype.ext (Matrix.toCols₂_fromCols _ _)) }

omit [Fact (IsHomogeneous c Q)] in
/-- The spaces `P^ψ ⊗ P'` vanish in low degrees when the homogeneous components of `R(ν)`
do. -/
theorem pairSpace_eq_bot {m₀ : ℤ} (hbdd : ∀ m < m₀, grading c Q ν m = ⊥) (d : ι → ℤ)
    (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ) (p' : Matrix ι' ι' (KLRAlgebra Q ν))
    {N : ℤ} (hN : N < m₀ - ∑ i, |d i| - ∑ j, |d' j|) : pairSpace c Q ν d p d' p' N = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw => Matrix.ext fun i j => ?_
  have h1 := hw.2 i j
  have h2 : N - d i - d' j < m₀ := by
    have h3 := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ i)
    have h4 := Finset.single_le_sum (fun j _ => abs_nonneg (d' j)) (Finset.mem_univ j)
    have h5 := neg_abs_le (d i)
    have h6 := neg_abs_le (d' j)
    linarith
  rw [hbdd _ h2] at h1
  exact (Submodule.mem_bot k).1 h1

omit [Fact (IsHomogeneous c Q)] in
/-- The dimensions of the spaces `P^ψ ⊗ P'` vanish in low degrees when the homogeneous
components of `R(ν)` do. -/
theorem bddBelow_support_finrank_pairSpace {m₀ : ℤ} (hbdd : ∀ m < m₀, grading c Q ν m = ⊥)
    (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) :
    BddBelow (Function.support fun N : ℤ =>
      (Module.finrank k (pairSpace c Q ν d p d' p' N) : ℤ)) := by
  refine ⟨m₀ - ∑ i, |d i| - ∑ j, |d' j|, fun N hN => ?_⟩
  by_contra h
  rw [not_le] at h
  apply hN
  change (Module.finrank k (pairSpace c Q ν d p d' p' N) : ℤ) = 0
  rw [pairSpace_eq_bot c Q hbdd d p d' p' h, finrank_bot, Nat.cast_zero]

end PairSpace

/-- The graded dimension pairing on `K₀(R(ν))` exists when the flip `ψ` preserves degrees
and the homogeneous components of `R(ν)` are finite-dimensional and vanish in low degrees. -/
theorem K0.exists_isPairing (ν : Multiset I)
    (hψ : ∀ (m : ℤ) (a : KLRAlgebra Q ν), a ∈ grading c Q ν m → psi Q ν a ∈ grading c Q ν m)
    (hfin : ∀ m, Module.Finite k (grading c Q ν m)) {m₀ : ℤ}
    (hbdd : ∀ m < m₀, grading c Q ν m = ⊥) : ∃ B, K0.IsPairing c Q ν B := by
  refine ⟨liftIdem₂ (𝒜 := grading c Q ν) (ℬ := grading c Q ν)
    (fun ι ι' _ _ P P' => (HahnSeries.ofSuppBddBelow _
      (bddBelow_support_finrank_pairSpace c Q hbdd P.shift P.matrix P'.shift P'.matrix) :
        LaurentSeries ℤ)) ?_ ?_ ?_ ?_, ?_⟩
  · intro ι κ ι' _ _ _ P P₂ P' h
    refine HahnSeries.ext ?_
    funext N
    exact congrArg Nat.cast
      (finrank_pairSpace_congr_left c Q hψ P.idem P₂.idem h P'.shift P'.matrix N)
  · intro ι ι' κ' _ _ _ P P' P₂ h
    refine HahnSeries.ext ?_
    funext N
    exact congrArg Nat.cast
      (finrank_pairSpace_congr_right c Q P.shift P.matrix P'.idem P₂.idem h N)
  · intro ι κ ι' _ _ _ P P₂ P'
    refine HahnSeries.ext ?_
    funext N
    exact (congrArg Nat.cast (finrank_pairSpace_sum_left c Q hfin P.shift P.matrix P₂.shift
      P₂.matrix P'.shift P'.matrix N)).trans (Nat.cast_add _ _)
  · intro ι ι' κ' _ _ _ P P' P₂
    refine HahnSeries.ext ?_
    funext N
    exact (congrArg Nat.cast (finrank_pairSpace_sum_right c Q hfin P.shift P.matrix P'.shift
      P'.matrix P₂.shift P₂.matrix N)).trans (Nat.cast_add _ _)
  · intro ι ι' _ _ d p hp hd d' p' hp' hd' N
    exact ⟨finite_pairSpace c Q hfin d p d' p' N,
      congrArg (fun s : LaurentSeries ℤ => s.coeff N)
        (liftIdem₂_ofIdem (𝒜 := grading c Q ν) (ℬ := grading c Q ν) _ _ _ _ _
          ⟨d, p, hp, hd⟩ ⟨d', p', hp', hd'⟩)⟩

section Shift

variable {ν : Multiset I} {ι ι' : Type} [Fintype ι] [Fintype ι']

omit [Fact (IsHomogeneous c Q)] in
/-- Raising the shifts of `P` by `a` moves the components of `P^ψ ⊗ P'` up by `a`. -/
theorem pairSpace_add_left (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (a N : ℤ) :
    pairSpace c Q ν (fun i => d i + a) p d' p' N = pairSpace c Q ν d p d' p' (N - a) := by
  ext u
  rw [mem_pairSpace, mem_pairSpace]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  rw [show N - (d i + a) - d' j = N - a - d i - d' j by ring]

omit [Fact (IsHomogeneous c Q)] in
/-- Raising the shifts of `P'` by `a` moves the components of `P^ψ ⊗ P'` up by `a`. -/
theorem pairSpace_add_right (d : ι → ℤ) (p : Matrix ι ι (KLRAlgebra Q ν)) (d' : ι' → ℤ)
    (p' : Matrix ι' ι' (KLRAlgebra Q ν)) (a N : ℤ) :
    pairSpace c Q ν d p (fun j => d' j + a) p' N = pairSpace c Q ν d p d' p' (N - a) := by
  ext u
  rw [mem_pairSpace, mem_pairSpace]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  rw [show N - d i - (d' j + a) = N - a - d i - d' j by ring]

open KTheory.GradedK0 IdemModule in
/-- A graded dimension pairing on `K₀(R(ν))` is linear over `ℤ[q, q⁻¹]` in the first variable:
`(q ^ a x, y) = q ^ a (x, y)`. -/
theorem K0.IsPairing.map_T_smul_left {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ}
    (hB : K0.IsPairing c Q ν B) (a : ℤ) (x y : K₀ c Q ν) :
    B ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) y =
      HahnSeries.single a (1 : ℤ) * B x y := by
  have key : B.comp (DistribSMul.toAddMonoidHom (K₀ c Q ν)
      (LaurentPolynomial.T a : LaurentPolynomial ℤ)) =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single a (1 : ℤ)))).comp B := by
    refine hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
    change B ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofMatrix d p hp hd)
        (ofMatrix d' p' hp' hd') =
      HahnSeries.single a (1 : ℤ) * B (ofMatrix d p hp hd) (ofMatrix d' p' hp' hd')
    have e : (LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofMatrix d p hp hd =
        ofMatrix (fun i => d i + a) p hp (IsHomog.add_right hd a) :=
      T_smul_ofIdem a ⟨d, p, hp, hd⟩
    rw [e]
    refine HahnSeries.ext ?_
    funext N
    rw [(hB _ _ _ p hp (IsHomog.add_right hd a) d' p' hp' hd' N).2, pairSpace_add_left,
      HahnSeries.coeff_single_mul, one_mul, (hB _ _ d p hp hd d' p' hp' hd' (N - a)).2]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

open KTheory.GradedK0 IdemModule in
/-- A graded dimension pairing on `K₀(R(ν))` is linear over `ℤ[q, q⁻¹]` in the second variable:
`(x, q ^ a y) = q ^ a (x, y)`. -/
theorem K0.IsPairing.map_T_smul_right {B : K₀ c Q ν →+ K₀ c Q ν →+ LaurentSeries ℤ}
    (hB : K0.IsPairing c Q ν B) (a : ℤ) (x y : K₀ c Q ν) :
    B x ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • y) =
      HahnSeries.single a (1 : ℤ) * B x y := by
  have key : (AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom (K₀ c Q ν)
      (LaurentPolynomial.T a : LaurentPolynomial ℤ))).comp B =
      (AddMonoidHom.compHom (AddMonoidHom.mulLeft (HahnSeries.single a (1 : ℤ)))).comp B := by
    refine hom_ext_ofMatrix fun n d p hp hd => hom_ext_ofMatrix fun n' d' p' hp' hd' => ?_
    change B (ofMatrix d p hp hd)
        ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofMatrix d' p' hp' hd') =
      HahnSeries.single a (1 : ℤ) * B (ofMatrix d p hp hd) (ofMatrix d' p' hp' hd')
    have e : (LaurentPolynomial.T a : LaurentPolynomial ℤ) • ofMatrix d' p' hp' hd' =
        ofMatrix (fun i => d' i + a) p' hp' (IsHomog.add_right hd' a) :=
      T_smul_ofIdem a ⟨d', p', hp', hd'⟩
    rw [e]
    refine HahnSeries.ext ?_
    funext N
    rw [(hB _ _ d p hp hd _ p' hp' (IsHomog.add_right hd' a) N).2, pairSpace_add_right,
      HahnSeries.coeff_single_mul, one_mul, (hB _ _ d p hp hd d' p' hp' hd' (N - a)).2]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

end Shift

section Zero

/-- In `R(0) = k` the flip `ψ` preserves degrees. -/
theorem psi_mem_grading_zero (m : ℤ) (a : KLRAlgebra Q (0 : Multiset I))
    (ha : a ∈ grading c Q 0 m) : psi Q 0 a ∈ grading c Q 0 m := by
  by_cases hm : m = 0
  · subst hm
    rw [grading_zero_zero]
    exact Submodule.mem_top
  · rw [eq_zero_of_mem_grading_zero c Q hm ha, map_zero]
    exact zero_mem _

/-- The graded dimension pairing on `K₀(R(0))` exists. -/
theorem K0.exists_isPairing_zero : ∃ B, K0.IsPairing c Q (0 : Multiset I) B := by
  have := finite_zero Q (I := I)
  exact K0.exists_isPairing c Q 0 (psi_mem_grading_zero c Q) (fun m => inferInstance) (m₀ := 0)
    (fun m hm => grading_zero_of_ne c Q hm.ne)

/-- The component of degree `N` of `P^ψ ⊗ P'` for `P = R(0){a}` and `P' = R(0){b}` is `k` for
`N = a + b`, and `0` otherwise. -/
theorem finrank_pairSpace_zero (a b N : ℤ) :
    Module.finrank k (pairSpace c Q (0 : Multiset I) (fun _ : Unit => a)
      (Matrix.of fun _ _ => 1) (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N) =
      if N = a + b then 1 else 0 := by
  by_cases h : N = a + b
  · have h1 : pairSpace c Q (0 : Multiset I) (fun _ : Unit => a) (Matrix.of fun _ _ => 1)
        (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N = ⊤ := by
      refine eq_top_iff.2 fun w _ => ⟨?_, fun i j => ?_⟩
      · ext i j
        simp [Matrix.mul_apply, psi_one]
      · have h2 : N - a - b = 0 := by rw [h]; ring
        rw [h2, grading_zero_zero]
        exact Submodule.mem_top
    have := finite_zero Q (I := I)
    rw [if_pos h, h1, finrank_top, Module.finrank_matrix, finrank_zero]
    simp
  · have h1 : pairSpace c Q (0 : Multiset I) (fun _ : Unit => a) (Matrix.of fun _ _ => 1)
        (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw => Matrix.ext fun i j => ?_
      exact eq_zero_of_mem_grading_zero c Q (fun h2 => h (by linarith)) (hw.2 i j)
    rw [if_neg h, h1, finrank_bot]

end Zero

section Free

variable {ν : Multiset I}

omit [Fact (IsHomogeneous c Q)] in
/-- The component of degree `N` of `P^ψ ⊗ P'` for `P = R(ν){a}` and `P' = R(ν){b}` is the
component of degree `N - a - b` of `R(ν)`. -/
theorem nonempty_pairSpace_free_equiv (a b N : ℤ) :
    Nonempty (pairSpace c Q ν (fun _ : Unit => a) (Matrix.of fun _ _ => 1)
      (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N ≃ₗ[k] grading c Q ν (N - a - b)) := by
  refine ⟨{ toFun := fun w => ⟨w.1 () (), w.2.2 () ()⟩
            map_add' := fun w w' => rfl
            map_smul' := fun r w => rfl
            invFun := fun y => ⟨Matrix.of fun _ _ => y.1, ?_, fun _ _ => y.2⟩
            left_inv := fun w => Subtype.ext (Matrix.ext fun _ _ => rfl)
            right_inv := fun y => rfl }⟩
  ext i j
  simp [Matrix.mul_apply, psi_one]

omit [Fact (IsHomogeneous c Q)] in
/-- The components of `P^ψ ⊗ P'` for `P = R(ν){a}` and `P' = R(ν){b}` have the dimensions of
the components of `R(ν)`. -/
theorem finrank_pairSpace_free (a b N : ℤ) :
    Module.finrank k (pairSpace c Q ν (fun _ : Unit => a) (Matrix.of fun _ _ => 1)
      (fun _ : Unit => b) (Matrix.of fun _ _ => 1) N) =
      Module.finrank k (grading c Q ν (N - a - b)) :=
  (nonempty_pairSpace_free_equiv c Q a b N).some.finrank_eq

omit [Fact (IsHomogeneous c Q)] in
/-- The component of degree `N` of `P^ψ ⊗ P'` for `P = R(ν) 1_i` and `P' = R(ν) 1_j` is the
component of degree `N` of `1_i R(ν) 1_j`, the image of the component of `R(ν)` under
`a ↦ 1_i a 1_j`. -/
theorem finrank_pairSpace_idem (i j : Seq ν) (N : ℤ) :
    Module.finrank k (pairSpace c Q ν (fun _ : Unit => 0) (Matrix.of fun _ _ => idem Q i)
      (fun _ : Unit => 0) (Matrix.of fun _ _ => idem Q j) N) =
      Module.finrank k ((grading c Q ν N).map
        ((LinearMap.mulLeft k (idem Q i)).comp (LinearMap.mulRight k (idem Q j)))) := by
  refine LinearEquiv.finrank_eq
    { toFun := fun w => ⟨w.1 () (), ?_⟩
      map_add' := fun w w' => rfl
      map_smul' := fun r w => rfl
      invFun := fun y => ⟨Matrix.of fun _ _ => y.1, ?_⟩
      left_inv := fun w => Subtype.ext (Matrix.ext fun _ _ => rfl)
      right_inv := fun y => rfl }
  · obtain ⟨h1, h2⟩ := (mem_pairSpace c Q).1 w.2
    have h3 := congrFun (congrFun h1 ()) ()
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, dual_apply,
      Matrix.of_apply, LinearMap.toAddMonoidHom_coe, psi_idem] at h3
    have h4 := h2 () ()
    rw [sub_zero, sub_zero] at h4
    refine Submodule.mem_map.2 ⟨w.1 () (), h4, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    exact h3
  · obtain ⟨b, hb, hy⟩ := Submodule.mem_map.1 y.2
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at hy
    refine (mem_pairSpace c Q).2 ⟨?_, fun _ _ => ?_⟩
    · ext
      simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, dual_apply,
        Matrix.of_apply, LinearMap.toAddMonoidHom_coe, psi_idem]
      rw [← hy, ← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc (idem Q i * b),
        idem_mul_idem, mul_assoc]
    · have h5 := SetLike.mul_mem_graded (idem_mem_grading c Q ν i)
        (SetLike.mul_mem_graded hb (idem_mem_grading c Q ν j))
      rw [hy, zero_add, add_zero] at h5
      rw [sub_zero, sub_zero]
      exact h5

end Free

section Vertex

variable (i : I)

/-- The dot of `R(i)`, which generates it as a polynomial ring. -/
noncomputable def vertexDot : KLRAlgebra Q ({i} : Multiset I) :=
  dotSum Q (⟨0, by simp⟩ : Fin (Multiset.card ({i} : Multiset I)))

omit [Fact (IsHomogeneous c Q)] in
/-- The dot of `R(i)` is homogeneous of degree `c i i`. -/
theorem vertexDot_mem_grading : vertexDot Q i ∈ grading c Q {i} (c i i) :=
  dotSum_mem_grading_of_forall_eq Q c (fun _ hx => Multiset.mem_singleton.1 hx) _

/-- `R(i) = k[x]`: evaluation of polynomials at the dot is bijective. -/
theorem aeval_vertexDot_bijective :
    Function.Bijective
      (Polynomial.aeval (vertexDot Q i) : Polynomial k → KLRAlgebra Q ({i} : Multiset I)) := by
  obtain ⟨s⟩ := Seq.nonempty ({i} : Multiset I)
  have := Seq.subsingleton_of_forall_eq (forall_eq_singleton i)
  have h : vertexDot Q i = dot Q ⟨0, by simp⟩ s := Fintype.sum_subsingleton _ s
  rw [h]
  exact aeval_dot_bijective Q i _ s

/-- A polynomial in the dot of `R(i)` that is homogeneous of degree `m` has no monomial of
another degree. -/
theorem coeff_eq_zero_of_aeval_vertexDot_mem_grading (he : c i i ≠ 0) {p : Polynomial k} {m : ℤ}
    (hp : Polynomial.aeval (vertexDot Q i) p ∈ grading c Q {i} m) {n : ℕ}
    (hn : (n : ℤ) * c i i ≠ m) : p.coeff n = 0 := by
  have hx : ∀ j : ℕ, vertexDot Q i ^ j ∈ grading c Q {i} ((j : ℤ) * c i i) := fun j => by
    have h := SetLike.pow_mem_graded j (vertexDot_mem_grading c Q i)
    rwa [nsmul_eq_mul] at h
  have h1 : GradedAlgebra.proj (grading c Q {i}) ((n : ℤ) * c i i)
      (Polynomial.aeval (vertexDot Q i) p) = 0 := by
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ hp (Ne.symm hn)]
  have h2 : ∀ j ∈ Finset.range (p.natDegree + 1),
      GradedAlgebra.proj (grading c Q {i}) ((n : ℤ) * c i i) (p.coeff j • vertexDot Q i ^ j) =
        if j = n then p.coeff n • vertexDot Q i ^ n else 0 := by
    intro j _
    rw [map_smul, GradedAlgebra.proj_apply]
    by_cases hj : j = n
    · subst hj
      rw [if_pos rfl, DirectSum.decompose_of_mem_same _ (hx j)]
    · have h3 : (j : ℤ) * c i i ≠ (n : ℤ) * c i i := fun h =>
        hj (Nat.cast_injective (mul_right_cancel₀ he h))
      rw [if_neg hj, DirectSum.decompose_of_mem_ne _ (hx j) h3, smul_zero]
  rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_congr rfl h2, Finset.sum_ite_eq'] at h1
  by_cases hn2 : n ∈ Finset.range (p.natDegree + 1)
  · rw [if_pos hn2] at h1
    have h4 : Polynomial.aeval (vertexDot Q i) (Polynomial.monomial n (p.coeff n)) = 0 := by
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
      exact h1
    exact (Polynomial.monomial_eq_zero_iff _ _).1
      ((aeval_vertexDot_bijective Q i).1 (h4.trans (map_zero _).symm))
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn2)

/-- The component of `R(i)` of a degree that is not a multiple of `i · i` vanishes. -/
theorem grading_singleton_eq_bot (he : c i i ≠ 0) {m : ℤ}
    (hm : ¬∃ n : ℕ, (n : ℤ) * c i i = m) : grading c Q ({i} : Multiset I) m = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  obtain ⟨p, rfl⟩ := (aeval_vertexDot_bijective Q i).2 a
  have hp : p = 0 := Polynomial.ext fun n =>
    coeff_eq_zero_of_aeval_vertexDot_mem_grading c Q i he ha fun h => hm ⟨n, h⟩
  rw [hp, map_zero]

/-- The component of `R(i)` of degree `n (i · i)` is spanned by the `n`-th power of the dot. -/
theorem finrank_grading_singleton_mul (he : c i i ≠ 0) (n : ℕ) :
    Module.finrank k (grading c Q ({i} : Multiset I) ((n : ℤ) * c i i)) = 1 := by
  have hx : vertexDot Q i ^ n ∈ grading c Q {i} ((n : ℤ) * c i i) := by
    have h := SetLike.pow_mem_graded n (vertexDot_mem_grading c Q i)
    rwa [nsmul_eq_mul] at h
  have hne : (⟨vertexDot Q i ^ n, hx⟩ : grading c Q ({i} : Multiset I) ((n : ℤ) * c i i)) ≠ 0 := by
    intro h
    have h2 : Polynomial.aeval (vertexDot Q i) (Polynomial.X ^ n : Polynomial k) = 0 := by
      rw [map_pow, Polynomial.aeval_X]
      exact congrArg Subtype.val h
    exact pow_ne_zero n Polynomial.X_ne_zero
      ((aeval_vertexDot_bijective Q i).1 (h2.trans (map_zero _).symm))
  refine (finrank_eq_one_iff_of_nonzero' _ hne).2 fun w => ?_
  obtain ⟨p, hp⟩ := (aeval_vertexDot_bijective Q i).2 w.1
  refine ⟨p.coeff n, Subtype.ext ?_⟩
  have hp2 : p = Polynomial.monomial n (p.coeff n) := by
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_monomial]
    by_cases hj : n = j
    · rw [if_pos hj, hj]
    · rw [if_neg hj]
      refine coeff_eq_zero_of_aeval_vertexDot_mem_grading c Q i he (m := (n : ℤ) * c i i) ?_
        fun h => hj (Nat.cast_injective (mul_right_cancel₀ he h)).symm
      rw [hp]
      exact w.2
  rw [← hp, hp2, Polynomial.aeval_monomial, ← Algebra.smul_def]
  simp

/-- `gdim R(i) = 1 / (1 - q ^ (i · i))` for `i · i > 0`: the component of `R(i) = k[x]` of degree
`m` is a line when `m ≥ 0` is a multiple of `i · i`, and zero otherwise. -/
theorem finrank_grading_singleton (he : 0 < c i i) (m : ℤ) :
    Module.finrank k (grading c Q ({i} : Multiset I) m) =
      if c i i ∣ m ∧ 0 ≤ m then 1 else 0 := by
  by_cases hm : c i i ∣ m ∧ 0 ≤ m
  · obtain ⟨⟨d, rfl⟩, h0⟩ := hm
    have hd : 0 ≤ d := nonneg_of_mul_nonneg_right h0 he
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [if_pos ⟨dvd_mul_right _ _, h0⟩, mul_comm, finrank_grading_singleton_mul c Q i he.ne']
  · have h2 : ¬∃ n : ℕ, (n : ℤ) * c i i = m := fun ⟨n, hn⟩ =>
      hm ⟨⟨n, by rw [← hn, mul_comm]⟩, hn ▸ mul_nonneg (Nat.cast_nonneg n) he.le⟩
    rw [if_neg hm, grading_singleton_eq_bot c Q i he.ne' h2, finrank_bot]

omit [Fact (IsHomogeneous c Q)] in
/-- For `i · i = 0` the component of degree `0` of `R(i) = k[x]` is all of `R(i)`, which is
not finite-dimensional. -/
theorem not_finite_grading_singleton (he : c i i = 0) :
    ¬ Module.Finite k (grading c Q ({i} : Multiset I) 0) := by
  intro hfin
  have hmem : ∀ p : Polynomial k,
      Polynomial.aeval (vertexDot Q i) p ∈ grading c Q ({i} : Multiset I) 0 := fun p => by
    rw [Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    have h := SetLike.pow_mem_graded n (vertexDot_mem_grading c Q i)
    rwa [he, smul_zero] at h
  let f : Polynomial k →ₗ[k] grading c Q ({i} : Multiset I) 0 :=
    (Polynomial.aeval (vertexDot Q i)).toLinearMap.codRestrict _ hmem
  have hf : Function.Injective f := fun p p' h =>
    (aeval_vertexDot_bijective Q i).1 (congrArg Subtype.val h)
  exact Polynomial.not_finite (Module.Finite.of_injective f hf)

/-- `gdim R(ν) = 1 / (1 - q ^ (i · i))` for `ν = i` with `i · i > 0`. -/
theorem finrank_grading_of_eq_singleton {ν : Multiset I} (hν : ν = {i}) (he : 0 < c i i)
    (m : ℤ) : Module.finrank k (grading c Q ν m) = if c i i ∣ m ∧ 0 ≤ m then 1 else 0 := by
  subst hν
  exact finrank_grading_singleton c Q i he m

end Vertex

/-- The graded dimension pairing on `K₀(R(ν))` exists for every `ν` when the form is symmetric
and `i · i > 0` for the vertices `i` of `ν`: the ring `R(ν)` is spanned by the products of
finitely many products of crossings with the monomials in the dots, so that its homogeneous
components are finite-dimensional and vanish in low degrees. -/
theorem K0.exists_isPairing_of_pos (ν : Multiset I) (hc : ∀ i j, c i j = c j i)
    (hpos : ∀ i ∈ ν, 0 < c i i) : ∃ B, K0.IsPairing c Q ν B := by
  obtain ⟨m₀, hbdd, hfin⟩ := exists_grading_eq_bot_and_finite Q c hpos
  exact K0.exists_isPairing c Q ν (fun _ _ ha => psi_mem_grading Q c hc ha) hfin hbdd

end KLRAlgebra
