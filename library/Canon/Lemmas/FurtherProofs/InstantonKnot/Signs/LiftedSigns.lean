/-
Relative signs of operators with lifted unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FredholmBorders

/-!
# Relative signs of lifted operators

Two operators on a path become invertible with further unknowns and equations. Operators between
other spaces get unknowns and equations that correspond to them. If these are invertible as soon as
the given ones are, with bounds, then the relative signs agree.

The proof gives a filter on the paths of operators between all spaces: a property holds in the end
if it holds for those which are invertible for finitely many unknowns and equations, with bounds.

## Main result

* `FurtherProofs.InstantonKnot.exists_forall_sign_eq`
-/

open Filter Set

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {m n p q : ℕ}

section Shear

variable {S N : E →L[ℝ] F}

/-- The inverse of an operator that is changed by a triangular term. -/
private theorem comp_eq_id (hS : S.IsInvertible) (hN : N ∘L S.inverse ∘L N = 0) (s : ℝ) :
    (S + s • N) ∘L (S.inverse - s • S.inverse ∘L N ∘L S.inverse) = .id ℝ F ∧
      (S.inverse - s • S.inverse ∘L N ∘L S.inverse) ∘L (S + s • N) = .id ℝ E := by
  have h0 (x : E) : N (S.inverse (N x)) = 0 := DFunLike.congr_fun hN x
  constructor
  · ext y
    simp [hS.self_apply_inverse, h0]
  · ext x
    simp [hS.inverse_apply_self, h0]

private theorem isInvertible_add_smul (hS : S.IsInvertible) (hN : N ∘L S.inverse ∘L N = 0) (s : ℝ) :
    (S + s • N).IsInvertible :=
  .of_inverse (comp_eq_id hS hN s).1 (comp_eq_id hS hN s).2

/-- Lower bounds along the straight line to a triangular term. -/
private theorem exists_le_norm (hS : S.IsInvertible) (hN : N ∘L S.inverse ∘L N = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, c * ‖x‖ ≤ ‖(S + s • N) x‖ := by
  refine ⟨(‖S.inverse‖ + ‖S.inverse ∘L N ∘L S.inverse‖ + 1)⁻¹, by positivity, fun s hs x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h1 : x = (S.inverse - s • S.inverse ∘L N ∘L S.inverse) ((S + s • N) x) :=
    (DFunLike.congr_fun (comp_eq_id hS hN s).2 x).symm
  have h2 : ‖S.inverse - s • S.inverse ∘L N ∘L S.inverse‖ ≤
      ‖S.inverse‖ + ‖S.inverse ∘L N ∘L S.inverse‖ + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [hs.2, norm_nonneg (S.inverse ∘L N ∘L S.inverse)]
  exact (congrArg norm h1).trans_le (ContinuousLinearMap.le_of_opNorm_le _ h2 _)

private theorem relSign_add (hS : S.IsInvertible) (hN : N ∘L S.inverse ∘L N = 0)
    (h : N ∈ approximable E F) : relSign S (S + N) = 1 := by
  have h1 := relSign_eq_one_of_path (T := fun s : ℝ => S + s • N) (by fun_prop)
    (fun s _ => isInvertible_add_smul hS hN s) fun s _ => by
      rw [zero_smul, add_zero, add_sub_cancel_left]
      exact Submodule.smul_mem _ s h
  simpa using h1

end Shear

section Further

variable (T : E →L[ℝ] F) (ψ : Fin m → F) (w : Fin n → E →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
  {r : ℕ} (φ : Fin r → F)

/-- The matrix with `r` further unknowns, which are given by further equations. -/
private def wide (M : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) : Matrix (Fin (n + r)) (Fin (m + r)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 1)

private theorem wide_mulVec (v : Fin (m + r) → ℝ) : (wide M r).mulVec v =
    Fin.append (M.mulVec fun i => v (Fin.castAdd r i)) fun i => v (Fin.natAdd m i) := by
  rw [wide, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have h1 : v ∘ finSumFinEquiv.symm.symm =
      Sum.elim (fun i => v (Fin.castAdd r i)) fun i => v (Fin.natAdd m i) := by
    ext i
    rcases i with i | i <;> simp
  rw [h1, Matrix.fromBlocks_mulVec]
  ext i
  refine i.addCases (fun i => ?_) fun i => ?_ <;> simp

/-- The terms of the further unknowns. -/
private def furtherTerm (n : ℕ) (m : ℕ) (φ : Fin r → F) :
    E × (Fin (m + r) → ℝ) →L[ℝ] F × (Fin (n + r) → ℝ) :=
  (.inl ℝ F (Fin (n + r) → ℝ) ∘L ∑ j, (ContinuousLinearMap.proj (Fin.natAdd m j) :
    (Fin (m + r) → ℝ) →L[ℝ] ℝ).smulRight (φ j)) ∘L .snd ℝ E (Fin (m + r) → ℝ)

private theorem furtherTerm_apply (x : E × (Fin (m + r) → ℝ)) :
    furtherTerm n m φ x = (∑ j, x.2 (Fin.natAdd m j) • φ j, 0) :=
  Prod.ext (by simp [furtherTerm, Prod.fst_sum]) (by simp [furtherTerm, Prod.snd_sum])

private theorem borderedBy_append :
    borderedBy T (Fin.append ψ φ) (Fin.append w fun _ => 0) (wide M r) =
      level (borderedBy T ψ w M) r + furtherTerm n m φ := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [add_apply, furtherTerm_apply, level_apply, borderedBy_apply, borderedBy_apply, wide_mulVec]
  refine Prod.ext ?_ ?_
  · simp [Fin.sum_univ_add, add_assoc]
  · ext i
    refine i.addCases (fun i => ?_) fun i => ?_ <;> simp

variable {T ψ w M}

private theorem isInvertible_append (h : (borderedBy T ψ w M).IsInvertible) :
    (borderedBy T (Fin.append ψ φ) (Fin.append w fun _ => 0) (wide M r)).IsInvertible ∧
      sign (borderedBy T ψ w M)
        (borderedBy T (Fin.append ψ φ) (Fin.append w fun _ => 0) (wide M r)) = 1 := by
  rw [borderedBy_append]
  set S := borderedBy T ψ w M
  let N : E × (Fin (m + r) → ℝ) →L[ℝ] F × (Fin (n + r) → ℝ) := furtherTerm n m φ
  have h1 := isInvertible_level h r
  have h2 : N ∈ approximable _ _ :=
    mem_approximable_comp (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) _
  have h3 : N ∘L (level S r).inverse ∘L N = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h4 := h1.self_apply_inverse (N x)
    change N ((level S r).inverse (N x)) = 0
    generalize (level S r).inverse (N x) = y at h4 ⊢
    rw [level_apply, furtherTerm_apply] at h4
    have h5 (j : Fin r) : y.2 (Fin.natAdd m j) = 0 := by
      simpa using congrFun (congrArg Prod.snd h4) (Fin.natAdd n j)
    exact (furtherTerm_apply φ y).trans (by simp [h5])
  have h4 := isInvertible_add_smul h1 h3 1
  rw [one_smul] at h4
  refine ⟨h4, ?_⟩
  rw [sign, ← padded_level S r, ← sign, sign_eq_relSign h1 h4 (by simpa using h2)]
  exact relSign_add h1 h3 h2

end Further

section Rows

variable {T : E →L[ℝ] F} {ψ : Fin m → F} {w w' : Fin n → E →L[ℝ] ℝ}
  {M M' : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin n) ℝ}

/-- A linear change of the equations. -/
private theorem prodMap_comp_bordered : (ContinuousLinearMap.id ℝ F).prodMap
    G.mulVecLin.toContinuousLinearMap ∘L borderedBy T ψ w M =
      borderedBy T ψ (fun b => ∑ j, G b j • w j) (G * M) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, borderedBy_apply, borderedBy_apply]
  refine Prod.ext rfl ?_
  change G.mulVec ((fun j => w j x.1) + M.mulVec x.2) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  refine congrArg (· + _) (funext fun b => ?_)
  simp [Matrix.mulVec, dotProduct]

/-- The straight line between two systems of equations. -/
private theorem bordered_line (s : ℝ) :
    borderedBy T ψ (fun b => (1 - s) • w b + s • w' b) ((1 - s) • M + s • M') =
      borderedBy T ψ w M + s • (borderedBy T ψ w' M' - borderedBy T ψ w M) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [add_apply, smul_apply, sub_apply, borderedBy_apply]
  refine Prod.ext ?_ ?_
  · simp
  · ext b
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    ring

private theorem bordered_sub_mem : borderedBy T ψ w' M' - borderedBy T ψ w M ∈
    approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  have h : .fst ℝ F (Fin n → ℝ) ∘L (borderedBy T ψ w' M' - borderedBy T ψ w M) = 0 :=
    ContinuousLinearMap.ext fun x => sub_self (T x.1 + ∑ i, x.2 i • ψ i)
  rw [h]
  exact zero_mem _

/-- Two systems of equations are joined by a linear change and a straight line, if they make one
operator with given further unknowns invertible. -/
private theorem exists_matrix (h : (borderedBy T ψ w M).IsInvertible)
    (h' : (borderedBy T ψ w' M').IsInvertible) : ∃ (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      G.mulVecLin.toContinuousLinearMap.IsInvertible ∧ 0 < c ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        let S := borderedBy T ψ (fun b => (1 - s) • (∑ j, G b j • w j) + s • w' b)
          ((1 - s) • (G * M) + s • M')
        S.IsInvertible ∧ ∀ x, c * ‖x‖ ≤ ‖S x‖ := by
  let C (A A' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    .snd ℝ F (Fin n → ℝ) ∘L A' ∘L A.inverse ∘L .inr ℝ F (Fin n → ℝ)
  have h1 {A A' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hA : A.IsInvertible)
      {x : E × (Fin m → ℝ)} (hx : (A x).1 = 0) : C A A' (A x).2 = (A' x).2 := by
    have h2 : A x = (0, (A x).2) := Prod.ext hx rfl
    change (A' (A.inverse (0, (A x).2))).2 = _
    rw [← h2, hA.inverse_apply_self]
  have h2 {A A' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hA : A.IsInvertible)
      (hA' : A'.IsInvertible) (h : ∀ x, (A x).1 = (A' x).1) : C A A' ∘L C A' A = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun y => ?_
    have h3 := hA'.self_apply_inverse ((0, y) : F × (Fin n → ℝ))
    exact (h1 hA ((h _).trans (congrArg Prod.fst h3))).trans (congrArg Prod.snd h3)
  set A := borderedBy T ψ w M
  set A' := borderedBy T ψ w' M'
  set G := LinearMap.toMatrix' (C A A').toLinearMap with hG
  have h3 : G.mulVecLin.toContinuousLinearMap = C A A' :=
    ContinuousLinearMap.ext fun y => LinearMap.toMatrix'_mulVec (C A A').toLinearMap y
  have h4 : (C A A').IsInvertible := .of_inverse (h2 h h' fun _ => rfl) (h2 h' h fun _ => rfl)
  have h5 := prodMap_comp_bordered (T := T) (ψ := ψ) (w := w) (M := M) (G := G)
  rw [h3] at h5
  have h6 : (borderedBy T ψ (fun b => ∑ j, G b j • w j) (G * M)).IsInvertible :=
    h5 ▸ ((isInvertible_id F).prodMap h4).comp h
  set B := borderedBy T ψ (fun b => ∑ j, G b j • w j) (G * M)
  have h7 : (A' - B) ∘L B.inverse ∘L (A' - B) = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h8 : ((A' - B) x).1 = 0 := sub_self (T x.1 + ∑ i, x.2 i • ψ i)
    have h9 := h6.self_apply_inverse ((A' - B) x)
    change (A' - B) (B.inverse ((A' - B) x)) = 0
    generalize B.inverse ((A' - B) x) = u at h9 ⊢
    have h10 : (A u).1 = 0 := (congrArg Prod.fst h9).trans h8
    have h11 : B u = (0, C A A' (A u).2) := by
      rw [← h5]
      exact Prod.ext h10 rfl
    rw [sub_apply, h11, h1 h h10]
    exact sub_eq_zero.2 (Prod.ext h10 rfl)
  obtain ⟨c, hc, h8⟩ := exists_le_norm h6 h7
  refine ⟨G, c, h3 ▸ h4, hc, fun s hs => ?_⟩
  rw [bordered_line]
  exact ⟨isInvertible_add_smul h6 h7 s, h8 s hs⟩

private theorem corner_sub_mem {p q : ℕ} {ψ' : Fin p → F} {v : Fin q → E →L[ℝ] ℝ}
    {N : Matrix (Fin q) (Fin p) ℝ} :
    corner (borderedBy T ψ' v N) - corner (borderedBy T ψ w M) ∈ approximable E F := by
  rw [corner_borderedBy, corner_borderedBy, sub_self]
  exact zero_mem _

/-- The relative sign for two systems of equations. -/
private theorem sign_eq_det [CompleteSpace E] [CompleteSpace F]
    (hG : G.mulVecLin.toContinuousLinearMap.IsInvertible) (h : (borderedBy T ψ w M).IsInvertible)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, (borderedBy T ψ (fun b => (1 - s) • (∑ j, G b j • w j) + s • w' b)
      ((1 - s) • (G * M) + s • M')).IsInvertible) :
    sign (borderedBy T ψ w M) (borderedBy T ψ w' M') =
      SignType.sign (LinearMap.det G.mulVecLin) := by
  have h1 := sign_comp_id_prodMap h (isInvertible_id (Fin m → ℝ)) hG
  have h2 : (ContinuousLinearMap.id ℝ E).prodMap (.id ℝ (Fin m → ℝ)) = .id ℝ _ := rfl
  rw [h2, ContinuousLinearMap.comp_id, prodMap_comp_bordered] at h1
  have h3 := relSign_eq_one_of_path (T := fun s => borderedBy T ψ
    (fun b => (1 - s) • (∑ j, G b j • w j) + s • w' b) ((1 - s) • (G * M) + s • M'))
    (by simp only [bordered_line]; fun_prop) hs fun s _ => bordered_sub_mem
  have h4 := hs 0 (left_mem_Icc.2 zero_le_one)
  have h5 := hs 1 (right_mem_Icc.2 zero_le_one)
  simp only [sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add] at h3 h4 h5
  rw [← sign_mul_sign h h4 h5 corner_sub_mem corner_sub_mem, h1,
    sign_eq_relSign h4 h5 bordered_sub_mem, h3, mul_one]
  simp

end Rows

section Order

/-- The order of the further unknowns. -/
private def order (σ : Fin m ≃ Fin n) : (Fin m → ℝ) →L[ℝ] Fin n → ℝ :=
  .pi fun i => .proj (σ.symm i)

private theorem isInvertible_order (σ : Fin m ≃ Fin n) : (order σ).IsInvertible :=
  .of_inverse (g := order σ.symm) (by ext; simp [order]) (by ext; simp [order])

private theorem bordered_comp_order (T : E →L[ℝ] F) (ψ : Fin n → F) (w : Fin q → E →L[ℝ] ℝ)
    (M : Matrix (Fin q) (Fin n) ℝ) (σ : Fin m ≃ Fin n) :
    borderedBy T ψ w M ∘L (ContinuousLinearMap.id ℝ E).prodMap (order σ) =
      borderedBy T (ψ ∘ σ) w (M.submatrix id σ) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (i : Fin n) : order σ x.2 i = x.2 (σ.symm i) := rfl
  have h2 : borderedBy T ψ w M (x.1, order σ x.2) =
      borderedBy T (ψ ∘ σ) w (M.submatrix id σ) x := by
    rw [borderedBy_apply, borderedBy_apply]
    refine Prod.ext ?_ ?_
    · refine congrArg (T x.1 + ·) ?_
      rw [← σ.sum_comp]
      simp [h1]
    · refine congrArg (_ + ·) ?_
      ext b
      simp only [Matrix.mulVec, dotProduct]
      rw [← σ.sum_comp]
      simp [h1]
  exact h2

/-- The sign of another order is the same for all operators. -/
private theorem sign_comp_order (hm : m = n) (σ : Fin m ≃ Fin n)
    {S : E × (Fin n → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : S.IsInvertible)
    {S' : E' × (Fin n → ℝ) →L[ℝ] F' × (Fin q → ℝ)} (hS' : S'.IsInvertible) :
    sign S (S ∘L (ContinuousLinearMap.id ℝ E).prodMap (order σ)) =
      sign S' (S' ∘L (ContinuousLinearMap.id ℝ E').prodMap (order σ)) := by
  subst hm
  have h1 := sign_comp_id_prodMap hS (isInvertible_order σ) (isInvertible_id (Fin q → ℝ))
  have h2 := sign_comp_id_prodMap hS' (isInvertible_order σ) (isInvertible_id (Fin q → ℝ))
  exact h1.trans h2.symm

/-- Two lists in the other order. -/
private theorem append_comp_finAddFlip {α : Type*} (a : Fin m → α) (b : Fin n → α) :
    Fin.append b a ∘ (finAddFlip : Fin (m + n) ≃ Fin (n + m)) = Fin.append a b :=
  funext fun i => i.addCases (fun i => by simp) fun i => by simp

/-- The relative sign of two borders in terms of borders with the same further unknowns. -/
private theorem sign_eq_mul [CompleteSpace E] [CompleteSpace F] {T : E →L[ℝ] F} {ψ : Fin m → F}
    {w : Fin n → E →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {ψ' : Fin p → F}
    {w' : Fin q → E →L[ℝ] ℝ} {M' : Matrix (Fin q) (Fin p) ℝ} (h : (borderedBy T ψ w M).IsInvertible)
    (h' : (borderedBy T ψ' w' M').IsInvertible) :
    let A := borderedBy T (Fin.append ψ ψ') (Fin.append w fun _ => 0) (wide M p)
    let A' := borderedBy T (Fin.append ψ ψ') (Fin.append w' fun _ => 0)
      ((wide M' m).submatrix id (finAddFlip : Fin (m + p) ≃ Fin (p + m)))
    let B := borderedBy T (Fin.append ψ' ψ) (Fin.append w' fun _ => 0) (wide M' m)
    A.IsInvertible ∧ A'.IsInvertible ∧ B.IsInvertible ∧
      B ∘L (ContinuousLinearMap.id ℝ E).prodMap (order finAddFlip) = A' ∧
      sign (borderedBy T ψ w M) (borderedBy T ψ' w' M') = sign A A' * sign B A' := by
  obtain ⟨h1, h2⟩ := isInvertible_append ψ' h
  obtain ⟨h3, h4⟩ := isInvertible_append ψ h'
  have h5 := h3.comp ((isInvertible_id E).prodMap
    (isInvertible_order (finAddFlip : Fin (m + p) ≃ Fin (p + m))))
  have h6 := bordered_comp_order T (Fin.append ψ' ψ) (Fin.append w' fun _ => 0) (wide M' m)
    (finAddFlip : Fin (m + p) ≃ Fin (p + m))
  rw [append_comp_finAddFlip] at h6
  rw [h6] at h5
  refine ⟨h1, h5, h3, h6, ?_⟩
  rw [← sign_mul_sign h h1 h' corner_sub_mem corner_sub_mem, h2, one_mul,
    ← sign_mul_sign h1 h5 h' corner_sub_mem corner_sub_mem,
    ← sign_mul_sign h5 h3 h' corner_sub_mem corner_sub_mem, sign_comm h3 h' corner_sub_mem, h4,
    mul_one, sign_comm h5 h3 corner_sub_mem]

end Order

variable {𝒱 𝒲 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [AddCommGroup 𝒲] [Module ℝ 𝒲]

universe u

/-- An operator with unknowns for elements of `𝒱` and equations for elements of `𝒲`. -/
private abbrev border (S : E →L[ℝ] F) (κ : 𝒱 →ₗ[ℝ] F) (π : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ) (ψ : Fin m → 𝒱)
    (w : Fin n → 𝒲) (M : Matrix (Fin n) (Fin m) ℝ) : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) :=
  borderedBy S (fun a => κ (ψ a)) (fun b => π (w b)) M

/-- A path of operators with vectors for `𝒱` and forms for `𝒲`. -/
private structure Lift (𝒱 𝒲 : Type*) [AddCommGroup 𝒱] [Module ℝ 𝒱] [AddCommGroup 𝒲]
    [Module ℝ 𝒲] where
  (E F : Type u)
  [normE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [completeE : CompleteSpace E]
  [normF : NormedAddCommGroup F]
  [spaceF : NormedSpace ℝ F]
  [completeF : CompleteSpace F]
  (S : ℝ → E →L[ℝ] F)
  (κ : 𝒱 →ₗ[ℝ] F)
  (π : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ)
  (continuousOn : ContinuousOn S (Icc 0 1))
  (mem : ∀ t ∈ Icc (0 : ℝ) 1, S t - S 0 ∈ approximable E F)

attribute [local instance] Lift.normE Lift.spaceE Lift.completeE Lift.normF Lift.spaceF
  Lift.completeF

section Lifts

variable {D : ℝ → E →L[ℝ] F} {f : 𝒱 →ₗ[ℝ] F} {g : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ}

variable (D f g) in
/-- The path `i` is invertible where `D` is so, for combinations of `V` and `W` with bounds. -/
private def IsLift {n : ℕ} (V : Fin n → 𝒱) (W : Fin n → 𝒲) (c C : ℝ) (i : Lift.{u} 𝒱 𝒲) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ (r s : ℕ) (A : Fin r → Fin n → ℝ) (B : Fin s → Fin n → ℝ)
    (X : Matrix (Fin s) (Fin r) ℝ), r ≤ n → s ≤ n → (∀ i j, |A i j| ≤ C) → (∀ i j, |B i j| ≤ C) →
      (∀ i j, |X i j| ≤ C) →
        let a i := ∑ j, A i j • V j
        let b i := ∑ j, B i j • W j
        (border (D t) f g a b X).IsInvertible → (∀ x, c * ‖x‖ ≤ ‖border (D t) f g a b X x‖) →
          (border (i.S t) i.κ i.π a b X).IsInvertible

private theorem sum_extend {α β γ : Type*} [Fintype α] [Fintype β] [AddCommGroup γ] [Module ℝ γ]
    {e : α → β} (he : e.Injective) (A : α → ℝ) (V : β → γ) :
    ∑ j, Function.extend e A 0 j • V j = ∑ j, A j • V (e j) :=
  (Fintype.sum_of_injective e he _ _ (fun j hj => by
    rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]) fun j => by
      rw [he.extend_apply]).symm

private theorem abs_extend_le {α β : Type*} {e : α → β} (he : e.Injective) {A : α → ℝ} {C C' : ℝ}
    (hA : ∀ j, |A j| ≤ C) (hC : C ≤ C') (hC' : 0 ≤ C') (j : β) :
    |Function.extend e A 0 j| ≤ C' := by
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    rw [he.extend_apply]
    exact (hA i).trans hC
  · rwa [Function.extend_apply' _ _ _ h, Pi.zero_apply, abs_zero]

private theorem IsLift.comp {n n' : ℕ} {V : Fin n' → 𝒱} {W : Fin n' → 𝒲} {c c' C C' : ℝ}
    {i : Lift.{u} 𝒱 𝒲} (h : IsLift D f g V W c' C' i) {e : Fin n → Fin n'} (he : e.Injective)
    (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') :
    IsLift D f g (fun j => V (e j)) (fun j => W (e j)) c C i := by
  intro t ht r s A B X hr hs hA hB hX a b hT hT'
  have hn : n ≤ n' := by simpa using Fintype.card_le_of_injective e he
  have h1 := h t ht r s (fun i => Function.extend e (A i) 0) (fun i => Function.extend e (B i) 0) X
    (hr.trans hn) (hs.trans hn) (fun i => abs_extend_le he (hA i) hC hC')
    (fun i => abs_extend_le he (hB i) hC hC') fun i j => (hX i j).trans hC
  simp only [sum_extend he] at h1
  exact h1 hT fun x => (mul_le_mul_of_nonneg_right hc (norm_nonneg x)).trans (hT' x)

variable (D f g) in
/-- The filter of the lifts: finitely many vectors and forms are lifted in the end. -/
private def lifts : Filter (Lift.{u} 𝒱 𝒲) where
  sets := {s | ∃ (n : ℕ) (V : Fin n → 𝒱) (W : Fin n → 𝒲) (c C : ℝ), 0 < c ∧
    ∀ i, IsLift D f g V W c C i → i ∈ s}
  univ_sets := ⟨0, 0, 0, 1, 0, one_pos, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨n, V, W, c, C, hc, h⟩ hs => ⟨n, V, W, c, C, hc, fun i hi => hs (h i hi)⟩
  inter_sets := by
    rintro s s' ⟨n, V, W, c, C, hc, h⟩ ⟨n', V', W', c', C', hc', h'⟩
    refine ⟨n + n', Fin.append V V', Fin.append W W', min c c', max 0 (max C C'), lt_min hc hc',
      fun i hi => ⟨h i ?_, h' i ?_⟩⟩
    · have h1 := hi.comp (Fin.castAdd_injective n n') (min_le_left c c')
        ((le_max_left C C').trans (le_max_right _ _)) (le_max_left _ _)
      rwa [funext (Fin.append_left V V'), funext (Fin.append_left W W')] at h1
    · have h1 := hi.comp (Fin.natAdd_injective n' n) (min_le_right c c')
        ((le_max_right C C').trans (le_max_right _ _)) (le_max_left _ _)
      rwa [funext (Fin.append_right V V'), funext (Fin.append_right W W')] at h1

/-- Vectors, and forms that are combinations of given ones, are lifted in the end. -/
private theorem eventually_isInvertible_sum (ψ : Fin m → 𝒱) (w : Fin q → 𝒲) (p : ℕ) {c : ℝ}
    (hc : 0 < c) (C : ℝ) : ∀ᶠ i in lifts.{u} D f g, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ (B : Fin p → Fin q → ℝ) (M : Matrix (Fin p) (Fin m) ℝ), (∀ a b, |B a b| ≤ C) →
        (∀ a b, |M a b| ≤ C) →
          let v a := ∑ b, B a b • w b
          (border (D t) f g ψ v M).IsInvertible → (∀ x, c * ‖x‖ ≤ ‖border (D t) f g ψ v M x‖) →
            (border (i.S t) i.κ i.π ψ v M).IsInvertible := by
  refine ⟨m + (q + p), Fin.append ψ 0, Fin.append 0 (Fin.append w 0), c, max 1 C, hc,
    fun i hi t ht B M hB hM => ?_⟩
  have h1 (a : Fin m) (j : Fin (m + (q + p))) :
      |Fin.append (Pi.single a 1 : Fin m → ℝ) 0 j| ≤ max 1 C := by
    refine j.addCases (fun j => ?_) fun j => by simp
    rw [Fin.append_left, Pi.single_apply]
    split_ifs <;> simp
  have h2 (a : Fin p) (j : Fin (m + (q + p))) :
      |Fin.append (0 : Fin m → ℝ) (Fin.append (B a) 0) j| ≤ max 1 C :=
    j.addCases (fun j => by simp) fun j => j.addCases (fun j => by simp [hB]) fun j => by simp
  have h3 := hi t ht m p _ _ M (by omega) (by omega) h1 h2
    fun a b => (hM a b).trans (le_max_right _ _)
  simpa [Fin.sum_univ_add, Pi.single_apply, ite_smul] using h3

/-- Given vectors and forms are lifted in the end, for all times together. -/
private theorem eventually_forall_isInvertible (ψ : Fin m → 𝒱) (w : Fin n → 𝒲)
    (M : Matrix (Fin n) (Fin m) ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ i in lifts.{u} D f g,
      ∀ t ∈ Icc (0 : ℝ) 1, (border (D t) f g ψ w M).IsInvertible →
        (∀ x, c * ‖x‖ ≤ ‖border (D t) f g ψ w M x‖) →
          (border (i.S t) i.κ i.π ψ w M).IsInvertible := by
  obtain ⟨C, hC⟩ := (finite_range fun x : Fin n × Fin m => |M x.1 x.2|).bddAbove
  filter_upwards [eventually_isInvertible_sum ψ w n hc (max 1 C)] with i hi t ht
  have h1 (a b : Fin n) : |(Pi.single a 1 : Fin n → ℝ) b| ≤ max 1 C := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  simpa [Pi.single_apply, ite_smul] using hi t ht _ M h1
    fun a b => (hC ⟨(a, b), rfl⟩).trans (le_max_right _ _)

/-- Invertible operators are lifted to invertible operators in the end. -/
private theorem eventually_isInvertible {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ψ : Fin m → 𝒱}
    {w : Fin n → 𝒲} {M : Matrix (Fin n) (Fin m) ℝ} (hS : (border (D t) f g ψ w M).IsInvertible) :
    ∀ᶠ i in lifts.{u} D f g, (border (i.S t) i.κ i.π ψ w M).IsInvertible := by
  obtain ⟨c, hc, hcS⟩ := exists_pos_le_norm hS
  filter_upwards [eventually_forall_isInvertible ψ w M hc] with i hi
  exact hi t ht hS hcS

variable [CompleteSpace E] [CompleteSpace F]

/-- Two systems of equations for one operator with given further unknowns. -/
private theorem eventually_sign_eq_of_vectors {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ψ : Fin m → 𝒱}
    {w : Fin n → 𝒲} {w' : Fin p → 𝒲} {M : Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin p) (Fin m) ℝ}
    (hp : p = n) (hS : (border (D t) f g ψ w M).IsInvertible)
    (hS' : (border (D t) f g ψ w' M').IsInvertible) : ∀ᶠ i in lifts.{u} D f g,
      sign (border (i.S t) i.κ i.π ψ w M) (border (i.S t) i.κ i.π ψ w' M') =
        sign (border (D t) f g ψ w M) (border (D t) f g ψ w' M') := by
  subst hp
  obtain ⟨G, c, hG, hc, hs⟩ := exists_matrix hS hS'
  obtain ⟨C₁, h1⟩ := (finite_range fun x : Fin p × Fin p => |G x.1 x.2|).bddAbove
  obtain ⟨C₂, h2⟩ := (finite_range fun x : Fin p × Fin m =>
    |(G * M) x.1 x.2| + |M' x.1 x.2|).bddAbove
  filter_upwards [eventually_isInvertible_sum ψ (Fin.append w w') p hc (max 1 (max C₁ C₂)),
    eventually_isInvertible ht hS] with i hi hi'
  rw [sign_eq_det hG hS fun s hs' => (hs s hs').1]
  refine sign_eq_det hG hi' fun s hs' => ?_
  have h3 : |1 - s| ≤ 1 := by rw [abs_of_nonneg] <;> linarith [hs'.1, hs'.2]
  have h4 : |s| ≤ 1 := by rw [abs_of_nonneg hs'.1]; exact hs'.2
  have h5 (a : Fin p) (b : Fin (p + p)) :
      |Fin.append (fun j => (1 - s) * G a j) (Pi.single a s) b| ≤ max 1 (max C₁ C₂) := by
    refine b.addCases (fun b => ?_) fun b => ?_
    · rw [Fin.append_left, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) h3).trans ((h1 ⟨(a, b), rfl⟩).trans ?_)
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [Fin.append_right, Pi.single_apply]
      split_ifs <;> simp [h4]
  have h6 (a : Fin p) (b : Fin m) : |((1 - s) • (G * M) + s • M') a b| ≤ max 1 (max C₁ C₂) := by
    refine (abs_add_le _ _).trans (le_trans ?_ ((h2 ⟨(a, b), rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
    change |(1 - s) * _| + |s * _| ≤ _
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h3)
      (mul_le_of_le_one_left (abs_nonneg _) h4)
  have h7 := hi t ht _ _ h5 h6
  have h8 (a : Fin p) : ∑ b, Fin.append (fun j => (1 - s) * G a j) (Pi.single a s) b •
      Fin.append w w' b = (1 - s) • (∑ j, G a j • w j) + s • w' a := by
    simp_rw [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    simp [Pi.single_apply, ite_smul, Finset.smul_sum, mul_smul]
  simp only [h8, border, map_add, map_smul, map_sum] at h7
  exact h7 (hs s hs').1 (hs s hs').2

private theorem comp_append {α β : Type*} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    (fun i => f (Fin.append a b i)) = Fin.append (fun i => f (a i)) fun i => f (b i) :=
  funext fun i => i.addCases (fun i => by simp) fun i => by simp

/-- Two ways to make an operator invertible have the relative sign of their lifts in the end. -/
private theorem eventually_sign_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ψ : Fin m → 𝒱} {w : Fin n → 𝒲}
    {M : Matrix (Fin n) (Fin m) ℝ} {ψ' : Fin p → 𝒱} {w' : Fin q → 𝒲} {M' : Matrix (Fin q) (Fin p) ℝ}
    (hS : (border (D t) f g ψ w M).IsInvertible) (hS' : (border (D t) f g ψ' w' M').IsInvertible) :
    ∀ᶠ i in lifts.{u} D f g,
      sign (border (i.S t) i.κ i.π ψ w M) (border (i.S t) i.κ i.π ψ' w' M') =
        sign (border (D t) f g ψ w M) (border (D t) f g ψ' w' M') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sign_eq_mul hS hS'
  have h7 := eventually_sign_eq_of_vectors.{u} (D := D) (f := f) (g := g) ht
    (ψ := Fin.append ψ ψ') (w := Fin.append w fun _ => 0) (w' := Fin.append w' fun _ => 0)
    (M := wide M p) (M' := (wide M' m).submatrix id finAddFlip)
    (add_eq_add hS hS' corner_sub_mem).symm
    (by simpa only [border, comp_append, map_zero] using h1)
    (by simpa only [border, comp_append, map_zero] using h2)
  filter_upwards [eventually_isInvertible ht hS, eventually_isInvertible ht hS', h7] with i k1 k2 h7
  obtain ⟨-, -, k3, k4, k5⟩ := sign_eq_mul k1 k2
  have h8 := sign_comp_order (add_comm m p) finAddFlip k3 h3
  rw [k4, h4] at h8
  rw [h5, k5, h8]
  refine congrArg (· * _) ?_
  simpa only [border, comp_append, map_zero] using h7

omit [CompleteSpace F] in
/-- Borders of nearby operators are lifted together. -/
private theorem exists_interval (hD : ContinuousOn D (Icc 0 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {ψ : Fin m → 𝒱} {w : Fin n → 𝒲} (hS : (border (D t₀) f g ψ w 0).IsInvertible) : ∃ δ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ, (border (D t) f g ψ w 0).IsInvertible) ∧
        ∀ᶠ i in lifts.{u} D f g, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ,
          (border (i.S t) i.κ i.π ψ w 0).IsInvertible := by
  obtain ⟨c, hc, hcS⟩ := exists_pos_le_norm hS
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousOn_iff.1 hD t₀ ht₀ (c / 2) (half_pos hc)
  have h4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) (x : E × (Fin m → ℝ)) :
      ‖(border (D t) f g ψ w 0 - border (D t₀) f g ψ w 0) x‖ ≤ c / 2 * ‖x‖ := by
    have h5 := (h3 t ht.1 ht.2).le
    rw [dist_eq_norm] at h5
    rw [sub_apply, borderedBy_apply, borderedBy_apply, Prod.mk_sub_mk, add_sub_add_right_eq_sub,
      sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), ← sub_apply]
    exact (ContinuousLinearMap.le_of_opNorm_le _ h5 _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) (half_pos hc).le)
  have h5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) :
      (border (D t) f g ψ w 0).IsInvertible :=
    isInvertible_of_norm_sub_lt hS hcS ((ContinuousLinearMap.opNorm_le_bound _ (half_pos hc).le
      (h4 t ht)).trans_lt (half_lt_self hc))
  refine ⟨δ, hδ, h5, ?_⟩
  filter_upwards [eventually_forall_isInvertible ψ w 0 (half_pos hc)] with i hi t ht
  refine hi t ht.1 (h5 t ht) fun x => ?_
  have h6 := norm_sub_norm_le (border (D t₀) f g ψ w 0 x) (border (D t) f g ψ w 0 x)
  have h7 := h4 t ht x
  rw [sub_apply, norm_sub_rev] at h7
  linarith [hcS x]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The sign is one along an interval of invertible operators. -/
private theorem sign_eq_one {A : ℝ → E →L[ℝ] F} (hA : ContinuousOn A (Icc 0 1))
    (hA' : ∀ t ∈ Icc (0 : ℝ) 1, A t - A 0 ∈ approximable E F) {t₀ δ s t : ℝ} {ψ : Fin m → F}
    {w : Fin n → E →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ, (borderedBy (A t) ψ w M).IsInvertible)
    (hs : s ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) (ht : t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) :
    sign (borderedBy (A s) ψ w M) (borderedBy (A t) ψ w M) = 1 := by
  have h1 (R : E →L[ℝ] F) : borderedBy R ψ w M =
      .inl ℝ F (Fin n → ℝ) ∘L R ∘L .fst ℝ E (Fin m → ℝ) + borderedBy 0 ψ w M := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [borderedBy_apply]
  have h2 : MapsTo (AffineMap.lineMap s t : ℝ → ℝ) (Icc 0 1) (Icc 0 1 ∩ Metric.ball t₀ δ) :=
    ((convex_Icc 0 1).inter (convex_ball t₀ δ)).mapsTo_lineMap hs ht
  have h3 (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      borderedBy (A u) ψ w M - borderedBy (A v) ψ w M ∈ approximable _ _ := by
    rw [h1, h1 (A v), add_sub_add_right_eq_sub, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
    refine comp_mem_approximable _ (mem_approximable_comp ?_ _)
    simpa using sub_mem (hA' u hu) (hA' v hv)
  have h4 := relSign_eq_one_of_path
    (T := fun u : ℝ => borderedBy (A (AffineMap.lineMap s t u)) ψ w M)
    (by
      have h5 := hA.comp (AffineMap.lineMap_continuous (p := s) (q := t)).continuousOn
        fun u hu => (h2 hu).1
      rw [funext fun u : ℝ => h1 (A (AffineMap.lineMap s t u))]
      exact (continuousOn_const.clm_comp (h5.clm_comp continuousOn_const)).add continuousOn_const)
    (fun u hu => h _ (h2 hu)) fun u hu =>
      h3 _ _ (h2 hu).1 (h2 (left_mem_Icc.2 zero_le_one)).1
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h4
  rw [sign_eq_relSign (h s hs) (h t ht) (h3 t s ht.1 hs.1), h4]

/-- Along a path of operators the relative sign is that of the lifts in the end. -/
private theorem eventually_sign_eq_path (hD : ContinuousOn D (Icc 0 1))
    (hD' : ∀ t ∈ Icc (0 : ℝ) 1, D t - D 0 ∈ approximable E F) (hf : DenseRange f)
    (hg : ∀ x, (∀ w, g w x = 0) → x = 0) {ψ : Fin m → 𝒱} {w : Fin n → 𝒲}
    {M : Matrix (Fin n) (Fin m) ℝ} {ψ' : Fin p → 𝒱} {w' : Fin q → 𝒲} {M' : Matrix (Fin q) (Fin p) ℝ}
    (hS : (border (D 0) f g ψ w M).IsInvertible) (hS' : (border (D 1) f g ψ' w' M').IsInvertible) :
    ∀ᶠ i in lifts.{u} D f g,
      sign (border (i.S 0) i.κ i.π ψ w M) (border (i.S 1) i.κ i.π ψ' w' M') =
        sign (border (D 0) f g ψ w M) (border (D 1) f g ψ' w' M') := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let P (t : ℝ) : Prop := ∀ (p q : ℕ) (ψ' : Fin p → 𝒱) (w' : Fin q → 𝒲)
    (M' : Matrix (Fin q) (Fin p) ℝ), (border (D t) f g ψ' w' M').IsInvertible →
      ∀ᶠ i in lifts.{u} D f g,
        sign (border (i.S 0) i.κ i.π ψ w M) (border (i.S t) i.κ i.π ψ' w' M') =
          sign (border (D 0) f g ψ w M) (border (D t) f g ψ' w' M')
  have h0 : P 0 := fun p q ψ' w' M' h' => eventually_sign_eq h01 hS h'
  have h1 {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ,
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ, P s → P t := by
    have h2 : ContinuousLinearMap.IsFredholm (D t₀) := by
      have h3 := (FloerAnalysis.isFredholm_add_compact (isFredholm_of_prod hS).1
        (isCompactOperator_of_mem_approximable (hD' t₀ ht₀))).1
      have h4 : D 0 + (D t₀ - D 0) = D t₀ := add_sub_cancel _ _
      have h5 := corner_borderedBy (D 0) (fun a => f (ψ a)) (fun b => g (w b)) M
      rw [corner] at h5
      rwa [h5, h4] at h3
    obtain ⟨m₀, n₀, ψ₀, w₀, hB⟩ := exists_isInvertible_borderedBy h2 hf hg
    obtain ⟨δ, hδ, h3, h4⟩ := exists_interval hD ht₀ hB
    refine ⟨δ, hδ, fun s hs t ht hP p q ψ' w' M' h' => ?_⟩
    have hD'' (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
        D u - D v ∈ approximable E F := by
      simpa using sub_mem (hD' u hu) (hD' v hv)
    filter_upwards [hP _ _ ψ₀ w₀ 0 (h3 s hs), h4, eventually_sign_eq ht.1 (h3 t ht) h',
      eventually_isInvertible h01 hS, eventually_isInvertible ht.1 h'] with i k1 k2 k3 k4 k5
    have hT' (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
        i.S u - i.S v ∈ approximable i.E i.F := by
      simpa using sub_mem (i.mem u hu) (i.mem v hv)
    rw [← sign_mul_sign k4 (k2 t ht) k5 (by simpa using hT' t 0 ht.1 h01) (by simp), k3,
      ← sign_mul_sign k4 (k2 s hs) (k2 t ht) (by simpa using hT' s 0 hs.1 h01)
        (by simpa using hT' t s ht.1 hs.1), k1, sign_eq_one i.continuousOn i.mem k2 hs ht, mul_one,
      ← sign_mul_sign hS (h3 t ht) h' (by simpa using hD'' t 0 ht.1 h01) (by simp),
      ← sign_mul_sign hS (h3 s hs) (h3 t ht) (by simpa using hD'' s 0 hs.1 h01)
        (by simpa using hD'' t s ht.1 hs.1), sign_eq_one hD hD' h3 hs ht, mul_one]
  classical
  have h2 : ContinuousOn (fun t => decide (P t)) (Icc 0 1) := fun t₀ ht₀ => by
    obtain ⟨δ, hδ, h3⟩ := h1 ht₀
    have h4 : t₀ ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ := ⟨ht₀, Metric.mem_ball_self hδ⟩
    refine (tendsto_const_nhds (x := decide (P t₀))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hδ)]
      with t ht ht'
    exact decide_eq_decide.2 ⟨h3 t₀ h4 t ⟨ht, ht'⟩, h3 t ⟨ht, ht'⟩ t₀ h4⟩
  have h3 := isPreconnected_Icc.constant h2 h01 (right_mem_Icc.2 zero_le_one)
  exact (decide_eq_decide.1 h3).1 h0 p q ψ' w' M' hS'

end Lifts

/-- **Lifts have the relative sign of the given operators**, along paths of operators `D` with
further unknowns and equations: finitely many of them and constants are such that it is enough to
lift the invertible ones with these bounds. -/
theorem exists_forall_sign_eq [CompleteSpace E'] [CompleteSpace F'] {p' q' : ℕ}
    {D : ℝ → E' →L[ℝ] F'} {f : 𝒱 →ₗ[ℝ] F'} {g : 𝒲 →ₗ[ℝ] E' →L[ℝ] ℝ} (hD : ContinuousOn D (Icc 0 1))
    (hD' : ∀ t ∈ Icc (0 : ℝ) 1, D t - D 0 ∈ approximable E' F') (hf : DenseRange f)
    (hg : ∀ x, (∀ w, g w x = 0) → x = 0) {ψ : Fin p → 𝒱} {w : Fin q → 𝒲}
    {M : Matrix (Fin q) (Fin p) ℝ} {ψ' : Fin p' → 𝒱} {w' : Fin q' → 𝒲}
    {M' : Matrix (Fin q') (Fin p') ℝ}
    (hS : (borderedBy (D 0) (fun i => f (ψ i)) (fun j => g (w j)) M).IsInvertible)
    (hS' : (borderedBy (D 1) (fun i => f (ψ' i)) (fun j => g (w' j)) M').IsInvertible) :
    ∃ (n : ℕ) (V : Fin n → 𝒱) (W : Fin n → 𝒲) (c C : ℝ), 0 < c ∧ ∀ (E F : Type u)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] [CompleteSpace F] (S : ℝ → E →L[ℝ] F) (κ : 𝒱 →ₗ[ℝ] F)
      (π : 𝒲 →ₗ[ℝ] E →L[ℝ] ℝ), ContinuousOn S (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, S t - S 0 ∈ approximable E F) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (r s : ℕ) (A : Fin r → Fin n → ℝ) (B : Fin s → Fin n → ℝ)
        (X : Matrix (Fin s) (Fin r) ℝ), r ≤ n → s ≤ n → (∀ i j, |A i j| ≤ C) →
        (∀ i j, |B i j| ≤ C) → (∀ i j, |X i j| ≤ C) →
        let a i := ∑ j, A i j • V j
        let b i := ∑ j, B i j • W j
        let T := borderedBy (D t) (fun i => f (a i)) (fun j => g (b j)) X
        T.IsInvertible → (∀ x, c * ‖x‖ ≤ ‖T x‖) →
          (borderedBy (S t) (fun i => κ (a i)) (fun j => π (b j)) X).IsInvertible) →
      sign (borderedBy (S 0) (fun i => κ (ψ i)) (fun j => π (w j)) M)
          (borderedBy (S 1) (fun i => κ (ψ' i)) (fun j => π (w' j)) M') =
        sign (borderedBy (D 0) (fun i => f (ψ i)) (fun j => g (w j)) M)
          (borderedBy (D 1) (fun i => f (ψ' i)) (fun j => g (w' j)) M') := by
  obtain ⟨n, V, W, c, C, hc, h⟩ := eventually_sign_eq_path.{u} hD hD' hf hg hS hS'
  exact ⟨n, V, W, c, C, hc, fun E F _ _ _ _ _ _ S κ π h1 h2 h3 => h ⟨E, F, S, κ, π, h1, h2⟩ h3⟩

end FurtherProofs.InstantonKnot
