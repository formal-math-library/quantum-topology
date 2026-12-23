/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.ExteriorClass

/-!
# Change of space and of bases in the class of a symbol

An equivariant homeomorphism pulls symbols and their classes back, and unitary intertwiners of
the source and of the target do not change the class.  A one-dimensional representation acts
injectively, so the exterior product with the class of a symbol on a point is injective when its
representations have total dimension one.

## Main results

* `KTheory.IsProperSymbol.map_symbolClass_comp`: the pull back of a class.
* `KTheory.IsProperSymbol.symbolClass_conj`: change of bases.
* `KTheory.k0Product_oneDimensional_injective`: one-dimensional classes act injectively.
* `KTheory.IsProperSymbol.exteriorMul_injective_of_subsingleton`: symbols on a point.
-/

open Filter Matrix Topology
open scoped OnePoint Kronecker

namespace KTheory

variable {G : Type*} [Group G]

section Pull

variable {X Y : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R]

/-- The pull back of functions on compactifications along a homeomorphism. -/
noncomputable def onePointPullback (e : X ≃ₜ Y) : C(OnePoint Y, R) →ₐ[ℂ] C(OnePoint X, R) :=
  ContinuousMap.compRightAlgHom ℂ R (e.onePointCongr : C(OnePoint X, OnePoint Y))

omit [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y] [ContinuousConstSMul G Y] in
/-- The pull back at a finite point. -/
@[simp]
theorem onePointPullback_coe (e : X ≃ₜ Y) (F : C(OnePoint Y, R)) (x : X) :
    onePointPullback e F (x : OnePoint X) = F (e x : OnePoint Y) := rfl

omit [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y] [ContinuousConstSMul G Y] in
/-- The pull back at infinity. -/
@[simp]
theorem onePointPullback_infty (e : X ≃ₜ Y) (F : C(OnePoint Y, R)) :
    onePointPullback e F (∞ : OnePoint X) = F (∞ : OnePoint Y) := rfl

/-- The pull back along an equivariant homeomorphism is equivariant. -/
theorem onePointPullback_onePointAction {e : X ≃ₜ Y} (he : ∀ (g : G) x, e (g • x) = g • e x)
    (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G) (F : C(OnePoint Y, R)) :
    onePointPullback e (onePointAction Y σ hσ g F) =
      onePointAction X σ hσ g (onePointPullback e F) := by
  ext z
  induction z using OnePoint.rec <;> simp [he]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : Y → Matrix κ ι ℂ} {q : Y → ℝ}

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- The pull back of a symbol along an equivariant homeomorphism. -/
theorem IsProperSymbol.comp_homeomorph (hc : IsProperSymbol ρ π c q) (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) :
    IsProperSymbol ρ π (fun x => c (e x)) (fun x => q (e x)) where
  continuous_symbol := hc.continuous_symbol.comp e.continuous
  continuous_norm := hc.continuous_norm.comp e.continuous
  nonneg _ := hc.nonneg _
  tendsto := by
    refine hc.tendsto.comp ((hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 ?_)
    exact fun s hs => ⟨e ⁻¹' s, ⟨hs.1.preimage e.continuous, e.isCompact_preimage.2 hs.2⟩,
      fun _ h => h⟩
  conjTranspose_mul _ := hc.conjTranspose_mul _
  mul_conjTranspose _ := hc.mul_conjTranspose _
  equivariant g x := by rw [he]; exact hc.equivariant g (e x)
  invariant g x := by rw [he]; exact hc.invariant g (e x)

variable [TopologicalSpace G]

/-- The class of a pulled back symbol is the pull back of the class. -/
theorem IsProperSymbol.map_symbolClass_comp (hc : IsProperSymbol ρ π c q) (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) (hρ : Continuous ρ) (hπ : Continuous π) :
    equivariantK0.map (onePointPullback e)
        (onePointPullback_onePointAction he (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (hc.symbolClass hρ hπ) =
      (hc.comp_homeomorph e he).symbolClass hρ hπ := by
  simp only [symbolClass, map_sub, map_idemClass]
  congr 1
  · refine idemClass_of_eq _ _ _ _ _ (Matrix.ext fun a b => ContinuousMap.ext fun z => ?_)
    induction z using OnePoint.rec <;> rfl
  · exact idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero _) (map_one _))

/-- The exterior product commutes with pull backs. -/
theorem map_onePointPullback_exteriorMul (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))
    (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (b : equivariantK0 (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id))
    (y : equivariantK0 σ) :
    equivariantK0.map (onePointPullback e) (onePointPullback_onePointAction he σ hσ)
        (exteriorMul Y σ hσ b y) =
      exteriorMul X σ hσ (equivariantK0.map (onePointPullback e)
        (onePointPullback_onePointAction he (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b) y := by
  have hq := onePointPullback_onePointAction he σ hσ
  have h := isCommutingPair_scalarFun Y σ hσ
  have hf : (onePointPullback e).comp (scalarFun R Y) =
      (scalarFun R X).comp (onePointPullback e) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  have hg : (onePointPullback e).comp (constAlgHom (X := Y)) =
      (constAlgHom (X := X)).comp (AlgHom.id ℂ R) :=
    AlgHom.ext fun _ => ContinuousMap.ext fun _ => rfl
  have h' : IsCommutingPair (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X σ hσ) ((onePointPullback e).comp (scalarFun R Y))
      ((onePointPullback e).comp (constAlgHom (X := Y))) :=
    ⟨fun a b => (h.commute a b).map (onePointPullback e),
      fun x a => (congrArg _ (h.equivariant_left x a)).trans (hq x _),
      fun x b => (congrArg _ (h.equivariant_right x b)).trans (hq x _)⟩
  have h'' : IsCommutingPair (onePointAction Y (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ
      (onePointAction X σ hσ) ((scalarFun R X).comp (onePointPullback e))
      ((constAlgHom (X := X)).comp (AlgHom.id ℂ R)) := by
    rw [← hf, ← hg]
    exact h'
  rw [exteriorMul, map_k0Product h _ hq h', k0Product_congr hf hg h' h'', exteriorMul,
    ← k0Product_map (isCommutingPair_scalarFun X σ hσ) _
      (onePointPullback_onePointAction he (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (AlgHom.id ℂ R) (fun _ _ => rfl) h'',
    k0_map_id (σ := σ) fun _ _ => rfl]

end Pull

section Bases

variable [TopologicalSpace G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {ρ' : G →* Matrix ι' ι' ℂ}
  {π' : G →* Matrix κ' κ' ℂ} {c : X → Matrix κ ι ℂ} {c' : X → Matrix κ' ι' ℂ} {q : X → ℝ}

/-- Unitary intertwiners of the source and of the target do not change the class of a symbol. -/
theorem IsProperSymbol.symbolClass_conj (hc : IsProperSymbol ρ π c q)
    (hc' : IsProperSymbol ρ' π' c' q) (U : Matrix ι ι' ℂ) (W : Matrix κ κ' ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hρU : ∀ g, ρ g * U = U * ρ' g) (hπW : ∀ g, π g * W = W * π' g)
    (hcc : ∀ x, c x * U = W * c' x) (hρ : Continuous ρ) (hπ : Continuous π)
    (hρ' : Continuous ρ') (hπ' : Continuous π') :
    hc'.symbolClass hρ' hπ' = hc.symbolClass hρ hπ := by
  have hUadj : ∀ g, ρ' g * Uᴴ = Uᴴ * ρ g := fun g => by
    have h := congrArg (fun M => Uᴴ * M * Uᴴ) (hρU g)
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul] at h
    rw [← h, Matrix.mul_assoc (Uᴴ * ρ g), hU', Matrix.mul_one]
  have hWadj : ∀ g, π' g * Wᴴ = Wᴴ * π g := fun g => by
    have h := congrArg (fun M => Wᴴ * M * Wᴴ) (hπW g)
    simp only [← Matrix.mul_assoc, hW, Matrix.one_mul] at h
    rw [← h, Matrix.mul_assoc (Wᴴ * π g), hW', Matrix.mul_one]
  have hadj : ∀ x, (c x)ᴴ * W = U * (c' x)ᴴ := fun x => by
    have h : W * c' x * Uᴴ = c x := by rw [← hcc, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [← h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc U, Matrix.mul_assoc, hW, Matrix.mul_one]
  set V : Matrix (ι ⊕ κ) (ι' ⊕ κ') ℂ := fromBlocks U 0 0 W
  have hV : Vᴴ * V = 1 := by simp [V, fromBlocks_conjTranspose, fromBlocks_multiply, hU, hW]
  have hV' : V * Vᴴ = 1 := by simp [V, fromBlocks_conjTranspose, fromBlocks_multiply, hU', hW']
  have hVq : ∀ g, blockRep ρ π g * V = V * blockRep ρ' π' g := fun g => by
    simp [V, fromBlocks_multiply, hρU, hπW]
  have hVq' : ∀ g, blockRep ρ' π' g * Vᴴ = Vᴴ * blockRep ρ π g := fun g => by
    simp [V, fromBlocks_conjTranspose, fromBlocks_multiply, hUadj, hWadj]
  have hval : V.map (algebraMap ℂ C(OnePoint X, ℂ)) * hc'.graphProjection =
      hc.graphProjection * V.map (algebraMap ℂ C(OnePoint X, ℂ)) := by
    refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
    have e : V * hc'.graphProjection.map (evalHom z) = hc.graphProjection.map (evalHom z) * V := by
      induction z using OnePoint.rec with
      | infty => simp [IsProperSymbol.map_evalHom_infty, V, fromBlocks_multiply]
      | coe x =>
        simp [IsProperSymbol.map_evalHom_coe, IsProperSymbol.graphValue, V, Matrix.mul_smul,
          fromBlocks_multiply, hcc, hadj]
    simpa [Matrix.mul_apply] using congrFun (congrFun e a) b
  simp only [IsProperSymbol.symbolClass]
  congr 1
  · refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.of_conj
      (w := V.map (algebraMap ℂ C(OnePoint X, ℂ))) (w' := Vᴴ.map (algebraMap ℂ C(OnePoint X, ℂ)))
      (intertwines_map_algebraMap hVq) (intertwines_map_algebraMap hVq') ?_ ?_
      hc'.isIdempotentElem_graphProjection hc'.intertwines_graphProjection hval)
    · rw [← Matrix.map_mul, hV, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, hV', Matrix.map_one _ (map_zero _) (map_one _)]
  · refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.of_conj
      (w := W.map (algebraMap ℂ C(OnePoint X, ℂ))) (w' := Wᴴ.map (algebraMap ℂ C(OnePoint X, ℂ)))
      (intertwines_map_algebraMap hπW) (intertwines_map_algebraMap hWadj) ?_ ?_
      IsIdempotentElem.one intertwines_one (by rw [Matrix.mul_one, Matrix.one_mul]))
    · rw [← Matrix.map_mul, hW, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, hW', Matrix.map_one _ (map_zero _) (map_one _)]

end Bases

section Point

variable [TopologicalSpace G] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  (σ : G →* (R →ₐ[ℂ] R))

/-- The class of a one-dimensional representation acts injectively. -/
theorem k0Product_oneDimensional_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 1) {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) :
    Function.Injective (k0Product (isCommutingPair_scalars σ)
      (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ hρ 1 IsIdempotentElem.one intertwines_one)) := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hι
  have : Subsingleton ι := ⟨fun a b => (hi₀ a).trans (hi₀ b).symm⟩
  have hne : ∀ g, ρ g i₀ i₀ ≠ 0 := fun g h => by
    have := congrFun (congrFun (map_mul ρ g g⁻¹) i₀) i₀
    rw [mul_inv_cancel, map_one, Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, h] at this
    simp at this
  let ρ' : G →* Matrix ι ι ℂ :=
    { toFun := fun g => Matrix.of fun _ _ => (ρ g i₀ i₀)⁻¹
      map_one' := by
        ext a b
        obtain rfl := Subsingleton.elim a b
        simp
      map_mul' := fun g h => by
        ext a b
        simp [Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, mul_comm] }
  have hρ' : Continuous ρ' :=
    continuous_matrix fun _ _ => ((hρ.matrix_elem i₀ i₀)).inv₀ hne
  refine Function.LeftInverse.injective (g := k0Product (isCommutingPair_scalars σ)
    (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ' hρ' 1 IsIdempotentElem.one intertwines_one)) fun x => ?_
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product (isCommutingPair_scalars σ)
      (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ' hρ' 1 IsIdempotentElem.one intertwines_one)).comp
      (k0Product (isCommutingPair_scalars σ)
        (idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ hρ 1 IsIdempotentElem.one intertwines_one)))
    (ψ := AddMonoidHom.id _) fun P => ?_) x
  have hP : Intertwines σ P.rep P.rep P.matrix := P.equivariant
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    show equivariantK0.of P = idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP from
      (idemClass_matrix P).symm, k0Product_idemClass, k0Product_idemClass]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  let _ : Unique ι := ⟨⟨i₀⟩, hi₀⟩
  set a : ι × ι × Fin P.rank ≃ Fin P.rank :=
    (Equiv.uniqueProd (ι × Fin P.rank) ι).trans (Equiv.uniqueProd (Fin P.rank) ι)
  have hrep : ∀ g, tensorRep ρ' (tensorRep ρ P.rep) g = (P.rep g).submatrix a a := by
    intro g
    ext ⟨i, i', x⟩ ⟨j, j', y⟩
    obtain rfl := hi₀ i
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i i'
    obtain rfl := Subsingleton.elim i j'
    simp [a, ρ', hne]
  have hmat : tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix ι ι ℂ)
      (tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix ι ι ℂ) P.matrix) =
      P.matrix.submatrix a a := by
    ext ⟨i, i', x⟩ ⟨j, j', y⟩
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i' j'
    simp [a]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem hP

variable (hσ : ∀ g, Continuous (σ g)) {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ}
  {q : X → ℝ}

/-- On a point, the exterior product with the class of a symbol between representations of
total dimension one is injective. -/
theorem IsProperSymbol.exteriorMul_injective_of_subsingleton [Subsingleton X] [Nonempty X]
    (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ) (hπ : Continuous π)
    (hcard : Fintype.card ι + Fintype.card κ = 1) :
    Function.Injective (exteriorMul X σ hσ (hc.symbolClass hρ hπ)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hfix : ∀ g : G, ((g • x₀ : X) : OnePoint X) = x₀ := fun g => by
    rw [Subsingleton.elim (g • x₀) x₀]
  have hev : ∀ (g : G) (F : C(OnePoint X, R)), evalHom (x₀ : OnePoint X)
      (onePointAction X σ hσ g F) = σ g (evalHom (x₀ : OnePoint X) F) :=
    fun g F => congrArg (σ g) (congrArg F (hfix g⁻¹))
  have hev₁ : ∀ (g : G) (F : C(OnePoint X, ℂ)), evalHom (x₀ : OnePoint X)
      (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
        (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (evalHom (x₀ : OnePoint X) F) :=
    fun g F => congrArg F (hfix g⁻¹)
  have hconst : ∀ b y, equivariantK0.map (evalHom (x₀ : OnePoint X)) hev
      (exteriorMul X σ hσ b y) = k0Product (isCommutingPair_scalars σ)
        (equivariantK0.map (evalHom (x₀ : OnePoint X)) hev₁ b) y := fun b y => by
    have h := isCommutingPair_scalarFun X σ hσ
    have hf : (evalHom (x₀ : OnePoint X)).comp (scalarFun R X) =
        (Algebra.ofId ℂ R).comp (evalHom (x₀ : OnePoint X)) :=
      AlgHom.ext fun _ => rfl
    have hg : (evalHom (x₀ : OnePoint X)).comp (constAlgHom (X := X)) =
        (AlgHom.id ℂ R).comp (AlgHom.id ℂ R) := AlgHom.ext fun _ => rfl
    have h' : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ σ
        ((evalHom (x₀ : OnePoint X)).comp (scalarFun R X))
        ((evalHom (x₀ : OnePoint X)).comp (constAlgHom (X := X))) :=
      ⟨fun a b => (h.commute a b).map (evalHom (x₀ : OnePoint X)),
        fun x a => (congrArg _ (h.equivariant_left x a)).trans (hev x _),
        fun x b => (congrArg _ (h.equivariant_right x b)).trans (hev x _)⟩
    have h'' : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ σ
        ((Algebra.ofId ℂ R).comp (evalHom (x₀ : OnePoint X)))
        ((AlgHom.id ℂ R).comp (AlgHom.id ℂ R)) := by
      rw [← hf, ← hg]
      exact h'
    rw [exteriorMul, map_k0Product h _ hev h', k0Product_congr hf hg h' h'',
      ← k0Product_map (isCommutingPair_scalars σ) _ hev₁ (AlgHom.id ℂ R) (fun _ _ => rfl) h'',
      k0_map_id (σ := σ) fun _ _ => rfl]
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have h₀ := hconst (hc.symbolClass hρ hπ) y
  rw [hy, map_zero, IsProperSymbol.symbolClass, map_sub, map_idemClass, map_idemClass] at h₀
  have hdisj : IsEmpty ι ∨ IsEmpty κ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with hκ | hκ
    · exact Or.inr (Fintype.card_eq_zero_iff.1 hκ)
    · exact Or.inl (Fintype.card_eq_zero_iff.1 (by omega))
  have hz : c x₀ = 0 := by
    rcases hdisj with h | h
    · exact Matrix.ext fun _ j => isEmptyElim j
    · exact Matrix.ext fun i _ => isEmptyElim i
  have hq : q x₀ = 0 := by
    rcases hdisj with h | h
    · obtain ⟨k⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card κ by
        have := Fintype.card_eq_zero (α := ι); omega)
      have := congrFun (congrFun (hc.mul_conjTranspose x₀) k) k
      simpa [hz] using this.symm
    · obtain ⟨i⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card ι by
        have := Fintype.card_eq_zero (α := κ); omega)
      have := congrFun (congrFun (hc.conjTranspose_mul x₀) i) i
      simpa [hz] using this.symm
  have hg : hc.graphProjection.map (evalHom (x₀ : OnePoint X)) =
      fromBlocks (1 : Matrix ι ι ℂ) 0 0 0 := by
    rw [IsProperSymbol.map_evalHom_coe, IsProperSymbol.graphValue, hz, hq]
    simp
  rw [idemClass_congr (continuous_blockRep hρ hπ) hρ _ IsIdempotentElem.one _ intertwines_one
      (hg.symm ▸ idemEquiv_fromBlocks_zero (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (π := π)
        IsIdempotentElem.one intertwines_one),
    idemClass_of_eq hπ _ IsIdempotentElem.one _ intertwines_one
      (Matrix.map_one _ (map_zero _) (map_one _))] at h₀
  rcases hdisj with h | h
  · have he : idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) ρ hρ 1 IsIdempotentElem.one intertwines_one = 0 :=
      (idemClass_of_eq hρ _ IsIdempotentElem.zero _ intertwines_zero
        (Subsingleton.elim _ _)).trans (idemClass_zero hρ)
    rw [he, zero_sub, map_neg, AddMonoidHom.neg_apply, eq_comm, neg_eq_zero] at h₀
    exact (injective_iff_map_eq_zero _).1 (k0Product_oneDimensional_injective σ
      (by have := Fintype.card_eq_zero (α := ι); omega) hπ) y h₀
  · have he : idemClass (1 : G →* (ℂ →ₐ[ℂ] ℂ)) π hπ 1 IsIdempotentElem.one intertwines_one = 0 :=
      (idemClass_of_eq hπ _ IsIdempotentElem.zero _ intertwines_zero
        (Subsingleton.elim _ _)).trans (idemClass_zero hπ)
    rw [he, sub_zero, eq_comm] at h₀
    exact (injective_iff_map_eq_zero _).1 (k0Product_oneDimensional_injective σ
      (by have := Fintype.card_eq_zero (α := κ); omega) hρ) y h₀

end Point

end KTheory
