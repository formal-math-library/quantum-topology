/-
Sums, adjoints and multiples of symbols.
-/
import Canon.Lemmas.KTheory.Banach.SymbolTransfer

/-!
# Sums, adjoints and multiples of symbols

The class of a block sum of two symbols is the sum of their classes, the adjoint of a symbol has
the opposite class, and the symbol `c ⊗ 1` between representations `ρ ⊗ W` and `π ⊗ W` has the
exterior product of the class of `c` with that of the representation `W`.

## Main results

* `KTheory.IsProperSymbol.symbolClass_fromBlocks`: block sums.
* `KTheory.IsProperSymbol.symbolClass_adjoint`: the adjoint.
* `KTheory.IsProperSymbol.symbolClass_kronecker`: multiples by a representation.
* `KTheory.repClass`, `KTheory.diagRep`, `KTheory.repClass_diagRep`: classes of representations
  of the group and the sum of the classes of characters.
-/

open Filter Matrix Topology
open scoped OnePoint Kronecker

noncomputable section

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

section Rep

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The class of a continuous representation in the equivariant `K_0` of the scalars. -/
def repClass (W : G →* Matrix F F ℂ) (hW : Continuous W) :
    equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  idemClass _ W hW 1 IsIdempotentElem.one intertwines_one

/-- The diagonal representation of a family of characters. -/
def diagRep (χ : F → (G →* ℂ)) : G →* Matrix F F ℂ where
  toFun g := diagonal fun s => χ s g
  map_one' := by simp
  map_mul' g h := by simp [diagonal_mul_diagonal]

omit [TopologicalSpace G] in
/-- The values of a diagonal representation. -/
@[simp]
theorem diagRep_apply (χ : F → (G →* ℂ)) (g : G) : diagRep χ g = diagonal fun s => χ s g := rfl

/-- A diagonal representation of continuous characters is continuous. -/
theorem continuous_diagRep {χ : F → (G →* ℂ)} (hχ : ∀ s, Continuous (χ s)) :
    Continuous (diagRep χ) :=
  (continuous_pi hχ).matrix_diagonal

/-- Equivalent representations have the same class. -/
theorem repClass_congr {F' : Type*} [Fintype F'] [DecidableEq F'] {W : G →* Matrix F F ℂ}
    {W' : G →* Matrix F' F' ℂ} (hW : Continuous W) (hW' : Continuous W') (a : F' ≃ F)
    (h : ∀ g, W' g = (W g).submatrix a a) : repClass W hW = repClass W' hW' := by
  refine idemClass_congr _ _ _ _ _ _ ?_
  have h1 := idemEquiv_submatrix (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (ρ := W) a
    (IsIdempotentElem.one (M := Matrix F F ℂ)) intertwines_one
  rwa [submatrix_one_equiv, ← funext h] at h1

/-- The class of a block sum of representations. -/
theorem repClass_blockRep {F' : Type*} [Fintype F'] [DecidableEq F'] {W : G →* Matrix F F ℂ}
    {W' : G →* Matrix F' F' ℂ} (hW : Continuous W) (hW' : Continuous W') :
    repClass (blockRep W W') (continuous_blockRep hW hW') = repClass W hW + repClass W' hW' := by
  rw [repClass, repClass, repClass,
    ← idemClass_fromBlocks hW hW' _ _ intertwines_one intertwines_one]
  exact idemClass_of_eq _ _ _ _ _ fromBlocks_one.symm

/-- The class of the representation of dimension zero. -/
theorem repClass_of_isEmpty [IsEmpty F] (W : G →* Matrix F F ℂ) (hW : Continuous W) :
    repClass W hW = 0 :=
  (idemClass_of_eq hW _ IsIdempotentElem.zero _ intertwines_zero (Subsingleton.elim _ _)).trans
    (idemClass_zero hW)

/-- The class of one character. -/
def charClass (χ : G →* ℂ) (hχ : Continuous χ) : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  repClass (diagRep fun _ : Fin 1 => χ) (continuous_diagRep fun _ => hχ)

/-- **The class of a sum of characters is the sum of their classes.** -/
theorem repClass_diagRep : ∀ {F : Type*} [Fintype F] [DecidableEq F] (χ : F → (G →* ℂ))
    (hχ : ∀ s, Continuous (χ s)),
    repClass (diagRep χ) (continuous_diagRep hχ) = ∑ s, charClass (χ s) (hχ s) := by
  intro F _ _ χ hχ
  have key : ∀ (k : ℕ) (ψ : Fin k → (G →* ℂ)) (hψ : ∀ s, Continuous (ψ s)),
      repClass (diagRep ψ) (continuous_diagRep hψ) = ∑ s, charClass (ψ s) (hψ s) := by
    intro k
    induction k with
    | zero => intro ψ hψ; rw [repClass_of_isEmpty, Fin.sum_univ_zero]
    | succ k ih =>
      intro ψ hψ
      rw [Fin.sum_univ_castSucc, ← ih _ fun s => hψ s.castSucc, charClass,
        ← repClass_blockRep]
      refine repClass_congr _ _ finSumFinEquiv fun g => ?_
      simp only [blockRep_apply, diagRep_apply, fromBlocks_diagonal, submatrix_diagonal_equiv]
      congr 1
      funext i
      rcases i with i | i
      · rfl
      · show ψ (Fin.last k) g = ψ (Fin.natAdd k i) g
        rw [Subsingleton.elim i 0]
        rfl
  set a := Fintype.equivFin F
  rw [← Fintype.sum_equiv a.symm (fun i => charClass (χ (a.symm i)) (hχ _)) _ fun _ => rfl,
    ← key _ (fun i => χ (a.symm i)) fun i => hχ _]
  refine repClass_congr _ _ a.symm fun g => ?_
  simp only [diagRep_apply, submatrix_diagonal_equiv]
  rfl

end Rep

section Symbol

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ} {q : X → ℝ}

omit [TopologicalSpace G] [ContinuousConstSMul G X] in
/-- A symbol for two block sums. -/
theorem IsProperSymbol.fromBlocks {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    [DecidableEq κ'] {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
    {c' : X → Matrix κ' ι' ℂ} (hc : IsProperSymbol ρ π c q) (hc' : IsProperSymbol ρ' π' c' q) :
    IsProperSymbol (blockRep ρ ρ') (blockRep π π')
      (fun x => Matrix.fromBlocks (c x) 0 0 (c' x)) q where
  continuous_symbol := hc.continuous_symbol.matrix_fromBlocks continuous_const continuous_const
    hc'.continuous_symbol
  continuous_norm := hc.continuous_norm
  nonneg := hc.nonneg
  tendsto := hc.tendsto
  conjTranspose_mul x := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hc.conjTranspose_mul,
      hc'.conjTranspose_mul, ← fromBlocks_one, fromBlocks_smul]
  mul_conjTranspose x := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, hc.mul_conjTranspose,
      hc'.mul_conjTranspose, ← fromBlocks_one, fromBlocks_smul]
  equivariant g x := by simp [fromBlocks_multiply, hc.equivariant, hc'.equivariant]
  invariant := hc.invariant

omit [TopologicalSpace G] [ContinuousConstSMul G X] in
/-- The adjoint of a symbol is a symbol. -/
theorem IsProperSymbol.adjoint (hc : IsProperSymbol ρ π c q) :
    IsProperSymbol π ρ (fun x => (c x)ᴴ) q where
  continuous_symbol := hc.continuous_symbol.matrix_conjTranspose
  continuous_norm := hc.continuous_norm
  nonneg := hc.nonneg
  tendsto := hc.tendsto
  conjTranspose_mul x := by rw [conjTranspose_conjTranspose, hc.mul_conjTranspose]
  mul_conjTranspose x := by rw [conjTranspose_conjTranspose, hc.conjTranspose_mul]
  equivariant := hc.equivariant_conjTranspose
  invariant := hc.invariant

omit [TopologicalSpace G] [ContinuousConstSMul G X] in
/-- The tensor product of a symbol with a representation is a symbol. -/
theorem IsProperSymbol.kronecker {F : Type*} [Fintype F] [DecidableEq F]
    (W : G →* Matrix F F ℂ) (hc : IsProperSymbol ρ π c q) :
    IsProperSymbol (tensorRep ρ W) (tensorRep π W) (fun x => c x ⊗ₖ (1 : Matrix F F ℂ)) q where
  continuous_symbol := continuous_matrix fun p p' =>
    (hc.continuous_symbol.matrix_elem p.1 p'.1).mul continuous_const
  continuous_norm := hc.continuous_norm
  nonneg := hc.nonneg
  tendsto := hc.tendsto
  conjTranspose_mul x := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hc.conjTranspose_mul,
      Matrix.one_mul, smul_kronecker, one_kronecker_one]
  mul_conjTranspose x := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hc.mul_conjTranspose,
      Matrix.one_mul, smul_kronecker, one_kronecker_one]
  equivariant g x := by
    rw [tensorRep_apply, tensorRep_apply, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hc.equivariant, Matrix.one_mul, Matrix.mul_one]
  invariant := hc.invariant

/-- **The class of a block sum of symbols is the sum of the classes.** -/
theorem IsProperSymbol.symbolClass_fromBlocks {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype κ'] [DecidableEq κ'] {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
    {c' : X → Matrix κ' ι' ℂ} (hc : IsProperSymbol ρ π c q) (hc' : IsProperSymbol ρ' π' c' q)
    (hρ : Continuous ρ) (hπ : Continuous π) (hρ' : Continuous ρ') (hπ' : Continuous π') :
    (hc.fromBlocks hc').symbolClass (continuous_blockRep hρ hρ') (continuous_blockRep hπ hπ') =
      hc.symbolClass hρ hπ + hc'.symbolClass hρ' hπ' := by
  have e₁ := hc.isIdempotentElem_graphProjection
  have e₂ := hc'.isIdempotentElem_graphProjection
  have key : idemClass _ (blockRep (blockRep ρ ρ') (blockRep π π'))
      (continuous_blockRep (continuous_blockRep hρ hρ') (continuous_blockRep hπ hπ'))
      (hc.fromBlocks hc').graphProjection (hc.fromBlocks hc').isIdempotentElem_graphProjection
      (hc.fromBlocks hc').intertwines_graphProjection =
      idemClass _ (blockRep ρ π) (continuous_blockRep hρ hπ) hc.graphProjection e₁
          hc.intertwines_graphProjection +
        idemClass _ (blockRep ρ' π') (continuous_blockRep hρ' hπ') hc'.graphProjection e₂
          hc'.intertwines_graphProjection := by
    rw [← idemClass_fromBlocks (continuous_blockRep hρ hπ) (continuous_blockRep hρ' hπ') e₁ e₂
      hc.intertwines_graphProjection hc'.intertwines_graphProjection]
    refine idemClass_congr _ _ _ _ _ _ ?_
    have h := idemEquiv_submatrix (σ := onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ))
        fun _ => continuous_id) (ρ := blockRep (blockRep ρ ρ') (blockRep π π'))
      (Equiv.sumSumSumComm ι κ ι' κ') (hc.fromBlocks hc').isIdempotentElem_graphProjection
      (hc.fromBlocks hc').intertwines_graphProjection
    have hr : (fun g => (blockRep (blockRep ρ ρ') (blockRep π π') g).submatrix
        (Equiv.sumSumSumComm ι κ ι' κ') (Equiv.sumSumSumComm ι κ ι' κ')) =
          fun g => blockRep (blockRep ρ π) (blockRep ρ' π') g := funext fun g => by
      ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Equiv.sumSumSumComm]
    have hm : (hc.fromBlocks hc').graphProjection.submatrix (Equiv.sumSumSumComm ι κ ι' κ')
        (Equiv.sumSumSumComm ι κ ι' κ') =
          Matrix.fromBlocks hc.graphProjection 0 0 hc'.graphProjection := by
      refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
      induction z using OnePoint.rec <;> rcases a with (i | i) | (i | i) <;>
        rcases b with (j | j) | (j | j) <;>
          simp [Equiv.sumSumSumComm, IsProperSymbol.graphValue, Matrix.one_apply]
    rw [hr, hm] at h
    exact h
  have hone : idemClass (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (blockRep π π') (continuous_blockRep hπ hπ') 1 IsIdempotentElem.one intertwines_one =
      idemClass _ π hπ 1 IsIdempotentElem.one intertwines_one +
        idemClass _ π' hπ' 1 IsIdempotentElem.one intertwines_one := by
    rw [← idemClass_fromBlocks hπ hπ' _ _ intertwines_one intertwines_one]
    exact idemClass_of_eq _ _ _ _ _ fromBlocks_one.symm
  simp only [IsProperSymbol.symbolClass, key, hone]
  abel

omit [TopologicalSpace G] [MulAction G X] [ContinuousConstSMul G X] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] in
/-- Signs on the two summands. -/
theorem fromBlocks_signs_mul {R : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    Matrix.fromBlocks (1 : Matrix ι ι R) 0 0 (-1 : Matrix κ κ R) * Matrix.fromBlocks A B C D *
        Matrix.fromBlocks (1 : Matrix ι ι R) 0 0 (-1 : Matrix κ κ R) =
      Matrix.fromBlocks A (-B) (-C) D := by
  simp [fromBlocks_multiply]

/-- **The adjoint of a symbol has the opposite class.** -/
theorem IsProperSymbol.symbolClass_adjoint (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ)
    (hπ : Continuous π) : hc.adjoint.symbolClass hπ hρ = -hc.symbolClass hρ hπ := by
  set σ := onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  set P := hc.graphProjection
  have hP := hc.isIdempotentElem_graphProjection
  have hPi := hc.intertwines_graphProjection
  have hP' : IsIdempotentElem (1 - P) := hP.one_sub
  have hP'i : Intertwines σ (blockRep ρ π) (blockRep ρ π) (1 - P) := hPi.one_sub
  -- the complement is the graph of the adjoint
  have hcompl : idemClass σ (blockRep ρ π) (continuous_blockRep hρ hπ) (1 - P) hP' hP'i =
      idemClass σ (blockRep π ρ) (continuous_blockRep hπ hρ) hc.adjoint.graphProjection
        hc.adjoint.isIdempotentElem_graphProjection hc.adjoint.intertwines_graphProjection := by
    set w : Matrix (ι ⊕ κ) (κ ⊕ ι) ℂ :=
      Matrix.fromBlocks 0 1 (-1) 0
    set w' : Matrix (κ ⊕ ι) (ι ⊕ κ) ℂ :=
      Matrix.fromBlocks 0 (-1) 1 0
    have hw : ∀ g, blockRep ρ π g * w = w * blockRep π ρ g := fun g => by
      simp [w, fromBlocks_multiply]
    have hw' : ∀ g, blockRep π ρ g * w' = w' * blockRep ρ π g := fun g => by
      simp [w', fromBlocks_multiply]
    refine idemClass_congr _ _ _ _ _ _ ((IdemEquiv.of_conj
      (w := w.map (algebraMap ℂ C(OnePoint X, ℂ))) (w' := w'.map (algebraMap ℂ C(OnePoint X, ℂ)))
      (intertwines_map_algebraMap hw) (intertwines_map_algebraMap hw') ?_ ?_
      hc.adjoint.isIdempotentElem_graphProjection hc.adjoint.intertwines_graphProjection ?_).symm)
    · rw [← Matrix.map_mul, show w' * w = 1 by simp [w, w', fromBlocks_multiply, fromBlocks_one],
        Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, show w * w' = 1 by simp [w, w', fromBlocks_multiply, fromBlocks_one],
        Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
    have e : w * hc.adjoint.graphProjection.map (evalHom z) =
        (1 - P.map (evalHom z)) * w := by
      induction z using OnePoint.rec with
      | infty =>
        simp [IsProperSymbol.map_evalHom_infty, P, w, Matrix.sub_mul, fromBlocks_multiply]
        rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
        simp
      | coe x =>
        have hne : ((1 + q x : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (by linarith [hc.nonneg x])
        have h1 : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) - IsProperSymbol.graphValue c q x =
            ((1 + q x : ℝ) : ℂ)⁻¹ •
              Matrix.fromBlocks ((q x : ℂ) • 1) (-(c x)ᴴ) (-(c x)) 1 := by
          refine (smul_right_injective _ hne) ?_
          simp only [IsProperSymbol.graphValue, smul_smul, mul_inv_cancel₀ hne,
            one_smul, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg,
            fromBlocks_add]
          have hne' : (1 + (q x : ℂ)) ≠ 0 := by exact_mod_cast hne
          push_cast
          simp only [fromBlocks_inj]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (match_scalars <;> field_simp <;> ring)
        rw [IsProperSymbol.map_evalHom_coe, IsProperSymbol.map_evalHom_coe, h1]
        simp [w, IsProperSymbol.graphValue, Matrix.mul_smul, fromBlocks_multiply]
    have e' : w * hc.adjoint.graphProjection.map (evalHom z) =
        (1 - P).map (evalHom z) * w := by
      rw [e, Matrix.map_sub (evalHom z) (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    simpa [Matrix.mul_apply] using congrFun (congrFun e' a) b
  -- the projection and its complement make one
  have hsum : idemClass σ (blockRep ρ π) (continuous_blockRep hρ hπ) P hP hPi +
      idemClass σ (blockRep ρ π) (continuous_blockRep hρ hπ) (1 - P) hP' hP'i =
        idemClass σ ρ hρ 1 IsIdempotentElem.one intertwines_one +
          idemClass σ π hπ 1 IsIdempotentElem.one intertwines_one := by
    rw [← idemClass_fromBlocks hρ hπ _ _ intertwines_one intertwines_one,
      ← idemClass_fromBlocks _ _ hP hP' hPi hP'i]
    refine (idemClass_congr _ (continuous_blockRep hρ hπ) _ IsIdempotentElem.one _ intertwines_one
      (idemEquiv_add_complement hP hPi)).trans ?_
    exact idemClass_of_eq _ _ _ _ _ fromBlocks_one.symm
  show idemClass σ (blockRep π ρ) (continuous_blockRep hπ hρ) hc.adjoint.graphProjection
      hc.adjoint.isIdempotentElem_graphProjection hc.adjoint.intertwines_graphProjection -
      idemClass σ ρ hρ 1 IsIdempotentElem.one intertwines_one =
    -(idemClass σ (blockRep ρ π) (continuous_blockRep hρ hπ) P hP hPi -
      idemClass σ π hπ 1 IsIdempotentElem.one intertwines_one)
  rw [← hcompl]
  rw [← sub_eq_zero] at hsum ⊢
  rw [← hsum]
  abel

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- **A multiple of a symbol has the product of the classes.** -/
theorem IsProperSymbol.symbolClass_kronecker (W : G →* Matrix F F ℂ) (hW : Continuous W)
    (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ) (hπ : Continuous π) :
    (hc.kronecker W).symbolClass (continuous_tensorRep hρ hW) (continuous_tensorRep hπ hW) =
      exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (hc.symbolClass hρ hπ)
        (repClass W hW) := by
  set σ := onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id
  simp only [IsProperSymbol.symbolClass, exteriorMul, repClass, map_sub, AddMonoidHom.sub_apply,
    k0Product_idemClass]
  congr 1
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have h := idemEquiv_submatrix (σ := σ) (ρ := blockRep (tensorRep ρ W) (tensorRep π W))
      (Equiv.sumProdDistrib ι κ F) (hc.kronecker W).isIdempotentElem_graphProjection
      (hc.kronecker W).intertwines_graphProjection
    have hr : (fun g => (blockRep (tensorRep ρ W) (tensorRep π W) g).submatrix
        (Equiv.sumProdDistrib ι κ F) (Equiv.sumProdDistrib ι κ F)) =
          fun g => tensorRep (blockRep ρ π) W g := funext fun g => by
      ext ⟨i | i, s⟩ ⟨j | j, t⟩ <;> simp
    have hm : (hc.kronecker W).graphProjection.submatrix (Equiv.sumProdDistrib ι κ F)
        (Equiv.sumProdDistrib ι κ F) =
          tensorMatrix (scalarFun ℂ X) (constAlgHom (X := X)) hc.graphProjection
            (1 : Matrix F F ℂ) := by
      refine Matrix.ext fun a b => ContinuousMap.ext fun z => ?_
      obtain ⟨i, s⟩ := a
      obtain ⟨j, t⟩ := b
      induction z using OnePoint.rec <;> rcases i with i | i <;> rcases j with j | j <;>
        by_cases hst : s = t <;>
          simp [IsProperSymbol.graphValue, scalarFun, constAlgHom, Matrix.one_apply, hst,
            Ne.symm, mul_comm]
    rw [hr, hm] at h
    exact h
  · refine idemClass_congr _ _ _ _ _ _ ?_
    have hm : tensorMatrix (scalarFun ℂ X) (constAlgHom (X := X))
        (1 : Matrix κ κ C(OnePoint X, ℂ)) (1 : Matrix F F ℂ) = 1 := by
      ext a b
      simp [Matrix.one_apply, Prod.ext_iff, apply_ite]
      split_ifs <;> simp_all
    rw [hm]
    exact IdemEquiv.refl IsIdempotentElem.one intertwines_one

end Symbol

end KTheory

end
