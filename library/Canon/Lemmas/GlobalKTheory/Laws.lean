import Canon.Lemmas.GlobalKTheory.Connective

/-!
# The algebraic laws of the action and of the multiplication

Associativity, unitality, equivariance and commutativity of the multiplication of the spaces
`C(Sym(ℂⁿ), Sⁿ)`, and the behaviour of the unit points.
-/

open scoped OnePoint Matrix

noncomputable section

namespace GlobalKTheory

open Config

variable {n m p k l : ℕ}

/-- Labelled configurations agree when they agree at the finite labels. -/
theorem level_ext {E F : Level n}
    (h : ∀ w : Fin n → ℝ, E.space (w : OnePoint (Fin n → ℝ)) = F.space (w : OnePoint (Fin n → ℝ))) :
    E = F :=
  ext_off_base fun b hb => by
    induction b using OnePoint.rec with
    | infty => exact absurd rfl hb
    | coe w => exact h w

/-- The value of the action at a finite label. -/
theorem space_levelAct (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) (w : Fin n → ℝ) :
    (levelAct A E).space (w : OnePoint (Fin n → ℝ)) =
      (E.space ((A.1ᵀ *ᵥ w : Fin n → ℝ) : OnePoint (Fin n → ℝ))).map
        (Fock.act A.1).toLinearMap := rfl

/-- The value of the multiplication at a finite label. -/
theorem space_levelMul (h : n + m = k) (E : Level n) (F : Level m) (w : Fin k → ℝ) :
    (levelMul h E F).space (w : OnePoint (Fin k → ℝ)) =
      subspaceProduct h (E.space ((w ∘ Fock.inlIdx h : Fin n → ℝ) : OnePoint (Fin n → ℝ)))
        (F.space ((w ∘ Fock.inrIdx h : Fin m → ℝ) : OnePoint (Fin m → ℝ))) := rfl

/-- The empty configuration has only zero members. -/
theorem space_empty (w : OnePoint (Fin n → ℝ)) :
    (levelBase n).space w = ⊥ := rfl

/-- The identity acts as the identity. -/
theorem levelAct_one (E : Level n) : levelAct 1 E = E := level_ext fun w => by
  rw [space_levelAct, Submonoid.coe_one, Fock.act_one, Matrix.transpose_one, Matrix.one_mulVec]
  exact Submodule.map_id _

/-- The action respects products. -/
theorem levelAct_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) :
    levelAct (A * B) E = levelAct A (levelAct B E) := level_ext fun w => by
  rw [space_levelAct, space_levelAct, space_levelAct, Submonoid.coe_mul, Fock.act_mul,
    Matrix.transpose_mul, ← Matrix.mulVec_mulVec, ← Submodule.map_comp]
  rfl

/-- The basepoint is fixed. -/
theorem levelAct_empty (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    levelAct A (levelBase n) = levelBase n :=
  level_ext fun w => by rw [space_levelAct, space_empty, Submodule.map_bot, space_empty]

/-- Multiplying by the basepoint gives the basepoint. -/
theorem levelMul_empty (h : n + m = k) (E : Level n) (F : Level m) :
    levelMul h (levelBase n) F = levelBase k ∧
      levelMul h E (levelBase m) = levelBase k :=
  ⟨level_ext fun w => by
      rw [space_levelMul, space_empty, space_empty, subspaceProduct, Submodule.map_bot,
        Submodule.bot_mul],
    level_ext fun w => by
      rw [space_levelMul, space_empty, space_empty, subspaceProduct, Submodule.map_bot,
        Submodule.mul_bot]⟩

/-- The image of a product of subspaces under an algebra map. -/
theorem map_subspaceProduct {q : ℕ} (φ : Fock k →ₐ[ℂ] Fock q) (h : n + m = k)
    (S : Submodule ℂ (Fock n)) (T : Submodule ℂ (Fock m)) :
    (subspaceProduct h S T).map φ.toLinearMap =
      S.map (φ.comp (Fock.incl (Fock.inlIdx h))).toLinearMap *
        T.map (φ.comp (Fock.incl (Fock.inrIdx h))).toLinearMap := by
  rw [subspaceProduct, Submodule.map_mul, ← Submodule.map_comp, ← Submodule.map_comp]
  rfl

/-- The multiplication is equivariant for block sums. -/
theorem levelMul_equivariant (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (E : Level n) (F : Level m) :
    levelMul h (levelAct A E) (levelAct B F) = levelAct C (levelMul h E F) :=
  level_ext fun w => by
    obtain ⟨h1, h2⟩ := Fock.act_comp_incl h hC
    obtain ⟨h3, h4⟩ := Fock.block_mulVec h hC w
    simp only [space_levelMul, space_levelAct, h3, h4, map_subspaceProduct, h1, h2]
    rw [subspaceProduct, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl

/-- The multiplication is associative. -/
theorem levelMul_assoc (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l) (E : Level n)
    (F : Level m) (G : Level p) :
    levelMul h₂ (levelMul h₁ E F) G = levelMul h₃ E (levelMul rfl F G) :=
  level_ext fun w => by
    have e1 : Fock.inlIdx h₂ ∘ Fock.inlIdx h₁ = Fock.inlIdx h₃ := funext fun i => Fin.ext (by
      simp [Fock.inlIdx])
    have e2 : Fock.inlIdx h₂ ∘ Fock.inrIdx h₁ = Fock.inrIdx h₃ ∘ Fock.inlIdx rfl :=
      funext fun i => Fin.ext (by simp [Fock.inlIdx, Fock.inrIdx])
    have e3 : Fock.inrIdx h₂ = Fock.inrIdx h₃ ∘ Fock.inrIdx rfl :=
      funext fun i => Fin.ext (by simp [Fock.inrIdx]; omega)
    simp only [space_levelMul]
    conv_lhs => rw [subspaceProduct, map_subspaceProduct]
    conv_rhs => rw [subspaceProduct, map_subspaceProduct]
    simp only [Fock.incl_comp_incl, e1, e2, ← e3, Function.comp_assoc, mul_assoc]

/-- The value of a unit point at a finite label. -/
theorem space_unitPoint (v w : Fin n → ℝ) :
    (unitPoint n (v : OnePoint (Fin n → ℝ))).space (w : OnePoint (Fin n → ℝ)) =
      if w = v then ℂ ∙ (1 : Fock n) else ⊥ := by
  classical
  show (if _ then _ else _) = _
  simp [OnePoint.coe_ne_infty]

/-- The unit point at `∞` is the basepoint. -/
theorem unitPoint_infty : unitPoint n (∞ : OnePoint (Fin n → ℝ)) = levelBase n :=
  level_ext fun w => by
    classical
    show (if _ then _ else _) = _
    simp [space_empty]

/-- The subspace spanned by `1` is carried to the one spanned by `1`. -/
theorem map_span_one (φ : Fock n →ₐ[ℂ] Fock k) :
    (ℂ ∙ (1 : Fock n)).map φ.toLinearMap = 1 := by
  rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply, map_one,
    Submodule.one_eq_span]

/-- The orthogonal group moves unit points by its action on the sphere. -/
theorem levelAct_unitPoint (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : OnePoint (Fin n → ℝ)) :
    levelAct A (unitPoint n v) = unitPoint n (OnePoint.map (A.1 *ᵥ ·) v) := by
  induction v using OnePoint.rec with
  | infty =>
    show levelAct A (unitPoint n ∞) = unitPoint n ∞
    rw [unitPoint_infty, levelAct_empty]
  | coe v =>
    refine level_ext fun w => ?_
    show _ = (unitPoint n ((A.1 *ᵥ v : Fin n → ℝ) : OnePoint (Fin n → ℝ))).space _
    rw [space_levelAct, space_unitPoint, space_unitPoint]
    have h1 : A.1ᵀ *ᵥ w = v ↔ w = A.1 *ᵥ v := by
      constructor <;> rintro rfl
      · rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2,
          Matrix.one_mulVec]
      · rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2,
          Matrix.one_mulVec]
    by_cases hw : w = A.1 *ᵥ v
    · rw [if_pos (h1.2 hw), if_pos hw, map_span_one, Submodule.one_eq_span]
    · rw [if_neg (mt h1.1 hw), if_neg hw, Submodule.map_bot]

/-- The product of unit points is the unit point of the join. -/
theorem levelMul_unitPoint (h : n + m = k) (u : OnePoint (Fin n → ℝ)) (v : OnePoint (Fin m → ℝ)) :
    levelMul h (unitPoint n u) (unitPoint m v) =
      unitPoint k (OrthogonalSpectrum.sphereJoin h u v) := by
  induction u using OnePoint.rec with
  | infty =>
    show _ = unitPoint k ∞
    rw [unitPoint_infty, unitPoint_infty, (levelMul_empty h (levelBase n) _).1]
  | coe u =>
    induction v using OnePoint.rec with
    | infty =>
      show _ = unitPoint k ∞
      rw [unitPoint_infty, unitPoint_infty, (levelMul_empty h _ (levelBase m)).2]
    | coe v =>
      refine level_ext fun w => ?_
      show _ = (unitPoint k ((Fin.append u v ∘ Fin.cast h.symm : Fin k → ℝ) :
        OnePoint (Fin k → ℝ))).space _
      rw [space_levelMul, space_unitPoint, space_unitPoint, space_unitPoint]
      have hsplit : w = Fin.append u v ∘ Fin.cast h.symm ↔
          w ∘ Fock.inlIdx h = u ∧ w ∘ Fock.inrIdx h = v := by
        subst h
        constructor
        · rintro rfl
          exact ⟨funext fun a => Fin.append_left u v a, funext fun b => Fin.append_right u v b⟩
        · rintro ⟨rfl, rfl⟩
          funext i
          exact (congrFun (Fin.append_castAdd_natAdd (f := w)) i).symm
      by_cases hw : w = Fin.append u v ∘ Fin.cast h.symm
      · rw [if_pos hw, if_pos (hsplit.1 hw).1, if_pos (hsplit.1 hw).2, subspaceProduct,
          map_span_one, map_span_one, one_mul, Submodule.one_eq_span]
      · rw [if_neg hw]
        by_cases hu : w ∘ Fock.inlIdx h = u
        · rw [if_neg fun hv => hw (hsplit.2 ⟨hu, hv⟩), subspaceProduct, Submodule.map_bot,
            Submodule.mul_bot]
        · rw [if_neg hu, subspaceProduct, Submodule.map_bot, Submodule.bot_mul]

/-- A continuous pairing composed with a continuous map in its second variable. -/
theorem continuous_pairing_right {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (μ : A → B → C) (u : D → B)
    (hμ : Continuous fun x : A × B => μ x.1 x.2) (hu : Continuous u) :
    Continuous fun x : A × D => μ x.1 (u x.2) :=
  hμ.comp (continuous_fst.prodMk (hu.comp continuous_snd))

/-- Multiplication by unit points is continuous. -/
theorem continuous_levelMul_unitPoint (h : n + m = k) :
    Continuous fun x : Level n × OnePoint (Fin m → ℝ) => levelMul h x.1 (unitPoint m x.2) :=
  continuous_pairing_right (levelMul h) (unitPoint m) (continuous_levelMul h)
    (continuous_unitPoint m)

/-- The unit is a left unit. -/
theorem levelMul_unit_left (E : Level n) :
    levelMul (Nat.zero_add n) (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) E = E :=
  level_ext fun w => by
    have e : Fock.inrIdx (Nat.zero_add n) = id := funext fun i => Fin.ext (by simp [Fock.inrIdx])
    rw [space_levelMul, space_unitPoint, if_pos (Subsingleton.elim _ _), subspaceProduct,
      map_span_one, one_mul, e, Fock.incl_id]
    exact Submodule.map_id _

/-- The unit is a right unit. -/
theorem levelMul_unit_right (E : Level n) :
    levelMul (Nat.add_zero n) E (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = E :=
  level_ext fun w => by
    have e : Fock.inlIdx (Nat.add_zero n) = id := funext fun i => Fin.ext (by simp [Fock.inlIdx])
    rw [space_levelMul, space_unitPoint, if_pos (Subsingleton.elim _ _), subspaceProduct,
      map_span_one, mul_one, e, Fock.incl_id]
    exact Submodule.map_id _

/-- A permutation that exchanges the two blocks exchanges the two factors. -/
theorem levelMul_comm (h : n + m = k) (h' : m + n = k) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (π : Equiv.Perm (Fin k)) (hC : (C : Matrix (Fin k) (Fin k) ℝ) = π.permMatrix ℝ)
    (hl : π ∘ Fock.inlIdx h = Fock.inrIdx h') (hr : π ∘ Fock.inrIdx h = Fock.inlIdx h')
    (E : Level n) (F : Level m) : levelMul h E F = levelAct C (levelMul h' F E) :=
  level_ext fun w => by
    have e1 : π.symm ∘ Fock.inlIdx h' = Fock.inrIdx h := by
      rw [← hr, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
    have e2 : π.symm ∘ Fock.inrIdx h' = Fock.inlIdx h := by
      rw [← hl, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
    rw [space_levelAct, space_levelMul, space_levelMul, map_subspaceProduct, hC,
      Fock.transpose_permMatrix_mulVec, Fock.act_permMatrix]
    simp only [Function.comp_assoc, e1, e2, Fock.incl_comp_incl]
    exact mul_comm _ _

end GlobalKTheory
