import Canon.Lemmas.FurtherTheory.LinkAugmentation.Abelian

/-!
# Augmentations of a link along a braid word

The values of the cords and the two matrices of a word, evaluated along the word. Multiplying the
strands by units changes them by conjugation.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv

variable {K : Type*} [Field K] {n : ℕ}

/-- The values of the cords after a braid word. -/
def moved (w : List (Fin (n - 1) × Bool)) (μ : Fin n → Kˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K) (q : {q : Fin n × Fin n // q.1 ≠ q.2}) : K :=
  values μ a (homologyBraidAction K n w (homologyCord K q.1.1 q.1.2))

/-- The matrix `Φ^L` of a word at the values `μ`, `a`. -/
def leftVal (w : List (Fin (n - 1) × Bool)) (μ : Fin n → Kˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K) : Matrix (Fin n) (Fin n) K :=
  (homologyLeftMatrix K n w).map (values μ a)

/-- The matrix `Φ^R` of a word at the values `μ`, `a`. -/
def rightVal (w : List (Fin (n - 1) × Bool)) (μ : Fin n → Kˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K) : Matrix (Fin n) (Fin n) K :=
  (homologyRightMatrix K n w).map (values μ a)

/-- The diagonal matrices with units on the diagonal. -/
def unitDiag : (Fin n → Kˣ) →* Matrix (Fin n) (Fin n) K where
  toFun v := Matrix.diagonal fun i => v i
  map_one' := by simp
  map_mul' u v := by simp

theorem unitDiag_mul_apply (v : Fin n → Kˣ) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (unitDiag v * M) i j = v i * M i j :=
  Matrix.diagonal_mul ..

theorem mul_unitDiag_apply (v : Fin n → Kˣ) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (M * unitDiag v) i j = M i j * v j :=
  Matrix.mul_diagonal ..

theorem unitDiag_inv_mul (v : Fin n → Kˣ) (M : Matrix (Fin n) (Fin n) K) :
    unitDiag v⁻¹ * (unitDiag v * M) = M := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

variable (μ : Fin n → Kˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K)

theorem values_comp (w : List (Fin (n - 1) × Bool)) :
    (values μ a).comp (homologyBraidAction K n w) = values (μ ∘ wordPerm w) (moved w μ a) :=
  homologyHom_ext (fun i j hij => by simp [homologyLift_cord _ _ _ hij, moved])
    fun i => by simp [homologyBraidAction_meridian]

theorem moved_nil : moved [] μ a = a := by
  funext q
  simp [moved, homologyBraidAction, homologyLift_cord _ _ _ q.2]

theorem wordPerm_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    wordPerm (w₁ ++ w₂) = wordPerm w₁ * wordPerm w₂ := by
  rw [wordPerm, show FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ from rfl, map_mul,
    map_mul]

theorem braid_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    homologyBraidAction K n (w₁ ++ w₂) =
        (homologyBraidAction K n w₁).comp (homologyBraidAction K n w₂) ∧
      homologyLeftMatrix K n (w₁ ++ w₂) =
        (homologyLeftMatrix K n w₂).map (homologyBraidAction K n w₁) * homologyLeftMatrix K n w₁ ∧
      homologyRightMatrix K n (w₁ ++ w₂) =
        homologyRightMatrix K n w₁ *
          (homologyRightMatrix K n w₂).map (homologyBraidAction K n w₁) := by
  induction w₁ with
  | nil => simp [homologyBraidAction, homologyLeftMatrix, homologyRightMatrix]
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [List.cons_append, homologyBraidAction, h₁, homologyBraidAction, AlgHom.comp_assoc]
    · rw [List.cons_append, homologyLeftMatrix, h₂, Matrix.map_mul, Matrix.map_map,
        ← AlgHom.coe_comp, homologyLeftMatrix, ← Matrix.mul_assoc, homologyBraidAction]
    · rw [List.cons_append, homologyRightMatrix, h₃, Matrix.map_mul, Matrix.map_map,
        ← AlgHom.coe_comp, homologyRightMatrix, Matrix.mul_assoc, homologyBraidAction]

theorem moved_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    moved (w₁ ++ w₂) μ a = moved w₂ (μ ∘ wordPerm w₁) (moved w₁ μ a) := by
  funext q
  rw [moved, (braid_append w₁ w₂).1, AlgHom.comp_apply, ← AlgHom.comp_apply, values_comp, moved]

theorem leftVal_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    leftVal (w₁ ++ w₂) μ a =
      leftVal w₂ (μ ∘ wordPerm w₁) (moved w₁ μ a) * leftVal w₁ μ a := by
  rw [leftVal, (braid_append w₁ w₂).2.1, Matrix.map_mul, Matrix.map_map, ← AlgHom.coe_comp,
    values_comp]
  rfl

theorem rightVal_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    rightVal (w₁ ++ w₂) μ a =
      rightVal w₁ μ a * rightVal w₂ (μ ∘ wordPerm w₁) (moved w₁ μ a) := by
  rw [rightVal, (braid_append w₁ w₂).2.2, Matrix.map_mul, Matrix.map_map, ← AlgHom.coe_comp,
    values_comp]
  rfl

/-- The matrix with the values `a` of the cords and the weight `x` above the diagonal. -/
abbrev cordVal (x : K) (μ : Fin n → Kˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K) :
    Matrix (Fin n) (Fin n) K :=
  linkMatrix x μ (fun i => x - μ i) a

theorem cordVal_injective (μ : Fin n → Kˣ) : Function.Injective (cordVal 1 μ) := by
  intro a b h
  funext q
  have h' := congrFun (congrFun h q.1.1) q.1.2
  simp only [linkMatrix, q.2, ↓reduceDIte, smul_eq_mul] at h'
  refine mul_left_cancel₀ ?_ h'
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.2 (Units.ne_zero _)

theorem cordVal_moved (w : List (Fin (n - 1) × Bool)) (x : Kˣ) :
    cordVal (x : K) (μ ∘ wordPerm w) (moved w μ a) =
      leftVal w μ a * cordVal (x : K) μ a * rightVal w μ a := by
  have h := linkMatrix_action (χ := values μ a) (μ := μ) (fun i => by simp) w x
  have hc : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, values μ a (homologyCord K p.1.1 p.1.2) = a p :=
    fun p => homologyLift_cord _ _ _ p.2
  simp only [hc] at h
  exact h

/-- The values of the cords with the strands multiplied by `v`. -/
def gauge (v : Fin n → Kˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K)
    (q : {q : Fin n × Fin n // q.1 ≠ q.2}) : K :=
  v q.1.1 * a q / v q.1.2

theorem cordVal_gauge (v : Fin n → Kˣ) (x : K) :
    cordVal x μ (gauge v a) = unitDiag v * cordVal x μ a * unitDiag v⁻¹ := by
  ext i j
  rw [mul_unitDiag_apply, unitDiag_mul_apply]
  by_cases hij : i = j
  · subst hij
    simp [linkMatrix]
    field_simp
  · simp [linkMatrix, hij, gauge]
    field_simp

theorem gauge_letter (v : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    moved [g] μ (gauge v a) = gauge (v ∘ swap (letterFst g.1) (letterSnd g.1)) (moved [g] μ a) ∧
      leftVal [g] μ (gauge v a) = unitDiag (v ∘ swap (letterFst g.1) (letterSnd g.1)) *
        leftVal [g] μ a * unitDiag v⁻¹ ∧
      rightVal [g] μ (gauge v a) = unitDiag v * rightVal [g] μ a *
        unitDiag (v ∘ swap (letterFst g.1) (letterSnd g.1))⁻¹ := by
  obtain ⟨k, b⟩ := g
  have hl : (letterSnd k : ℕ) = letterFst k + 1 := rfl
  generalize hk' : (letterFst k : Fin n) = k' at hl
  generalize hl' : (letterSnd k : Fin n) = l' at hl
  have hkl : k' < l' := Fin.lt_def.2 (by omega)
  have h := hkl.ne
  have h' := hkl.ne'
  have h'' := not_lt.2 hkl.le
  have side := strand_cases hl
  refine ⟨?_, ?_, ?_⟩
  · funext ⟨⟨i, j⟩, hij⟩
    simp only [moved, homologyBraidAction, AlgHom.comp_apply, AlgHom.id_apply, gauge,
      homologyLetterAction, homologyLift_cord _ _ _ hij, hk', hl']
    rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
    rcases side j with rfl | rfl | ⟨c₁, c₂, d₁, d₂, ⟨c₃, c₄, c₅, c₆⟩ | ⟨c₃, c₄, c₅, c₆⟩⟩ <;>
    cases b <;>
    first
      | exact absurd rfl hij
      | (simp [homologyCrossingImage, homologyInverseCrossingImage, homologyLift_cord, gauge,
          swap_apply_of_ne_of_ne, *] <;> field_simp)
  · ext i j
    rw [mul_unitDiag_apply, unitDiag_mul_apply]
    rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, -⟩ <;>
    rcases side j with rfl | rfl | ⟨c₁, c₂, d₁, d₂, -⟩ <;>
    cases b <;>
      (simp [leftVal, homologyLeftMatrix, homologyLetterLeft, blockMatrix, homologyLift_cord, gauge,
          swap_apply_of_ne_of_ne, *] <;> field_simp) <;> split_ifs with e <;> simp [e]
  · ext i j
    rw [mul_unitDiag_apply, unitDiag_mul_apply]
    rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, -⟩ <;>
    rcases side j with rfl | rfl | ⟨c₁, c₂, d₁, d₂, -⟩ <;>
    cases b <;>
      (simp [rightVal, homologyRightMatrix, homologyLetterRight, blockMatrix, homologyLift_cord,
          gauge, swap_apply_of_ne_of_ne, *] <;> field_simp) <;> split_ifs with e <;> simp [e]

theorem gauge_word (v : Fin n → Kˣ) (w : List (Fin (n - 1) × Bool)) :
    moved w μ (gauge v a) = gauge (v ∘ wordPerm w) (moved w μ a) ∧
      leftVal w μ (gauge v a) = unitDiag (v ∘ wordPerm w) * leftVal w μ a * unitDiag v⁻¹ ∧
      rightVal w μ (gauge v a) =
        unitDiag v * rightVal w μ a * unitDiag (v ∘ wordPerm w)⁻¹ := by
  induction w generalizing μ a v with
  | nil =>
    refine ⟨by simp [moved_nil, wordPerm_nil], ?_, ?_⟩ <;>
      simp [leftVal, rightVal, homologyLeftMatrix, homologyRightMatrix, wordPerm_nil,
        Matrix.map_one, ← map_mul]
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := gauge_letter μ a v g
    obtain ⟨i₁, i₂, i₃⟩ := ih (μ ∘ wordPerm [g]) (moved [g] μ a)
      (v ∘ swap (letterFst g.1) (letterSnd g.1))
    have hw : ⇑(wordPerm (g :: w)) = swap (letterFst g.1) (letterSnd g.1) ∘ wordPerm w :=
      congrArg DFunLike.coe (toPerm_cons g w)
    rw [hw, show g :: w = [g] ++ w from rfl, moved_append, leftVal_append, rightVal_append,
      moved_append, leftVal_append, rightVal_append, h₁, i₁, i₂, i₃, h₂, h₃]
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [mul_assoc, unitDiag_inv_mul, Function.comp_assoc]

/-- The two equations of matrices of an augmentation, with arbitrary longitudes `c` of the
strands. -/
def Solves (w : List (Fin (n - 1) × Bool)) (c μ : Fin n → Kˣ) (Q : Kˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K) : Prop :=
  cordVal (Q : K) μ a = unitDiag c * leftVal w μ a * cordVal 1 μ a ∧
    cordVal 1 μ a = cordVal (Q : K) μ a * rightVal w μ a * unitDiag c⁻¹

variable {μ a} {w : List (Fin (n - 1) × Bool)} {c : Fin n → Kˣ} {Q : Kˣ}

/-- A solution moves the cords by its longitudes. -/
theorem Solves.moved_eq (h : Solves w c μ Q a) (hμ : μ ∘ wordPerm w = μ) :
    moved w μ a = gauge c⁻¹ a := by
  have h₁ := cordVal_moved μ a w 1
  have h₂ : cordVal 1 μ (gauge c⁻¹ a) = leftVal w μ a * cordVal 1 μ a * rightVal w μ a := by
    have h₃ : cordVal 1 μ a * unitDiag c = cordVal (Q : K) μ a * rightVal w μ a := by
      conv_lhs => rw [h.2]
      rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [cordVal_gauge, inv_inv, mul_assoc, h₃, h.1]
    simp only [mul_assoc, unitDiag_inv_mul]
  rw [hμ, Units.val_one, ← h₂] at h₁
  exact cordVal_injective μ h₁

/-- If the braid preserves the meridians, the two equations of matrices are all conditions on an
augmentation. -/
theorem augments_iff_solves {lam : Fin n → Kˣ} (hμ : μ ∘ wordPerm w = μ) :
    Augments w lam μ Q a ↔ Solves w (linkLongitude w lam μ Q) μ Q a := by
  rw [Augments, comp_firstStrand (congrFun hμ)]
  refine ⟨fun h => h.2, fun h => ⟨fun q => ?_, h⟩⟩
  have h' := congrFun (h.moved_eq hμ) q
  rw [moved, gauge] at h'
  rw [h']
  simp
  field_simp

/-- Multiplying the strands by units changes the longitudes. -/
theorem Solves.gauge (h : Solves w c μ Q a) (v : Fin n → Kˣ) :
    Solves w (v * c / (v ∘ wordPerm w)) μ Q (gauge v a) := by
  obtain ⟨-, h₂, h₃⟩ := gauge_word μ a v w
  rw [Solves, cordVal_gauge, cordVal_gauge, h₂, h₃]
  constructor
  · conv_lhs => rw [h.1]
    simp only [div_eq_mul_inv, map_mul, mul_assoc, unitDiag_inv_mul]
  · conv_lhs => rw [h.2]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, map_mul, mul_assoc, unitDiag_inv_mul]

/-- Whether there is a solution depends on the longitudes through their products over the components
alone. -/
theorem exists_solves_of_prod_eq {c' : Fin n → Kˣ} (h : ∀ x,
    ∏ i with SameComponent w x i, c i = ∏ i with SameComponent w x i, c' i)
    (hs : ∃ a, Solves w c μ Q a) : ∃ a, Solves w c' μ Q a := by
  obtain ⟨v, hv⟩ := exists_coboundary_of_cycles (wordPerm w) (c / c') fun x => by
    simp only [Pi.div_apply, Finset.prod_div_distrib]
    rw [h x, div_self']
  obtain ⟨a, ha⟩ := hs
  refine ⟨_, (?_ : v * c / (v ∘ wordPerm w) = c') ▸ ha.gauge v⟩
  funext i
  simp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply, hv]
  rw [mul_div_mul_left_eq_div, div_div_cancel]

/-- A solution for `w₁ w₂` gives one for `w₂ w₁`: the cords are moved by `w₁`, and the meridians and
longitudes go with the strands. -/
theorem Solves.rotate {w₁ w₂ : List (Fin (n - 1) × Bool)} (h : Solves (w₁ ++ w₂) c μ Q a)
    (hμ : μ ∘ wordPerm (w₁ ++ w₂) = μ) :
    Solves (w₂ ++ w₁) (c ∘ wordPerm w₁) (μ ∘ wordPerm w₁) Q (moved w₁ μ a) := by
  have hm := h.moved_eq hμ
  obtain ⟨-, h₂, h₃⟩ := gauge_word μ a c⁻¹ w₁
  have e₁ : (μ ∘ wordPerm w₁) ∘ wordPerm w₂ = μ := by
    rw [Function.comp_assoc, ← Perm.coe_mul, ← wordPerm_append, hμ]
  have e₂ := cordVal_moved μ a w₁ 1
  have e₃ := cordVal_moved μ a w₁ Q
  rw [Units.val_one] at e₂
  rw [moved_append] at hm
  rw [Solves, e₂, e₃, leftVal_append, rightVal_append, e₁, hm, h₂, h₃]
  have h₄ := h.1
  have h₅ := h.2
  rw [leftVal_append] at h₄
  rw [rightVal_append] at h₅
  have hc : c⁻¹ ∘ wordPerm w₁ = (c ∘ wordPerm w₁)⁻¹ := rfl
  have hi : ∀ (v : Fin n → Kˣ) (M : Matrix (Fin n) (Fin n) K),
      unitDiag v * (unitDiag v⁻¹ * M) = M := fun v M => by simpa using unitDiag_inv_mul v⁻¹ M
  constructor
  · conv_lhs => rw [h₄]
    simp only [hc, inv_inv, mul_assoc, hi]
  · conv_lhs => rw [h₅]
    simp only [hc, inv_inv, mul_assoc]
    rw [← map_mul, mul_inv_cancel, map_one, mul_one]

end FurtherTheory.LinkAugmentation
