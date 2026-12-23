import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Cartan
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Unipotent

/-!
# The contraction of the unipotent radical

Conjugation by a diagonal matrix with decreasing powers of a parameter contracts the unipotent
radical to the identity.  The Lie derivative along its vector field multiplies each entry above the
diagonal, and each generator, by its height.

## Main definitions

* `FurtherTheory.EquivariantSplitting.coneField`: the components of the vector field.

## Main results

* `FurtherTheory.EquivariantSplitting.cartanC_coordinate`,
  `FurtherTheory.EquivariantSplitting.cartanC_generator`: the Lie derivative on coordinates and
  generators.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  (hR : IsAlgebraicGroup R₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}

/-! ### Sums over roots -/

/-- A sum over the roots in the row of a root, up to its column. -/
theorem sum_row {M : Type*} [AddCommMonoid M] (a : Root n ℓ) (g : Root n ℓ → M)
    (hg : ∀ b : Root n ℓ, ¬(b.copy = a.copy ∧ b.row = a.row ∧ b.col ≤ a.col) → g b = 0) :
    ∑ b, g b = g a + ∑ j : {j : Fin n // a.row < j ∧ j < a.col}, g ⟨a.copy, a.row, j, j.2.1⟩ := by
  let e : Option {j : Fin n // a.row < j ∧ j < a.col} → Root n ℓ := fun o =>
    o.elim a fun j => ⟨a.copy, a.row, j, j.2.1⟩
  have he : Function.Injective e := by
    rintro (_ | j) (_ | j') h
    · rfl
    · exact absurd (congrArg Root.col h) j'.2.2.ne'
    · exact absurd (congrArg Root.col h) j.2.2.ne
    · exact congrArg some (Subtype.ext (congrArg Root.col h))
  have := Fintype.sum_of_injective e he (fun o => g (e o)) g (fun b hb => hg b fun h => hb ?_)
    fun _ => rfl
  · rw [← this, Fintype.sum_option]
    rfl
  · rcases h.2.2.eq_or_lt with h' | h'
    · exact ⟨none, Root.ext' h.1.symm h.2.1.symm h'.symm⟩
    · exact ⟨some ⟨b.col, h.2.1 ▸ b.row_lt_col, h'⟩, Root.ext' h.1.symm h.2.1.symm rfl⟩

/-- A sum over the roots in the column of a root, from its row on. -/
theorem sum_col {M : Type*} [AddCommMonoid M] (a : Root n ℓ) (g : Root n ℓ → M)
    (hg : ∀ b : Root n ℓ, ¬(b.copy = a.copy ∧ b.col = a.col ∧ a.row ≤ b.row) → g b = 0) :
    ∑ b, g b = g a + ∑ j : {j : Fin n // a.row < j ∧ j < a.col}, g ⟨a.copy, j, a.col, j.2.2⟩ := by
  let e : Option {j : Fin n // a.row < j ∧ j < a.col} → Root n ℓ := fun o =>
    o.elim a fun j => ⟨a.copy, j, a.col, j.2.2⟩
  have he : Function.Injective e := by
    rintro (_ | j) (_ | j') h
    · rfl
    · exact absurd (congrArg Root.row h) j'.2.1.ne
    · exact absurd (congrArg Root.row h) j.2.1.ne'
    · exact congrArg some (Subtype.ext (congrArg Root.row h))
  have := Fintype.sum_of_injective e he (fun o => g (e o)) g (fun b hb => hg b fun h => hb ?_)
    fun _ => rfl
  · rw [← this, Fintype.sum_option]
    rfl
  · rcases h.2.2.eq_or_lt with h' | h'
    · exact ⟨none, Root.ext' h.1.symm h' h.2.1.symm⟩
    · exact ⟨some ⟨b.row, h', h.2.1 ▸ b.row_lt_col⟩, Root.ext' h.1.symm rfl h.2.1.symm⟩

/-! ### The vector field -/

/-- The diagonal matrix with entries `0, 1, 2, …`, conjugated by a unipotent element. -/
def coneMat (u : unipotents G n ℓ) (k : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ :=
  borelMat n (u.1.2.1 k) * Matrix.diagonal (fun i : Fin n => (i : ℂ)) * borelMat n (u.1⁻¹.2.1 k)

theorem coneMat_mul (u : unipotents G n ℓ) (k : Fin ℓ) :
    coneMat u k * borelMat n (u.1.2.1 k) =
      borelMat n (u.1.2.1 k) * Matrix.diagonal fun i : Fin n => (i : ℂ) := by
  have h : borelMat n (u.1⁻¹.2.1 k) * borelMat n (u.1.2.1 k) = 1 := by
    rw [← map_mul]
    show borelMat n ((u.1.2.1 k)⁻¹ * u.1.2.1 k) = 1
    rw [inv_mul_cancel, map_one]
  rw [coneMat, mul_assoc, h, mul_one]

theorem coneMat_of_lt (u : unipotents G n ℓ) (k : Fin ℓ) {i j : Fin n} (h : j < i) :
    coneMat u k i j = 0 :=
  (((u.1.2.1 k).2.mul (Matrix.blockTriangular_diagonal _)).mul (u.1⁻¹.2.1 k).2) h

theorem coneMat_diag (u : unipotents G n ℓ) (k : Fin ℓ) (i : Fin n) : coneMat u k i i = i := by
  have h := congrFun (congrFun (coneMat_mul u k) i) i
  rw [Matrix.mul_diagonal, unipotents_diag, one_mul, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_, unipotents_diag,
    mul_one] at h
  · exact h
  · rcases lt_or_gt_of_ne hj with h | h
    · rw [coneMat_of_lt u k h, zero_mul]
    · rw [borelMat_of_lt _ h, mul_zero]

theorem coneMat_mem (k : Fin ℓ) (i j : Fin n) :
    (fun u : unipotents G n ℓ => coneMat u k i j) ∈ unipotentRing G n ℓ := by
  simp_rw [coneMat, Matrix.mul_apply (N := borelMat n _), Matrix.mul_diagonal]
  convert Subalgebra.sum_mem (unipotentRing G n ℓ) fun p (_ : p ∈ Finset.univ) =>
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (entry_mem_unipotentRing k i p)
      (const_mem_unipotentRing (p : ℂ))) (inv_entry_mem_unipotentRing k p j) using 1
  funext u
  simp

/-- The entries of `coneMat`, as regular functions. -/
def coneC (k : Fin ℓ) (i j : Fin n) : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring :=
  ⟨fun u => coneMat u k i j, coneMat_mem k i j⟩

/-- The components of the vector field of the contraction. -/
def coneField (a : Root n ℓ) : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring :=
  -coneC hR a.copy a.row a.col

/-- The entries of the matrices, as regular functions. -/
def entryC (k : Fin ℓ) (i j : Fin n) : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring :=
  ⟨fun u => borelMat n (u.1.2.1 k) i j, entry_mem_unipotentRing k i j⟩

/-- The derivative of a function that is affine along a root subgroup. -/
theorem lie_eq_of_affine (b : Root n ℓ) {f g : unipotents G n ℓ → ℂ}
    (h : ∀ t u, f (leftMove (rootSubgroup b t)⁻¹ u) = f u + t * g u) :
    (unipotentSpace (n := n) (ℓ := ℓ) hR).lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) b f =
      g := by
  refine curveDeriv_eq (c := fun t => (unipotentSpace (n := n) (ℓ := ℓ) hR).mapRep
    (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (rootSubgroup b t) f) fun φ => ?_
  have e : (fun t => φ ((unipotentSpace (n := n) (ℓ := ℓ) hR).mapRep
      (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (rootSubgroup b t) f)) =
      fun t => φ f + t * φ g := by
    funext t
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    exact congrArg φ (funext fun u => h t u)
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (φ g)).const_add (φ f)

/-- The elementary matrix of a root, in its copy. -/
def rootMat (b : Root n ℓ) (k : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ :=
  if k = b.copy then Matrix.single b.row b.col 1 else 0

theorem borelMat_rootSubgroup (b : Root n ℓ) (t : ℂ) (k : Fin ℓ) :
    borelMat n ((rootSubgroup (G := G) b t).2.1 k) = 1 + t • rootMat b k := by
  show borelMat n (Function.update (1 : Fin ℓ → borelSubgroup n) b.copy
    (borelTransvection b.row b.col b.row_lt_col t) k) = _
  by_cases hk : k = b.copy
  · subst hk
    rw [Function.update_self, rootMat, if_pos rfl, Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  · rw [Function.update_of_ne hk, rootMat, if_neg hk, smul_zero, add_zero, Pi.one_apply, map_one]

theorem coe_leftMove_rootSubgroup (b : Root n ℓ) (t : ℂ) (u : unipotents G n ℓ) :
    (leftMove (rootSubgroup b t) u).1 = rootSubgroup b t * u.1 := by
  rw [coe_leftMove, torusProj, MonoidHom.comp_apply, torusPart_rootSubgroup, map_one, inv_one,
    mul_one]

theorem rootMat_mul_apply (b : Root n ℓ) (k : Fin ℓ) (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (rootMat b k * M) i j = if b.copy = k ∧ b.row = i then M b.col j else 0 := by
  by_cases hk : k = b.copy
  · subst hk
    rw [rootMat, if_pos rfl]
    by_cases hi : b.row = i
    · subst hi
      simp
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hi), if_neg (by simp [hi])]
  · rw [rootMat, if_neg hk, if_neg (by simp [Ne.symm hk])]
    simp

theorem mul_rootMat_apply (b : Root n ℓ) (k : Fin ℓ) (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (M * rootMat b k) i j = if b.copy = k ∧ b.col = j then M i b.row else 0 := by
  by_cases hk : k = b.copy
  · subst hk
    rw [rootMat, if_pos rfl]
    by_cases hj : b.col = j
    · subst hj
      simp
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hj), if_neg (by simp [hj])]
  · rw [rootMat, if_neg hk, if_neg (by simp [Ne.symm hk])]
    simp

theorem lieC_entryC (b : Root n ℓ) (k : Fin ℓ) (i j : Fin n) :
    lieC b (entryC hR k i j) =
      -if b.copy = k ∧ b.row = i then entryC hR k b.col j else 0 := by
  refine Subtype.ext ((lie_eq_of_affine hR b (g := fun u =>
    -(rootMat b k * borelMat n (u.1.2.1 k)) i j) fun t u => ?_).trans (funext fun u => ?_))
  · have h : (leftMove (rootSubgroup b t)⁻¹ u).1.2.1 k =
        (rootSubgroup (G := G) b (-t)).2.1 k * u.1.2.1 k := by
      rw [rootSubgroup_inv, coe_leftMove_rootSubgroup]
      rfl
    show borelMat n ((leftMove (rootSubgroup b t)⁻¹ u).1.2.1 k) i j = _
    rw [h, map_mul, borelMat_rootSubgroup, add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, neg_mul, mul_neg]
    rfl
  · rw [rootMat_mul_apply]
    split_ifs <;> rfl

theorem lieC_coneField (a b : Root n ℓ) :
    lieC b (coneField hR a) =
      (if b.copy = a.copy ∧ b.row = a.row then coneC hR a.copy b.col a.col else 0) -
        if b.copy = a.copy ∧ b.col = a.col then coneC hR a.copy a.row b.row else 0 := by
  refine Subtype.ext ((lie_eq_of_affine hR b (g := fun u =>
    (rootMat b a.copy * coneMat u a.copy) a.row a.col -
      (coneMat u a.copy * rootMat b a.copy) a.row a.col) fun t u => ?_).trans (funext fun u => ?_))
  · have h₁ : (leftMove (rootSubgroup b t)⁻¹ u).1.2.1 a.copy =
        (rootSubgroup (G := G) b (-t)).2.1 a.copy * u.1.2.1 a.copy := by
      rw [rootSubgroup_inv, coe_leftMove_rootSubgroup]
      rfl
    have h₂ : (leftMove (rootSubgroup b t)⁻¹ u).1⁻¹.2.1 a.copy =
        u.1⁻¹.2.1 a.copy * (rootSubgroup (G := G) b t).2.1 a.copy := by
      rw [rootSubgroup_inv, coe_leftMove_rootSubgroup, mul_inv_rev, rootSubgroup_inv, neg_neg]
      rfl
    have h₃ : coneMat (leftMove (rootSubgroup b t)⁻¹ u) a.copy =
        (1 + -t • rootMat b a.copy) * coneMat u a.copy * (1 + t • rootMat b a.copy) := by
      rw [coneMat, h₁, h₂, map_mul, map_mul, borelMat_rootSubgroup, borelMat_rootSubgroup, coneMat]
      simp only [mul_assoc]
    have h₄ : rootMat b a.copy * coneMat u a.copy * rootMat b a.copy = 0 := by
      ext i j
      rw [mul_rootMat_apply]
      split_ifs with h
      · rw [rootMat_mul_apply, coneMat_of_lt u _ b.row_lt_col]
        simp
      · rfl
    have h₅ : coneMat (leftMove (rootSubgroup b t)⁻¹ u) a.copy = coneMat u a.copy -
        t • (rootMat b a.copy * coneMat u a.copy - coneMat u a.copy * rootMat b a.copy) := by
      rw [h₃, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, add_mul,
        Matrix.smul_mul, h₄]
      module
    show -coneMat (leftMove (rootSubgroup b t)⁻¹ u) a.copy a.row a.col =
      -coneMat u a.copy a.row a.col + _
    rw [h₅, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [rootMat_mul_apply, mul_rootMat_apply]
    split_ifs <;> rfl

/-- The height of a root, its distance from the diagonal. -/
def rootHeight (a : Root n ℓ) : ℕ :=
  a.col - a.row

theorem rootHeight_pos (a : Root n ℓ) : 0 < rootHeight a :=
  Nat.sub_pos_of_lt a.row_lt_col

theorem coe_rootHeight (a : Root n ℓ) : (rootHeight a : ℂ) = (a.col : ℕ) - (a.row : ℕ) := by
  rw [rootHeight, Nat.cast_sub (le_of_lt a.row_lt_col)]

/-- A sum over the roots of a row. -/
theorem sum_root_row {M : Type*} [AddCommMonoid M] (k : Fin ℓ) (i : Fin n) (g : Fin n → M) :
    (∑ b : Root n ℓ, if b.copy = k ∧ b.row = i then g b.col else 0) =
      ∑ q, if i < q then g q else 0 := by
  have h₁ := Fintype.sum_of_injective (fun q : {q // i < q} => (⟨k, i, q, q.2⟩ : Root n ℓ))
    (fun q q' h => Subtype.ext (congrArg Root.col h)) (fun q => g q)
    (fun b => if b.copy = k ∧ b.row = i then g b.col else 0)
    (fun b hb => if_neg fun h : b.copy = k ∧ b.row = i => hb ⟨⟨b.col, h.2 ▸ b.row_lt_col⟩,
      Root.ext' h.1.symm h.2.symm rfl⟩) (fun q => (if_pos ⟨rfl, rfl⟩).symm)
  have h₂ := Fintype.sum_of_injective (Subtype.val : {q // i < q} → Fin n)
    Subtype.val_injective (fun q => g q) (fun q => if i < q then g q else 0)
    (fun q hq => if_neg fun h => hq ⟨⟨q, h⟩, rfl⟩) (fun q => (if_pos q.2).symm)
  exact h₁.symm.trans h₂

/-- The Lie derivative multiplies an entry above the diagonal by its height. -/
theorem sum_coneField_lieC (a : Root n ℓ) :
    ∑ b, coneField hR b * lieC b (entryC hR a.copy a.row a.col) =
      (rootHeight a : ℂ) • entryC hR a.copy a.row a.col := by
  refine Subtype.ext (funext fun u => ?_)
  have h₁ : (∑ b, coneField hR b * lieC b (entryC hR a.copy a.row a.col)).1 u =
      ∑ b : Root n ℓ, if b.copy = a.copy ∧ b.row = a.row then
        coneMat u a.copy a.row b.col * borelMat n (u.1.2.1 a.copy) b.col a.col else 0 := by
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lieC_entryC]
    split_ifs with h
    · rw [← h.1, ← h.2]
      exact neg_mul_neg _ _
    · rw [neg_zero, mul_zero]
      rfl
  have h₂ := congrFun (congrFun (coneMat_mul u a.copy) a.row) a.col
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at h₂
  rw [h₁, sum_root_row a.copy a.row fun q =>
    coneMat u a.copy a.row q * borelMat n (u.1.2.1 a.copy) q a.col]
  have h₃ : ∀ q, coneMat u a.copy a.row q * borelMat n (u.1.2.1 a.copy) q a.col =
      (if a.row < q then coneMat u a.copy a.row q * borelMat n (u.1.2.1 a.copy) q a.col else 0) +
        if q = a.row then (a.row : ℂ) * borelMat n (u.1.2.1 a.copy) a.row a.col else 0 := by
    intro q
    rcases lt_trichotomy q a.row with h | rfl | h
    · rw [if_neg h.not_gt, if_neg h.ne, coneMat_of_lt u _ h, zero_mul, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, coneMat_diag, zero_add]
    · rw [if_pos h, if_neg h.ne', add_zero]
  rw [Finset.sum_congr rfl fun q _ => h₃ q, Finset.sum_add_distrib, Finset.sum_ite_eq' _ a.row,
    if_pos (Finset.mem_univ _)] at h₂
  show _ = (rootHeight a : ℂ) * borelMat n (u.1.2.1 a.copy) a.row a.col
  rw [coe_rootHeight]
  linear_combination h₂

theorem cartanC_coordinate (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    cartanC hρ (coneField hR) (mulC (entryC hR a.copy a.row a.col) m) =
      (rootHeight a : ℂ) • mulC (entryC hR a.copy a.row a.col) m +
        mulC (entryC hR a.copy a.row a.col) (cartanC hρ (coneField hR) m) := by
  rw [cartanC_mulC, sum_coneField_lieC]
  refine congrArg (· + _) (Subtype.ext (funext fun T => funext fun z => ?_))
  exact smul_assoc (rootHeight a : ℂ) (borelMat n (z.1.2.1 a.copy) a.row a.col) (m.1 T z)

/-- The differential of a component of the vector field. -/
theorem gradC_coneField (a : Root n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    gradC (coneField hR a) m = (rootHeight a : ℂ) • extC a m +
      ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
        (mulC (coneField hR ⟨a.copy, a.row, j, j.2.1⟩) (extC ⟨a.copy, j, a.col, j.2.2⟩ m) -
          mulC (coneField hR ⟨a.copy, j, a.col, j.2.2⟩) (extC ⟨a.copy, a.row, j, j.2.1⟩ m)) := by
  have hsub : ∀ (g g' : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
      (x : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W),
      mulC (g - g') x = mulC g x - mulC g' x := fun g g' x =>
    Subtype.ext (funext fun T => funext fun z => sub_smul _ _ _)
  have hneg : ∀ (g : (unipotentSpace (n := n) (ℓ := ℓ) hR).ring)
      (x : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W),
      mulC (-g) x = -mulC g x := fun g x =>
    Subtype.ext (funext fun T => funext fun z => neg_smul _ _)
  have hzero : ∀ x : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W, mulC 0 x = 0 := fun x =>
    Subtype.ext (funext fun T => funext fun z => zero_smul _ _)
  have hdiag : ∀ (i : Fin n) (x : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W),
      mulC (coneC hR a.copy i i) x = (i : ℂ) • x := fun i x =>
    Subtype.ext (funext fun T => funext fun z => by
      show coneMat z a.copy i i • x.1 T z = _
      rw [coneMat_diag]
      rfl)
  have hlow : ∀ {i j : Fin n}, j < i → coneC hR a.copy i j = 0 := fun h =>
    Subtype.ext (funext fun u => coneMat_of_lt u a.copy h)
  simp only [gradC_apply, lieC_coneField, hsub, map_sub, Finset.sum_sub_distrib]
  rw [sum_row a _ fun b hb => ?_, sum_col a _ fun b hb => ?_]
  · simp only [and_self, if_true, hdiag, map_smul, extC_mulC, coneField, hneg,
      Finset.sum_neg_distrib, coe_rootHeight]
    module
  · split_ifs with h
    · rw [hlow (not_le.1 fun h' => hb ⟨h.1, h.2, h'⟩), hzero, map_zero]
    · rw [hzero, map_zero]
  · split_ifs with h
    · rw [hlow (not_le.1 fun h' => hb ⟨h.1, h.2, h'⟩), hzero, map_zero]
    · rw [hzero, map_zero]

theorem cartanC_generator (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) hR).cochains W) :
    cartanC hρ (coneField hR) (extC a m) =
      (rootHeight a : ℂ) • extC a m + extC a (cartanC hρ (coneField hR) m) := by
  rw [cartanC_extC, gradC_coneField, add_sub_cancel_right]

end FurtherTheory.EquivariantSplitting
