import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Transport
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The unipotent radical as a space

The unipotent radical `U` of `G × B^ℓ × T_sc`, the kernel of the projection to `G × T^ℓ × T_sc`, is
an affine space: its regular functions are the polynomials in the entries above the diagonal.  The
whole group acts on it, `U` by left translations and `G × T^ℓ × T_sc` by conjugation.

## Main definitions

* `FurtherTheory.EquivariantSplitting.torusPart`: the projection to `G × T^ℓ × T_sc`.
* `FurtherTheory.EquivariantSplitting.unipotentSpace`: the unipotent radical, with the action of the
  group.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The matrix of an element of the Borel subgroup. -/
def borelMat (n : ℕ) : borelSubgroup n →* Matrix (Fin n) (Fin n) ℂ :=
  (Units.coeHom _).comp (borelSubgroup n).subtype

theorem borelMat_of_lt (b : borelSubgroup n) {i j : Fin n} (h : j < i) : borelMat n b i j = 0 :=
  b.2 h

theorem borelMat_mul_diag (b c : borelSubgroup n) (i : Fin n) :
    borelMat n (b * c) i i = borelMat n b i i * borelMat n c i i := by
  rw [map_mul, Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_
  rcases lt_or_gt_of_ne hj with h | h
  · rw [borelMat_of_lt b h, zero_mul]
  · rw [borelMat_of_lt c h, mul_zero]

theorem borelMat_diag_mul_inv (b : borelSubgroup n) (i : Fin n) :
    borelMat n b i i * borelMat n b⁻¹ i i = 1 := by
  rw [← borelMat_mul_diag, mul_inv_cancel, map_one, Matrix.one_apply_eq]

/-- The diagonal of an upper triangular matrix. -/
def borelTorus (n : ℕ) : borelSubgroup n →* (Fin n → ℂˣ) where
  toFun b i := ⟨borelMat n b i i, borelMat n b⁻¹ i i, borelMat_diag_mul_inv b i, by
    rw [mul_comm, borelMat_diag_mul_inv]⟩
  map_one' := funext fun i => Units.ext (by simp)
  map_mul' b c := funext fun i => Units.ext (borelMat_mul_diag b c i)

@[simp] theorem coe_borelTorus (b : borelSubgroup n) (i : Fin n) :
    (borelTorus n b i : ℂ) = borelMat n b i i :=
  rfl

@[simp] theorem borelMat_borelDiag (c : Fin n → ℂˣ) :
    borelMat n (borelDiag c) = Matrix.diagonal fun i => (c i : ℂ) :=
  rfl

/-- The projection of `G × B^ℓ × T_sc` to `G × T^ℓ × T_sc`. -/
def torusPart : EquivGroup G n ℓ →* StrongGroup G n ℓ where
  toFun h := (h.1, fun k => borelTorus n (h.2.1 k), h.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun _ => map_one (borelTorus n)) rfl)
  map_mul' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => map_mul (borelTorus n) _ _) rfl)

@[simp] theorem torusPart_strongIncl (s : StrongGroup G n ℓ) :
    torusPart (strongIncl G n ℓ s) = s := by
  refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => Units.ext ?_) rfl)
  show borelMat n (borelDiag (s.2.1 k)) i i = _
  rw [borelMat_borelDiag, Matrix.diagonal_apply_eq]

@[simp] theorem torusPart_rootSubgroup (a : Root n ℓ) (t : ℂ) :
    torusPart (rootSubgroup (G := G) a t) = 1 := by
  refine Prod.ext rfl (Prod.ext (funext fun k => funext fun i => Units.ext ?_) rfl)
  show borelMat n (Function.update (1 : Fin ℓ → borelSubgroup n) a.copy
    (borelTransvection a.row a.col a.row_lt_col t) k) i i = 1
  by_cases hk : k = a.copy
  · subst hk
    have h : ¬(a.row = i ∧ a.col = i) := fun h => a.row_lt_col.ne (h.1.trans h.2.symm)
    rw [Function.update_self]
    show (Matrix.transvection a.row a.col t) i i = 1
    simp [Matrix.transvection, h]
  · rw [Function.update_of_ne hk, Pi.one_apply, map_one, Matrix.one_apply_eq]

/-- The unipotent radical of `G × B^ℓ × T_sc`. -/
abbrev unipotents (G : Type) [Group G] (n ℓ : ℕ) : Subgroup (EquivGroup G n ℓ) :=
  (torusPart (G := G) (n := n) (ℓ := ℓ)).ker

theorem unipotents_diag (u : unipotents G n ℓ) (k : Fin ℓ) (i : Fin n) :
    borelMat n (u.1.2.1 k) i i = 1 :=
  congrArg Units.val (congrFun (congrFun (congrArg (fun s => s.2.1) (MonoidHom.mem_ker.1 u.2)) k) i)

theorem unipotents_fst (u : unipotents G n ℓ) : u.1.1 = 1 :=
  congrArg Prod.fst (MonoidHom.mem_ker.1 u.2)

theorem unipotents_snd (u : unipotents G n ℓ) : u.1.2.2 = 1 :=
  congrArg (fun s => s.2.2) (MonoidHom.mem_ker.1 u.2)

/-- The polynomials in the entries above the diagonal. -/
def unipotentRing (G : Type) [Group G] (n ℓ : ℕ) : Subalgebra ℂ (unipotents G n ℓ → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun (a : Root n ℓ) u => borelMat n (u.1.2.1 a.copy) a.row a.col)

theorem entry_mem_unipotentRing (k : Fin ℓ) (i j : Fin n) :
    (fun u : unipotents G n ℓ => borelMat n (u.1.2.1 k) i j) ∈ unipotentRing G n ℓ := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact Algebra.subset_adjoin ⟨⟨k, i, j, h⟩, rfl⟩
  · simp_rw [unipotents_diag]
    exact (unipotentRing G n ℓ).one_mem
  · simp_rw [borelMat_of_lt _ h]
    exact (unipotentRing G n ℓ).zero_mem

omit [Group G] in
/-- A map to the group pulls back all regular functions once it does so for the generators. -/
theorem comp_mem_of_generators {Y : Type*} {R : Subalgebra ℂ (Y → ℂ)} {ψ : Y → EquivGroup G n ℓ}
    (h₀ : ∀ a ∈ R₀, (fun y => a (ψ y).1) ∈ R)
    (h₁ : ∀ k i j, (fun y => borelMat n ((ψ y).2.1 k) i j) ∈ R)
    (h₂ : ∀ k i, (fun y => (borelMat n ((ψ y).2.1 k) i i)⁻¹) ∈ R)
    (h₃ : ∀ f ∈ ({fun c => (c.1 : ℂ), fun c => (c.1 : ℂ)⁻¹, fun c => (c.2 : ℂ),
      fun c => (c.2 : ℂ)⁻¹} : Set (ℂˣ × ℂˣ → ℂ)), (fun y => f (ψ y).2.2) ∈ R)
    {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) : (fun y => f (ψ y)) ∈ R := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact h₀ a ha
    · exact h₁ p.1 p.2.1 p.2.2
    · exact h₂ p.1 p.2
    · rcases hx with rfl | rfl | rfl | rfl
      · exact h₃ (fun c => (c.1 : ℂ)) (by simp)
      · exact h₃ (fun c => (c.1 : ℂ)⁻¹) (by simp)
      · exact h₃ (fun c => (c.2 : ℂ)) (by simp)
      · exact h₃ (fun c => (c.2 : ℂ)⁻¹) (by simp)
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy

omit [Group G] in
theorem entry_mem_equivGroupRing (k : Fin ℓ) (i j : Fin n) :
    (fun h : EquivGroup G n ℓ => borelMat n (h.2.1 k) i j) ∈ equivGroupRing R₀ n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))

omit [Group G] in
theorem inv_entry_mem_equivGroupRing (k : Fin ℓ) (i : Fin n) :
    (fun h : EquivGroup G n ℓ => (borelMat n (h.2.1 k) i i)⁻¹) ∈ equivGroupRing R₀ n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, i), rfl⟩))

/-- The projection of the group to `G × T^ℓ × T_sc`, as a map to itself. -/
def torusProj : EquivGroup G n ℓ →* EquivGroup G n ℓ :=
  (strongIncl G n ℓ).comp torusPart

@[simp] theorem torusPart_torusProj (h : EquivGroup G n ℓ) :
    torusPart (torusProj h) = torusPart h :=
  torusPart_strongIncl _

theorem borelMat_torusProj_inv (h : EquivGroup G n ℓ) (k : Fin ℓ) :
    borelMat n ((torusProj h)⁻¹.2.1 k) =
      Matrix.diagonal fun i => (borelMat n (h.2.1 k) i i)⁻¹ := by
  rw [torusProj, MonoidHom.comp_apply, ← map_inv]
  exact (borelMat_borelDiag _).trans (congrArg _ (funext fun i => by
    simp [torusPart]))

/-- The left action of the group on its unipotent radical: left translations and conjugation. -/
def leftMove (h : EquivGroup G n ℓ) (u : unipotents G n ℓ) : unipotents G n ℓ :=
  ⟨h * u.1 * (torusProj h)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 u.2, map_inv,
      torusPart_torusProj, mul_one, mul_inv_cancel]⟩

theorem coe_leftMove (h : EquivGroup G n ℓ) (u : unipotents G n ℓ) :
    (leftMove h u).1 = h * u.1 * (torusProj h)⁻¹ :=
  rfl

/-- The right action of the group on its unipotent radical: right translations and conjugation. -/
def rightMove (h : EquivGroup G n ℓ) (u : unipotents G n ℓ) : unipotents G n ℓ :=
  ⟨(torusProj h)⁻¹ * u.1 * h, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 u.2, map_inv,
      torusPart_torusProj, mul_one, inv_mul_cancel]⟩

theorem coe_rightMove (h : EquivGroup G n ℓ) (u : unipotents G n ℓ) :
    (rightMove h u).1 = (torusProj h)⁻¹ * u.1 * h :=
  rfl

/-- The left action of the group on the unipotent radical is regular. -/
theorem leftMove_mem_prodRing {a : unipotents G n ℓ → ℂ} (ha : a ∈ unipotentRing G n ℓ) :
    (fun p : EquivGroup G n ℓ × unipotents G n ℓ => a (leftMove p.1 p.2)) ∈
      prodRing (equivGroupRing R₀ n ℓ) (unipotentRing G n ℓ) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have e : ∀ p : EquivGroup G n ℓ × unipotents G n ℓ,
        borelMat n ((leftMove p.1 p.2).1.2.1 a.copy) a.row a.col =
          (∑ j, borelMat n (p.1.2.1 a.copy) a.row j * borelMat n (p.2.1.2.1 a.copy) j a.col) *
            (borelMat n (p.1.2.1 a.copy) a.col a.col)⁻¹ := fun p => by
      have h : (leftMove p.1 p.2).1.2.1 a.copy =
          p.1.2.1 a.copy * p.2.1.2.1 a.copy * (torusProj p.1)⁻¹.2.1 a.copy := rfl
      rw [h, map_mul, map_mul, borelMat_torusProj_inv, Matrix.mul_diagonal, Matrix.mul_apply]
    simp_rw [e]
    have h := fun j => Subalgebra.mul_mem _
      (fst_mem_prodRing (R' := unipotentRing G n ℓ)
        (entry_mem_equivGroupRing (G := G) (R₀ := R₀) a.copy a.row j))
      (snd_mem_prodRing (R := equivGroupRing R₀ n ℓ)
        (entry_mem_unipotentRing (G := G) a.copy j a.col))
    convert Subalgebra.mul_mem _ (Subalgebra.sum_mem _ fun j (_ : j ∈ Finset.univ) => h j)
      (fst_mem_prodRing (R' := unipotentRing G n ℓ)
        (inv_entry_mem_equivGroupRing (G := G) (R₀ := R₀) a.copy a.col)) using 1
    funext p
    simp
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The right action of the group on the unipotent radical is regular. -/
theorem rightMove_mem_prodRing {a : unipotents G n ℓ → ℂ} (ha : a ∈ unipotentRing G n ℓ) :
    (fun p : EquivGroup G n ℓ × unipotents G n ℓ => a (rightMove p.1 p.2)) ∈
      prodRing (equivGroupRing R₀ n ℓ) (unipotentRing G n ℓ) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have e : ∀ p : EquivGroup G n ℓ × unipotents G n ℓ,
        borelMat n ((rightMove p.1 p.2).1.2.1 a.copy) a.row a.col =
          (borelMat n (p.1.2.1 a.copy) a.row a.row)⁻¹ *
          ∑ j, borelMat n (p.2.1.2.1 a.copy) a.row j * borelMat n (p.1.2.1 a.copy) j a.col :=
        fun p => by
      have h : (rightMove p.1 p.2).1.2.1 a.copy =
          (torusProj p.1)⁻¹.2.1 a.copy * p.2.1.2.1 a.copy * p.1.2.1 a.copy := rfl
      rw [h, mul_assoc, map_mul, map_mul, borelMat_torusProj_inv, Matrix.diagonal_mul,
        Matrix.mul_apply]
    simp_rw [e]
    have h := fun j => Subalgebra.mul_mem _
      (snd_mem_prodRing (R := equivGroupRing R₀ n ℓ)
        (entry_mem_unipotentRing (G := G) a.copy a.row j))
      (fst_mem_prodRing (R' := unipotentRing G n ℓ)
        (entry_mem_equivGroupRing (G := G) (R₀ := R₀) a.copy j a.col))
    convert Subalgebra.mul_mem _ (fst_mem_prodRing (R' := unipotentRing G n ℓ)
        (inv_entry_mem_equivGroupRing (G := G) (R₀ := R₀) a.copy a.row))
      (Subalgebra.sum_mem _ fun j (_ : j ∈ Finset.univ) => h j) using 1
    funext p
    simp
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The group that acts on a space is algebraic. -/
theorem _root_.MatrixFactorization.BorelSpace.isAlgebraic (S : BorelSpace G R₀ n ℓ) :
    IsAlgebraicGroup R₀ :=
  ⟨S.algebraic, S.regular_inv⟩

/-- The unipotent radical is an affine variety. -/
theorem isCoordinateRing_unipotentRing : IsCoordinateRing (unipotentRing G n ℓ) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    (fun u u' h => ?_) fun χ => ?_
  · refine Subtype.ext (Prod.ext ((unipotents_fst u).trans (unipotents_fst u').symm)
      (Prod.ext (funext fun k => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
        ((unipotents_snd u).trans (unipotents_snd u').symm)))
    show borelMat n (u.1.2.1 k) i j = borelMat n (u'.1.2.1 k) i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h _ ⟨⟨k, i, j, hij⟩, rfl⟩
    · rw [unipotents_diag, unipotents_diag]
    · rw [borelMat_of_lt _ hij, borelMat_of_lt _ hij]
  · let M (k : Fin ℓ) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => χ ⟨_, entry_mem_unipotentRing k i j⟩
    have hM (k : Fin ℓ) : (M k).BlockTriangular id := fun i j hij =>
      (congrArg χ (Subtype.ext (funext fun u => borelMat_of_lt _ hij))).trans (map_zero χ)
    have h1 (k : Fin ℓ) (i : Fin n) : M k i i = 1 :=
      (congrArg χ (Subtype.ext (funext fun u => unipotents_diag u k i))).trans (map_one χ)
    have hdet (k : Fin ℓ) : (M k).det ≠ 0 := by simp [Matrix.det_of_isUpperTriangular (hM k), h1]
    refine ⟨⟨(1, fun k => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (M k) (hdet k), hM k⟩, 1),
      MonoidHom.mem_ker.2 (Prod.ext rfl (Prod.ext (funext fun k => funext fun i =>
        Units.ext (h1 k i)) rfl))⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    rfl

/-- The unipotent radical, as a space with an action of the group. -/
abbrev unipotentSpace (hR : IsAlgebraicGroup R₀) : BorelSpace G R₀ n ℓ where
  Point := unipotents G n ℓ
  action :=
    { smul := leftMove
      one_smul := fun u => Subtype.ext (by
        show 1 * u.1 * (torusProj 1)⁻¹ = u.1
        simp)
      mul_smul := fun h h' u => Subtype.ext (by
        show h * h' * u.1 * (torusProj (h * h'))⁻¹ =
          h * (h' * u.1 * (torusProj h')⁻¹) * (torusProj h)⁻¹
        rw [map_mul]
        group) }
  ring := unipotentRing G n ℓ
  variety := isCoordinateRing_unipotentRing
  algebraic := hR.1
  regular_inv := hR.2
  regular_smul _ ha := leftMove_mem_prodRing ha

/-! ### Regularity of the inclusion and of the inversion -/

theorem const_mem_unipotentRing (c : ℂ) :
    (fun _ : unipotents G n ℓ => c) ∈ unipotentRing G n ℓ :=
  (unipotentRing G n ℓ).algebraMap_mem c

/-- The matrix of the inverse is the adjugate. -/
theorem borelMat_inv_unipotents (u : unipotents G n ℓ) (k : Fin ℓ) :
    borelMat n (u.1⁻¹.2.1 k) = (borelMat n (u.1.2.1 k)).adjugate := by
  have hd : (borelMat n (u.1.2.1 k)).det = 1 :=
    (Matrix.det_of_isUpperTriangular (u.1.2.1 k).2).trans
      (Finset.prod_eq_one fun i _ => unipotents_diag u k i)
  have h : borelMat n (u.1.2.1 k) * borelMat n (u.1⁻¹.2.1 k) = 1 := by
    rw [← map_mul]
    show borelMat n (u.1.2.1 k * (u.1.2.1 k)⁻¹) = 1
    rw [mul_inv_cancel, map_one]
  calc borelMat n (u.1⁻¹.2.1 k)
      = (borelMat n (u.1.2.1 k)).adjugate * borelMat n (u.1.2.1 k) * borelMat n (u.1⁻¹.2.1 k) := by
        rw [Matrix.adjugate_mul, hd, one_smul, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

theorem inv_entry_mem_unipotentRing (k : Fin ℓ) (i j : Fin n) :
    (fun u : unipotents G n ℓ => borelMat n (u.1⁻¹.2.1 k) i j) ∈ unipotentRing G n ℓ := by
  simp_rw [borelMat_inv_unipotents, Matrix.adjugate_apply, Matrix.det_apply]
  have h : ∀ (τ : Equiv.Perm (Fin n)) p, (fun u : unipotents G n ℓ =>
      (borelMat n (u.1.2.1 k)).updateRow j (Pi.single i 1) (τ p) p) ∈ unipotentRing G n ℓ := by
    intro τ p
    by_cases hp : τ p = j
    · simp_rw [hp, Matrix.updateRow_self]
      exact const_mem_unipotentRing _
    · simp_rw [Matrix.updateRow_ne hp]
      exact entry_mem_unipotentRing k _ _
  convert Subalgebra.sum_mem (unipotentRing G n ℓ) fun τ (_ : τ ∈ Finset.univ) =>
    Subalgebra.smul_mem (unipotentRing G n ℓ) (Subalgebra.prod_mem (unipotentRing G n ℓ)
      fun p (_ : p ∈ Finset.univ) => h τ p) ((Equiv.Perm.sign τ : ℤ) : ℂ) using 1
  funext u
  simp [Units.smul_def]

/-- Regular functions on the group restrict to the unipotent radical. -/
theorem restrict_mem_unipotentRing {f : EquivGroup G n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun u : unipotents G n ℓ => f u.1) ∈ unipotentRing G n ℓ := by
  refine comp_mem_of_generators (fun a _ => ?_) entry_mem_unipotentRing (fun k i => ?_)
    (fun f _ => ?_) hf
  · simp_rw [unipotents_fst]
    exact const_mem_unipotentRing _
  · simp_rw [unipotents_diag]
    exact const_mem_unipotentRing _
  · simp_rw [unipotents_snd]
    exact const_mem_unipotentRing _

/-- Regular functions on the group, at the inverses of unipotent elements. -/
theorem restrict_inv_mem_unipotentRing {f : EquivGroup G n ℓ → ℂ}
    (hf : f ∈ equivGroupRing R₀ n ℓ) :
    (fun u : unipotents G n ℓ => f u.1⁻¹) ∈ unipotentRing G n ℓ := by
  refine comp_mem_of_generators (fun a _ => ?_) inv_entry_mem_unipotentRing (fun k i => ?_)
    (fun f _ => ?_) hf
  · simp_rw [show ∀ u : unipotents G n ℓ, u.1⁻¹.1 = 1 from fun u => unipotents_fst u⁻¹]
    exact const_mem_unipotentRing _
  · simp_rw [show ∀ u : unipotents G n ℓ, borelMat n (u.1⁻¹.2.1 k) i i = 1 from
      fun u => unipotents_diag u⁻¹ k i]
    exact const_mem_unipotentRing _
  · simp_rw [show ∀ u : unipotents G n ℓ, u.1⁻¹.2.2 = 1 from fun u => unipotents_snd u⁻¹]
    exact const_mem_unipotentRing _

/-- Regular functions on a product pull back along pairs of maps. -/
theorem comp_prodMk_mem {Z₁ Z₂ Y : Type*} {R₁ : Subalgebra ℂ (Z₁ → ℂ)}
    {R₂ : Subalgebra ℂ (Z₂ → ℂ)} {R : Subalgebra ℂ (Y → ℂ)} {α : Y → Z₁} {β : Y → Z₂}
    (hα : ∀ a ∈ R₁, (fun y => a (α y)) ∈ R) (hβ : ∀ b ∈ R₂, (fun y => b (β y)) ∈ R)
    {f : Z₁ × Z₂ → ℂ} (hf : f ∈ prodRing R₁ R₂) : (fun y => f (α y, β y)) ∈ R := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hα a ha
    · exact hβ b hb
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy

end FurtherTheory.EquivariantSplitting
