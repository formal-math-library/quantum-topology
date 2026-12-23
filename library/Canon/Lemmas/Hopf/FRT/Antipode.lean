/-
Bialgebras and Hopf algebras presented by intertwiners of a matrix of generators.
-/
import Canon.Lemmas.Hopf.FRT.Comatrix
import Canon.Lemmas.Hopf.FRT.Intertwiner
import Canon.Lemmas.Hopf.AntipodeOfAntiHom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Algebras presented by intertwiners

Let `H` be universal among algebras with a matrix `T` whose tensor powers are intertwined by a
set `G` of scalar matrices. Products of commuting solutions and the identity matrix are
solutions, so `H` has a comultiplication and a counit with `Δ T = T ⊗ T` and `ε T = 1`. If `T`
has a two-sided inverse, the inverse is a solution in the opposite algebra, so `H` has an
antipode with `S T = T⁻¹`, and is a Hopf algebra.

## Main results

* `Bialgebra.FRT.Intertwines.mul`, `intertwines_one`, `Intertwines.map`.
* `Bialgebra.FRT.IsPresented.existsUnique_comul`, `existsUnique_counit`.
* `Bialgebra.FRT.IsPresented.exists_antipode`.
-/

open scoped TensorProduct

open Matrix MulOpposite

universe u v w

namespace Bialgebra.FRT

variable {k : Type u} [CommRing k] {ι : Type}

section Words

variable {B : Type v} [Semiring B]

/-- The products along two words, split at their first letters. -/
theorem wordMatrix_cons (X : Matrix ι ι B) {a : ℕ} (i j : ι) (I J : Fin a → ι) :
    wordMatrix X (a + 1) (Fin.cons i I) (Fin.cons j J) = X i j * wordMatrix X a I J := by
  simp [List.ofFn_succ]

/-- A homomorphism acts on the products along words letter by letter. -/
theorem wordMatrix_map {C : Type w} [Semiring C] (f : B →+* C) (X : Matrix ι ι B) (a : ℕ) :
    wordMatrix (X.map f) a = (wordMatrix X a).map f := by
  ext I J
  simp [map_list_prod, List.map_ofFn, Function.comp_def]

/-- The products along the reversed words of a matrix. -/
def revWordMatrix (X : Matrix ι ι B) (a : ℕ) : Matrix (Fin a → ι) (Fin a → ι) B :=
  (wordMatrix (X.map op) a).map unop

/-- The reversed products along two words, split at their first letters. -/
theorem revWordMatrix_cons (X : Matrix ι ι B) {a : ℕ} (i j : ι) (I J : Fin a → ι) :
    revWordMatrix X (a + 1) (Fin.cons i I) (Fin.cons j J) = revWordMatrix X a I J * X i j := by
  simp [revWordMatrix]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A sum over the words with one more letter, split at their first letters. -/
theorem sum_pi_succ {M : Type*} [AddCommMonoid M] {a : ℕ} (F : (Fin (a + 1) → ι) → M) :
    ∑ K, F K = ∑ j, ∑ J : Fin a → ι, F (Fin.cons j J) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] in
/-- The tensor powers of the identity matrix are identity matrices. -/
theorem wordMatrix_one (a : ℕ) : wordMatrix (1 : Matrix ι ι B) a = 1 := by
  induction a with
  | zero =>
    ext I J
    rw [Subsingleton.elim I J]
    simp
  | succ a ih =>
    ext I J
    obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective I
    obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective J
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, wordMatrix_cons, ih]
    by_cases hi : i = j <;> by_cases hI : I' = J' <;>
      simp [Matrix.one_apply, hi, hI]

omit [DecidableEq ι] in
/-- The tensor powers of a product of matrices with commuting entries are the products of the
tensor powers. -/
theorem wordMatrix_mul {X Y : Matrix ι ι B} (hXY : ∀ a b c d, Commute (X a b) (Y c d)) (a : ℕ) :
    wordMatrix (X * Y) a = wordMatrix X a * wordMatrix Y a := by
  induction a with
  | zero =>
    ext I J
    simp [Matrix.mul_apply]
  | succ a ih =>
    ext I J
    obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective I
    obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective J
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, wordMatrix_cons, ih, Matrix.mul_apply,
      sum_pi_succ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun K _ => ?_
    refine Commute.mul_mul_mul_comm ?_ _ _
    exact (Commute.list_prod_left _ _ (by
      simp only [List.forall_mem_ofFn_iff]
      exact fun p => hXY _ _ _ _)).symm

/-- The reversed products of a right inverse give a right inverse of the tensor powers. -/
theorem wordMatrix_mul_revWordMatrix {X Y : Matrix ι ι B} (h : X * Y = 1) (a : ℕ) :
    wordMatrix X a * revWordMatrix Y a = 1 := by
  induction a with
  | zero =>
    ext I J
    rw [Subsingleton.elim I J]
    simp [Matrix.mul_apply, revWordMatrix]
  | succ a ih =>
    ext I J
    obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective I
    obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective J
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Matrix.mul_apply, sum_pi_succ, wordMatrix_cons,
      revWordMatrix_cons]
    have e : ∀ l, ∑ K, X i l * wordMatrix X a I' K * (revWordMatrix Y a K J' * Y l j) =
        X i l * (1 : Matrix (Fin a → ι) (Fin a → ι) B) I' J' * Y l j := fun l => by
      rw [← ih, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc]
    simp only [e]
    by_cases hI : I' = J'
    · simpa [hI, Matrix.mul_apply, Matrix.one_apply, Fin.cons_inj]
        using congrFun (congrFun h i) j
    · simp [hI]

/-- The reversed products of a left inverse give a left inverse of the tensor powers. -/
theorem revWordMatrix_mul_wordMatrix {X Y : Matrix ι ι B} (h : Y * X = 1) (a : ℕ) :
    revWordMatrix Y a * wordMatrix X a = 1 := by
  induction a with
  | zero =>
    ext I J
    rw [Subsingleton.elim I J]
    simp [Matrix.mul_apply, revWordMatrix]
  | succ a ih =>
    ext I J
    obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective I
    obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective J
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Matrix.mul_apply, sum_pi_succ, wordMatrix_cons,
      revWordMatrix_cons]
    rw [Finset.sum_comm]
    have e : ∀ K, ∑ l, revWordMatrix Y a I' K * Y i l * (X l j * wordMatrix X a K J') =
        revWordMatrix Y a I' K * (1 : Matrix ι ι B) i j * wordMatrix X a K J' := fun K => by
      rw [← h, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      simp only [mul_assoc]
    simp only [e]
    by_cases hi : i = j
    · simpa [hi, Matrix.mul_apply, Matrix.one_apply, Fin.cons_inj]
        using congrFun (congrFun ih I') J'
    · simp [hi]

end Words

variable [Fintype ι]

section Solutions

variable {B : Type v} [Semiring B] [Algebra k B] {a b : ℕ}
  {g : Matrix (Fin b → ι) (Fin a → ι) k}

/-- An algebra homomorphism keeps an intertwiner. -/
theorem Intertwines.map {C : Type w} [Semiring C] [Algebra k C] {X : Matrix ι ι B}
    (h : Intertwines X g) (f : B →ₐ[k] C) : Intertwines (X.map f) g := by
  unfold Intertwines at h ⊢
  have hg : g.map (algebraMap k C) = (g.map (algebraMap k B)).map f.toRingHom := by
    ext I J
    simp
  have hw : ∀ c, wordMatrix (X.map f) c = (wordMatrix X c).map f.toRingHom :=
    fun c => wordMatrix_map f.toRingHom X c
  rw [hg, hw, hw, ← Matrix.map_mul, ← Matrix.map_mul, h]

variable [DecidableEq ι]

/-- The identity matrix is intertwined by every matrix. -/
theorem intertwines_one : Intertwines (1 : Matrix ι ι B) g := by
  simp [Intertwines, wordMatrix_one]

omit [DecidableEq ι] in
/-- The product of two solutions with commuting entries is a solution. -/
theorem Intertwines.mul {X Y : Matrix ι ι B} (hX : Intertwines X g) (hY : Intertwines Y g)
    (hXY : ∀ a b c d, Commute (X a b) (Y c d)) : Intertwines (X * Y) g := by
  unfold Intertwines at hX hY ⊢
  rw [wordMatrix_mul hXY, wordMatrix_mul hXY, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX,
    Matrix.mul_assoc]

/-- The inverse of a solution is a solution in the opposite algebra. -/
theorem Intertwines.op_inverse {X Y : Matrix ι ι B} (hX : Intertwines X g) (h₁ : X * Y = 1)
    (h₂ : Y * X = 1) : Intertwines (Y.map op) g := by
  unfold Intertwines at hX
  have key : revWordMatrix Y b * g.map (algebraMap k B) =
      g.map (algebraMap k B) * revWordMatrix Y a := by
    calc revWordMatrix Y b * g.map (algebraMap k B)
        = revWordMatrix Y b * (g.map (algebraMap k B) * wordMatrix X a) * revWordMatrix Y a := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, wordMatrix_mul_revWordMatrix h₁, Matrix.mul_one]
      _ = g.map (algebraMap k B) * revWordMatrix Y a := by
          rw [← hX, ← Matrix.mul_assoc, revWordMatrix_mul_wordMatrix h₂, Matrix.one_mul]
  unfold Intertwines
  ext I J
  apply unop_injective
  have e := congrFun (congrFun key I) J
  simp only [revWordMatrix, Matrix.mul_apply, Matrix.map_apply] at e
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.unop_sum, unop_mul,
    MulOpposite.algebraMap_apply, unop_op, Algebra.commutes] at e ⊢
  exact e

end Solutions

/-- The algebra `H` with the matrix `T` is universal among algebras in the universe of `k` with a
matrix whose tensor powers have the intertwiners `G`. -/
structure IsPresented (G : ∀ a b : ℕ, Set (Matrix (Fin b → ι) (Fin a → ι) k)) {H : Type u}
    [Ring H] [Algebra k H] (T : Matrix ι ι H) : Prop where
  rel : ∀ a b, ∀ g ∈ G a b, Intertwines T g
  exists_hom : ∀ {B : Type u} [Ring B] [Algebra k B] (X : Matrix ι ι B),
    (∀ a b, ∀ g ∈ G a b, Intertwines X g) → ∃ f : H →ₐ[k] B, ∀ i j, f (T i j) = X i j
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) = ⊤

variable {G : ∀ a b : ℕ, Set (Matrix (Fin b → ι) (Fin a → ι) k)} {H : Type u} [Ring H]

/-- Two homomorphisms out of a presented algebra agree when they agree on the entries of `T`. -/
theorem IsPresented.hom_ext [Algebra k H] {T : Matrix ι ι H} (h : IsPresented G T) {B : Type v}
    [Semiring B] [Algebra k B] {f g : H →ₐ[k] B} (hfg : ∀ i j, f (T i j) = g (T i j)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top h.adjoin_eq_top (by rintro _ ⟨p, rfl⟩; exact hfg p.1 p.2)

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A presented algebra has exactly one comultiplication with `Δ T = T ⊗ T`. -/
theorem IsPresented.existsUnique_comul [Algebra k H] {T : Matrix ι ι H} (h : IsPresented G T) :
    ∃! Δ : H →ₐ[k] H ⊗[k] H, ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j := by
  obtain ⟨f, hf⟩ := h.exists_hom
    (T.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
      T.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)) fun a b g hg =>
    ((h.rel a b g hg).map _).mul ((h.rel a b g hg).map _)
      fun a b c d => by simp [Commute, SemiconjBy]
  refine ⟨f, fun i j => ?_, fun g hg => h.hom_ext fun i j => ?_⟩
  · simpa [Matrix.mul_apply] using hf i j
  · rw [hg, hf]
    simp [Matrix.mul_apply]

/-- A presented algebra has exactly one counit with `ε T = 1`. -/
theorem IsPresented.existsUnique_counit [Algebra k H] {T : Matrix ι ι H} (h : IsPresented G T) :
    ∃! ε : H →ₐ[k] k, ∀ i j, ε (T i j) = if i = j then 1 else 0 := by
  obtain ⟨f, hf⟩ := h.exists_hom (1 : Matrix ι ι k) fun _ _ _ _ => intertwines_one
  exact ⟨f, fun i j => by simpa [Matrix.one_apply] using hf i j,
    fun g hg => h.hom_ext fun i j => by simp [hg, hf, Matrix.one_apply]⟩

/-- The comultiplication and the counit of a presented algebra satisfy the coalgebra axioms. -/
theorem IsPresented.coalgebra_axioms [Algebra k H] {T : Matrix ι ι H} (h : IsPresented G T)
    (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k) (hΔ : ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j)
    (hε : ∀ i j, ε (T i j) = if i = j then 1 else 0) :
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k H)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id k H) Δ).comp Δ ∧
    (Algebra.TensorProduct.map ε (AlgHom.id k H)).comp Δ =
      (Algebra.TensorProduct.lid k H).symm ∧
    (Algebra.TensorProduct.map (AlgHom.id k H) ε).comp Δ =
      (Algebra.TensorProduct.rid k k H).symm := by
  refine ⟨h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_⟩
  · simp only [AlgHom.comp_apply, hΔ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  · simp [hΔ, hε, TensorProduct.ite_tmul]
  · simp [hΔ, hε, TensorProduct.tmul_ite]

variable [Bialgebra k H] {T U : Matrix ι ι H}

/-- A presented bialgebra in which `T` has the two-sided inverse `U` has an antipode sending
`T` to `U`. -/
theorem IsPresented.exists_antipode (h : IsPresented G T) (hT : IsComatrix (k := k) T)
    (h₁ : T * U = 1) (h₂ : U * T = 1) :
    ∃ S : H →ₗ[k] H, (∀ i j, S (T i j) = U i j) ∧ S 1 = 1 ∧ (∀ x y, S (x * y) = S y * S x) ∧
      LinearMap.mul' k H ∘ₗ S.rTensor H ∘ₗ Coalgebra.comul =
        Algebra.linearMap k H ∘ₗ Coalgebra.counit ∧
      LinearMap.mul' k H ∘ₗ S.lTensor H ∘ₗ Coalgebra.comul =
        Algebra.linearMap k H ∘ₗ Coalgebra.counit := by
  obtain ⟨S, hS⟩ := h.exists_hom (B := Hᵐᵒᵖ) (U.map op) fun a b g hg =>
    (h.rel a b g hg).op_inverse h₁ h₂
  have hmem : ∀ x : H, x ∈ Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) := fun x => by
    rw [h.adjoin_eq_top]; trivial
  have hT' : ∀ i j, Bialgebra.comulAlgHom k H (T i j) = ∑ l, T i l ⊗ₜ[k] T l j := hT.comul_apply
  refine ⟨Hopf.antiHomLinear S, fun i j => by simp [hS], by simp, fun x y => by simp,
    LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · change LinearMap.mul' k H ((Hopf.antiHomLinear S).rTensor H (Bialgebra.comulAlgHom k H x)) =
      algebraMap k H (Bialgebra.counitAlgHom k H x)
    induction hmem x using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hy
      simpa [hT', hS, hT.counit_apply, Matrix.mul_apply, Matrix.one_apply, apply_ite]
        using congrFun (congrFun h₂ i) j
    | algebraMap r => exact Hopf.antipode_left_algebraMap S _ _ r
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | mul y z _ _ hy hz => exact Hopf.antipode_left_mul S _ _ hy hz
  · change LinearMap.mul' k H ((Hopf.antiHomLinear S).lTensor H (Bialgebra.comulAlgHom k H x)) =
      algebraMap k H (Bialgebra.counitAlgHom k H x)
    induction hmem x using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hy
      simpa [hT', hS, hT.counit_apply, Matrix.mul_apply, Matrix.one_apply, apply_ite]
        using congrFun (congrFun h₁ i) j
    | algebraMap r => exact Hopf.antipode_right_algebraMap S _ _ r
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | mul y z _ _ hy hz => exact Hopf.antipode_right_mul S _ _ hy hz

end Bialgebra.FRT
