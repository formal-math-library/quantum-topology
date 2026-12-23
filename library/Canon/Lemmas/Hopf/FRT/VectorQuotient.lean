/-
The quotients of the bialgebra of a braiding datum by the metric relations and the top form.
-/
import Canon.Lemmas.BMW.ExteriorTop
import Canon.Lemmas.Hopf.FRT.Antipode
import Canon.Lemmas.Hopf.FRT.Basic

/-!
# Quotients by the metric relations and the top form

For a braiding datum `d`, a matrix `T` intertwined by the cup and the cap satisfies
`T C Tᵀ = C` and `Tᵀ D T = D`, so that `C Tᵀ D` is its two-sided inverse. If the quantum exterior
algebra is bounded by `N` and `f` is a function of length `N` that kills the relations, a matrix
intertwined by the braiding multiplies `f` by one element.

## Main results

* `BMW.Datum.intertwines_cupWord_iff`, `BMW.Datum.intertwines_capWord_iff`.
* `BMW.Datum.intertwines_braidWord_iff`: the relation `R T₁ T₂ = T₂ T₁ R`.
* `BMW.Datum.exists_formScalar`.
-/

open scoped TensorProduct

open Finset Matrix Bialgebra.FRT
open Bialgebra (IsComatrix)

universe u v

namespace Bialgebra

variable {k : Type u} {A : Type v} [CommRing k] [Semiring A] [Bialgebra k A] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The tensor powers of a comatrix are comatrices. -/
theorem IsComatrix.wordMatrix {T : Matrix ι ι A} (hT : IsComatrix (k := k) T) (a : ℕ) :
    IsComatrix (k := k) (FRT.wordMatrix T a) := by
  have hΔ : T.map (comulAlgHom k A) =
      T.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) *
        T.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) := by
    ext i j
    simp [hT.comul_apply, Matrix.mul_apply]
  have hε : T.map (counitAlgHom k A) = 1 := by
    ext i j
    simp [hT.counit_apply, Matrix.one_apply]
  refine ⟨fun I J => ?_, fun I J => ?_⟩
  · have h := wordMatrix_map (comulAlgHom k A).toRingHom T a
    rw [show T.map (comulAlgHom k A).toRingHom = _ from hΔ,
      wordMatrix_mul (fun _ _ _ _ => by simp [Commute, SemiconjBy]) a] at h
    have hl := wordMatrix_map
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toRingHom T a
    have hr := wordMatrix_map
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toRingHom T a
    erw [hl, hr] at h
    have e := congrFun (congrFun h I) J
    simp [Matrix.mul_apply] at e
    simpa using e.symm
  · have h := wordMatrix_map (counitAlgHom k A).toRingHom T a
    rw [show T.map (counitAlgHom k A).toRingHom = _ from hε, wordMatrix_one] at h
    have e := congrFun (congrFun h I) J
    simp [Matrix.one_apply] at e
    simpa using e.symm

end Bialgebra

namespace BMW.Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k k ι)

/-- The braiding as a matrix on words of two letters. -/
def braidWord : Matrix (Fin 2 → ι) (Fin 2 → ι) k :=
  Matrix.of fun I J => d.X (I 0) (I 1) (J 0) (J 1)

/-- The cup as a matrix from the empty word. -/
def cupWord : Matrix (Fin 2 → ι) (Fin 0 → ι) k :=
  Matrix.of fun I _ => d.C (I 0) (I 1)

/-- The cap as a matrix to the empty word. -/
def capWord : Matrix (Fin 0 → ι) (Fin 2 → ι) k :=
  Matrix.of fun _ J => d.D (J 0) (J 1)

/-- A function on words as a matrix to the empty word. -/
def formWord (N : ℕ) (f : List ι → k) : Matrix (Fin 0 → ι) (Fin N → ι) k :=
  Matrix.of fun _ J => f (List.ofFn J)

/-- The intertwiners that define the quotient by the metric relations. -/
inductive MetricRel : ∀ a b : ℕ, Matrix (Fin b → ι) (Fin a → ι) k → Prop
  | braid : MetricRel 2 2 d.braidWord
  | cup : MetricRel 0 2 d.cupWord
  | cap : MetricRel 2 0 d.capWord

section Relations

variable {B : Type v} [Semiring B] [Algebra k B] {T : Matrix ι ι B}

omit [DecidableEq ι] in
/-- A sum over the words of two letters. -/
theorem sum_two {M : Type*} [AddCommMonoid M] (F : (Fin 2 → ι) → M) :
    ∑ I, F I = ∑ i, ∑ j, F ![i, j] := by
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The product along two words of two letters. -/
theorem wordMatrix_two (I J : Fin 2 → ι) :
    wordMatrix T 2 I J = T (I 0) (J 0) * T (I 1) (J 1) := by
  simp [List.ofFn_succ]

/-- The braiding intertwines `T` exactly when the exchange relations hold. -/
theorem intertwines_braidWord_iff :
    Intertwines T d.braidWord ↔ ∀ i j m n, ∑ a, ∑ b, d.X a b m n • (T i a * T j b) =
      ∑ a, ∑ b, d.X i j a b • (T a m * T b n) := by
  unfold Intertwines
  rw [← Matrix.ext_iff]
  have l : ∀ I J, (wordMatrix T 2 * d.braidWord.map (algebraMap k B)) I J =
      ∑ a, ∑ b, d.X a b (J 0) (J 1) • (T (I 0) a * T (I 1) b) := fun I J => by
    simp [Matrix.mul_apply, sum_two, braidWord, Algebra.smul_def, Algebra.commutes,
      List.ofFn_succ]
  have r : ∀ I J, (d.braidWord.map (algebraMap k B) * wordMatrix T 2) I J =
      ∑ a, ∑ b, d.X (I 0) (I 1) a b • (T a (J 0) * T b (J 1)) := fun I J => by
    simp [Matrix.mul_apply, sum_two, braidWord, Algebra.smul_def, List.ofFn_succ]
  simp only [l, r]
  exact ⟨fun h i j m n => by simpa using h ![i, j] ![m, n],
    fun h I J => h (I 0) (I 1) (J 0) (J 1)⟩

/-- The exchange relations are those of `R T₁ T₂ = T₂ T₁ R` for the braiding with the flip. -/
theorem isRTT_iff_intertwines {R : Matrix (ι × ι) (ι × ι) k}
    (hR : ∀ i j a b, R (i, j) (a, b) = d.X j i a b) :
    IsRTT R T ↔ Intertwines T d.braidWord := by
  rw [intertwines_braidWord_iff]
  simp only [IsRTT, hR]
  constructor
  · intro h i j m n
    rw [Finset.sum_comm]
    exact (h j i m n).symm
  · intro h i j m n
    rw [← h j i m n, Finset.sum_comm]

/-- The cup intertwines `T` exactly when `T C Tᵀ = C`. -/
theorem intertwines_cupWord_iff :
    Intertwines T d.cupWord ↔
      T * (Matrix.of d.C).map (algebraMap k B) * Tᵀ = (Matrix.of d.C).map (algebraMap k B) := by
  unfold Intertwines
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  have l : ∀ I J, (wordMatrix T 2 * d.cupWord.map (algebraMap k B)) I J =
      (T * (Matrix.of d.C).map (algebraMap k B) * Tᵀ) (I 0) (I 1) := fun I J => by
    simp only [Matrix.mul_apply, sum_two, cupWord, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_mul, wordMatrix_two, Matrix.transpose_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Algebra.commutes, ← Algebra.commutes (d.C a b) (T (I 0) a), mul_assoc]
  have r : ∀ I J, (d.cupWord.map (algebraMap k B) * wordMatrix T 0) I J =
      algebraMap k B (d.C (I 0) (I 1)) := fun I J => by
    simp [Matrix.mul_apply, cupWord, Subsingleton.elim _ J]
  simp only [l, r]
  exact ⟨fun h i j => by simpa using h ![i, j] Fin.elim0, fun h I _ => h (I 0) (I 1)⟩

/-- The cap intertwines `T` exactly when `Tᵀ D T = D`. -/
theorem intertwines_capWord_iff :
    Intertwines T d.capWord ↔
      Tᵀ * (Matrix.of d.D).map (algebraMap k B) * T = (Matrix.of d.D).map (algebraMap k B) := by
  unfold Intertwines
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  have r : ∀ I J, (d.capWord.map (algebraMap k B) * wordMatrix T 2) I J =
      (Tᵀ * (Matrix.of d.D).map (algebraMap k B) * T) (J 0) (J 1) := fun I J => by
    simp only [Matrix.mul_apply, sum_two, capWord, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_mul, wordMatrix_two, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [Algebra.commutes, mul_assoc]
  have l : ∀ I J, (wordMatrix T 0 * d.capWord.map (algebraMap k B)) I J =
      algebraMap k B (d.D (J 0) (J 1)) := fun I J => by
    simp [Matrix.mul_apply, capWord, Subsingleton.elim _ I]
  simp only [l, r]
  exact ⟨fun h i j => (by simpa using (h Fin.elim0 ![i, j]).symm :),
    fun h _ J => (h (J 0) (J 1)).symm⟩

/-- A matrix intertwined by the cup and the cap has the two-sided inverse `C Tᵀ D`. -/
theorem mul_inverse_eq_one (hC : Intertwines T d.cupWord) (hD : Intertwines T d.capWord) :
    T * ((Matrix.of d.C).map (algebraMap k B) * Tᵀ * (Matrix.of d.D).map (algebraMap k B)) = 1 ∧
    ((Matrix.of d.C).map (algebraMap k B) * Tᵀ * (Matrix.of d.D).map (algebraMap k B)) * T = 1 := by
  have h : (Matrix.of d.C).map (algebraMap k B) * (Matrix.of d.D).map (algebraMap k B) = 1 := by
    rw [← Matrix.map_mul, show Matrix.of d.C * Matrix.of d.D = 1 by
      ext i l; simp [Matrix.mul_apply, d.snake_CD, Matrix.one_apply],
      Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.intertwines_cupWord_iff).1 hC, h]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ, (d.intertwines_capWord_iff).1 hD, h]

end Relations

section Form

variable {H : Type v} [Ring H] [Algebra k H] {T : Matrix ι ι H}

/-- The value of the transform by `T` of a function on words at a word. -/
def formValue (T : Matrix ι ι H) : (List ι → k) → List ι → H
  | g, [] => algebraMap k H (g [])
  | g, j :: w => ∑ i, T i j * formValue T (fun z => g (i :: z)) w

omit [DecidableEq ι] in
/-- The transform of a linear combination of functions. -/
theorem formValue_sum {κ : Type*} (s : Finset κ) (c : κ → k) :
    ∀ (g : κ → List ι → k) (w : List ι),
      formValue T (fun z => ∑ x ∈ s, c x * g x z) w = ∑ x ∈ s, c x • formValue T (g x) w := by
  intro g w
  induction w generalizing g with
  | nil => simp [formValue, Algebra.smul_def]
  | cons j w ih =>
    simp only [formValue, ih fun x z => g x (_ :: z), Finset.mul_sum, Finset.smul_sum,
      mul_smul_comm]
    exact Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
/-- The transform of zero. -/
theorem formValue_zero [Fintype ι] : ∀ w : List ι, formValue (k := k) T (fun _ => 0) w = 0
  | [] => map_zero _
  | j :: w => by simp [formValue, formValue_zero w]

omit [DecidableEq ι] in
/-- The transform at a word depends only on the values at the words of the same length. -/
theorem formValue_congr {g g' : List ι → k} : ∀ w : List ι,
    (∀ z, z.length = w.length → g z = g' z) → formValue T g w = formValue T g' w
  | [], h => by simp [formValue, h [] rfl]
  | j :: w, h => by
    simp only [formValue]
    exact Finset.sum_congr rfl fun i _ => by
      rw [formValue_congr w fun z hz => h (i :: z) (by simp [hz])]

omit [DecidableEq ι] in
/-- The transform in terms of the tensor powers of `T`. -/
theorem formValue_ofFn : ∀ {N : ℕ} (g : List ι → k) (J : Fin N → ι),
    formValue T g (List.ofFn J) = ∑ I, g (List.ofFn I) • wordMatrix T N I J := by
  intro N
  induction N with
  | zero => intro g J; simp [formValue, Algebra.smul_def]
  | succ N ih =>
    intro g J
    simp only [List.ofFn_succ (f := J), formValue, ih, sum_pi_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
    obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (N + 1) => ι).surjective J
    simp [Fin.consEquiv, List.ofFn_succ]

/-- The transform of a function that kills the relations kills the relations. -/
theorem sum_relCoeff_formValue (hX : Intertwines T d.braidWord) :
    ∀ (x y : List ι) {g : List ι → k}, d.KillsRelations (x.length + y.length + 2) g → ∀ u v,
      ∑ i, ∑ j, d.relCoeff u v i j • formValue T g (x ++ i :: j :: y) = 0 := by
  intro x
  induction x with
  | nil =>
    intro y g hg u v
    have hex : ∀ a b, ∑ i, ∑ j, d.relCoeff u v i j • (T a i * T b j) =
        ∑ c, ∑ e, d.relCoeff c e a b • (T c u * T e v) := fun a b => by
      simp only [relCoeff, add_smul, Finset.sum_add_distrib]
      rw [(d.intertwines_braidWord_iff).1 hX a b u v]
      simp [ite_and, eq_comm]
    calc ∑ i, ∑ j, d.relCoeff u v i j • formValue T g ([] ++ i :: j :: y)
        = ∑ a, ∑ b, (∑ i, ∑ j, d.relCoeff u v i j • (T a i * T b j)) *
            formValue T (fun z => g (a :: b :: z)) y := by
          simp only [List.nil_append, formValue, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
            smul_mul_assoc, mul_assoc, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
            fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
      _ = ∑ c, ∑ e, (T c u * T e v) *
            formValue T (fun z => ∑ a, ∑ b, d.relCoeff c e a b * g (a :: b :: z)) y := by
          simp only [hex, ← Fintype.sum_prod_type', formValue_sum, Finset.mul_sum, Finset.sum_mul,
            mul_smul_comm, smul_mul_assoc]
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
            fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
      _ = 0 := Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => by
          rw [show formValue T (fun z => ∑ a, ∑ b, d.relCoeff c e a b * g (a :: b :: z)) y =
            formValue T (fun _ => (0 : k)) y from ?_, formValue_zero, mul_zero]
          refine formValue_congr y fun z hz => ?_
          exact hg [] z (by simp [hz]) c e
  | cons a x ih =>
    intro y g hg u v
    simp only [List.cons_append, formValue, Finset.smul_sum, ← mul_smul_comm]
    rw [show (∑ i, ∑ j, ∑ b, T b a * (d.relCoeff u v i j •
        formValue T (fun z => g (b :: z)) (x ++ i :: j :: y))) = ∑ b, T b a * ∑ i, ∑ j,
          d.relCoeff u v i j • formValue T (fun z => g (b :: z)) (x ++ i :: j :: y) by
      simp only [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ih y (fun x' y' h' => hg (b :: x') y' (by simp at h' ⊢; omega)) u v, mul_zero]

/-- If the quantum exterior algebra is bounded by `N`, a matrix intertwined by the braiding
multiplies a function of length `N` that kills the relations by a single element. -/
theorem exists_formScalar {N : ℕ} (hb : d.IsExteriorBounded N) {f : List ι → k}
    (hf : d.KillsRelations N f) (hX : Intertwines T d.braidWord) :
    ∃ D : H, ∀ J : Fin N → ι,
      ∑ I, f (List.ofFn I) • wordMatrix T N I J = f (List.ofFn J) • D := by
  by_cases h0 : ∀ w : List ι, w.length = N → f w = 0
  · exact ⟨0, fun J => by simp [h0 _ (List.length_ofFn)]⟩
  push Not at h0
  obtain ⟨w₀, hw₀, hne⟩ := h0
  refine ⟨(f w₀)⁻¹ • formValue T f w₀, fun J => ?_⟩
  rw [← formValue_ofFn, smul_smul]
  refine eq_of_sub_eq_zero ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)
  have hkill : d.KillsRelations N fun w => ξ (formValue T f w) := fun x y hxy u v => by
    have := congrArg ξ (d.sum_relCoeff_formValue hX x y (hxy ▸ hf) u v)
    simpa using this
  have := hb.proportional _ _ hkill hf (List.ofFn J) w₀ List.length_ofFn hw₀
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  field_simp
  linear_combination this

end Form

section Hopf

variable {H : Type u} [Ring H] [Bialgebra k H] {T : Matrix ι ι H}
  {G : ∀ a b : ℕ, Set (Matrix (Fin b → ι) (Fin a → ι) k)}

end Hopf

end BMW.Datum
