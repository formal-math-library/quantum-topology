import Canon.Lemmas.Links2.Paragroup.ProductConnection
import Canon.Lemmas.Links2.Paragroup.StringAlgebra
import Canon.Published2.Paragroup.ConnectionAlgebra
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The amplitudes of a connection are unitary

One more cell multiplies the matrix of the amplitudes by the blocks of the connection, so by
induction the amplitudes form a unitary matrix between the two kinds of paths.

## Main results

* `Published2.Paragroup.BiunitaryConnection.amp_succ`
* `Published2.Paragroup.BiunitaryConnection.isRectUnitary_amp`
* `Published2.Paragroup.BiunitaryConnection.amp_mul_extend_incl`
* `Published2.Paragroup.BiunitaryConnection.amp_one_mul_extend_apply`
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Published2.Paragroup

theorem IsRectUnitary.one_kronecker {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] {M : Matrix m n ℂ} (hM : IsRectUnitary M) :
    IsRectUnitary ((1 : Matrix l l ℂ) ⊗ₖ M) where
  mul_conjTranspose := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hM.mul_conjTranspose, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  conjTranspose_mul := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hM.conjTranspose_mul, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]

namespace BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- The paths that run in `K`, go down a vertical edge and along one edge of `L`, sorted by their
last edge or by the vertex at which they leave `K`. -/
def stepMidEquiv (n : ℕ) (d : W) :
    (Σ l : EdgeTo α.large.graph d, Σ b, K.Path n b × α.Edge b l.source) ≃
      Σ a, K.Path n a × Σ c, α.Edge a c × Fin (L.graph.adj c d) where
  toFun x := ⟨x.2.1, x.2.2.1, x.1.source, x.2.2.2, x.1.index⟩
  invFun y := ⟨⟨y.2.2.1, y.2.2.2.2⟩, y.1, y.2.1, y.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The paths that run in `K` and go down a vertical edge at the end, sorted by the last but one
vertex in `K`. -/
def stepColEquiv (n : ℕ) (d : W) : (Σ b, K.Path (n + 1) b × α.Edge b d) ≃
    Σ a, K.Path n a × Σ b, Fin (K.graph.adj a b) × α.Edge b d where
  toFun | ⟨b, .snoc k p, j⟩ => ⟨k.source, p, b, k.index, j⟩
  invFun y := ⟨y.2.2.1, .snoc ⟨y.1, y.2.2.2.1⟩ y.2.1, y.2.2.2.2⟩
  left_inv | ⟨_, .snoc _ _, _⟩ => rfl
  right_inv _ := rfl

theorem amp_succ (n : ℕ) (d : W) : α.amp (n + 1) d =
    (blockDiagonal' fun l : EdgeTo α.large.graph d => α.amp n l.source).submatrix
        (α.large.pathSuccEquiv n d) (Equiv.refl _) *
      (blockDiagonal' fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
        α.value.block a d).submatrix (α.stepMidEquiv n d) (α.stepColEquiv n d) := by
  ext q ⟨b, p, j⟩
  cases q with | snoc l q
  cases p with | snoc k p
  refine Eq.trans ?_ (blockDiagonal'_mul_apply
    (fun l : EdgeTo α.large.graph d => α.amp n l.source)
    ((blockDiagonal' fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
      α.value.block a d).submatrix
      (α.stepMidEquiv n d) (α.stepColEquiv n d)) l q ⟨b, .snoc k p, j⟩).symm
  change ∑ m : α.Edge k.source l.source,
    α.amp n l.source q ⟨k.source, p, m⟩ * α.value k.index m j l.index = _
  have h (x : K.Path n k.source) (m : α.Edge k.source l.source) :
      ((blockDiagonal' fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
        α.value.block a d).submatrix (α.stepMidEquiv n d) (α.stepColEquiv n d))
          ⟨l, k.source, x, m⟩ ⟨b, .snoc k p, j⟩ =
        if x = p then α.value k.index m j l.index else 0 := by
    refine (blockDiagonal'_apply_eq (fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
      α.value.block a d) k.source (x, ⟨l.source, m, l.index⟩) (p, ⟨b, k.index, j⟩)).trans ?_
    rw [kroneckerMap_apply, one_apply, ite_mul, one_mul, zero_mul]
    rfl
  rw [Fintype.sum_sigma, Finset.sum_eq_single k.source, Fintype.sum_prod_type_right]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · exact fun a _ ha => Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _
      (blockDiagonal'_apply_ne (fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
        α.value.block a d) (z.1, ⟨l.source, z.2, l.index⟩) (p, ⟨b, k.index, j⟩) ha)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The amplitudes form a unitary matrix. -/
theorem isRectUnitary_amp (n : ℕ) (d : W) : IsRectUnitary (α.amp n d) := by
  induction n generalizing d with
  | zero =>
    let f : α.large.Path 0 d ≃ Σ b, K.Path 0 b × α.Edge b d :=
      ⟨fun | .start s => ⟨s.1, .start s.2.1, s.2.2⟩, fun | ⟨a, .start s, m⟩ => .start ⟨a, s, m⟩,
        fun | .start _ => rfl, fun | ⟨_, .start _, _⟩ => rfl⟩
    convert (IsRectUnitary.one (m := Σ b, K.Path 0 b × α.Edge b d)).submatrix f (Equiv.refl _)
      using 1
    ext q x
    cases q with | start s
    rw [submatrix_apply, one_apply]
    exact if_congr eq_comm rfl rfl
  | succ n ih =>
    rw [amp_succ]
    exact ((IsRectUnitary.blockDiagonal' fun l => ih l.source).submatrix _ _).mul
      ((IsRectUnitary.blockDiagonal' fun a =>
        (α.isBiunitary.isRectUnitary a d).one_kronecker).submatrix _ _)

/-- A family of matrices on the paths in `K`, extended by the identity on the vertical edges. -/
noncomputable abbrev extend {n : ℕ} (x : K.Level n) (d : W) :
    Matrix (Σ b, K.Path n b × α.Edge b d) (Σ b, K.Path n b × α.Edge b d) ℂ :=
  blockDiagonal' fun b => x b ⊗ₖ (1 : Matrix (α.Edge b d) (α.Edge b d) ℂ)

/-- The extension by the identity on the vertical edges is a homomorphism of star algebras. -/
noncomputable def extendHom (n : ℕ) (d : W) :
    K.Level n →⋆ₐ[ℂ] Matrix (Σ b, K.Path n b × α.Edge b d) (Σ b, K.Path n b × α.Edge b d) ℂ where
  toFun x := α.extend x d
  map_one' := by
    rw [extend, ← blockDiagonal'_one]
    exact congrArg _ (funext fun b => one_kronecker_one)
  map_mul' x y := by
    rw [extend, extend, extend, ← blockDiagonal'_mul]
    exact congrArg _ (funext fun b => by rw [← mul_kronecker_mul, Matrix.one_mul, Pi.mul_apply])
  map_zero' := by
    rw [extend, ← blockDiagonal'_zero]
    exact congrArg _ (funext fun b => zero_kronecker _)
  map_add' x y := by
    rw [extend, extend, extend, ← blockDiagonal'_add]
    exact congrArg _ (funext fun b => add_kronecker _ _ _)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, extend,
      ← blockDiagonal'_one, ← blockDiagonal'_smul]
    exact congrArg _ (funext fun b => by
      rw [Pi.smul_apply, Pi.one_apply, smul_kronecker, one_kronecker_one, Pi.smul_apply, Pi.one_apply])
  map_star' x := by
    rw [extend, extend, star_eq_conjTranspose, blockDiagonal'_conjTranspose]
    exact congrArg _ (funext fun b => by
      rw [conjTranspose_kronecker, conjTranspose_one, Pi.star_apply, star_eq_conjTranspose])

/-- The extension by the identity on the vertical edges, conjugated by the amplitudes. -/
noncomputable abbrev conjExtend (n : ℕ) (d : W) :
    K.Level n →⋆ₐ[ℂ] Matrix (α.large.Path n d) (α.large.Path n d) ℂ :=
  (α.isRectUnitary_amp n d).conj.comp (α.extendHom n d)

theorem extend_incl {n : ℕ} (x : K.Level n) (d : W) : α.extend (K.incl n x) d =
    (blockDiagonal' fun a => x a ⊗ₖ (1 : Matrix (Σ b, Fin (K.graph.adj a b) × α.Edge b d)
      (Σ b, Fin (K.graph.adj a b) × α.Edge b d) ℂ)).submatrix (α.stepColEquiv n d)
        (α.stepColEquiv n d) := by
  ext ⟨b, p, j⟩ ⟨b', p', j'⟩
  cases p with | snoc k p
  cases p' with | snoc k' p'
  obtain ⟨u, i⟩ := k
  obtain ⟨u', i'⟩ := k'
  change _ = (blockDiagonal' fun a => x a ⊗ₖ (1 : Matrix (Σ b, Fin (K.graph.adj a b) × α.Edge b d)
    (Σ b, Fin (K.graph.adj a b) × α.Edge b d) ℂ)) ⟨u, p, b, i, j⟩ ⟨u', p', b', i', j'⟩
  obtain rfl | hb := eq_or_ne b b'
  · rw [extend, blockDiagonal'_apply_eq, kroneckerMap_apply]
    obtain rfl | hu := eq_or_ne u u'
    · rw [blockDiagonal'_apply_eq, kroneckerMap_apply]
      obtain rfl | hi := eq_or_ne i i'
      · rw [K.incl_apply n x ⟨u, i⟩]
        congr 1
        simp [one_apply]
      · rw [StringGraph.incl_apply_of_ne x (e := ⟨u, i⟩) (f := ⟨u, i'⟩) (by simpa using hi), zero_mul,
          one_apply_ne (by simp [hi]), mul_zero]
    · rw [StringGraph.incl_apply_of_ne x (e := ⟨u, i⟩) (f := ⟨u', i'⟩)
        fun h => hu (congrArg EdgeTo.source h), zero_mul, blockDiagonal'_apply_ne _ _ _ hu]
  · rw [extend, blockDiagonal'_apply_ne _ _ _ hb]
    obtain rfl | hu := eq_or_ne u u'
    · rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_ne fun h => hb (congrArg Sigma.fst h),
        mul_zero]
    · rw [blockDiagonal'_apply_ne _ _ _ hu]

theorem extend_submatrix {n : ℕ} (x : K.Level n) (d : W) :
    (blockDiagonal' fun a => x a ⊗ₖ (1 : Matrix (Σ c, α.Edge a c × Fin (L.graph.adj c d))
      (Σ c, α.Edge a c × Fin (L.graph.adj c d)) ℂ)).submatrix (α.stepMidEquiv n d)
        (α.stepMidEquiv n d) =
      blockDiagonal' fun l : EdgeTo α.large.graph d => α.extend x l.source := by
  ext ⟨l, b, p, m⟩ ⟨l', b', p', m'⟩
  change (blockDiagonal' fun a => x a ⊗ₖ (1 : Matrix (Σ c, α.Edge a c × Fin (L.graph.adj c d))
    (Σ c, α.Edge a c × Fin (L.graph.adj c d)) ℂ)) ⟨b, p, l.source, m, l.index⟩
      ⟨b', p', l'.source, m', l'.index⟩ = _
  obtain rfl | hl := eq_or_ne l l'
  · rw [blockDiagonal'_apply_eq (fun l : EdgeTo α.large.graph d => α.extend x l.source)]
    obtain rfl | hb := eq_or_ne b b'
    · rw [blockDiagonal'_apply_eq, extend, blockDiagonal'_apply_eq, kroneckerMap_apply,
        kroneckerMap_apply, one_apply, one_apply]
      refine congrArg _ (if_congr ⟨fun h => ?_, fun h => congrArg (fun m : α.Edge b l.source =>
        (⟨l.source, m, l.index⟩ : Σ c, α.Edge b c × Fin (L.graph.adj c d))) h⟩ rfl rfl)
      exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1
    · rw [blockDiagonal'_apply_ne _ _ _ hb, extend, blockDiagonal'_apply_ne _ _ _ hb]
  · rw [blockDiagonal'_apply_ne (fun l : EdgeTo α.large.graph d => α.extend x l.source) _ _ hl]
    obtain rfl | hb := eq_or_ne b b'
    · rw [blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_ne, mul_zero]
      intro h
      obtain ⟨c, i⟩ := l
      obtain ⟨c', i'⟩ := l'
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact hl (congrArg _ (Prod.mk.inj (eq_of_heq h)).2)
    · rw [blockDiagonal'_apply_ne _ _ _ hb]

/-- Conjugation by the amplitudes respects the prolongation of strings by one edge. -/
theorem amp_mul_extend_incl {n : ℕ} (x : K.Level n) (d : W) :
    α.amp (n + 1) d * α.extend (K.incl n x) d * (α.amp (n + 1) d)ᴴ =
      (blockDiagonal' fun l : EdgeTo α.large.graph d =>
        α.amp n l.source * α.extend x l.source * (α.amp n l.source)ᴴ).submatrix
          (α.large.pathSuccEquiv n d) (α.large.pathSuccEquiv n d) := by
  have h1 : (blockDiagonal' fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ
        α.value.block a d) * (blockDiagonal' fun a => x a ⊗ₖ
          (1 : Matrix (Σ b, Fin (K.graph.adj a b) × α.Edge b d)
            (Σ b, Fin (K.graph.adj a b) × α.Edge b d) ℂ)) *
      (blockDiagonal' fun a => (1 : Matrix (K.Path n a) (K.Path n a) ℂ) ⊗ₖ α.value.block a d)ᴴ =
      blockDiagonal' fun a => x a ⊗ₖ (1 : Matrix (Σ c, α.Edge a c × Fin (L.graph.adj c d))
        (Σ c, α.Edge a c × Fin (L.graph.adj c d)) ℂ) := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    refine congrArg _ (funext fun a => ?_)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, conjTranspose_one, Matrix.mul_one, α.isBiunitary.block_mul_conjTranspose]
  have h2 := congrArg (submatrix · (α.stepMidEquiv n d) (α.stepMidEquiv n d)) h1
  rw [extend_submatrix, ← submatrix_mul_equiv _ _ _ (α.stepColEquiv n d),
    ← submatrix_mul_equiv _ _ _ (α.stepColEquiv n d), ← conjTranspose_submatrix] at h2
  have h3 {m₁ m₂ m₃ : Type} [Fintype m₁] [Fintype m₂] [Fintype m₃] (A : Matrix m₁ m₂ ℂ)
      (B : Matrix m₂ m₃ ℂ) (C : Matrix m₃ m₃ ℂ) : A * B * C * (A * B)ᴴ = A * (B * C * Bᴴ) * Aᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [amp_succ, extend_incl, h3, h2, blockDiagonal'_mul, blockDiagonal'_mul,
    ← blockDiagonal'_conjTranspose]
  rw [← submatrix_mul_equiv _ _ _ (Equiv.refl _), ← submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  rfl

/-! ### Paths with one edge -/

/-- A row of the matrix of the amplitudes between paths with one edge. -/
theorem sum_amp_one {a : V} {c d : W} (s : K.Start a) (m : α.Edge a c) (l : Fin (L.graph.adj c d))
    (F : (Σ b, K.Path 1 b × α.Edge b d) → ℂ) :
    ∑ y, α.amp 1 d (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩)) y * F y =
      ∑ b, ∑ k : Fin (K.graph.adj a b), ∑ n : α.Edge b d,
        α.value k m n l * F ⟨b, .snoc ⟨a, k⟩ (.start s), n⟩ := by
  classical
  have h (y : Σ a', K.Path 0 a' × Σ b, Fin (K.graph.adj a' b) × α.Edge b d) :
      α.amp 1 d (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩)) ((α.stepColEquiv 0 d).symm y) =
        ∑ m' : α.Edge y.1 c, (if (⟨y.1, y.2.1, m'⟩ : Σ b, K.Path 0 b × α.Edge b c) =
          ⟨a, .start s, m⟩ then 1 else 0) * α.value y.2.2.2.1 m' y.2.2.2.2 l :=
    rfl
  rw [← Equiv.sum_comp (α.stepColEquiv 0 d).symm, Fintype.sum_sigma, Finset.sum_eq_single a,
    Fintype.sum_prod_type, Finset.sum_eq_single (.start s), Fintype.sum_sigma]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    rw [h, Finset.sum_eq_single m, if_pos rfl, one_mul]
    · rfl
    · exact fun m' _ hm => by rw [if_neg fun e => hm (by simpa using e), zero_mul]
    · exact fun hm => absurd (Finset.mem_univ _) hm
  · intro p _ hp
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [h, Finset.sum_eq_zero, zero_mul]
    intro m' _
    refine mul_eq_zero_of_left (if_neg fun e => hp ?_) _
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
  · exact fun hp => absurd (Finset.mem_univ _) hp
  · intro a' _ ha
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [h, Finset.sum_eq_zero, zero_mul]
    exact fun m' _ => mul_eq_zero_of_left (if_neg fun e => ha (congrArg Sigma.fst e)) _
  · exact fun ha => absurd (Finset.mem_univ _) ha

/-- Conjugation by the amplitudes on strings with one edge. -/
theorem amp_one_mul_extend_apply (x : K.Level 1) {a a' : V} {c c' d : W} (s : K.Start a) (s' : K.Start a')
    (m : α.Edge a c) (m' : α.Edge a' c') (l : Fin (L.graph.adj c d)) (l' : Fin (L.graph.adj c' d)) :
    (α.amp 1 d * α.extend x d * (α.amp 1 d)ᴴ) (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩))
        (.snoc ⟨c', l'⟩ (.start ⟨a', s', m'⟩)) =
      ∑ b, ∑ k : Fin (K.graph.adj a b), ∑ n : α.Edge b d, ∑ k' : Fin (K.graph.adj a' b),
        α.value k m n l * (x b (.snoc ⟨a, k⟩ (.start s)) (.snoc ⟨a', k'⟩ (.start s')) *
          conj (α.value k' m' n l')) := by
  rw [Matrix.mul_assoc, mul_apply, sum_amp_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, mul_apply]
  congr 1
  have h1 (y : Σ b, K.Path 1 b × α.Edge b d) :
      α.extend x d ⟨b, .snoc ⟨a, k⟩ (.start s), n⟩ y *
        (α.amp 1 d)ᴴ y (.snoc ⟨c', l'⟩ (.start ⟨a', s', m'⟩)) =
      conj (α.amp 1 d (.snoc ⟨c', l'⟩ (.start ⟨a', s', m'⟩)) y *
        conj (α.extend x d ⟨b, .snoc ⟨a, k⟩ (.start s), n⟩ y)) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
    rfl
  simp only [h1]
  rw [← map_sum, sum_amp_one, Finset.sum_eq_single b, map_sum]
  · refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_eq_single n, map_mul, Complex.conj_conj, extend, blockDiagonal'_apply_eq,
      kroneckerMap_apply, one_apply_eq, mul_one, mul_comm]
    · intro n' _ hn
      rw [extend, blockDiagonal'_apply_eq, kroneckerMap_apply, one_apply_ne hn.symm, mul_zero, map_zero,
        mul_zero]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  · intro b' _ hb
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun n' _ => ?_
    rw [extend, blockDiagonal'_apply_ne _ _ _ hb.symm, map_zero, mul_zero]
  · exact fun hb => absurd (Finset.mem_univ _) hb

end BiunitaryConnection

end Published2.Paragroup
