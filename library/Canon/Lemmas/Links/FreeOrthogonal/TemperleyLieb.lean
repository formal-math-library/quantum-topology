/-
The Temperley–Lieb operators of a free orthogonal quantum group are intertwiners.
-/
import Canon.Lemmas.Links.FreeOrthogonal.CupAt
import Canon.Lemmas.Links.FreeOrthogonal.WordPower
import Canon.Published.FreeOrthogonal.TemperleyLieb

/-!
# Properties of the Temperley–Lieb operators

The Temperley–Lieb operators of `F` intertwine the tensor powers of every unitary matrix `u` with
`u F = F ū`, over an algebra that need not be commutative: of the fundamental matrix of the free
orthogonal quantum group `O⁺(F)`, and of every unitary complex matrix with this property.

* `map_mul_wordPower`: a Temperley–Lieb operator intertwines the tensor powers of `u`.
-/

open Matrix

namespace Published.FreeOrthogonal

variable {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ} {k l m r s : ℕ}

/-! ### The operations -/

theorem mem_temperleyLieb {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} :
    T ∈ temperleyLieb F k l ↔
      ∀ V : ∀ k l : ℕ, Submodule ℂ (Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ),
        (∀ r s, cupMatrix F r s ∈ V (r + s) (r + 2 + s)) → (∀ k, 1 ∈ V k k) →
        (∀ k l m, ∀ S ∈ V k l, ∀ T ∈ V l m, T * S ∈ V k m) →
        (∀ k l, ∀ T ∈ V k l, Tᴴ ∈ V l k) → T ∈ V k l := by
  simp only [temperleyLieb, Submodule.mem_iInf]

theorem cupMatrix_mem_temperleyLieb : cupMatrix F r s ∈ temperleyLieb F (r + s) (r + 2 + s) :=
  mem_temperleyLieb.2 fun _ h _ _ _ => h r s

theorem one_mem_temperleyLieb : 1 ∈ temperleyLieb F k k :=
  mem_temperleyLieb.2 fun _ _ h _ _ => h k

theorem mul_mem_temperleyLieb {S : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    {T : Matrix (Fin m → Fin n) (Fin l → Fin n) ℂ} (hT : T ∈ temperleyLieb F l m)
    (hS : S ∈ temperleyLieb F k l) : T * S ∈ temperleyLieb F k m :=
  mem_temperleyLieb.2 fun V h1 h2 h3 h4 => h3 k l m S (mem_temperleyLieb.1 hS V h1 h2 h3 h4) T
    (mem_temperleyLieb.1 hT V h1 h2 h3 h4)

theorem conjTranspose_mem_temperleyLieb {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F k l) : Tᴴ ∈ temperleyLieb F l k :=
  mem_temperleyLieb.2 fun V h1 h2 h3 h4 => h4 k l T (mem_temperleyLieb.1 hT V h1 h2 h3 h4)

/-- A property of the generators `1_r ⊗ t_F ⊗ 1_s` and of the identities that is kept by composition,
adjoints and linear combinations holds for all Temperley–Lieb operators. -/
theorem temperleyLieb_induction
    {p : ∀ (k l : ℕ) (T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ), T ∈ temperleyLieb F k l → Prop}
    (cup : ∀ r s, p (r + s) (r + 2 + s) (cupMatrix F r s) cupMatrix_mem_temperleyLieb)
    (one : ∀ k, p k k 1 one_mem_temperleyLieb)
    (mul : ∀ k l m S T hS hT, p k l S hS → p l m T hT → p k m (T * S) (mul_mem_temperleyLieb hT hS))
    (adjoint : ∀ k l T hT, p k l T hT → p l k Tᴴ (conjTranspose_mem_temperleyLieb hT))
    (zero : ∀ k l, p k l 0 (zero_mem _))
    (add : ∀ k l S T hS hT, p k l S hS → p k l T hT → p k l (S + T) (add_mem hS hT))
    (smul : ∀ k l (c : ℂ) T hT, p k l T hT → p k l (c • T) (Submodule.smul_mem _ c hT))
    {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} (hT : T ∈ temperleyLieb F k l) : p k l T hT :=
  (mem_temperleyLieb.1 hT (fun k l =>
    { carrier := {T | ∃ h : T ∈ temperleyLieb F k l, p k l T h}
      zero_mem' := ⟨_, zero k l⟩
      add_mem' := fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, add k l _ _ _ _ h1 h2⟩
      smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, smul k l c _ _ h⟩ })
    (fun r s => ⟨_, cup r s⟩) (fun k => ⟨_, one k⟩)
    (fun k l m _ ⟨_, h1⟩ _ ⟨_, h2⟩ => ⟨_, mul k l m _ _ _ _ h1 h2⟩)
    fun k l _ ⟨_, h⟩ => ⟨_, adjoint k l _ _ h⟩).2

/-- The entries of the matrix of `1_r ⊗ t_F ⊗ 1_s`: the word `p q` goes to the words `p a b q`, with
the coefficient `F b a`. -/
theorem cupMatrix_append (p p' : Fin r → Fin n) (q q' : Fin s → Fin n) (a b : Fin n) :
    cupMatrix F r s (Fin.append (Fin.append p' ![a, b]) q') (Fin.append p q) =
      if p' = p ∧ q' = q then F b a else 0 :=
  toMatrix_cupAt_append F p p' q q' a b

/-! ### Temperley–Lieb operators are intertwiners -/

section Intertwiner

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {u : Matrix (Fin n) (Fin n) B}

/-- The vector `t_F` is fixed by `u ⊗ u`. -/
theorem sum_smul_mul_eq (hu : u ∈ unitary (Matrix (Fin n) (Fin n) B))
    (hF : u * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * u.map star) (a b : Fin n) :
    ∑ c, ∑ d, F d c • (u a c * u b d) = F b a • (1 : B) := by
  have h1 : ∀ c, ∑ d, F d c • u b d = ∑ e, F b e • star (u e c) := by
    intro c
    have := congrFun (congrFun hF b) c
    simpa [Matrix.mul_apply, Algebra.smul_def, Algebra.commutes] using this
  have h2 : ∀ e, ∑ c, u a c * star (u e c) = if a = e then 1 else 0 := fun e =>
    congrFun (congrFun (Unitary.mem_iff.1 hu).2 a) e
  calc ∑ c, ∑ d, F d c • (u a c * u b d)
      = ∑ c, u a c * ∑ d, F d c • u b d := by simp only [Finset.mul_sum, mul_smul_comm]
    _ = ∑ e, F b e • ∑ c, u a c * star (u e c) := by
        simp only [h1, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
        exact Finset.sum_comm
    _ = F b a • 1 := by simp [h2]

theorem map_cupMatrix_mul_wordPower (hu : u ∈ unitary (Matrix (Fin n) (Fin n) B))
    (hF : u * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * u.map star) :
    (cupMatrix F r s).map (algebraMap ℂ B) * wordPower u (r + s) =
      wordPower u (r + 2 + s) * (cupMatrix F r s).map (algebraMap ℂ B) := by
  ext x y
  obtain ⟨⟨x, q'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
  obtain ⟨⟨p', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
  obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
  obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv _).symm.surjective x
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, finTwoArrowEquiv_symm_apply, Matrix.mul_apply,
    sum_append, sum_two, map_apply, cupMatrix_append, wordPower_append, apply_ite (algebraMap ℂ B),
    map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc algebraMap ℂ B (F b a) * (wordPower u r p' p * wordPower u s q' q)
      = wordPower u r p' p * (F b a • 1) * wordPower u s q' q := by
        simp only [Algebra.smul_def, mul_one, ← mul_assoc, Algebra.commutes]
    _ = _ := by
        rw [← sum_smul_mul_eq hu hF]
        simp only [Finset.mul_sum, Finset.sum_mul, wordPower_two]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
        rfl

/-- For a unitary matrix `u` with `u F = F ū`, the Temperley–Lieb operators of `F` intertwine the
tensor powers of `u`. -/
theorem map_mul_wordPower [StarModule ℂ B] (hu : u ∈ unitary (Matrix (Fin n) (Fin n) B))
    (hF : u * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * u.map star)
    {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} (hT : T ∈ temperleyLieb F k l) :
    T.map (algebraMap ℂ B) * wordPower u k = wordPower u l * T.map (algebraMap ℂ B) := by
  induction hT using temperleyLieb_induction with
  | cup r s => exact map_cupMatrix_mul_wordPower hu hF
  | one k => simp
  | mul k l m S T _ _ h1 h2 =>
    rw [Matrix.map_mul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  | adjoint k l T _ h =>
    have hk := (Unitary.mem_iff.1 (wordPower_mem_unitary hu k)).2
    have hl := (Unitary.mem_iff.1 (wordPower_mem_unitary hu l)).1
    rw [star_eq_conjTranspose] at hk hl
    have h1 : (wordPower u l)ᴴ * T.map (algebraMap ℂ B) =
        T.map (algebraMap ℂ B) * (wordPower u k)ᴴ :=
      calc (wordPower u l)ᴴ * T.map (algebraMap ℂ B)
          = (wordPower u l)ᴴ * (T.map (algebraMap ℂ B) * wordPower u k) * (wordPower u k)ᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc (T.map _), hk, Matrix.mul_one]
        _ = _ := by rw [h, ← Matrix.mul_assoc, hl, Matrix.one_mul]
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, ← conjTranspose_map _ fun c => algebraMap_star_comm c] at h2
    exact h2
  | zero k l => simp
  | add k l S T _ _ h1 h2 =>
    rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.mul_add, h1, h2]
  | smul k l c T _ h =>
    have hc : (c • T).map (algebraMap ℂ B) = c • T.map (algebraMap ℂ B) :=
      Matrix.ext fun i j => by simp [Algebra.smul_def]
    rw [hc, Matrix.smul_mul, Matrix.mul_smul, h]

end Intertwiner

end Published.FreeOrthogonal
