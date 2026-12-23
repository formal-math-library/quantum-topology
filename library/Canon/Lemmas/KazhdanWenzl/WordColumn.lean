/-
Adding a full column to a Young diagram does not change the simple constituent of the word
comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.Seminormal.DetBlock
import Canon.Lemmas.KazhdanWenzl.DetLine
import Canon.Lemmas.KazhdanWenzl.FullColumns
import Canon.Lemmas.KazhdanWenzl.WordComoduleShift
import Canon.Lemmas.KazhdanWenzl.WordPieri

/-!
# Full columns and the word comodules

Let `q` be a unit of a field `k` with `q ^ 2` admissible, and let `W_m` be the comodule of the
words of length `m` in `n` letters over `O_q(SL_n)`, on which the Hecke algebra on `m` strands
acts. A standard tableau `T` with `m` cells and at most `n` rows cuts out of `W_m` the image of
its diagonal matrix unit. This file shows that the image does not change, up to isomorphism,
when a column of length `n` is added to the shape of `T`: the quantum determinant is trivial.

* `HeckeAlgebraB.ContentRep.seminormalRep_incl_matUnit_mul_shift_mul_eq`: the seminormal matrix
  of the product `p` of the diagonal matrix unit of `T` on the first `m` strands and of the sign
  idempotent of the last `n` strands has rank at most one in the rows of the tableaux with at
  most `n` rows.
* `QuantumGroup.OqSL.exists_heckeEnd_mul_eq_matUnit_self`: an idempotent of the Hecke algebra
  whose seminormal matrix has rank one in these rows acts on the words as an idempotent
  equivalent to a diagonal matrix unit.
* `QuantumGroup.OqSL.exists_comp_eq_heckeEnd_matUnit_self`: the diagonal matrix units of `T`
  and of a tableau `T'` of the shape of `T` with a column of length `n` added act on `W_m` and
  on `W_{m+n}` as the two composites of a pair of morphisms `W_m ⟶ W_{m+n} ⟶ W_m`.
* `QuantumGroup.OqSL.nonempty_iso_wordPieri_addColumn`: in the Pieri system of the vector
  comodule, the object of a diagram with a column of length `n` added is isomorphic to the
  object of the diagram.

On `W_{m+n} ≅ W_m ⊗ W_n` the element `p` acts as the tensor product of the matrix unit of `T`
and of the sign idempotent, and the latter factors through the unit comodule
(`QuantumGroup.OqSL.detOut_detIn`); so `p` is equivalent to the matrix unit of `T`. In the
Hecke algebra, `p` is an idempotent of rank one in the block of the shape of `T'`, up to the
blocks of the shapes with more than `n` rows, which act by zero on words.
-/

universe u

open CategoryTheory MonoidalCategory YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep

variable {R : Type*} [CommRing R] {t : Rˣ} {m n : ℕ} (ht : Admissible t)
  {ε : HeckeAlgebraB R ((t : R) - 1) t n}

/-- **Rank at most one.** Let every generator act by `-1` on `ε` from the left. In the seminormal
matrix of the product of the diagonal matrix unit of a standard tableau `T` of the first `m`
strands and of `ε` on the last `n` strands, the `2 × 2` minors with rows at two tableaux whose
shapes have at most `n` rows vanish. -/
theorem seminormalRep_incl_matUnit_mul_shift_mul_eq
    (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε) (T : Std m)
    {U U₀ : Std (m + n)} (hU : U.shape.colLen 0 ≤ n) (hU₀ : U₀.shape.colLen 0 ≤ n)
    (V V₀ : Std (m + n)) :
    seminormalRep ht (m + n)
        (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
          shift ((t : R) - 1) (t : R) m ε) U V₀ *
      seminormalRep ht (m + n)
        (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
          shift ((t : R) - 1) (t : R) m ε) U₀ V =
    seminormalRep ht (m + n)
        (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
          shift ((t : R) - 1) (t : R) m ε) U₀ V₀ *
      seminormalRep ht (m + n)
        (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
          shift ((t : R) - 1) (t : R) m ε) U V := by
  set p := incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) (matUnit ht T T) *
    shift ((t : R) - 1) (t : R) m ε with hp
  -- a row with a non-zero entry starts with `T` and has the shape of `T` with a column added
  have hrow : ∀ {W : Std (m + n)}, W.shape.colLen 0 ≤ n →
      ¬(W.take n = T ∧ W.shape = addColumn n T.shape) →
      ∀ V' : Std (m + n), seminormalRep ht (m + n) p W V' = 0 := by
    intro W hW hne V'
    by_contra h
    obtain ⟨h1, -, h2⟩ :=
      eq_addColumn_of_seminormalRep_incl_matUnit_mul_shift_ne_zero ht hε T h hW
    exact hne ⟨h1, h2⟩
  by_cases h1 : U.take n = T ∧ U.shape = addColumn n T.shape
  swap
  · rw [hrow hU h1 V₀, hrow hU h1 V, zero_mul, mul_zero]
  by_cases h2 : U₀.take n = T ∧ U₀.shape = addColumn n T.shape
  swap
  · rw [hrow hU₀ h2 V₀, hrow hU₀ h2 V, zero_mul, mul_zero]
  have key := seminormalRep_shift_mul_eq ht hε (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm) V₀ V
  simp only [hp, seminormalRep_incl_matUnit_mul_shift, h1.1, h2.1, true_and]
  split_ifs
  · linear_combination key
  · rw [mul_zero, mul_zero]
  · rw [zero_mul, zero_mul]
  · rfl

/-- The product of a matrix unit `E_{T' U₀}`, of an idempotent `p` twice and of a matrix unit
`E_{V₀ T'}` is the diagonal matrix unit of `T'` times the entry of `p` at `(U₀, V₀)`. -/
theorem matUnit_mul_mul_mul_matUnit {N : ℕ} {p : HeckeAlgebraB R ((t : R) - 1) t N}
    (hp : IsIdempotentElem p) {T' U₀ V₀ : Std N} (h₁ : T'.shape = U₀.shape)
    (h₂ : V₀.shape = T'.shape) :
    matUnit ht T' U₀ * p * (p * matUnit ht V₀ T') =
      seminormalRep ht N p U₀ V₀ • matUnit ht T' T' := by
  rw [mul_assoc, ← mul_assoc p, hp.eq, ← mul_assoc, matUnit_mul_mul_matUnit ht h₁ h₂]

/-- The entries of the seminormal matrix of the product of an element `p`, of the matrix units
`E_{V₀ T'}` and `E_{T' U₀}` and of `p` again are the products of an entry of the column `V₀` and
of an entry of the row `U₀` of the matrix of `p`. -/
theorem seminormalRep_mul_matUnit_mul_matUnit_mul {N : ℕ}
    (p : HeckeAlgebraB R ((t : R) - 1) t N) {T' U₀ V₀ : Std N} (h₁ : T'.shape = U₀.shape)
    (h₂ : V₀.shape = T'.shape) (U V : Std N) :
    seminormalRep ht N (p * matUnit ht V₀ T' * (matUnit ht T' U₀ * p)) U V =
      seminormalRep ht N p U V₀ * seminormalRep ht N p U₀ V := by
  have h : p * matUnit ht V₀ T' * (matUnit ht T' U₀ * p) = p * matUnit ht V₀ U₀ * p := by
    rw [mul_assoc, ← mul_assoc (matUnit ht V₀ T'), matUnit_mul_matUnit ht h₂ h₁, if_pos rfl,
      mul_assoc]
  rw [h, map_mul, map_mul, seminormalRep_matUnit ht (h₂.trans h₁), Matrix.mul_apply,
    Finset.sum_eq_single U₀]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro W _ hW
    rw [Matrix.mul_single_apply_of_ne (1 : R) V₀ U₀ U W hW, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ContentRep

end HeckeAlgebraB

namespace QuantumGroup

namespace OqSL

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2)) {m : ℕ}

/-- **Idempotents of rank one on the word comodule.** Let `p` be an idempotent of the Hecke
algebra on `N` strands that does not act by zero on the words in `n` letters, and let `T'` be a
standard tableau. Suppose that in the rows of the tableaux with at most `n` rows the seminormal
matrix of `p` vanishes outside the shape of `T'` and has vanishing `2 × 2` minors. Then there
are elements `u` and `v` of the Hecke algebra such that `u * v` acts on the words as the
diagonal matrix unit of `T'` and `v * u` acts as `p`. -/
theorem exists_heckeEnd_mul_eq_matUnit_self {N : ℕ}
    {p : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) N}
    (hidem : IsIdempotentElem p) (hp : heckeEnd q n N p ≠ 0) (T' : Std N)
    (hshape : ∀ U V : Std N, U.shape.colLen 0 ≤ n → seminormalRep ht N p U V ≠ 0 →
      U.shape = T'.shape)
    (hminor : ∀ U U₀ V V₀ : Std N, U.shape.colLen 0 ≤ n → U₀.shape.colLen 0 ≤ n →
      seminormalRep ht N p U V₀ * seminormalRep ht N p U₀ V =
        seminormalRep ht N p U₀ V₀ * seminormalRep ht N p U V) :
    ∃ u v : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) N,
      heckeEnd q n N (u * v) = heckeEnd q n N (matUnit ht T' T') ∧
      heckeEnd q n N (v * u) = heckeEnd q n N p := by
  have h0 := (heckeEnd_eq_zero_iff q n ht p).not.1 hp
  push Not at h0
  obtain ⟨U₀, V₀, hU₀, hc⟩ := h0
  have h₁ : T'.shape = U₀.shape := (hshape U₀ V₀ hU₀ hc).symm
  have h₂ : V₀.shape = T'.shape := by
    by_contra hne
    exact hc (seminormalRep_apply_of_shape_ne ht p U₀ V₀ fun e => hne (e.symm.trans h₁.symm))
  refine ⟨(seminormalRep ht N p U₀ V₀)⁻¹ • (matUnit ht T' U₀ * p), p * matUnit ht V₀ T',
    ?_, ?_⟩
  · rw [smul_mul_assoc, matUnit_mul_mul_mul_matUnit ht hidem h₁ h₂, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · rw [← sub_eq_zero, ← map_sub, heckeEnd_eq_zero_iff q n ht]
    intro U V hU
    rw [map_sub, Matrix.sub_apply, mul_smul_comm, map_smul, Matrix.smul_apply,
      seminormalRep_mul_matUnit_mul_matUnit_mul ht p h₁ h₂, hminor U U₀ V V₀ hU hU₀,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]

/-- **Adding a full column.** Let `T` be a standard tableau with `m` cells whose shape has at
most `n` rows, and `T'` a standard tableau with `m + n` cells whose shape is the shape of `T`
with a column of length `n` added. The diagonal matrix units of `T` and of `T'` act on the words
of lengths `m` and `m + n` as equivalent idempotents: they are the two composites of a pair of
morphisms between the word comodules. -/
theorem exists_comp_eq_heckeEnd_matUnit_self (T : Std m) (hT : T.shape.colLen 0 ≤ n)
    {T' : Std (m + n)} (hT' : T'.shape = addColumn n T.shape) :
    ∃ (f : wordComodule q n m ⟶ wordComodule q n (m + n))
      (g : wordComodule q n (m + n) ⟶ wordComodule q n m),
      f ≫ g = heckeEnd q n m (matUnit ht T T) ∧
        g ≫ f = heckeEnd q n (m + n) (matUnit ht T' T') := by
  have hTidem : IsIdempotentElem (matUnit ht T T) := by
    unfold IsIdempotentElem
    rw [matUnit_mul_matUnit ht rfl rfl, if_pos rfl]
  have hT'idem : IsIdempotentElem (matUnit ht T' T') := by
    unfold IsIdempotentElem
    rw [matUnit_mul_matUnit ht rfl rfl, if_pos rfl]
  obtain ⟨E, hE⟩ : ∃ E : wordComodule q n m ⟶ wordComodule q n m,
      E = heckeEnd q n m (matUnit ht T T) := ⟨_, rfl⟩
  have hEE : E ≫ E = E := by
    rw [hE]
    exact (map_mul (heckeEnd q n m) _ _).symm.trans (congrArg _ hTidem.eq)
  obtain ⟨p, hp⟩ : ∃ p : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) (m + n),
      p = incl (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) (Nat.le_add_right m n)
          (matUnit ht T T) *
        shift (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m (signIdem ht n) := ⟨_, rfl⟩
  -- the idempotent `p` on the words of length `m + n` is equivalent to `E`
  obtain ⟨α, β, hβα, hαβ⟩ : ∃ (α : wordComodule q n (m + n) ⟶ wordComodule q n m)
      (β : wordComodule q n m ⟶ wordComodule q n (m + n)),
      β ≫ α = E ∧ α ≫ β = heckeEnd q n (m + n) p := by
    refine ⟨(wordAddIso q n m n).hom ≫ (E ⊗ₘ detOut q n) ≫ (ρ_ _).hom,
      (ρ_ _).inv ≫ (E ⊗ₘ detIn q n) ≫ (wordAddIso q n m n).inv, ?_, ?_⟩
    · simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [tensorHom_comp_tensorHom_assoc, hEE, detIn_detOut ht, tensorHom_id,
        rightUnitor_naturality, Iso.inv_hom_id_assoc]
    · simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [tensorHom_comp_tensorHom_assoc, hEE, detOut_detIn ht, hp, hE]
      exact (heckeEnd_incl_mul_shift q n m n (matUnit ht T T) (signIdem ht n)).symm
  have hp0 : heckeEnd q n (m + n) p ≠ 0 := by
    intro h0
    have h1 : E = 0 := by
      calc E = (β ≫ α) ≫ β ≫ α := by rw [hβα, hEE]
        _ = β ≫ (α ≫ β) ≫ α := by simp only [Category.assoc]
        _ = 0 := by rw [hαβ, h0, Limits.zero_comp, Limits.comp_zero]
    rw [hE] at h1
    exact absurd ((heckeEnd_matUnit_eq_zero_iff q n ht rfl).1 h1) (not_lt.2 hT)
  have hpidem : IsIdempotentElem p := by
    rw [hp]
    exact isIdempotentElem_incl_mul_shift (a := ((q ^ 2 : kˣ) : k) - 1)
      (b := ((q ^ 2 : kˣ) : k)) hTidem (isIdempotentElem_signIdem ht n)
  obtain ⟨u, v, huv, hvu⟩ := exists_heckeEnd_mul_eq_matUnit_self q n ht hpidem hp0 T'
    (fun U V hU h => by
      rw [hp] at h
      rw [hT']
      exact (eq_addColumn_of_seminormalRep_incl_matUnit_mul_shift_ne_zero ht
        (T_mul_signIdem ht) T h hU).2.2)
    (fun U U₀ V V₀ hU hU₀ => by
      rw [hp]
      exact seminormalRep_incl_matUnit_mul_shift_mul_eq ht (T_mul_signIdem ht) T hU hU₀ V V₀)
  rw [map_mul] at huv hvu
  have huv' : heckeEnd q n (m + n) v ≫ heckeEnd q n (m + n) u =
      heckeEnd q n (m + n) (matUnit ht T' T') := huv
  have hvu' : heckeEnd q n (m + n) u ≫ heckeEnd q n (m + n) v = α ≫ β := hvu.trans hαβ.symm
  have hE'E' : heckeEnd q n (m + n) (matUnit ht T' T') ≫ heckeEnd q n (m + n) (matUnit ht T' T') =
      heckeEnd q n (m + n) (matUnit ht T' T') :=
    (map_mul (heckeEnd q n (m + n)) _ _).symm.trans (congrArg _ hT'idem.eq)
  refine ⟨β ≫ heckeEnd q n (m + n) u, heckeEnd q n (m + n) v ≫ α, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (heckeEnd q n (m + n) u), hvu', Category.assoc,
      ← Category.assoc β, hβα, hEE, hE]
  · rw [Category.assoc, ← Category.assoc α, ← hvu', Category.assoc, ← Category.assoc, huv',
      hE'E']

variable {n}

/-- **The full column in the Pieri system of `O_q(SL_n)`.** In the Pieri system of the vector
comodule of `O_q(SL_n)`, for `q ^ 2` admissible, the object of a Young diagram with at most `n`
rows with a column of length `n` added is isomorphic to the object of the diagram. -/
theorem nonempty_iso_wordPieri_addColumn (l : KazhdanWenzl.YDn n m) :
    Nonempty ((wordPieri q n ht).T (m + n) l.addColumn ≅ (wordPieri q n ht).T m l) := by
  obtain ⟨f, g, hfg, hgf⟩ := exists_comp_eq_heckeEnd_matUnit_self q n ht (KazhdanWenzl.YDn.tab l)
    (by rw [KazhdanWenzl.YDn.shape_tab]; exact l.2.2) (T' := KazhdanWenzl.YDn.tab l.addColumn)
    (by rw [KazhdanWenzl.YDn.shape_tab, KazhdanWenzl.YDn.shape_tab, KazhdanWenzl.YDn.val_addColumn])
  rw [← wordPieriProj_comp_wordPieriIncl] at hfg hgf
  refine ⟨⟨wordPieriIncl q ht l.addColumn ≫ g ≫ wordPieriProj q ht l,
    wordPieriIncl q ht l ≫ f ≫ wordPieriProj q ht l.addColumn, ?_, ?_⟩⟩
  · calc (wordPieriIncl q ht l.addColumn ≫ g ≫ wordPieriProj q ht l) ≫
          wordPieriIncl q ht l ≫ f ≫ wordPieriProj q ht l.addColumn
        = wordPieriIncl q ht l.addColumn ≫ (g ≫ (wordPieriProj q ht l ≫ wordPieriIncl q ht l) ≫
            f) ≫ wordPieriProj q ht l.addColumn := by simp only [Category.assoc]
      _ = wordPieriIncl q ht l.addColumn ≫ ((g ≫ f) ≫ g ≫ f) ≫
            wordPieriProj q ht l.addColumn := by rw [← hfg]; simp only [Category.assoc]
      _ = 𝟙 _ := by
        rw [hgf]
        simp only [Category.assoc, wordPieriIncl_comp_wordPieriProj_assoc,
          wordPieriIncl_comp_wordPieriProj]
  · calc (wordPieriIncl q ht l ≫ f ≫ wordPieriProj q ht l.addColumn) ≫
          wordPieriIncl q ht l.addColumn ≫ g ≫ wordPieriProj q ht l
        = wordPieriIncl q ht l ≫ (f ≫ (wordPieriProj q ht l.addColumn ≫
            wordPieriIncl q ht l.addColumn) ≫ g) ≫ wordPieriProj q ht l := by
          simp only [Category.assoc]
      _ = wordPieriIncl q ht l ≫ ((f ≫ g) ≫ f ≫ g) ≫ wordPieriProj q ht l := by
        rw [← hgf]; simp only [Category.assoc]
      _ = 𝟙 _ := by
        rw [hfg]
        simp only [Category.assoc, wordPieriIncl_comp_wordPieriProj_assoc,
          wordPieriIncl_comp_wordPieriProj]

end OqSL

end QuantumGroup
