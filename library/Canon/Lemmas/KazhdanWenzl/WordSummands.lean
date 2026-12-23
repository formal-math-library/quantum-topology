/-
The summands of the word comodules of `O_q(SL_n)` cut out by the matrix units of the Hecke
algebra.
-/
import Canon.Lemmas.KazhdanWenzl.WordBlocks
import Canon.Lemmas.KazhdanWenzl.WordEndomorphisms
import Canon.Lemmas.Comodule.Retract

/-!
# The summands of the word comodules

Let `q` be a unit of a field `k` with `q ^ 2` admissible, and `W_m` the comodule of the words of
length `m` in `n` letters over `O_q(SL_n)`. The diagonal matrix units `E_T` of the Hecke algebra
with parameter `q ^ 2`, labelled by the standard tableaux `T` with `m` cells, act on `W_m` by
orthogonal idempotent maps of comodules with sum `1`. This file studies their images.

* `QuantumGroup.OqSL.wordSummand`: the image `L_T` of `E_T` on `W_m`, with its inclusion
  `wordSummandι` and projection `wordSummandπ`.
* `QuantumGroup.OqSL.wordSummandHom`: the map `L_U → L_V` given by the matrix unit `E_{VU}`;
  for tableaux of the same shape these maps compose, and `L_U ≅ L_V`
  (`QuantumGroup.OqSL.wordSummandIso`).
* `QuantumGroup.OqSL.id_wordSummand_eq_zero_iff`: `L_T` is zero exactly when the shape of `T`
  has more than `n` rows.
-/

universe u

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2)) {m : ℕ}

/-! ### Matrix units as maps of comodules -/

/-- The multiplication table of the matrix units on the word comodule, written with the
composition of maps of comodules. -/
theorem heckeEnd_matUnit_comp {U V V' W : Std m} (h₁ : U.shape = V.shape)
    (h₂ : V'.shape = W.shape) :
    heckeEnd q n m (matUnit ht V' W) ≫ heckeEnd q n m (matUnit ht U V) =
      if V = V' then heckeEnd q n m (matUnit ht U W) else 0 :=
  heckeEnd_matUnit_mul q n ht h₁ h₂

/-- A diagonal matrix unit acts on the word comodule by an idempotent. -/
theorem heckeEnd_matUnit_self_comp (T : Std m) :
    heckeEnd q n m (matUnit ht T T) ≫ heckeEnd q n m (matUnit ht T T) =
      heckeEnd q n m (matUnit ht T T) := by
  rw [heckeEnd_matUnit_comp q n ht rfl rfl, if_pos rfl]

/-! ### The summands -/

/-- The summand of the comodule of words of length `m` cut out by the diagonal matrix unit of a
standard tableau `T` with `m` cells: the image of this idempotent map of comodules. -/
noncomputable def wordSummand (T : Std m) : FDComod k (OqSL k q n).1 :=
  FDComod.image (heckeEnd q n m (matUnit ht T T)) (heckeEnd_matUnit_self_comp q n ht T)

/-- The inclusion of the summand of a standard tableau into the comodule of words. -/
noncomputable def wordSummandι (T : Std m) : wordSummand q n ht T ⟶ wordComodule q n m :=
  FDComod.imageι _ _

/-- The projection of the comodule of words onto the summand of a standard tableau. -/
noncomputable def wordSummandπ (T : Std m) : wordComodule q n m ⟶ wordSummand q n ht T :=
  FDComod.imageπ _ _

@[reassoc (attr := simp)]
theorem wordSummandι_π (T : Std m) :
    wordSummandι q n ht T ≫ wordSummandπ q n ht T = 𝟙 (wordSummand q n ht T) :=
  FDComod.imageι_π _ _

@[reassoc]
theorem wordSummandπ_ι (T : Std m) :
    wordSummandπ q n ht T ≫ wordSummandι q n ht T = heckeEnd q n m (matUnit ht T T) :=
  FDComod.imageπ_ι _ _

@[reassoc (attr := simp)]
theorem wordSummandι_heckeEnd (T : Std m) :
    wordSummandι q n ht T ≫ heckeEnd q n m (matUnit ht T T) = wordSummandι q n ht T :=
  FDComod.imageι_comp _ _

@[reassoc (attr := simp)]
theorem heckeEnd_wordSummandπ (T : Std m) :
    heckeEnd q n m (matUnit ht T T) ≫ wordSummandπ q n ht T = wordSummandπ q n ht T :=
  FDComod.comp_imageπ _ _

/-- The summand of a tableau is the zero comodule exactly when its matrix unit acts by zero on
words: when the shape of the tableau has more than `n` rows. -/
theorem id_wordSummand_eq_zero_iff (T : Std m) :
    𝟙 (wordSummand q n ht T) = 0 ↔ n < T.shape.colLen 0 := by
  rw [← heckeEnd_matUnit_eq_zero_iff q n ht (U := T) (V := T) rfl]
  constructor
  · intro h
    rw [← wordSummandπ_ι, ← Category.comp_id (wordSummandπ q n ht T), h, Limits.comp_zero,
      Limits.zero_comp]
  · intro h
    rw [← wordSummandι_π, ← wordSummandι_heckeEnd, h, Limits.comp_zero, Limits.zero_comp]

/-! ### Maps between summands of one word comodule -/

/-- The map from the summand of the tableau `U` to the summand of the tableau `V` given by the
matrix unit `E_{VU}` of the Hecke algebra; it is zero unless `U` and `V` have the same shape. -/
noncomputable def wordSummandHom (U V : Std m) : wordSummand q n ht U ⟶ wordSummand q n ht V :=
  wordSummandι q n ht U ≫ heckeEnd q n m (matUnit ht V U) ≫ wordSummandπ q n ht V

/-- The map from the summand of a tableau to itself is the identity. -/
@[simp]
theorem wordSummandHom_self (T : Std m) : wordSummandHom q n ht T T = 𝟙 _ := by
  rw [wordSummandHom, wordSummandι_heckeEnd_assoc, wordSummandι_π]

/-- The maps between the summands of tableaux of one shape compose. -/
theorem wordSummandHom_comp {U V W : Std m} (hUV : U.shape = V.shape) (hVW : V.shape = W.shape) :
    wordSummandHom q n ht U V ≫ wordSummandHom q n ht V W = wordSummandHom q n ht U W := by
  have h1 : heckeEnd q n m (matUnit ht V U) ≫ heckeEnd q n m (matUnit ht V V) =
      heckeEnd q n m (matUnit ht V U) := by
    rw [heckeEnd_matUnit_comp q n ht rfl hUV.symm, if_pos rfl]
  have h2 : heckeEnd q n m (matUnit ht V U) ≫ heckeEnd q n m (matUnit ht W V) =
      heckeEnd q n m (matUnit ht W U) := by
    rw [heckeEnd_matUnit_comp q n ht hVW.symm hUV.symm, if_pos rfl]
  simp only [wordSummandHom, Category.assoc]
  rw [wordSummandπ_ι_assoc, reassoc_of% h1, reassoc_of% h2]

/-- The summands of two standard tableaux of the same shape are isomorphic, by the matrix units
between the two tableaux. -/
noncomputable def wordSummandIso {U V : Std m} (h : U.shape = V.shape) :
    wordSummand q n ht U ≅ wordSummand q n ht V where
  hom := wordSummandHom q n ht U V
  inv := wordSummandHom q n ht V U
  hom_inv_id := by rw [wordSummandHom_comp q n ht h h.symm, wordSummandHom_self]
  inv_hom_id := by rw [wordSummandHom_comp q n ht h.symm h, wordSummandHom_self]

/-! ### Tensoring a summand with the vector comodule -/

/-! ### The empty tableau -/

end OqSL

end QuantumGroup
