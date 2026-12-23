/-
The tensor product of two summands of the word comodules of `O_q(SL_n)` in the Grothendieck ring.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Grothendieck.RetractDecomposition
import Canon.Lemmas.Hecke.Seminormal.LRFactorisation
import Canon.Lemmas.KazhdanWenzl.WordComoduleShift

/-!
# The tensor product of two summands of the word comodules

Let `q` be a unit of a field `k` of characteristic zero with `q ^ 2` admissible, and `W_m` the
comodule of the words of length `m` in `n` letters over `O_q(SL_n)`, on which the Hecke algebra
with parameter `q ^ 2` acts (`QuantumGroup.OqSL.heckeEnd`). Splitting a word of length `a + b`
into its first `a` and its last `b` letters embeds the tensor product of the images of the
diagonal matrix units `E_S` on `W_a` and `E_{S'}` on `W_b` into `W_{a+b}` as the image of the
idempotent `E_S ⊗ E_{S'}` of the Hecke algebra, and this idempotent factors through the diagonal
matrix units with the Littlewood–Richardson numbers `HeckeAlgebraB.ContentRep.lrNumber` as
multiplicities. Hence the classes of these images multiply in the Grothendieck ring by these
numbers, which depend neither on `q` nor on `n`.

* `QuantumGroup.OqSL.mk_tensor_eq_sum_lrNumber_of_retract`: the class of the tensor product of
  the images of `E_S` and `E_{S'}` is the sum of the classes of the images of the diagonal matrix
  units of a system of tableaux, one for each shape with `a + b` cells, with the
  Littlewood–Richardson numbers as multiplicities.
-/

universe u

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  TensorCat

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] [CharZero k] (q : kˣ) (n : ℕ) (ht : Admissible (q ^ 2))

/-- **The tensor product of two summands of the word comodules.** Let `S` and `S'` be standard
tableaux with `a` and `b` cells, `Y` and `Y'` the images of their diagonal matrix units on the
comodules of words of lengths `a` and `b` (given as retracts), `rep` a system of standard
tableaux with `a + b` cells, one for each shape, and `L i` the image of the diagonal matrix unit
of `rep i` on the comodule of words of length `a + b`. In the Grothendieck ring, the class of
`Y ⊗ Y'` is the sum of the classes of the `L i`, with the Littlewood–Richardson numbers of the
three shapes as multiplicities. -/
theorem mk_tensor_eq_sum_lrNumber_of_retract {a b : ℕ} (S : Std a) (S' : Std b)
    {Y Y' : FDComod k (OqSL k q n).1} (i : Y ⟶ wordComodule q n a) (p : wordComodule q n a ⟶ Y)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = heckeEnd q n a (matUnit ht S S))
    (i' : Y' ⟶ wordComodule q n b) (p' : wordComodule q n b ⟶ Y') (hip' : i' ≫ p' = 𝟙 Y')
    (hpi' : p' ≫ i' = heckeEnd q n b (matUnit ht S' S')) {ι : Type*} [Fintype ι]
    (rep : ι → Std (a + b)) (hrep : ∀ T : Std (a + b), ∃! j, (rep j).shape = T.shape)
    (L : ι → FDComod k (OqSL k q n).1) (iL : ∀ j, L j ⟶ wordComodule q n (a + b))
    (pL : ∀ j, wordComodule q n (a + b) ⟶ L j) (hL : ∀ j, iL j ≫ pL j = 𝟙 (L j))
    (hLe : ∀ j, pL j ≫ iL j = heckeEnd q n (a + b) (matUnit ht (rep j) (rep j))) :
    (GrothendieckRing.mk (Y ⊗ Y') : GrothendieckRing (FDComod k (OqSL k q n).1)) =
      ∑ j, lrNumber S.shape S'.shape (rep j).shape • GrothendieckRing.mk (L j) := by
  classical
  have : Limits.HasFiniteBiproducts (FDComod k (OqSL k q n).1) :=
    Limits.HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨u, v, hEu, hvE, huv, hsum⟩ := exists_factorisation_lrIdem ht S S' rep hrep
  refine GrothendieckRing.mk_eq_sum_nsmul_of_factorisation
    (heckeEnd q n (a + b)).toRingHom (P := lrIdem ht S S')
    ((i ⊗ₘ i') ≫ (wordAddIso q n a b).inv) ((wordAddIso q n a b).hom ≫ (p ⊗ₘ p')) ?_ ?_
    (fun j => matUnit ht (rep j) (rep j)) L iL pL hL hLe
    (fun j => lrNumber S.shape S'.shape (rep j).shape) u v hEu hvE huv hsum
  · rw [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, hip, hip',
      id_tensorHom_id]
  · have h := heckeEnd_incl_mul_shift q n a b (matUnit ht S S) (matUnit ht S' S')
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, hpi, hpi']
    exact h.symm

end OqSL

end QuantumGroup
