import Canon.Braid.BlockCrossing
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Braiding
import Canon.Lemmas.Links3.Proofs.KazhdanWenzl.BraidDatumStrands
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin

/-!
# The braiding of words as the operator of a braid

The degrees of a braiding datum are the objects of a braided category: the braiding
`KazhdanWenzl.BraidDatum.braidIso` takes the first `a` strands across the other `m`. On the tensor
powers of `V = ι → k` it is the operator of a braid in the official representation of the crossing,
`QuantumGroup.braidGroupRepresentation`. The braid is `Braid.blockCrossing a m`, in which a cable of
`a` strands crosses a cable of `m` strands.

## Main results

* `Published3.Links.BraidDatum.arrayOp_braidIso`: the braiding is the operator of this braid.
-/

open KazhdanWenzl KazhdanWenzl.WordArray
open scoped TensorProduct

namespace Published3.Links.BraidDatum

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] {P : TubaWenzl.Param k}
  (B : BraidDatum P ι)

/-- The crossing of the strands `i` and `i + 1` among `n` strands. -/
private noncomputable def crossingOp (n i : ℕ) : Module.End k (⨂[k]^n (ι → k)) :=
  arrayOp n n (BraidDatum.placeVal i 2 n B.X)

/-- One strand crosses `m` strands. -/
private theorem arrayOp_strandBlock {n : ℕ} (m s c : ℕ) (h : n = s + (m + 1 + c)) :
    arrayOp n n (padL s (padR (m + 1) (m + 1) (B.strandBlock m) c)) =
      ((List.range m).reverse.map fun i => crossingOp B n (s + i)).prod := by
  induction m generalizing s with
  | zero =>
    simp only [BraidDatum.strandBlock]
    rw [padR_one, padL_one, ← show n = s + (0 + 1 + c) from h, arrayOp_one]
    rfl
  | succ m ih =>
    have h1 : padR (m + 1 + 1) (m + 1 + 1) (padR 2 2 B.X m) c = padR 2 2 B.X (m + c) := by
      rw [show m + 1 + 1 = 2 + m by omega]
      exact padR_padR 2 2 B.X m c
    have h2 : padR (m + 1 + 1) (m + 1 + 1) (padL 1 (B.strandBlock m)) c =
        padL 1 (padR (m + 1) (m + 1) (B.strandBlock m) c) := by
      rw [show m + 1 + 1 = 1 + (m + 1) by omega]
      exact padR_padL 1 (m + 1) (m + 1) (B.strandBlock m) c
    rw [BraidDatum.strandBlock, ← comp_padR, h1, h2, ← comp_padL, padL_padL, ← h, arrayOp_comp,
      ← Module.End.mul_eq_comp, ih (s + 1) (by omega), List.range_succ_eq_map]
    simp [crossingOp, BraidDatum.placeVal, Function.comp_def, add_assoc, add_comm 1,
      show n - s - 2 = m + c by omega]

/-- A block of `a` strands crosses `m` strands. -/
private theorem arrayOp_block {n : ℕ} (a m c : ℕ) (h : n = a + m + c) :
    arrayOp n n (padR (a + m) (m + a) (B.block a m) c) =
      ((List.range a).map fun j =>
        ((List.range m).reverse.map fun i => crossingOp B n (j + i)).prod).prod := by
  induction a generalizing c with
  | zero =>
    simp only [BraidDatum.block]
    rw [Nat.zero_add, Nat.add_zero, padR_one, ← show n = m + c by omega, arrayOp_one]
    rfl
  | succ a ih =>
    have h1 : padR (a + 1 + m) (a + m + 1) (padL a (B.strandBlock m)) c =
        padL a (padR (m + 1) (m + 1) (B.strandBlock m) c) := by
      rw [show a + 1 + m = a + (m + 1) by omega, show a + m + 1 = a + (m + 1) by omega]
      exact padR_padL a (m + 1) (m + 1) (B.strandBlock m) c
    have h2 : padR (a + m + 1) (m + (a + 1)) (padR (a + m) (m + a) (B.block a m) 1) c =
        padR (a + m) (m + a) (B.block a m) (1 + c) :=
      padR_padR (a + m) (m + a) (B.block a m) 1 c
    rw [BraidDatum.block, ← comp_padR, h1, h2, show a + m + 1 + c = n by omega, arrayOp_comp,
      ← Module.End.mul_eq_comp, ih (1 + c) (by omega), arrayOp_strandBlock B m a c (by omega),
      List.range_succ, List.map_append, List.prod_append]
    simp

omit [Fintype ι] [DecidableEq ι] in
/-- The crossing of a Kauffman braiding satisfies the relations of the braid groups. -/
theorem braidWordHom_crossing {V : Type*} [AddCommGroup V] [Module k V] {q r : kˣ}
    (D : KauffmanBraiding k V q r) (n : ℕ) :
    ∀ w ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom D.crossing n w = 1 := by
  refine TuraevBraid.yangBaxterArtin _ ?_ n
  have h := congrArg (TensorProduct.assoc k V V V).conj D.yang_baxter
  have h1 (X : Module.End k (V ⊗[k] V)) : (TensorProduct.assoc k V V V).conj
      (_root_.YangBaxter.lTensorAssoc k V X) = X.lTensor V := by
    ext
    simp [LinearEquiv.conj_apply, _root_.YangBaxter.lTensorAssoc]
  simp only [LinearEquiv.conj_comp, h1] at h
  exact h

/-- **The braiding.** The braiding of the degrees `X` and `Y` is the operator of the crossing of a
cable of `X` strands with a cable of `Y` strands, in the representation of the braid group given by
the crossing. -/
theorem arrayOp_braidIso (X Y : B.system.Cat) :
    arrayOp (X.as + Y.as) (X.as + Y.as) (B.braidIso X Y).hom.1 =
      (QuantumGroup.braidGroupRepresentation (toKauffman B).crossing (X.as + Y.as)
        (braidWordHom_crossing (toKauffman B) _)
        (BraidGroup.ofArtin _ (Braid.blockCrossing X.as Y.as))).toLinearMap := by
  have hc := braidWordHom_crossing (toKauffman B) (X.as + Y.as)
  let Φ : BraidGroup (X.as + Y.as) →* Module.End k (⨂[k]^(X.as + Y.as) (ι → k)) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (QuantumGroup.braidGroupRepresentation (toKauffman B).crossing (X.as + Y.as) hc)
  have hσ (i : Fin (X.as + Y.as - 1)) :
      Φ (BraidGroup.sigma i) = crossingOp B (X.as + Y.as) i :=
    (YangBaxter.braidGroupRepresentation_sigma _ _ hc i).1.trans (arrayOp_placeVal i B.X).symm
  change _ = Φ _
  have h := arrayOp_block B (n := X.as + Y.as) X.as Y.as 0 rfl
  rw [padR_zero (B.block_mem X.as Y.as)] at h
  have hr (n : ℕ) : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [B.braidIso_hom_val, h, Braid.blockCrossing]
  simp only [hr, ← List.map_reverse, List.map_map, map_list_prod, Function.comp_def,
    BraidGroup.ofArtin_σ, hσ]

end Published3.Links.BraidDatum
