/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.ConjugateVectors
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedDeformation
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange

/-!
# Versal families of words

The torsor on a curve glued by a word is a member of a versal family over an affine space that is
glued by a word as well, if the group is simply connected.

## Main results

* `HopfAlgebra.CellDatum.exists_isVersalAt_word`
-/

noncomputable section

universe u

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- A product over a list with at most one factor different from `1`. -/
theorem List.prod_ofFn_eq_of_ne {M : Type*} [Monoid M] {n : ℕ} {f : Fin n → M} (m : Fin n)
    (h : ∀ l, l ≠ m → f l = 1) : (List.ofFn f).prod = f m := by
  induction n with
  | zero => exact m.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction m using Fin.cases with
    | zero =>
      rw [List.prod_eq_one fun y hy ↦ ?_, mul_one]
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      exact h _ (Fin.succ_ne_zero j)
    | succ m =>
      rw [h 0 (Fin.succ_ne_zero m).symm, one_mul]
      exact ih m fun l hl ↦ h _ fun e ↦ hl (Fin.succ_injective _ e)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- If the coroots span the cocharacters, points that reduce to the unit along an ideal of square
zero are products of root elements. -/
theorem mem_elementary_of_pointsMap_eq_one [Infinite k] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {L L₀ : Type u} [CommRing L] [Algebra k L]
    [CommRing L₀] [Algebra k L₀] {f : L →ₐ[k] L₀} (sq : RingHom.ker f.toRingHom ^ 2 = ⊥)
    {z : Points k H L} (hz : pointsMap k H f z = 1) : z ∈ D.elementary L := by
  have := D.finite_index
  obtain ⟨m, c, i, h, -, hc⟩ := D.exists_conjugates hD
  rw [hc L _ sq z (pointsMap_mk_eq_one_iff.2 fun a ↦ ?_)]
  · refine list_prod_mem fun y hy ↦ ?_
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    have hj : pointsMap k H (Algebra.ofId k L) (c j) ∈ D.elementary L :=
      D.pointsMap_mem_elementary _ (D.elementary_eq_top hD k ▸ Subgroup.mem_top _)
    exact mul_mem (mul_mem hj (D.x_mem_elementary _ _)) (inv_mem hj)
  · have := congrArg (fun y ↦ Points.toAlgHom y a) hz
    rw [Points.toAlgHom_pointsMap, Points.toAlgHom_one_apply] at this
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact this.trans (f.commutes _).symm

/-- The product of a list of words. -/
theorem word_flatten {R : Type*} [CommRing R] [Algebra k R] (l : List (List (ι × R))) :
    D.word l.flatten = (l.map D.word).prod := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.flatten_cons, word_append, ih, List.map_cons, List.prod_cons]

end HopfAlgebra.CellDatum

namespace MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

/-- The line through the origin in a coordinate direction, on first-order polynomials. -/
def lineMap (l : Fin n) : TrivSqZeroExt k k →ₗ[k] MvPolynomial (Fin n) k :=
  Algebra.linearMap k _ ∘ₗ (TrivSqZeroExt.fstHom k k k).toLinearMap +
    LinearMap.toSpanSingleton k _ (X l) ∘ₗ TrivSqZeroExt.sndHom k k

theorem tangentPoint_lineMap_self (l : Fin n) (t : TrivSqZeroExt k k) :
    tangentPoint (0 : Fin n → k) (Pi.single l (1 : k)) (lineMap l t) = AlgHom.id k _ t := by
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [lineMap, tangentPoint, TrivSqZeroExt.algebraMap_eq_inl]

theorem tangentPoint_lineMap_of_ne {l m : Fin n} (h : l ≠ m) (t : TrivSqZeroExt k k) :
    tangentPoint (0 : Fin n → k) (Pi.single m (1 : k)) (lineMap l t) =
      (Algebra.ofId k (TrivSqZeroExt k k)).comp (TrivSqZeroExt.fstHom k k k) t := by
  refine TrivSqZeroExt.ext ?_ ?_ <;>
    simp [lineMap, tangentPoint, h, Algebra.ofId_apply]

theorem aeval_zero_lineMap (l : Fin n) (t : TrivSqZeroExt k k) :
    aeval (0 : Fin n → k) (lineMap l t) = TrivSqZeroExt.fstHom k k k t := by
  simp [lineMap]

/-- A linear map that an algebra map carries to an algebra map, on tensor products. -/
theorem map_rTensor_eq {R S T A : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing T] [Algebra k T] [CommRing A] [Algebra k A] {φ : R →ₐ[k] S} {L : T →ₗ[k] R}
    {ψ : T →ₐ[k] S} (h : ∀ t, φ (L t) = ψ t) (s : T ⊗[k] A) :
    Algebra.TensorProduct.map φ (AlgHom.id k A) (L.rTensor A s) =
      Algebra.TensorProduct.map ψ (AlgHom.id k A) s := by
  induction s with
  | zero => simp
  | tmul t a => simp [h]
  | add s s' hs hs' => simp only [map_add, hs, hs']

end MvPolynomial

namespace HopfAlgebra.CellDatum

open ClassicalLanglands.BunG.TwoChartTorsor (exists_spanning_points ker_map_id_sq ker_fstHom_sq)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {A : Type u} [CommRing A]
  [Algebra k A] {r : ℕ}

open MvPolynomial in
/-- The words of a family over an affine space with given tangent vectors at the origin. -/
theorem map_word_lineMap {S : Type u} [CommRing S] [Algebra k S]
    {φ : MvPolynomial (Fin r) k →ₐ[k] S} {l : Fin r} {ψ : TrivSqZeroExt k k →ₐ[k] S}
    (h : ∀ t, φ (lineMap l t) = ψ t) (v : List (ι × TrivSqZeroExt k k ⊗[k] A)) :
    paramMap H A φ (D.word (v.map (Prod.map id ((lineMap l).rTensor A)))) =
      paramMap H A ψ (D.word v) := by
  rw [map_word, map_word, List.map_map]
  exact congrArg D.word (List.map_congr_left fun p _ ↦ Prod.ext rfl (map_rTensor_eq h p.2))

/-- The value of a constant word followed by a list of words. -/
theorem paramMap_word_append_flatten {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (w : List (ι × k ⊗[k] A)) (V : Fin r → List (ι × R ⊗[k] A)) :
    paramMap H A φ (D.word (w.map (Prod.map id (Algebra.TensorProduct.map (Algebra.ofId k R)
        (AlgHom.id k A))) ++ (List.ofFn V).flatten)) =
      paramMap H A (Algebra.ofId k S) (D.word w) *
        (List.ofFn fun l ↦ paramMap H A φ (D.word (V l))).prod := by
  rw [word_append, map_mul, word_flatten, ← map_word, paramMap_paramMap, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  exact congrArg (fun f ↦ paramMap H A f (D.word w) * _) (Subsingleton.elim _ _)

open MvPolynomial in
/-- Words over the dual numbers that reduce to the unit are the tangent vectors in the coordinate
directions of a family of words over an affine space. -/
theorem exists_word_of_tangents (w : List (ι × k ⊗[k] A))
    (v : Fin r → List (ι × TrivSqZeroExt k k ⊗[k] A))
    (hv : ∀ l, paramMap H A (TrivSqZeroExt.fstHom k k k) (D.word (v l)) = 1) :
    ∃ W : List (ι × MvPolynomial (Fin r) k ⊗[k] A),
      paramMap H A (aeval (0 : Fin r → k)) (D.word W) = D.word w ∧
      ∀ l, paramMap H A (MvPolynomial.tangentPoint 0 (Pi.single l (1 : k))) (D.word W) =
        paramMap H A (Algebra.ofId k _) (D.word w) * D.word (v l) := by
  refine ⟨_, (D.paramMap_word_append_flatten _ w fun l ↦
      (v l).map (Prod.map id ((lineMap l).rTensor A))).trans ?_, fun l ↦
    (D.paramMap_word_append_flatten _ w _).trans (congrArg (_ * ·) ?_)⟩
  · rw [List.prod_eq_one, mul_one, Subsingleton.elim (Algebra.ofId k k) (AlgHom.id k k),
      paramMap_id]
    intro y hy
    obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact (D.map_word_lineMap (aeval_zero_lineMap l) (v l)).trans (hv l)
  · rw [List.prod_ofFn_eq_of_ne l fun m hm ↦ ?_]
    · exact (D.map_word_lineMap (tangentPoint_lineMap_self l) (v l)).trans (paramMap_id _)
    · refine (D.map_word_lineMap (tangentPoint_lineMap_of_ne hm) (v m)).trans ?_
      rw [← paramMap_paramMap, hv, map_one]

variable {C : TwoChartCurve k}

open MvPolynomial in
/-- **Versal families of words.** For a simply connected group the torsor glued by a word is a
member of a versal family of torsors glued by a word over an affine space. -/
theorem exists_isVersalAt_word [Infinite k] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) [Algebra.FiniteType k H]
    [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (w : List (ι × k ⊗[k] C.A)) :
    ∃ (r : ℕ) (W : List (ι × MvPolynomial (Fin r) k ⊗[k] C.A)),
      paramMap H C.A (aeval (0 : Fin r → k)) (D.word W) = D.word w ∧
      ∀ T : ClassicalLanglands.BunG.TwoChartTorsor H C _, T.IsGluedBy (D.word W) →
        T.IsVersalAt (aeval (0 : Fin r → k)) := by
  obtain ⟨r, g, hg, hs⟩ := exists_spanning_points (C := C) hμ (D.word w)
  let c : Points k H (TrivSqZeroExt k k ⊗[k] C.A) := paramMap H C.A (Algebra.ofId k _) (D.word w)
  have hn (l : Fin r) : paramMap H C.A (TrivSqZeroExt.fstHom k k k) (c⁻¹ * g l) = 1 := by
    rw [map_mul, map_inv, paramMap_paramMap, hg,
      Subsingleton.elim (AlgHom.comp _ _) (AlgHom.id k k), paramMap_id, inv_mul_cancel]
  have sq := ker_map_id_sq TrivSqZeroExt.fst_surjective (ker_fstHom_sq (k := k) k) C.A
  have he (l : Fin r) : c⁻¹ * g l ∈ D.elementary _ :=
    D.mem_elementary_of_pointsMap_eq_one hD sq (hn l)
  choose v hv using fun l ↦ D.exists_word_eq (he l)
  obtain ⟨W, hW₀, hW⟩ := D.exists_word_of_tangents w v fun l ↦ by rw [hv, hn]
  refine ⟨r, W, hW₀, hs r _ 0 hW₀ fun l ↦ ⟨Pi.single l 1, ?_⟩⟩
  rw [hW, hv, mul_inv_cancel_left]

end HopfAlgebra.CellDatum
