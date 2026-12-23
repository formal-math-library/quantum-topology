/-
Homology cylinders with a value computed up to internal degree one.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.OfLinking
import Canon.Lemmas.FurtherTheory.CylinderValues.Untwisted
import Canon.Lemmas.FurtherTheory.RealisedValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingLaws
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorAssembly
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.FurtherTheory.YTripod.Value

/-!
# Homology cylinders with a value computed up to internal degree one

Three clasps below a commutator give homology cylinders over `F_3` whose values, without the struts,
begin with the empty diagram and a multiple of the tripod on the colours `1⁺`, `2⁺`, `3⁺`.  In every
genus there is a homology cylinder with a value that has no diagram with exactly one vertex.

## Main results

* `FurtherTheory.CylinderValues.exists_isLMOValue_arcs`.
* `FurtherTheory.CylinderValues.exists_isLMOValue_tripod`.
* `FurtherTheory.CylinderValues.exists_isLMOValue_iDegreePart_one`.
* `FurtherTheory.CylinderValues.yPart_ne_of_isLMOValue`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations StrandChord CylinderLie Matrix
open JacobiSeries (iDegreePart iFilter sPart yPart recolour)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The part without struts and the parts of the internal degrees are independent. -/
theorem iDegreePart_yPart {C : Type} (m : ℕ) (x : JacobiSeries ℚ C) :
    iDegreePart ℚ C m (yPart ℚ C x) = yPart ℚ C (iDegreePart ℚ C m x) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [iDegreePart, yPart, GradedCompletion.component_mapL,
    YTripod.keep_vertexCount_keep_substantial]

/-- The normalisation leaves the part of internal degree one alone. -/
theorem iDegreePart_one_comp_tGenus {g f : ℕ} (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    (u : TsA ℚ g f) {t : TsA ℚ g g} (ht : t.1 = tGenus Φ g) :
    iDegreePart ℚ _ 1 (TsA.comp u t).1 = iDegreePart ℚ _ 1 u.1 := by
  have hq := iDegreePart_one_eq_zero_iff.1 (iDegreePart_one_tGenus Φ g)
  obtain ⟨q, rfl⟩ : ∃ q, t = TsA.id ℚ g + q := ⟨t - TsA.id ℚ g, by abel⟩
  rw [← ht, show sPart ℚ _ (TsA.id ℚ g + q).1 = (TsA.id ℚ g).1 from by
    rw [ht, sPart_tGenus hA hΦ], Submodule.coe_add, add_sub_cancel_left] at hq
  rw [TsA.comp_add, TsA.comp_id, Submodule.coe_add, map_add,
    iDegreePart_one_of_mem_iFilter (x := (TsA.comp u q).1), add_zero]
  simpa using TsA.iFilter_comp (a := 0) (b := 2) (x := u) (by simp [iFilter]) hq

/-- Over a surface with a handle the identity is not the empty diagram. -/
theorem tsA_id_ne_one {g : ℕ} (i : Fin g) : (TsA.id ℚ g).1 ≠ 1 := fun h => by
  have h' := congrArg (DiagramSpace.crossEval ℚ fun _ a => if a = (0 : Fin 3) then (1 : ℚ) else 0)
    (congrArg (GradedCompletion.component _ 1) h)
  rw [TsA.id, JacobiSeries.component_exp_ofHomogeneous, GradedCompletion.component_one,
    if_neg one_ne_zero] at h'
  simp [DiagramSpace.crossEval_strut] at h'
  exact i.pos.ne' (by exact_mod_cast h')

/-- **The values of the normalised invariant of a homology cylinder have struts** when the surface
has a handle. -/
theorem yPart_ne_of_isLMOValue {g : ℕ} (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (i : Fin g)
    {x : Cylinder g} {w v : NonAssocWord Unit} {z : TsA ℚ g g} (hz : IsLMOValue Φ w v x.1 z) :
    yPart ℚ _ z.1 ≠ z.1 := fun h => by
  obtain ⟨M, hM, hcyl⟩ := x.2
  rw [← hM] at hz
  obtain ⟨he, y, -, hy, hexp⟩ := eq_id_mul_yPart_of_isLMOValue hA hΦ (readsLinking hA hΦ) hcyl.2.2 hz
  have h0 : GradedCompletion.component _ 0 y = 0 := by
    rw [← JacobiSeries.mem_iFilter_iff.1 hy 0,
      DiagramSpace.keepGe_eq_zero (by omega) (GradedCompletion.component_mem 0 y)]
  rw [hexp] at he h
  rw [← h] at he
  refine tsA_id_ne_one i ?_
  rw [← mul_one (TsA.id ℚ g).1, ← GradedCompletion.exp_mul_exp_neg h0, ← mul_assoc, ← he]

/-- **Three clasps below a commutator**: a homology cylinder over `F_3` with a value whose diagrams
with exactly one vertex are known, a multiple of the tripod. -/
theorem exists_isLMOValue_arcs (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (σ : Fin 4 → Bool) :
    ∃ (x : Cylinder 3) (z : TsA ℚ 3 3),
      IsLMOValue Φ (leftBracketedWord 3) (leftBracketedWord 3) x.1 z ∧
      iDegreePart ℚ _ 1 (yPart ℚ _ z.1) = -BorromeanArcs.weight σ • YTripod.tripodSeries := by
  obtain ⟨c, u, t, hc, hu, ht, hz⟩ := YTripod.exists_value hA hΦ σ
  obtain ⟨c', u', t', hc', hu', ht', hz'⟩ := YTripod.exists_value hA hΦ ![true, false, true, false]
  obtain rfl : t = t' := Subtype.ext (ht.trans ht'.symm)
  obtain ⟨x, hx⟩ := exists_cylinder_of_hasLinking hc
  refine ⟨x, _, hx ▸ hz, ?_⟩
  have h := YTripod.iDegreePart_yPart_sub hA hΦ hu hu' ht (by
    simpa using sub_mem
      (sub_expStruts_mem_iFilter_of_isLMOValue hA hΦ (readsLinking hA hΦ) c _ _ hc hz)
      (sub_expStruts_mem_iFilter_of_isLMOValue hA hΦ (readsLinking hA hΦ) c' _ _ hc' hz'))
  rw [map_sub, iDegreePart_yPart 1 (TsA.comp u' t).1, iDegreePart_one_comp_tGenus hA hΦ u' ht,
    iDegreePart_one_of_untwisted hA hΦ hu', map_zero, sub_zero] at h
  rw [h]
  congr 1
  norm_num [BorromeanArcs.weight, BorromeanArcs.half]

/-- **A homology cylinder over `F_3` with a tripod**: the only diagram with exactly one vertex in the
part of its value without struts is the tripod on the colours `1⁺`, `2⁺`, `3⁺`. -/
theorem exists_isLMOValue_tripod (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) :
    ∃ (x : Cylinder 3) (z : TsA ℚ 3 3),
      IsLMOValue Φ (leftBracketedWord 3) (leftBracketedWord 3) x.1 z ∧
      iDegreePart ℚ _ 1 (yPart ℚ _ z.1) = YTripod.tripodSeries := by
  obtain ⟨x, z, hz, h⟩ := exists_isLMOValue_arcs hA hΦ ![true, true, false, false]
  have hw : BorromeanArcs.weight ![true, true, false, false] = -1 := by
    show (BorromeanArcs.half true + BorromeanArcs.half true) *
      (BorromeanArcs.half false + BorromeanArcs.half false) = -1
    norm_num [BorromeanArcs.half]
  exact ⟨x, z, hz, by rw [h, hw, neg_neg, one_smul]⟩

/-- The linking matrices of two products side by side make that of a product. -/
theorem reindex_product (g h : ℕ) :
    (fromBlocks (fromBlocks 0 1 1 0 : Matrix (ArcIndex g g) (ArcIndex g g) ℤ) 0 0
        (fromBlocks 0 1 1 0 : Matrix (ArcIndex h h) (ArcIndex h h) ℤ)).reindex
      ((Equiv.sumSumSumComm (Fin g) (Fin g) (Fin h) (Fin h)).trans
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))
      ((Equiv.sumSumSumComm (Fin g) (Fin g) (Fin h) (Fin h)).trans
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)) = fromBlocks 0 1 1 0 := by
  set e := (Equiv.sumSumSumComm (Fin g) (Fin g) (Fin h) (Fin h)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
    simp [e, one_apply, Fin.ext_iff] <;> omega

/-- **Every genus has a class with the linking matrix of the product and a value without diagrams
with exactly one vertex.** -/
theorem exists_hasLinking_iDegreePart_one (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (g : ℕ) :
    ∃ (c : LagrangianClass g g) (z : TsA ℚ g g), c.HasLinking (fromBlocks 0 1 1 0) ∧
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) c.1 z ∧
      iDegreePart ℚ _ 1 z.1 = 0 := by
  have small : ∀ n, n ≤ 1 → ∃ (c : LagrangianClass n n) (z : TsA ℚ n n),
      c.HasLinking (fromBlocks 0 1 1 0) ∧
      IsLMOValue Φ (leftBracketedWord n) (leftBracketedWord n) c.1 z ∧
      iDegreePart ℚ _ 1 z.1 = 0 := fun n hn => by
    obtain ⟨c, z, hc, hz⟩ := exists_hasLinking_isLMOValue hA hΦ (length_word n) (length_word n) 1
      isSymm_zero
    rw [transpose_one] at hc
    refine ⟨c, z, hc, hz, iDegreePart_one_eq_zero (fun f hf => ?_) _⟩
    have := Fintype.card_le_of_injective f hf
    simp at this
    omega
  induction g with
  | zero => exact small 0 zero_le_one
  | succ g ih =>
    obtain ⟨c, z, hc, hz, h0⟩ := ih
    obtain ⟨d, y, hd, hy, h1⟩ := small 1 le_rfl
    refine ⟨c.tensor d, TsA.tensor z y, reindex_product g 1 ▸ hasLinking_tensor hc hd, ?_,
      iDegreePart_one_mul ?_ ?_⟩
    · rw [leftBracketedWord_succ]
      exact hz.tensor_class hy
    · rw [iDegreePart_recolour, h0, map_zero]
    · rw [iDegreePart_recolour, h1, map_zero]

/-- **Every genus has a homology cylinder with a value without diagrams with exactly one vertex.** -/
theorem exists_isLMOValue_iDegreePart_one (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (g : ℕ) :
    ∃ (x : Cylinder g) (z : TsA ℚ g g),
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z ∧ iDegreePart ℚ _ 1 z.1 = 0 := by
  obtain ⟨c, z, hc, hz, h1⟩ := exists_hasLinking_iDegreePart_one hA hΦ g
  obtain ⟨x, hx⟩ := exists_cylinder_of_hasLinking hc
  exact ⟨x, z, hx ▸ hz, h1⟩

end FurtherTheory.CylinderValues

end
