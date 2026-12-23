/-
The bimodule of a crossing of red strands and the drawn diagrams.
-/
import Canon.FoamCategories.Webster.Crossing
import Canon.Lemmas.KLR.WStendhalPicture.Graded

/-!
# The bimodule of a crossing of red strands and the drawn diagrams

Let `D` be the determinant of the Cartan matrix.  Webster's graded bimodule `B_w`, for the exchange
`w` of two neighbouring red strands, is spanned by drawn diagrams, modulo the local relations and
the violated diagrams.  It is `FoamCat.Webster.crossingBimodule`, whose degrees are the source's
times `D`.

## Main results

* `QuantumGroup.Realization.InvariantForm.index_mul_form`: the values of an invariant form.
* `FoamCat.Webster.exists_addEquiv_crossingBimodule`: the bimodule is that of the drawn diagrams.
-/

universe u v

noncomputable section

open KLR QuantumGroup FoamCat.Webster FurtherTheory.Webster
open StendhalDiagramAlgebra (isStack_genPieces)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {h : Type*} [AddCommGroup h]
  [Module ℂ h] {Rz : Realization C h} (B : Rz.InvariantForm) {l : ℕ} {lam : Fin l → I → ℕ}
  (μ : RedWeights Rz lam)

/-- If the Cartan matrix is invertible, then every invariant form of a realization has the same
values at two weights, given by their values on the coroots. -/
theorem QuantumGroup.Realization.InvariantForm.index_mul_form (hC : C.index ≠ 0)
    {μ ν : Module.Dual ℂ h} {x y : I → ℤ} (hx : ∀ i, μ (Rz.coroot i) = x i)
    (hy : ∀ i, ν (Rz.coroot i) = y i) :
    C.index * B.form μ ν = C.scaledWeightForm x y := by
  have hdet : IsUnit (C.cartan.map (Int.cast : ℤ → ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact ((Int.castRingHom ℂ).map_det C.cartan).symm.trans_ne (Int.cast_ne_zero.2 hC)
  have hrank : Module.rank ℂ h = Fintype.card I := by
    have h := Rz.rank_add_rank
    rw [Matrix.rank_of_isUnit _ hdet, two_mul, Nat.cast_add] at h
    exact Cardinal.eq_of_add_eq_add_right h Cardinal.natCast_lt_aleph0
  have : Module.Finite ℂ h := Module.rank_lt_aleph0_iff.1 (hrank ▸ Cardinal.natCast_lt_aleph0)
  have hspan : Submodule.span ℂ (Set.range Rz.coroot) = ⊤ :=
    Rz.linearIndependent_coroot.span_eq_top_of_card_eq_finrank'
      (Module.finrank_eq_of_rank_eq hrank).symm
  have hy' (i : I) : ∑ j, C.cartan i j * C.cartan.adjugate.mulVec y j = C.index * y i := by
    have h : C.cartan.mulVec (C.cartan.adjugate.mulVec y) = C.index • y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    exact congrFun h i
  have hν : (C.index : ℂ) • ν = ∑ j, (C.cartan.adjugate.mulVec y j : ℂ) • Rz.root j := by
    refine LinearMap.ext_on_range hspan fun i => ?_
    rw [LinearMap.smul_apply, hy, LinearMap.sum_apply, smul_eq_mul]
    simp only [LinearMap.smul_apply, Rz.root_coroot, smul_eq_mul]
    rw [← Int.cast_mul, ← hy']
    push_cast
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← smul_eq_mul, ← map_smul, hν, map_sum, CartanDatum.scaledWeightForm, dotProduct,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, B.isSymm.eq, B.form_root, hx, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  push_cast
  rw [smul_eq_mul]
  ring

namespace FoamCat.Webster

/-- The complex degree of a stack of pieces is its rational degree. -/
theorem stackDegree_weightPairing (hC : C.index ≠ 0) {ν : Multiset I} (σ : Equiv.Perm (Fin l))
    (x : List (WStendhalDiagram.Piece lam ν)) :
    WStendhalDiagram.stackDegree C (weightPairing B μ) σ x =
      (WStendhalDiagram.stackDegree C (redPairing C lam) σ x : ℚ) := by
  have hp (a b : Fin l) : weightPairing B μ a b = (redPairing C lam a b : ℚ) := by
    rw [redPairing, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
      eq_div_iff (Int.cast_ne_zero.2 hC), mul_comm]
    exact B.index_mul_form hC (fun i => by rw [μ.2, Int.cast_natCast])
      fun i => by rw [μ.2, Int.cast_natCast]
  induction x generalizing σ with
  | nil => simp [WStendhalDiagram.stackDegree]
  | cons p x ih =>
    rw [WStendhalDiagram.stackDegree, WStendhalDiagram.stackDegree, Rat.cast_add, ih]
    congr 1
    rcases p with (x | x | x | x) | x <;> simp [WStendhalDiagram.Piece.degree, hp]

/-- The complex degree of a diagram is its rational degree. -/
theorem degree_eq_diagramDegree (hC : C.index ≠ 0) {w : Equiv.Perm (Fin l)} {ν : Multiset I}
    {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (x : WStendhalDiagram lam w s t) :
    x.degree B μ = (diagramDegree C lam x : ℚ) := by
  induction x using Quot.ind with
  | mk x => exact stackDegree_weightPairing B μ hC 1 x.1

variable {D : ℕ} [NeZero D] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (i : Fin (l - 1)) (ν : Multiset I)

/-- `FoamCat.Webster.crossingBimodule` is Webster's bimodule `B_w` for the exchange `w` of two
neighbouring red strands, with all degrees multiplied by the determinant `D` of the Cartan matrix:
by an isomorphism `f` it is the span of the drawn `w`-Stendhal diagrams up to isotopy modulo the
local relations, the moves (6.21a–c) and the violated diagrams, and its elements of degree `z` are
the combinations of the diagrams of degree `z / D`.  Drawn Stendhal diagrams `S` and `S'` act on a
diagram `P` by being put on top of it and under it, and as zero if they do not fit to `P`; here `a`
and `b` are the isomorphisms from the algebras of drawn Stendhal diagrams that take every drawn dot
or crossing to the generator. -/
theorem exists_addEquiv_crossingBimodule (hD : (D : ℤ) = C.index) :
    ∃ (a : DrawnStendhalAlgebra Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν)
      (b : DrawnStendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν ≃ₐ[k]
        StendhalAlgebra Q (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
      (f : DrawnBraidingBimodule Q lam (crossingPerm i) ν ≃+
        (crossingBimodule C D Q lam i ν).carrier),
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        a (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        b (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ (S : StendhalPicture lam ν) (P : WStendhalPicture lam (crossingPerm i) ν)
          (S' : StendhalPicture (lam ∘ ⇑(crossingPerm i)⁻¹) ν),
        (∀ R : WStendhalPicture lam (crossingPerm i) ν, R.HasLayers S.toWPicture P S'.toWPicture →
          TensorProductAlgebra.mk Q _ (a (.mk Q S)) • MulOpposite.op
            (TensorProductAlgebra.mk Q _ (b (.mk Q S'))) • f (.mk Q P) = f (.mk Q R)) ∧
        ((∀ R : WStendhalPicture lam (crossingPerm i) ν,
            ¬ R.HasLayers S.toWPicture P S'.toWPicture) →
          TensorProductAlgebra.mk Q _ (a (.mk Q S)) • MulOpposite.op
            (TensorProductAlgebra.mk Q _ (b (.mk Q S'))) • f (.mk Q P) = 0)) ∧
      ∀ (z : ℤ) x, f x ∈ (crossingBimodule C D Q lam i ν).deg z ↔
        x ∈ Submodule.span k {y | ∃ P : WStendhalPicture lam (crossingPerm i) ν,
          P.degree B μ = z / D ∧ DrawnBraidingBimodule.mk Q P = y} := by
  have hC : C.index ≠ 0 := hD ▸ Nat.cast_ne_zero.2 (NeZero.ne D)
  have hd {s : StendhalTriple (lam ∘ ⇑(crossingPerm i)⁻¹) ν} {t : StendhalTriple lam ν}
      (x : WStendhalDiagram lam (crossingPerm i) s t) (z : ℤ) :
      x.degree B μ = z / D ↔ x.pairDegree (scaledDatum C D) (redPair C D lam) = z := by
    rw [← diagramDegree_eq_div_iff hD, degree_eq_diagramDegree B μ hC]
    norm_cast
  refine ⟨DrawnStendhalAlgebra.equiv Q lam ν, DrawnStendhalAlgebra.equiv Q _ ν,
    (DrawnBraidingBimodule.equiv Q lam (crossingPerm i) ν).toAddEquiv,
    fun _ _ h => DrawnStendhalAlgebra.equiv_mk h, fun _ _ h => DrawnStendhalAlgebra.equiv_mk h,
    fun S P S' => ⟨fun R h => ?_, fun h => ?_⟩, fun z x => ?_⟩
  · exact (BraidingBimodule.mk_smul_op_mk_smul _ _ _).trans (congrArg Submodule.Quotient.mk
      ((DrawnLocalWQuotient.smul_equiv_mk S P S').trans (congrArg LocalWQuotient.mk h.action_eq)))
  · exact (BraidingBimodule.mk_smul_op_mk_smul _ _ _).trans (congrArg Submodule.Quotient.mk
      ((DrawnLocalWQuotient.smul_equiv_mk S P S').trans ((congrArg LocalWQuotient.mk
        (WStendhalPicture.action_eq_zero h)).trans (map_zero _))))
  · have hz : (Submodule.span k {y | ∃ P : WStendhalPicture lam (crossingPerm i) ν,
        P.degree B μ = z / D ∧ DrawnBraidingBimodule.mk Q P = y}).map
          (DrawnBraidingBimodule.equiv Q lam (crossingPerm i) ν).toLinearMap =
        crossingPiece C D Q lam i ν z := by
      rw [Submodule.map_span]
      refine congrArg (Submodule.span k) (Set.ext fun y => ⟨?_, ?_⟩)
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨P.toIndex, (hd _ z).1 ((P.shows_toIndex.degree_eq B μ).symm.trans hP),
          congrArg (fun x => BraidingBimodule.mk Q lam _ ν (LocalWQuotient.mk x))
            (WStendhalPicture.spanEquiv_draw k P.shows_toIndex).symm⟩
      · rintro ⟨⟨s, t, x⟩, hx, rfl⟩
        obtain ⟨P, hP⟩ := WStendhalPicture.exists_picture x
        exact ⟨_, ⟨P, (hP.degree_eq B μ).trans ((hd x z).2 hx), rfl⟩,
          congrArg (fun x => BraidingBimodule.mk Q lam _ ν (LocalWQuotient.mk x))
            (WStendhalPicture.spanEquiv_draw k hP)⟩
    show DrawnBraidingBimodule.equiv Q lam (crossingPerm i) ν x ∈ crossingPiece C D Q lam i ν z ↔ _
    rw [← hz, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end FoamCat.Webster
