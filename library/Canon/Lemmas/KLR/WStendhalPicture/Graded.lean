import Canon.KLR.BraidingFunctor
import Canon.Lemmas.KLR.WStendhalPicture.Bimodule
import Canon.Lemmas.KLR.WStendhalPicture.Degree

/-!
# The graded bimodules of drawn `w`-Stendhal diagrams

Webster's graded bimodules of `w`-Stendhal diagrams are spanned by drawn diagrams, and their
elements of degree `z` are the combinations of the drawn diagrams of degree `z`.

## Main results

* `KLR.WStendhalModule.exists_addEquiv_drawn`: the bimodule `B̃̃_w`, before any local relation.
* `KLR.BraidingBimodule.exists_addEquiv_gradedBimodule`: the bimodule `B_w`.
-/

universe u v

open scoped TensorProduct

noncomputable section

namespace KLR

open StendhalDiagramAlgebra (isStack_genPieces)
open WStendhalPicture (Span spanEquiv draw)

variable {I : Type u} [Fintype I] {C : QuantumGroup.CartanDatum I} {h : Type*} [AddCommGroup h]
  [Module ℂ h] {Rz : QuantumGroup.Realization C h} (B : Rz.InvariantForm) {l : ℕ}
  {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam) (w : Equiv.Perm (Fin l)) (ν : Multiset I)

/-- The diagrams of degree `z` are the pictures of degree `z`. -/
theorem WStendhalPicture.map_span_degree (k : Type v) [CommRing k] (z : ℂ) :
    (Submodule.span k {y | ∃ P : WStendhalPicture lam w ν, P.degree B μ = z ∧ draw k P = y}).map
      (spanEquiv k lam w ν).toLinearMap =
        WStendhalModule.degreePiece k lam w ν (fun x => WStendhalDiagram.degree B μ x.2.2) z := by
  rw [Submodule.map_span, WStendhalModule.degreePiece]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P.toIndex, (P.shows_toIndex.degree_eq B μ).symm.trans hP,
      (spanEquiv_draw k P.shows_toIndex).symm⟩
  · rintro ⟨⟨s, t, D⟩, hD, rfl⟩
    obtain ⟨P, hP⟩ := exists_picture D
    exact ⟨_, ⟨P, (hP.degree_eq B μ).trans hD, rfl⟩, spanEquiv_draw k hP⟩

/-- **Webster's bimodule `B̃̃_w` is the span of the drawn `w`-Stendhal diagrams**, and its elements
of degree `z` are the combinations of the diagrams of degree `z`. Drawn Stendhal diagrams `S` and
`S'` act on a diagram `P` by being put on top of it and under it, and as zero if they do not fit to
`P`; here `a` and `b` are the isomorphisms from the algebras of drawn Stendhal diagrams that take
every drawn dot or crossing to the generator. -/
theorem WStendhalModule.exists_addEquiv_drawn (k : Type v) [CommRing k] :
    ∃ (a : StendhalPicture.DrawnAlgebra k lam ν ≃ₐ[k] StendhalDiagramAlgebra.Block k lam ν)
      (b : StendhalPicture.DrawnAlgebra k (lam ∘ ⇑w⁻¹) ν ≃ₐ[k]
        StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)
      (e : Span k lam w ν ≃+ (wStendhalBimodule B k lam μ w ν).carrier),
      (∀ g (P : StendhalPicture lam ν), P.Shows (.mk _ (isStack_genPieces g)) →
        a (P.draw k) = StendhalDiagramAlgebra.mk k _ (FreeAlgebra.ι k g)) ∧
      (∀ g (P : StendhalPicture (lam ∘ ⇑w⁻¹) ν), P.Shows (.mk _ (isStack_genPieces g)) →
        b (P.draw k) = StendhalDiagramAlgebra.mk k _ (FreeAlgebra.ι k g)) ∧
      (∀ (S : StendhalPicture lam ν) (P : WStendhalPicture lam w ν)
          (S' : StendhalPicture (lam ∘ ⇑w⁻¹) ν),
        (∀ R : WStendhalPicture lam w ν, R.HasLayers S.toWPicture P S'.toWPicture →
          a (S.draw k) • MulOpposite.op (b (S'.draw k)) • e (draw k P) = e (draw k R)) ∧
        ((∀ R : WStendhalPicture lam w ν, ¬ R.HasLayers S.toWPicture P S'.toWPicture) →
          a (S.draw k) • MulOpposite.op (b (S'.draw k)) • e (draw k P) = 0)) ∧
      ∀ z x, e x ∈ (wStendhalBimodule B k lam μ w ν).deg z ↔
        x ∈ Submodule.span k {y | ∃ P : WStendhalPicture lam w ν, P.degree B μ = z ∧
          draw k P = y} := by
  let e : Span k lam w ν ≃+ (wStendhalBimodule B k lam μ w ν).carrier :=
    (spanEquiv k lam w ν).toAddEquiv
  have act (x : StendhalDiagramAlgebra.Block k lam ν)
      (y : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν) (p : Span k lam w ν) :
      x • MulOpposite.op y • e p = (WStendhalModule.topAction k lam w ν x
        ((WStendhalModule.bottomAction k lam w ν y).unop (spanEquiv k lam w ν p)) :
          WStendhalModule k lam w ν) :=
    (WStendhalModule.includeLeft_smul x _).trans
      (congrArg _ (WStendhalModule.includeRight_smul (MulOpposite.op y) (spanEquiv k lam w ν p)))
  refine ⟨StendhalPicture.equivBlock k lam ν, StendhalPicture.equivBlock k _ ν, e,
    fun g P h => StendhalPicture.equivBlock_draw_gen k h,
    fun g P h => StendhalPicture.equivBlock_draw_gen k h,
    fun S P S' => ⟨fun R h => ?_, fun h => ?_⟩, fun z x => ?_⟩
  · exact (act _ _ _).trans h.action_eq
  · exact (act _ _ _).trans (WStendhalPicture.action_eq_zero h)
  · show spanEquiv k lam w ν x ∈ WStendhalModule.degreePiece k lam w ν _ z ↔ _
    rw [← WStendhalPicture.map_span_degree, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]

/-- **Webster's graded bimodule `B_w` is spanned by drawn diagrams**: by an isomorphism `f` it is
the span of the drawn `w`-Stendhal diagrams up to isotopy modulo the local relations, the moves
(6.21a–c) and the violated diagrams, and its elements of degree `z` are the combinations of the
diagrams of degree `z`. Drawn Stendhal diagrams `S` and `S'` act on a diagram `P` by being put on
top of it and under it, and as zero if they do not fit to `P`; here `a` and `b` are the isomorphisms
from the algebras of drawn Stendhal diagrams that take every drawn dot or crossing to the
generator. -/
theorem BraidingBimodule.exists_addEquiv_gradedBimodule {k : Type v} [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)] :
    ∃ (a : DrawnStendhalAlgebra Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν)
      (b : DrawnStendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν ≃ₐ[k] StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)
      (f : DrawnBraidingBimodule Q lam w ν ≃+ (gradedBimodule B Q lam μ w ν).carrier),
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        a (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        b (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ (S : StendhalPicture lam ν) (P : WStendhalPicture lam w ν)
          (S' : StendhalPicture (lam ∘ ⇑w⁻¹) ν),
        (∀ R : WStendhalPicture lam w ν, R.HasLayers S.toWPicture P S'.toWPicture →
          TensorProductAlgebra.mk Q _ (a (.mk Q S)) • MulOpposite.op
            (TensorProductAlgebra.mk Q _ (b (.mk Q S'))) • f (.mk Q P) = f (.mk Q R)) ∧
        ((∀ R : WStendhalPicture lam w ν, ¬ R.HasLayers S.toWPicture P S'.toWPicture) →
          TensorProductAlgebra.mk Q _ (a (.mk Q S)) • MulOpposite.op
            (TensorProductAlgebra.mk Q _ (b (.mk Q S'))) • f (.mk Q P) = 0)) ∧
      ∀ z x, f x ∈ (gradedBimodule B Q lam μ w ν).deg z ↔
        x ∈ Submodule.span k {y | ∃ P : WStendhalPicture lam w ν, P.degree B μ = z ∧
          DrawnBraidingBimodule.mk Q P = y} := by
  refine ⟨DrawnStendhalAlgebra.equiv Q lam ν, DrawnStendhalAlgebra.equiv Q _ ν,
    (DrawnBraidingBimodule.equiv Q lam w ν).toAddEquiv,
    fun _ _ h => DrawnStendhalAlgebra.equiv_mk h, fun _ _ h => DrawnStendhalAlgebra.equiv_mk h,
    fun S P S' => ⟨fun R h => ?_, fun h => ?_⟩, fun z x => ?_⟩
  · exact (mk_smul_op_mk_smul _ _ _).trans (congrArg Submodule.Quotient.mk
      ((DrawnLocalWQuotient.smul_equiv_mk S P S').trans (congrArg LocalWQuotient.mk h.action_eq)))
  · exact (mk_smul_op_mk_smul _ _ _).trans (congrArg Submodule.Quotient.mk
      ((DrawnLocalWQuotient.smul_equiv_mk S P S').trans ((congrArg LocalWQuotient.mk
        (WStendhalPicture.action_eq_zero h)).trans (map_zero _))))
  · have hz : (Submodule.span k {y | ∃ P : WStendhalPicture lam w ν, P.degree B μ = z ∧
        DrawnBraidingBimodule.mk Q P = y}).map (DrawnBraidingBimodule.equiv Q lam w ν).toLinearMap =
          Submodule.span k ((fun x => mk Q lam w ν (LocalWQuotient.mk (WStendhalModule.of x))) ''
            {x | WStendhalDiagram.degree B μ x.2.2 = z}) := by
      rw [Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        exact ⟨P.toIndex, (P.shows_toIndex.degree_eq B μ).symm.trans hP,
          congrArg (fun x => mk Q lam w ν (LocalWQuotient.mk x))
            (WStendhalPicture.spanEquiv_draw k P.shows_toIndex).symm⟩
      · rintro ⟨⟨s, t, D⟩, hD, rfl⟩
        obtain ⟨P, hP⟩ := WStendhalPicture.exists_picture D
        exact ⟨_, ⟨P, (hP.degree_eq B μ).trans hD, rfl⟩,
          congrArg (fun x => mk Q lam w ν (LocalWQuotient.mk x))
            (WStendhalPicture.spanEquiv_draw k hP)⟩
    show DrawnBraidingBimodule.equiv Q lam w ν x ∈ Submodule.span k _ ↔ _
    refine (iff_of_eq (congrArg (_ ∈ ·) hz.symm)).trans ?_
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end KLR
