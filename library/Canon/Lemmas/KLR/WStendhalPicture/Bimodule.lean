import Canon.KLR.BraidingBimoduleDegree
import Canon.Lemmas.SharedLemmasB.StendhalQuotient
import Canon.Lemmas.KLR.StendhalPicture.DrawnAlgebras
import Canon.Lemmas.KLR.WStendhalPicture.CrossingMoves
import Canon.Lemmas.KLR.WStendhalPicture.Violated

/-!
# The bimodules of drawn `w`-Stendhal diagrams

Webster's bimodule `B̃_w` is spanned by the `w`-Stendhal diagrams drawn in the strip, up to isotopy,
modulo the local relations of Stendhal diagrams and the moves (6.21a–c) of a strand over a crossing
of two red strands, and `B_w` is its quotient by the violated diagrams. A Stendhal diagram acts from
the left by being put on top of a `w`-Stendhal diagram, and from the right by being put under it.

## Main definitions

* `KLR.DrawnLocalWQuotient Q lam w ν`, `KLR.DrawnBraidingBimodule Q lam w ν`: the spans of drawn
  diagrams modulo relations.

## Main results

* `KLR.BraidingBimodule.exists_addEquiv_drawn`: they are the bimodules `B̃_w` and `B_w`.
-/

universe u v

open scoped TensorProduct

noncomputable section

namespace KLR

open StendhalDiagramAlgebra (isStack_genPieces toStendhal)
open WStendhalPicture (Span spanEquiv draw localRelations crossingMoves)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

namespace WStendhalPicture

variable {S : StendhalPicture lam ν} {P : WStendhalPicture lam w ν}
  {S' : StendhalPicture (lam ∘ ⇑w⁻¹) ν}

/-- Stendhal diagrams act at the top and at the bottom of a picture by being put on top of it and
under it. -/
theorem HasLayers.action_eq {R : WStendhalPicture lam w ν}
    (h : R.HasLayers S.toWPicture P S'.toWPicture) :
    WStendhalModule.topAction k lam w ν (StendhalPicture.equivBlock k lam ν (S.draw k))
      ((WStendhalModule.bottomAction k lam w ν (StendhalPicture.equivBlock k _ ν (S'.draw k))).unop
        (spanEquiv k lam w ν (draw k P))) = spanEquiv k lam w ν (draw k R) := by
  obtain ⟨x, M, hM, hR⟩ := h
  obtain rfl := hM.perm_eq.2.trans (one_mul w)
  rw [bottomAction_spanEquiv hM, topAction_spanEquiv hR]

/-- Stendhal diagrams that do not fit to a picture act as zero. -/
theorem action_eq_zero
    (h : ∀ R : WStendhalPicture lam w ν, ¬ R.HasLayers S.toWPicture P S'.toWPicture) :
    WStendhalModule.topAction k lam w ν (StendhalPicture.equivBlock k lam ν (S.draw k))
      ((WStendhalModule.bottomAction k lam w ν (StendhalPicture.equivBlock k _ ν (S'.draw k))).unop
        (spanEquiv k lam w ν (draw k P))) = 0 := by
  by_cases h' : ∃ M : WStendhalPicture lam w ν, M.IsStack P S'.toWPicture
  · obtain ⟨M, hM⟩ := h'
    rw [bottomAction_spanEquiv hM]
    exact topAction_spanEquiv_eq_zero fun R hR => h R ⟨w, M, hM, hR⟩
  · rw [bottomAction_spanEquiv_eq_zero fun M hM => h' ⟨M, hM⟩, map_zero]

end WStendhalPicture

variable (lam w ν)

/-- The bimodule `B̃_w` of Webster (Definition 6.3), in the block of the diagrams with red weights
`lam` along the top and black labels `ν`: the formal combinations of the drawn `w`-Stendhal diagrams
up to isotopy, modulo the local relations of Stendhal diagrams and the moves (6.21a–c). -/
abbrev DrawnLocalWQuotient : Type (max u v) :=
  Span k lam w ν ⧸ Submodule.span k (localRelations Q lam w ν ∪ crossingMoves k lam w ν)

namespace DrawnLocalWQuotient

variable {lam w ν} in
/-- The class of a drawn diagram. -/
def mk (P : WStendhalPicture lam w ν) : DrawnLocalWQuotient Q lam w ν :=
  Submodule.Quotient.mk (draw k P)

/-- The span of the violated diagrams. -/
def violated : Submodule k (DrawnLocalWQuotient Q lam w ν) :=
  Submodule.span k {x | ∃ P : WStendhalPicture lam w ν, P.IsViolated ∧ mk Q P = x}

/-- Reading the pictures is an isomorphism to `B̃_w`. -/
def equiv : DrawnLocalWQuotient Q lam w ν ≃ₗ[k] LocalWQuotient Q lam w ν :=
  Submodule.Quotient.equiv _ _ (spanEquiv k lam w ν)
    (WStendhalPicture.map_span_relations Q lam w ν)

/-- The violated pictures are the violated diagrams. -/
theorem map_violated : (violated Q lam w ν).map (equiv Q lam w ν).toLinearMap =
    LocalWQuotient.violated Q lam w ν := by
  rw [violated, LocalWQuotient.violated, WStendhalDiagram.violatedSubmodule, Submodule.map_span,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨E, hE⟩ := P.exists_hasStack
    exact ⟨_, ⟨_, _, E, hE.isViolated_iff.1 hP, rfl⟩,
      (congrArg LocalWQuotient.mk hE.spanEquiv_draw).symm⟩
  · rintro _ ⟨_, ⟨s, t, D, hD, rfl⟩, rfl⟩
    by_cases h : WStendhalDiagram.IsStack D s t ∧ WStendhalDiagram.IsReducedFor w D
    · obtain ⟨P, hP, rfl, rfl⟩ := WStendhalPicture.exists_hasStack_eq (lam := lam) h.1 h.2
      exact Submodule.subset_span ⟨_, ⟨P, hP.isViolated_iff.2 hD, rfl⟩,
        congrArg LocalWQuotient.mk hP.spanEquiv_draw⟩
    · rw [WStendhalDiagram.toSpan_of_not h, map_zero]
      exact zero_mem _

end DrawnLocalWQuotient

/-- The bimodule `B_w` of Webster (Definition 6.3), in the same block: the quotient of `B̃_w` by the
span of the violated diagrams. -/
abbrev DrawnBraidingBimodule : Type (max u v) :=
  DrawnLocalWQuotient Q lam w ν ⧸ DrawnLocalWQuotient.violated Q lam w ν

namespace DrawnBraidingBimodule

variable {lam w ν} in
/-- The class of a drawn diagram. -/
def mk (P : WStendhalPicture lam w ν) : DrawnBraidingBimodule Q lam w ν :=
  Submodule.Quotient.mk (DrawnLocalWQuotient.mk Q P)

/-- Reading the pictures is an isomorphism to `B_w`. -/
def equiv : DrawnBraidingBimodule Q lam w ν ≃ₗ[k] BraidingBimodule Q lam w ν where
  __ := (Submodule.Quotient.equiv _ _ (DrawnLocalWQuotient.equiv Q lam w ν)
    (DrawnLocalWQuotient.map_violated Q lam w ν)).toAddEquiv
  map_smul' c x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      exact (congrArg (BraidingBimodule.mk Q lam w ν)
        (map_smul (DrawnLocalWQuotient.equiv Q lam w ν) c x)).trans
          ((BraidingBimodule.mk Q lam w ν).map_smul c _)

end DrawnBraidingBimodule

/-- The isomorphism from the algebra of drawn Stendhal diagrams that takes the drawn dots and
crossings to the generators. -/
def DrawnStendhalAlgebra.equiv : DrawnStendhalAlgebra Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν :=
  StendhalDiagramAlgebra.quotientEquivStendhal Q (StendhalPicture.equivBlock k lam ν)
    (StendhalPicture.image_localRelations Q lam ν)

variable {Q lam w ν}

theorem DrawnStendhalAlgebra.equiv_mk {g : StendhalAlgebra.Gen lam ν} {S : StendhalPicture lam ν}
    (h : S.Shows (.mk _ (isStack_genPieces g))) :
    equiv Q lam ν (mk Q S) = StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g) :=
  (congrArg _ (StendhalPicture.equivBlock_draw_gen k h)).trans
    (StendhalDiagramAlgebra.toStendhal_mk k lam Q _)

/-- Drawn Stendhal diagrams act on a picture as they do on the formal combinations of diagrams. -/
theorem DrawnLocalWQuotient.smul_equiv_mk (S : StendhalPicture lam ν)
    (P : WStendhalPicture lam w ν) (S' : StendhalPicture (lam ∘ ⇑w⁻¹) ν) :
    (DrawnStendhalAlgebra.equiv Q lam ν (.mk Q S) ⊗ₜ[k] MulOpposite.op
      (DrawnStendhalAlgebra.equiv Q (lam ∘ ⇑w⁻¹) ν (.mk Q S'))) •
        (show LocalWQuotient.bimodule Q lam w ν from equiv Q lam w ν (mk Q P)) =
      LocalWQuotient.mk (WStendhalModule.topAction k lam w ν
        (StendhalPicture.equivBlock k lam ν (S.draw k)) ((WStendhalModule.bottomAction k lam w ν
          (StendhalPicture.equivBlock k _ ν (S'.draw k))).unop
            (spanEquiv k lam w ν (draw k P)))) :=
  (SharedLemmasB.StendhalQuotient.mk_action (_ ⊗ₜ MulOpposite.op _) _).symm

/-- Elements of the algebras `T̃` act on `B_w` as their images in `T^λ` and `T^{w·λ}`. -/
theorem BraidingBimodule.mk_smul_op_mk_smul (x : StendhalAlgebra Q lam ν)
    (y : StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν) (m : BraidingBimodule Q lam w ν) :
    TensorProductAlgebra.mk Q lam x • MulOpposite.op (TensorProductAlgebra.mk Q _ y) • m =
      (x ⊗ₜ[k] MulOpposite.op y) • m := by
  have key {A B : Type (max u v)} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (p : A) (q : B) :
      (p ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] q) = p ⊗ₜ[k] q := by simp
  rw [op_mk_smul_eq, mk_smul_eq, ← mul_smul]
  exact congrArg (· • m) (key x _)

variable (Q lam w ν)

/-- **Webster's bimodules `B̃_w` and `B_w` are spanned by drawn diagrams.** By an isomorphism `e`
the bimodule `LocalWQuotient.bimodule` is the span of the drawn `w`-Stendhal diagrams up to isotopy
modulo the local relations and the moves (6.21a–c), and by the isomorphism `f` that `e` induces
`BraidingBimodule` is its quotient by the violated diagrams. Drawn Stendhal diagrams `S` and `S'`
act on a diagram `P` by being put on top of it and under it, and as zero if they do not fit to `P`;
here `a` and `b` are the isomorphisms from the algebras of drawn Stendhal diagrams that take every
drawn dot or crossing to the generator. -/
theorem BraidingBimodule.exists_addEquiv_drawn :
    ∃ (a : DrawnStendhalAlgebra Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν)
      (b : DrawnStendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν ≃ₐ[k] StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν)
      (e : DrawnLocalWQuotient Q lam w ν ≃+ LocalWQuotient.bimodule Q lam w ν)
      (f : DrawnBraidingBimodule Q lam w ν ≃+ BraidingBimodule Q lam w ν),
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        a (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ g P, P.Shows (.mk _ (isStack_genPieces g)) →
        b (.mk Q P) = StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)) ∧
      (∀ (S : StendhalPicture lam ν) (P : WStendhalPicture lam w ν)
          (S' : StendhalPicture (lam ∘ ⇑w⁻¹) ν),
        (∀ R : WStendhalPicture lam w ν, R.HasLayers S.toWPicture P S'.toWPicture →
          (a (.mk Q S) ⊗ₜ[k] MulOpposite.op (b (.mk Q S'))) • e (.mk Q P) = e (.mk Q R)) ∧
        ((∀ R : WStendhalPicture lam w ν, ¬ R.HasLayers S.toWPicture P S'.toWPicture) →
          (a (.mk Q S) ⊗ₜ[k] MulOpposite.op (b (.mk Q S'))) • e (.mk Q P) = 0)) ∧
      ∀ x, f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := by
  refine ⟨DrawnStendhalAlgebra.equiv Q lam ν, DrawnStendhalAlgebra.equiv Q _ ν,
    (DrawnLocalWQuotient.equiv Q lam w ν).toAddEquiv,
    (DrawnBraidingBimodule.equiv Q lam w ν).toAddEquiv,
    fun _ _ h => DrawnStendhalAlgebra.equiv_mk h, fun _ _ h => DrawnStendhalAlgebra.equiv_mk h,
    fun S P S' => ⟨fun R h => ?_, fun h => ?_⟩, fun _ => rfl⟩
  · exact (DrawnLocalWQuotient.smul_equiv_mk S P S').trans (congrArg LocalWQuotient.mk h.action_eq)
  · exact (DrawnLocalWQuotient.smul_equiv_mk S P S').trans ((congrArg LocalWQuotient.mk
      (WStendhalPicture.action_eq_zero h)).trans (map_zero _))

end KLR
