/-
The moduli algebra of the surface of a gluing pattern.
-/
import Canon.Published2.ModuliAlgebra
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Proofs
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleTensorCategory
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.InternalEnd

/-!
# The moduli algebra of the surface of a gluing pattern

Theorem 5.14 of Ben-Zvi, Brochier and Jordan, *Integrating quantum groups over surfaces*, is
proved in the library for the algebra of internal endomorphisms of the distinguished object.  Here
it is read for the moduli algebra `Published2.ModuliAlgebra.IsModuliAlgebraOf`, with two cases.

## Main results

* `Published2.ModuliAlgebra.isModuliAlgebraOf_gluingPattern`: for an abelian rigid balanced braided
  tensor category and the surface of a gluing pattern, the moduli algebras are the algebras
  isomorphic to the algebra of the pattern.
* `Published2.ModuliAlgebra.exists_isModuliAlgebraOf_quantumGroup`: for the representations of a
  quantum group and the surface of genus `g` with one disc removed, the moduli algebra is the
  algebra presented by the holonomies of `2 g` loops.
* `Published2.ModuliAlgebra.isModuliAlgebraOf_disc_vect`: for vector spaces and the disc it is the
  unit algebra, and no algebra on a space that is not of dimension one.
-/

universe w

noncomputable section

open CategoryTheory MonoidalCategory FactorizationHomology PrTensor InfinityCat

namespace Published2.ModuliAlgebra

/-- **The moduli algebra of the surface of a gluing pattern** `P` is the algebra `a_P`, for every
abelian rigid balanced braided tensor category `(A, θ)` over a field: the factorization homology
of the surface exists with its distinguished object, and its moduli algebras are the algebras
isomorphic to `a_P`. -/
theorem isModuliAlgebraOf_gluingPattern {k : Type w} [Field k] (A : Pr.{w, w, w + 1} k)
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier]
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k))
    (habelian : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive)
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w + 1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ) {n : ℕ}
    (P : _root_.Surface.GluingPattern n) :
    Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      (∃ (M : Pr.{w, w, w + 1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
        MarkedInterval.IsPointedModule (GluingPattern.markedInterval.{w + 1} P).2 A θ M O) ∧
      ∀ F_A : BraidedCategory.CoendAlgebra A.carrier,
        ∃ _ : ∀ X : A.carrier, (tensorLeft X).IsLeftAdjoint,
          ∀ (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier),
            MarkedInterval.IsPointedModule (GluingPattern.markedInterval.{w + 1} P).2 A θ M O →
              ∀ X : Mon A.carrier,
                IsModuliAlgebraOf (GluingPattern.markedInterval.{w + 1} P).2 A θ M O X ↔
                  Nonempty (X ≅ GluingPattern.algebra P F_A) := by
  obtain ⟨h₁, ⟨𝔽, F, M, i, O, -, -, -, h, h'⟩, h₃⟩ :=
    GluingPattern.nonempty_iso_internalEnd_algebra_proved A hA habelian hrigid θ hθ P
  refine ⟨h₁, ⟨M, i, O, 𝔽, h, h'⟩, fun F_A => ?_⟩
  obtain ⟨hl, h₄⟩ := h₃ F_A
  refine ⟨hl, fun M _ O hM X => ?_⟩
  obtain ⟨𝔽, h⟩ := hM
  have hp := h.2.1.2.1.1
  obtain ⟨hO, ⟨e⟩, -⟩ := h₄ 𝔽 (underlyingMap 𝔽 hp) M (underlyingMap_ι 𝔽 hp)
    ⟨h.2.1.1, preimage_ι_comp_underlyingMap 𝔽 hp,
      (isLeftKanExtendedFromDisk2_iff false 𝔽 hp).1 h.2.1.2.2⟩ h.1.1.1 h.1 O h.2
  exact ⟨fun ⟨_, _, ⟨e'⟩⟩ => ⟨e' ≪≫ e⟩, fun ⟨e'⟩ => ⟨⟨𝔽, h⟩, hO, ⟨e' ≪≫ e.symm⟩⟩⟩

open QuantumGroup ChainFactorization FurtherNotions.ModuliAlgebra in
/-- **Quantum groups.**  With coefficients in the category `Rep_q(G)` of a quantum group, with the
braiding of an R-matrix, the moduli algebra of the surface of genus `g` with one disc removed is
the algebra of Alekseev, presented by the holonomies of the `2 g` loops of the surface. -/
theorem exists_isModuliAlgebraOf_quantumGroup {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (g : ℕ) :
    letI : BraidedCategory (repPr G q).carrier := braided D
    ∃ (M : Pr.{0, 0, 1} ℂ) (_ : MonoidalRightAction (repPr G q).carrier M.carrier) (O : M.carrier),
      IsModuliAlgebraOf (GluingPattern.markedInterval.{1} (AGS.graphPattern g 0)).2 (repPr G q)
        (balancing D) M O (Mon.mk (moduliObject D g)) := by
  let _ : BraidedCategory (repPr G q).carrier := braided D
  obtain ⟨M, i, O, h⟩ := exists_isSurfaceModule D g
  obtain ⟨hO, ⟨e⟩⟩ := nonempty_iso_internalEnd h
  obtain ⟨𝔽, F, -, -, -, h₁, h₂⟩ := h
  exact ⟨M, i, O, ⟨𝔽, h₁, h₂⟩, hO, ⟨e.symm⟩⟩

/-- Vector spaces over a field, as a locally presentable linear category. -/
abbrev vect (k : Type w) [Field k] : Pr.{w, w, w + 1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := PrTensor.isLocallyPresentable_moduleCat k

/-- Vector spaces form a rigid tensor category: the compact ones are of finite dimension. -/
theorem isRigid_vect (k : Type w) [Field k] :
    @LFPCat.IsRigid k _ (LFPCat.ofAlgebra k k) inferInstance
      (LFPCat.isTensorCategory_ofAlgebra k k) := fun X hX => by
  have := (PrTensorLemmas.isFinitelyPresentable_iff_finite (X : ModuleCat.{w} k)).1 hX
  obtain ⟨r⟩ := PrTensorLemmas.nonempty_hasRightDual_of_finite k X
  obtain ⟨l⟩ := PrTensorLemmas.nonempty_hasLeftDual_of_finite k X
  exact ⟨⟨_, ⟨r.exact⟩⟩, _, ⟨l.exact⟩⟩

/-- **A value and a non-example.**  With coefficients in vector spaces the moduli algebra of the
disc is the unit algebra `k`: this is one, and an algebra on a space that is not of dimension one
is none, for any factorization homology. -/
theorem isModuliAlgebraOf_disc_vect (k : Type w) [Field k] :
    (∃ (M : Pr.{w, w, w + 1} k) (_ : MonoidalRightAction (vect k).carrier M.carrier)
        (O : M.carrier),
      IsModuliAlgebraOf (GluingPattern.markedInterval.{w + 1} GluingPattern.null).2 (vect k)
        (Iso.refl _) M O (Mon.trivial _)) ∧
      ∀ (M : Pr.{w, w, w + 1} k) [MonoidalRightAction (vect k).carrier M.carrier] (O : M.carrier)
        (X : Mon (ModuleCat.{w} k)), Module.finrank k X.X ≠ 1 →
        ¬ IsModuliAlgebraOf (GluingPattern.markedInterval.{w + 1} GluingPattern.null).2 (vect k)
          (Iso.refl _) M O X := by
  have : IsLocallyFinitelyPresentable.{w} (vect k).carrier :=
    PrTensor.isLocallyFinitelyPresentable_moduleCat k
  obtain ⟨⟨F_A⟩, ⟨M, i, O, h⟩, h'⟩ := isModuliAlgebraOf_gluingPattern (vect k)
    (LFPCat.isTensorCategory_ofAlgebra k k) ⟨inferInstance, rfl⟩ (isRigid_vect k)
    (Iso.refl _) (fun X Y => by
      simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_tensorHom_id, Category.comp_id]
      exact (SymmetricCategory.symmetry (C := ModuleCat.{w} k) X Y).symm) GluingPattern.null
  obtain ⟨_, h''⟩ := h' F_A
  refine ⟨⟨M, i, O, (h'' M O h _).2 ⟨Iso.refl _⟩⟩, fun M _ O X hX h => hX ?_⟩
  obtain ⟨e⟩ := (h'' M O h.1 X).1 h
  exact (((Mon.forget _).mapIso e).toLinearEquiv.finrank_eq).trans (Module.finrank_self k)

end Published2.ModuliAlgebra
