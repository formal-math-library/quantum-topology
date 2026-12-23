/-
The braided functor from the representations of a group to the equivariantization.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.EquivariantBraiding
import Canon.Lemmas.Links2.Proofs.TensorCat.RepEmbedding
import Canon.Lemmas.TensorCat.Gauging.RepFunctor

/-!
# The braided embedding of the representations

For a braided `G`-crossed category the proofs make the functor `V ↦ V ⊗ 𝟙` from the finite
dimensional representations of `G` to the equivariantization a braided functor,
`TensorCat.repFunctorBraided`.  Officially there are two conditions: a braiding of the
equivariantization is the induced one, `TensorCat.BraidedGCrossed.IsEquivariantBraiding`, and a
monoidal functor is the embedding of the representations,
`TensorCat.Equivariant.IsRepEmbedding`.  The braiding of the proofs is the only one that satisfies
the first, and the functors that satisfy the second are the braided functors isomorphic to that of
the proofs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace Published2.Links.TensorCat

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- **The induced braiding.**  The braiding `TensorCat.BraidedGCrossed.equivariantBraidedCategory`
of the proofs is the only braiding of the equivariantization that is officially induced by the
crossed braiding. -/
theorem isEquivariantBraiding_iff_eq (b : BraidedCategory (Equivariant S.action)) :
    S.IsEquivariantBraiding b ↔ b = S.equivariantBraidedCategory := by
  rw [EquivariantBraiding.isEquivariantBraiding_iff_flipHom]
  refine ⟨fun h => ?_, fun h X Y => h ▸ rfl⟩
  have h' : b.braiding = S.equivariantBraidedCategory.braiding :=
    funext fun X => funext fun Y => Iso.ext (Equivariant.hom_ext (h X Y))
  cases b
  congr

variable [HasFiniteBiproducts C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The braided embedding of the representations.**  Let `b` be the officially induced braiding
of the equivariantization.  A monoidal functor from the finite dimensional representations to the
equivariantization is an official embedding exactly when it is braided for `b` and isomorphic, as a
braided functor, to `TensorCat.repFunctorBraided`. -/
theorem isRepEmbedding_iff_exists_braided {b : BraidedCategory (Equivariant S.action)}
    (hb : S.IsEquivariantBraiding b) (F : Rep.FinDim k G ⥤ Equivariant S.action)
    [M : F.Monoidal] :
    Equivariant.IsRepEmbedding F ↔ ∃ B : F.Braided, B.toMonoidal = M ∧
      ∃ φ : F ≅ (Gauging.repFunctor S.action : Rep.FinDim k G ⥤ Equivariant S.action),
        @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ φ.hom M.toLaxMonoidal
          (repFunctorBraided S).toMonoidal.toLaxMonoidal := by
  obtain rfl := (isEquivariantBraiding_iff_eq S b).1 hb
  let := S.equivariantBraidedCategory
  rw [isRepEmbedding_iff S.action F]
  constructor
  · rintro ⟨φ, hφ⟩
    let := repFunctorBraided S
    have : NatTrans.IsMonoidal φ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal φ.inv)
    exact ⟨{ M with braided := (Functor.LaxBraided.ofNatIso φ.symm).braided }, rfl, φ, hφ⟩
  · rintro ⟨-, -, φ, hφ⟩
    exact ⟨φ, hφ⟩

end Published2.Links.TensorCat
