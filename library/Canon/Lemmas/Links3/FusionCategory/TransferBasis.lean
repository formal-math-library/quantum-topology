import Canon.Lemmas.FSymbol.TransferChosen

/-!
# The transfer functor on basis vectors

The transfer functor between two fusion categories with the same fusion rules carries the basis
vectors of the splitting spaces of the first category to those of the second.
-/

universe w v u v' u' uS

noncomputable section

namespace FSymbol

open CategoryTheory MonoidalCategory Realization.Decomp

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {R : Realization k C N} {R' : Realization k C' N}

omit [MonoidalLinear k C] [MonoidalLinear k C'] in
/-- The basis vectors of a splitting space in two categories correspond. -/
theorem rel_v (s t u : S) : Rel (R.single u) ((R.single s).tensor (R.single t)) (R'.single u)
    ((R'.single s).tensor (R'.single t)) (R.v s t u) (R'.v s t u) := by
  rintro a ⟨_, rfl⟩ ⟨⟨⟨b, c⟩, hN⟩, ⟨_, hb⟩, ⟨_, hc⟩⟩
  obtain rfl : b = s := hb
  obtain rfl : c = t := hc
  change N b c a at hN
  simp [entry, Realization.Decomp.tensor, Realization.single, R.v_w _ _ _ hN, R'.v_w _ _ _ hN,
    R.coeff_id, R'.coeff_id]

variable (D : R.DecompChoice) {obj : C → C'} (d' : ∀ Y, R'.Decomp (D.idx Y) (obj Y))

/-- The transfer functor carries the object of a label to the object of this label. -/
def chosenTransferFunctorXIso (s : S) : R'.X s ≅ (chosenTransferFunctor D d').obj (R.X s) :=
  Realization.Decomp.transferIso (R.single s) (D.decomp (R.X s)) (R'.single s) (d' (R.X s))
    (Iso.refl (R.X s))

/-- The transfer functor carries the basis vectors of the splitting spaces of the first category to
those of the second. -/
theorem v_comp_chosenTransferFunctorμ (s t u : S) :
    R'.v s t u ≫
      ((chosenTransferFunctorXIso D d' s).hom ⊗ₘ (chosenTransferFunctorXIso D d' t).hom) ≫
      (chosenTransferFunctorμ D d' (R.X s) (R.X t)).hom =
        (chosenTransferFunctorXIso D d' u).hom ≫ (chosenTransferFunctor D d').map (R.v s t u) := by
  have hX : ∀ s, Rel (R.single s) (D.decomp (R.X s)) (R'.single s) (d' (R.X s)) (𝟙 (R.X s))
      (chosenTransferFunctorXIso D d' s).hom := fun s => rel_transfer _ _ _ _ _
  have h1 := (rel_v (R := R) (R' := R') s t u).comp (((hX s).tensor (hX t)).comp
    (rel_chosenTransferFunctorμ D d' (R.X s) (R.X t)))
  have h2 := (hX u).comp (rel_chosenTransferFunctor_map D d' (R.v s t u))
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id] at h1
  rw [Category.id_comp] at h2
  exact h1.unique h2

end FSymbol
