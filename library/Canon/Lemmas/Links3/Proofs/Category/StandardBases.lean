import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.Links3.Proofs.Category.FusionMatrices
import Canon.Lemmas.Links3.Proofs.Category.FusionSymbolSystem
import Canon.Published3.FusionCategory.BraidedCategory
import Canon.Published3.FusionCategory.StandardBases

/-!
# The standard bases of a category of 6j-symbols

The category of a system of 6j-symbols has a standard basis vector for every admissible triple of
labels, and so has the official category of the system of F-symbols with the same numbers.  The
equivalence of the two categories carries the one family of vectors to the other.

## Main results

* `Published3.Links.StandardBases.exists_equivalence_of_fSymbol_eq`: the equivalence of two
  categories with the same F-symbols carries basis vectors to basis vectors.
* `Published3.Links.StandardBases.exists_equivalence`: the standard bases.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Published3.Links.StandardBases

section Transfer

open FSymbol FSymbol.Realization.Decomp

universe w v' u' uS

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {R : Realization k C N} {R' : Realization k C' N}

section Functor

variable [HasFiniteBiproducts C'] (g : R.Generates)

/-- The isomorphism of the image of an object of the first realisation with that of the second. -/
noncomputable def objIso (s : S) : (transferFunctor R R' g).obj (R.X s) ≅ R'.X s :=
  transferFunctorObjIso R R' g (R.single s) (R'.single s)

/-- The isomorphism corresponds to the identity. -/
theorem rel_objIso (s : S) : Rel (g.decomp (R.X s)) (R.single s) (R'.sumDecomp (g.idx (R.X s)))
    (R'.single s) (𝟙 (R.X s)) (objIso (R' := R') g s).hom :=
  rel_transfer _ _ _ _ _

end Functor

variable [∀ s t u, Decidable (N s t u)] [MonoidalPreadditive C] [MonoidalPreadditive C']

variable (R R') in
/-- The basis vectors of two realisations correspond. -/
theorem rel_v (s t u : S) :
    Rel (R.single u) ((R.single s).tensor (R.single t)) (R'.single u)
      ((R'.single s).tensor (R'.single t)) (R.v s t u) (R'.v s t u) := by
  rintro u' ⟨⟨⟩, hu⟩ ⟨⟨⟨s', t'⟩, hN⟩, ⟨⟨⟩, hs⟩, ⟨⟨⟩, ht⟩⟩
  change u' = u at hu
  change s' = s at hs
  change t' = t at ht
  subst hu hs ht
  simp [entry, Realization.Decomp.tensor, Realization.single, R.v_w _ _ _ hN, R'.v_w _ _ _ hN,
    R.coeff_id, R'.coeff_id]

variable (R R') in
/-- The dual basis vectors of two realisations correspond. -/
theorem rel_w (s t u : S) :
    Rel ((R.single s).tensor (R.single t)) (R.single u) ((R'.single s).tensor (R'.single t))
      (R'.single u) (R.w s t u) (R'.w s t u) := by
  rintro u' ⟨⟨⟨s', t'⟩, hN⟩, ⟨⟨⟩, hs⟩, ⟨⟨⟩, ht⟩⟩ ⟨⟨⟩, hu⟩
  change u' = u at hu
  change s' = s at hs
  change t' = t at ht
  subst hu hs ht
  simp [entry, Realization.Decomp.tensor, Realization.single, R.v_w _ _ _ hN, R'.v_w _ _ _ hN,
    R.coeff_id, R'.coeff_id]

variable [MonoidalLinear k C] [MonoidalLinear k C'] [HasFiniteBiproducts C'] (g : R.Generates)

/-- The tensorator and the isomorphisms of two objects correspond to the identity. -/
theorem rel_objIso_tensor (s t : S) : Rel (g.decomp (R.X s ⊗ R.X t))
    ((R.single s).tensor (R.single t)) (R'.sumDecomp (g.idx (R.X s ⊗ R.X t)))
    ((R'.single s).tensor (R'.single t)) (𝟙 (R.X s ⊗ R.X t))
    ((transferFunctorμ R R' g (R.X s) (R.X t)).inv ≫ ((objIso g s).hom ⊗ₘ (objIso g t).hom)) := by
  have hμ : Rel (g.decomp (R.X s ⊗ R.X t)) ((g.decomp (R.X s)).tensor (g.decomp (R.X t)))
      (R'.sumDecomp (g.idx (R.X s ⊗ R.X t)))
      ((R'.sumDecomp (g.idx (R.X s))).tensor (R'.sumDecomp (g.idx (R.X t)))) (𝟙 _)
      (transferFunctorμ R R' g (R.X s) (R.X t)).inv := rel_transfer _ _ _ _ _
  have h := hμ.comp ((rel_objIso (R' := R') g s).tensor (rel_objIso (R' := R') g t))
  rwa [id_tensorHom_id, Category.comp_id] at h

/-- The functor carries basis vectors to basis vectors. -/
theorem map_v (s t u : S) : (transferFunctor R R' g).map (R.v s t u) ≫
    (transferFunctorμ R R' g (R.X s) (R.X t)).inv ≫ ((objIso g s).hom ⊗ₘ (objIso g t).hom) =
      (objIso (R' := R') g u).hom ≫ R'.v s t u := by
  have h1 := (rel_transferFunctor_map R R' g (R.v s t u)).comp (rel_objIso_tensor g s t)
  have h2 := (rel_objIso (R' := R') g u).comp (rel_v R R' s t u)
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  exact h1.unique h2

/-- The functor carries dual basis vectors to dual basis vectors. -/
theorem map_w (s t u : S) : (transferFunctor R R' g).map (R.w s t u) ≫ (objIso g u).hom =
    ((transferFunctorμ R R' g (R.X s) (R.X t)).inv ≫
      ((objIso g s).hom ⊗ₘ (objIso g t).hom)) ≫ R'.w s t u := by
  have h1 := (rel_transferFunctor_map R R' g (R.w s t u)).comp (rel_objIso (R' := R') g u)
  have h2 := (rel_objIso_tensor (R' := R') g s t).comp (rel_w R R' s t u)
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  exact h1.unique h2

variable {e : S} {ε : 𝟙_ C ≅ R.X e} {ε' : 𝟙_ C' ≅ R'.X e}

/-- Two linear monoidal categories that are generated by unital realisations of the same fusion
rules with the same F-symbols are equivalent, by an equivalence that carries the basis vectors of
the one to those of the other. -/
theorem exists_equivalence_of_fSymbol_eq [HasFiniteBiproducts C] (hF : R.fSymbol = R'.fSymbol)
    (hu : R.IsUnital e ε) (hu' : R'.IsUnital e ε') (g : R.Generates) (g' : R'.Generates) :
    ∃ (Φ : C ⥤ C') (_ : Φ.Monoidal) (_ : Φ.Additive) (θ : ∀ s, Φ.obj (R.X s) ≅ R'.X s),
      Φ.Linear k ∧ Φ.IsEquivalence ∧
        (∀ s t u, Φ.map (R.v s t u) ≫ (Functor.Monoidal.μIso Φ _ _).inv ≫
          ((θ s).hom ⊗ₘ (θ t).hom) = (θ u).hom ≫ R'.v s t u) ∧
        ∀ s t u, Φ.map (R.w s t u) ≫ (θ u).hom =
          ((Functor.Monoidal.μIso Φ _ _).inv ≫ ((θ s).hom ⊗ₘ (θ t).hom)) ≫ R'.w s t u :=
  ⟨transferFunctor R R' g, (transferFunctorCoreMonoidal R R' g hF hu hu').toMonoidal,
    transferFunctor_additive R R' g, objIso g, transferFunctor_linear R R' g,
    transferFunctor_isEquivalence R R' g g', map_v g, map_w g⟩

end Transfer

variable {k : Type v} [Field k] {L : Type u} [Fintype L] [DecidableEq L]
  (S : Canon.FusionSymbols k L)

open FusionSymbolSystem FusionMatrices

/-- **The standard bases.**  The category of 6j-symbols with antiparticles is equivalent, as a
linear monoidal category, to the official category of the system of F-symbols with the same numbers,
and the equivalence carries the standard bases of the one to those of the other. -/
theorem exists_equivalence (hS : HasAntiparticles S) :
    ∃ (Φ : S.Cat ⥤ (toSystem S hS).MatrixCat) (_ : Φ.Monoidal) (_ : Φ.Additive)
      (θ : ∀ x, Φ.obj ((Canon.FusionBases.standard S).obj x) ≅ (toSystem S hS).standardBases.X x),
    Φ.Linear k ∧ Φ.IsEquivalence ∧
      (∀ x y z, Φ.map ((Canon.FusionBases.standard S).incl x y z) ≫
        (Functor.Monoidal.μIso Φ _ _).inv ≫ ((θ x).hom ⊗ₘ (θ y).hom) =
          (θ z).hom ≫ (toSystem S hS).standardBases.v x y z) ∧
      ∀ x y z, Φ.map ((Canon.FusionBases.standard S).proj x y z) ≫ (θ z).hom =
        ((Functor.Monoidal.μIso Φ _ _).inv ≫ ((θ x).hom ⊗ₘ (θ y).hom)) ≫
          (toSystem S hS).standardBases.w x y z := by
  have : HasFiniteBiproducts S.Cat := Abelian.hasFiniteBiproducts
  exact exists_equivalence_of_fSymbol_eq (R := (bases S).toRealization)
    (R' := (toSystem S hS).standardBases.toRealization)
    ((fSymbol_bases S).trans (FusionMat.realization_fSymbol (toSystem S hS).coherent).symm)
    (bases S).isUnital (toSystem S hS).standardBases.isUnital (generates_bases S)
    (FusionMat.realization_generates _)

end Published3.Links.StandardBases
