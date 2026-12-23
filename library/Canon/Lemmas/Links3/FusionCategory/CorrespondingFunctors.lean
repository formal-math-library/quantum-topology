import Canon.Lemmas.FSymbol.TransferChosen

/-!
# Functors with corresponding images

Let two categories have realisations of the same fusion rules. A linear functor between them that
preserves the simple objects preserves the coefficients of all morphisms, and if it also preserves
the basis vectors, its tensorators correspond to identities. Two functors with these properties are
isomorphic, also as monoidal functors.

## Main definitions and results

* `FSymbol.isoOfRel`: the isomorphism of two functors.
* `FSymbol.isoOfRel_isMonoidal`: it is monoidal.
-/

universe w v u v' u' uS

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace FSymbol

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {R : Realization k C N} {R' : Realization k C' N}

namespace Realization.Decomp

variable {I J K : S → Type uS} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
  {Y Z : C} (F : C ⥤ C') [F.Additive] [F.Linear k] (θ : ∀ s, F.obj (R.X s) ≅ R'.X s)

/-- The image of a decomposition under a functor that preserves the objects of the realisations. -/
def map (d : R.Decomp I Y) : R'.Decomp I (F.obj Y) where
  ι s i := (θ s).inv ≫ F.map (d.ι s i)
  π s i := F.map (d.π s i) ≫ (θ s).hom
  ι_π s i := by
    rw [Category.assoc, ← F.map_comp_assoc, d.ι_π]
    simp
  ι_π_of_ne s i j h := by
    rw [Category.assoc, ← F.map_comp_assoc, d.ι_π_of_ne s i j h]
    simp
  sum_π_ι := by
    rw [← F.map_id, ← d.sum_π_ι]
    simp

omit [F.Additive] in
/-- A linear functor preserves the coefficients of endomorphisms. -/
theorem coeff_map (s : S) (f : R.X s ⟶ R.X s) :
    R'.coeff s ((θ s).inv ≫ F.map f ≫ (θ s).hom) = R.coeff s f := by
  conv_lhs => rw [R.eq_coeff_smul s f]
  simp [R'.coeff_smul, R'.coeff_id]

/-- A morphism corresponds to its image. -/
theorem rel_map (d : R.Decomp I Y) (e : R.Decomp J Z) (f : Y ⟶ Z) :
    Rel d e (d.map F θ) (e.map F θ) f (F.map f) := fun s i j => by
  refine (coeff_map F θ s _).symm.trans ?_
  simp [entry, map]

variable [F.Monoidal]

/-- The tensorator corresponds to the identity if the functor preserves the basis vectors. -/
theorem rel_map_μ [∀ s t u, Decidable (N s t u)] [MonoidalPreadditive C] [MonoidalPreadditive C']
    (hv : ∀ s t u, R'.v s t u ≫ ((θ s).inv ⊗ₘ (θ t).inv) ≫ μ F _ _ =
      (θ u).inv ≫ F.map (R.v s t u))
    (d : R.Decomp I Y) (e : R.Decomp J Z) (h : R.Decomp K (Y ⊗ Z)) :
    Rel (d.tensor e) h ((d.map F θ).tensor (e.map F θ)) (h.map F θ) (𝟙 (Y ⊗ Z)) (μ F Y Z) := by
  rintro u ⟨⟨⟨s, t⟩, hN⟩, i, j⟩ l
  refine (coeff_map F θ u _).symm.trans (congrArg (R'.coeff u) ?_)
  simp only [tensor, map, F.map_comp, Category.assoc, Category.id_comp]
  rw [← reassoc_of% hv s t u, ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]

/-- The comparison of the units corresponds to the identity if the functor preserves the isomorphism
with the unit. -/
theorem rel_map_ε [DecidableEq S] {e : S} {η : 𝟙_ C ≅ R.X e} {η' : 𝟙_ C' ≅ R'.X e}
    (hη : η'.hom ≫ (θ e).inv = ε F ≫ F.map η.hom) (h : R.Decomp K (𝟙_ C)) :
    Rel (R.unitDecomp e η) h (R'.unitDecomp e η') (h.map F θ) (𝟙 (𝟙_ C)) (ε F) := by
  rintro u ⟨⟨⟩, hu⟩ l
  change u = e at hu
  subst hu
  refine (coeff_map F θ u _).symm.trans (congrArg (R'.coeff u) ?_)
  have h1 : (θ u).inv ≫ F.map η.inv = η'.inv ≫ ε F := by
    rw [← cancel_epi η'.hom, reassoc_of% hη, ← F.map_comp]
    simp
  simp [unitDecomp, ofIso, single, map, reassoc_of% h1]

end Realization.Decomp

open Realization.Decomp

variable (D : R.DecompChoice) {F G : C ⥤ C'} (d : ∀ Y, R'.Decomp (D.idx Y) (F.obj Y))
  (e : ∀ Y, R'.Decomp (D.idx Y) (G.obj Y))

/-- Two functors are isomorphic if every morphism corresponds to its images under both. -/
def isoOfRel (hF : ∀ Y Z (f : Y ⟶ Z), Rel (D.decomp Y) (D.decomp Z) (d Y) (d Z) f (F.map f))
    (hG : ∀ Y Z (f : Y ⟶ Z), Rel (D.decomp Y) (D.decomp Z) (e Y) (e Z) f (G.map f)) : F ≅ G :=
  NatIso.ofComponents (fun Y => transferIso (D.decomp Y) (D.decomp Y) (d Y) (e Y) (Iso.refl Y))
    fun {Y Z} f => by
      have h1 := (hF Y Z f).comp (rel_transfer (D.decomp Z) (D.decomp Z) (d Z) (e Z) (𝟙 Z))
      have h2 := (rel_transfer (D.decomp Y) (D.decomp Y) (d Y) (e Y) (𝟙 Y)).comp (hG Y Z f)
      rw [Category.comp_id] at h1
      rw [Category.id_comp] at h2
      exact h1.unique h2

/-- The isomorphism is monoidal if the tensorators and the comparisons of the units correspond to
identities. -/
theorem isoOfRel_isMonoidal [DecidableEq S] [∀ s t u, Decidable (N s t u)] [MonoidalPreadditive C]
    [MonoidalPreadditive C'] [MonoidalLinear k C] [MonoidalLinear k C'] [F.Monoidal] [G.Monoidal]
    (hF : ∀ Y Z (f : Y ⟶ Z), Rel (D.decomp Y) (D.decomp Z) (d Y) (d Z) f (F.map f))
    (hG : ∀ Y Z (f : Y ⟶ Z), Rel (D.decomp Y) (D.decomp Z) (e Y) (e Z) f (G.map f))
    (hFμ : ∀ Y Z, Rel ((D.decomp Y).tensor (D.decomp Z)) (D.decomp (Y ⊗ Z)) ((d Y).tensor (d Z))
      (d (Y ⊗ Z)) (𝟙 (Y ⊗ Z)) (μ F Y Z))
    (hGμ : ∀ Y Z, Rel ((D.decomp Y).tensor (D.decomp Z)) (D.decomp (Y ⊗ Z)) ((e Y).tensor (e Z))
      (e (Y ⊗ Z)) (𝟙 (Y ⊗ Z)) (μ G Y Z))
    {a : S} {η : 𝟙_ C ≅ R.X a} {η' : 𝟙_ C' ≅ R'.X a}
    (hFε : Rel (R.unitDecomp a η) (D.decomp (𝟙_ C)) (R'.unitDecomp a η') (d (𝟙_ C)) (𝟙 (𝟙_ C))
      (ε F))
    (hGε : Rel (R.unitDecomp a η) (D.decomp (𝟙_ C)) (R'.unitDecomp a η') (e (𝟙_ C)) (𝟙 (𝟙_ C))
      (ε G)) : NatTrans.IsMonoidal (isoOfRel D d e hF hG).hom where
  unit := by
    have h1 := hFε.comp (rel_transfer (D.decomp (𝟙_ C)) (D.decomp (𝟙_ C)) (d (𝟙_ C)) (e (𝟙_ C))
      (𝟙 (𝟙_ C)))
    rw [Category.id_comp] at h1
    exact h1.unique hGε
  tensor Y Z := by
    have h0 := fun Y => rel_transfer (D.decomp Y) (D.decomp Y) (d Y) (e Y) (𝟙 Y)
    have h1 := (hFμ Y Z).comp (h0 (Y ⊗ Z))
    have h2 := ((h0 Y).tensor (h0 Z)).comp (hGμ Y Z)
    rw [id_tensorHom_id] at h2
    exact h1.unique h2

end FSymbol
