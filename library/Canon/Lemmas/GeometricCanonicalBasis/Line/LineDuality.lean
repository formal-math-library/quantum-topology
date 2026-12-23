import Canon.Lemmas.GeometricCanonicalBasis.Duality.LineBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ProjectiveLine
import Canon.Lemmas.GeometricCanonicalBasis.Line.LineSupport
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Line units from the duality of projective lines

Let `P` be a projective line over `S` with structure morphism `f` that contains the affine line as
an open subscheme, and let `j` be the inclusion. The duality of projective lines gives a morphism
`j_! K ⟶ f^* f_* j_! K` of degree two such that every morphism from `j_! K` to an inverse image
factors uniquely through it. We show that it gives a line unit of `K`.

## Main results

* `exists_isLineUnit`: a constructible complex on an affine line has a line unit.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D)
  [G.CommShift ℤ] {K : D} {M N : C} {n : ℤ}

/-- A morphism to a shift of the image of `M` as a morphism to the image of a shift of `M`. -/
theorem comp_commShiftIso_inv_comp_map (η : K ⟶ (G.obj M)⟦n⟧) (g : M ⟶ N⟦-n⟧) :
    (η ≫ (G.commShiftIso n).inv.app M) ≫ G.map (g⟦n⟧' ≫ (shiftNegShift N n).hom) =
      (η ≫ (G.map g)⟦n⟧' ) ≫ (G.commShiftIso n).inv.app (N⟦-n⟧) ≫
        G.map (shiftNegShift N n).hom := by
  have := (G.commShiftIso n).inv.naturality g
  dsimp at this
  rw [G.map_comp, Category.assoc, Category.assoc, reassoc_of% this]

/-- A universal morphism of degree `n` is a universal morphism to the shifted object. -/
theorem bijective_comp_map_of_shift {η : K ⟶ (G.obj M)⟦n⟧}
    (h : Function.Bijective fun g : M ⟶ N⟦-n⟧ ↦ η ≫ (G.map g)⟦n⟧' ) :
    Function.Bijective fun g : M⟦n⟧ ⟶ N ↦ (η ≫ (G.commShiftIso n).inv.app M) ≫ G.map g := by
  let e : (M ⟶ N⟦-n⟧) ≃ (M⟦n⟧ ⟶ N) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).homEquiv).trans
      (shiftNegShift N n).homToEquiv
  let e' : (K ⟶ (G.obj (N⟦-n⟧))⟦n⟧) ≃ (K ⟶ G.obj N) :=
    (((G.commShiftIso n).app (N⟦-n⟧)).symm ≪≫ G.mapIso (shiftNegShift N n)).homToEquiv
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  convert e'.bijective.comp h using 1
  exact funext fun g ↦ comp_commShiftIso_inv_comp_map G η g

end Shift

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S P : Scheme.{u}} {f : P ⟶ S} {j : 𝔸(PUnit.{u + 1}; S) ⟶ P}
  [IsOpenImmersion j] [QuasiCompact j] {K : AdicComplex ℓ 𝔸(PUnit.{u + 1}; S)} {M : AdicComplex ℓ S}

/-- Let `P` be a projective line over `S` that contains the affine line as an open subscheme. If the
direct image of the extension by zero of `K` to `P` is dual to the inverse image, then `K` has a
line unit. -/
theorem exists_isLineUnit_of_bijective (hj : j ≫ f = 𝔸(PUnit.{u + 1}; S) ↘ S)
    (hM : M.IsConstructible)
    (η : (AdicComplex.extendByZero ℓ j).obj K ⟶ ((AdicComplex.pullback ℓ f).obj M)⟦(2 : ℤ)⟧)
    (R : ObjectProperty (AdicComplex ℓ S)) [R.IsStableUnderShift ℤ]
    (hR : ∀ N : AdicComplex ℓ S, N.IsConstructible → R N)
    (hR' : ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] (s : Spec (.of κ) ⟶ S) (m : ℤ),
      R ((AdicComplex.pushforward ℓ s).obj ((AdicComplex.constant ℓ _)⟦m⟧)))
    (hη : ∀ N, R N → Function.Bijective fun g : M ⟶ N ↦
      η ≫ ((AdicComplex.pullback ℓ f).map g)⟦(2 : ℤ)⟧' ) :
    ∃ (N : AdicComplex ℓ S) (η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N),
      AdicComplex.IsLineUnit η := by
  let e := (AdicComplex.extendByZeroAdjunction ℓ j).homEquiv K
  let i := (AdicComplex.pullbackComp' (ℓ := ℓ) hj).symm
  let η₁ := η ≫ ((AdicComplex.pullback ℓ f).commShiftIso (2 : ℤ)).inv.app M
  have h (N) (hN : R N) : Function.Bijective fun g : M⟦(2 : ℤ)⟧ ⟶ N ↦
      (e _ η₁ ≫ i.hom.app _) ≫ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).map g := by
    convert ((e _).trans (i.app N).homToEquiv).bijective.comp
      (bijective_comp_map_of_shift _ (hη _ (R.le_shift (-2) _ hN))) using 1
    funext g
    refine (Category.assoc _ _ _).trans ?_
    rw [← i.hom.naturality g]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ i.hom.app N) (Adjunction.homEquiv_naturality_right _ _ _).symm)
  exact ⟨_, e _ η₁ ≫ i.hom.app _, isConstructible_shift hM 2, fun f hN ↦ (h _ (hR _ hN)).2 f,
    fun κ _ _ s m g hg ↦ (h _ (hR' κ s m)).1 (hg.trans (by simp))⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] (s : S ⟶ Spec (.of k))

include s

/-- A constructible complex on an affine line has a line unit. -/
theorem exists_isLineUnit [LocallyOfFiniteType s] [QuasiCompact s] (hK : K.IsConstructible) :
    ∃ (N : AdicComplex ℓ S) (η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N),
      AdicComplex.IsLineUnit η := by
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine S
  have := L.isProper
  have := QuasiCompact.compactSpace_of_compactSpace s
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ s)
  have := QuasiCompact.compactSpace_of_compactSpace (𝔸(PUnit.{u + 1}; S) ↘ S)
  have := noetherianSpace_of_locallyOfFiniteType (𝔸(PUnit.{u + 1}; S) ↘ S ≫ s)
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ s)
  have : IsNoetherian S := {}
  have : IsNoetherian P := {}
  have hK' := isConstructible_extendByZero L.z hK
  obtain ⟨η, hη⟩ := L.exists_unit s (hK'.isGenerated (f ≫ s))
  have hM := (ProjectiveLine.isGood L).isConstructible_pushforward .of_id_fst s hK'
  exact exists_isLineUnit_of_bijective L.z_comp hM η AdicComplex.IsGenerated
    (fun N hN ↦ hN.isGenerated s)
    (fun κ _ _ x m ↦
      .pushforward (ObjectProperty.le_shift _ m _ AdicComplex.isGenerated_constant) x) hη

end ComparisonTheorems.GeometricCanonicalBasis
