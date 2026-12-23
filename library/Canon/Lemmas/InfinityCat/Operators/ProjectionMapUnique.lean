import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# Projection maps are unique

The projection map of a symmetric monoidal functor with a right adjoint is given by a condition on
an edge between any choices of the two tensor products.  Two such edges at the same objects agree up
to equivalences of the tensor products.

## Main results

* `InfinityCat.Operators.exists_equivalences_of_isProjectionMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.OplaxMonoidal

namespace InfinityCat.Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- The counit of colours is natural. -/
theorem colourCounit_naturality {Q Q' : (underlyingQCat D).obj _⦋0⦌} (b : Edge Q Q') :
    colourCounit hf adj Q ≫ (underlyingToColours D).map
        (Truncated.HomotopyCategory.homMk b.toTruncated) =
      (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map ((underlyingToColours C).map
          (Truncated.HomotopyCategory.homMk (b.map G.hom).toTruncated)) ≫
            colourCounit hf adj Q' := by
  have h₁ := (underlyingToColoursIso hf).hom.naturality
    (Truncated.HomotopyCategory.homMk (b.map G.hom).toTruncated)
  have h₂ := (Adjunction.homotopyCategoryAdjunction adj).counit.naturality
    (Truncated.HomotopyCategory.homMk b.toTruncated)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((underlyingToColours D).map_comp _ _).symm.trans
      ((congrArg _ h₂.symm).trans ((underlyingToColours D).map_comp _ _)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))

/-- Two maps whose adjuncts agree up to isomorphisms agree up to isomorphisms. -/
theorem comp_eq_of_adjuncts {A B : Type*} [Category A] [Category B] (Φ : A ⥤ B) {T P P' S S' : A}
    {R Q Q' : B} (θ : T ≅ P) (η : T ≅ P') {c : P ⟶ S} {c' : P' ⟶ S'} {g : S ⟶ S'}
    {ε : Φ.obj S ⟶ Q} {ε' : Φ.obj S' ⟶ Q'} (θ' : R ≅ Q) (η' : R ≅ Q')
    (hg : ε ≫ θ'.inv ≫ η'.hom = Φ.map g ≫ ε')
    (h : Φ.map (θ.hom ≫ c) ≫ ε ≫ θ'.inv = Φ.map (η.hom ≫ c') ≫ ε' ≫ η'.inv)
    (hε : Function.Injective fun z : P ⟶ S' => Φ.map z ≫ ε') :
    c ≫ g = (θ.inv ≫ η.hom) ≫ c' := hε <| by
  calc Φ.map (c ≫ g) ≫ ε' = Φ.map θ.inv ≫ (Φ.map (θ.hom ≫ c) ≫ ε ≫ θ'.inv) ≫ η'.hom := by
        simp [hg]
    _ = Φ.map ((θ.inv ≫ η.hom) ≫ c') ≫ ε' := by
        rw [h]
        simp

/-- **Projection maps are unique.** Two projection maps at the same objects agree up to equivalences
between the tensor products chosen. -/
theorem exists_equivalences_of_isProjectionMap {M : (underlyingQCat D).obj _⦋0⦌}
    {N : (underlyingQCat C).obj _⦋0⦌} {P P' : (underlyingQCat C).obj _⦋0⦌}
    {Q Q' : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    {d' : Edge P' (G.hom.app _ Q')} (hd : IsProjectionMap hf adj M N d)
    (hd' : IsProjectionMap hf adj M N d') :
    ∃ (a : Edge P P') (b : Edge Q Q') (e : Edge P (G.hom.app _ Q')),
      IsInvertibleEdge a ∧ IsInvertibleEdge b ∧ Nonempty (Edge.CompStruct d (b.map G.hom) e) ∧
        Nonempty (Edge.CompStruct a d' e) := by
  have := (underlyingQCat C).property
  have := (underlyingQCat D).property
  obtain ⟨θ, θ', h⟩ := exists_class_of_isProjectionMap hf adj hd
  obtain ⟨η, η', h'⟩ := exists_class_of_isProjectionMap hf adj hd'
  let α := (underlyingToColours C).preimageIso (θ.symm ≪≫ η)
  let β := (underlyingToColours D).preimageIso (θ'.symm ≪≫ η')
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq α.hom
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq β.hom
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (underlyingQCat C).obj)
      a.toTruncated ≫ Truncated.HomotopyCategory.homMk d'.toTruncated)
  refine ⟨a, b, e, (isInvertibleEdge_iff_isIso_class a).2 (ha ▸ α.isIso_hom),
    (isInvertibleEdge_iff_isIso_class b).2 (hb ▸ β.isIso_hom),
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (Eq.trans ?_ he.symm),
    (TwoCells.nonempty_compStruct_iff _ _ _).2 he.symm⟩
  have hα := (congrArg (underlyingToColours C).map ha).trans
    ((underlyingToColours C).map_preimage _)
  have hβ := (congrArg (underlyingToColours D).map hb).trans
    ((underlyingToColours D).map_preimage _)
  refine (underlyingToColours C).map_injective ?_
  refine ((underlyingToColours C).map_comp _ _).trans (Eq.trans ?_
    ((underlyingToColours C).map_comp _ _).symm)
  refine (comp_eq_of_adjuncts _ θ η θ' η' ?_ (h.trans h'.symm)
    (bijective_colourCounit hf adj Q' _).injective).trans (congrArg (· ≫ _) hα.symm)
  exact (congrArg (colourCounit hf adj Q ≫ ·) hβ.symm).trans (colourCounit_naturality hf adj b)

end InfinityCat.Operators
