import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourJoin
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver

/-!
# Chains over colours are chains with roots on discs, naturally

A morphism of prestacks to the chains of Hecke actions over an operation with a colour as output
comes from one to the chains with roots on discs over the operation of colours under it, and maps
over a map of such operations that join two of them naturally come from such maps.

## Main results

* `LanglandsTheory.Hecke.exists_colourLift`
* `LanglandsTheory.Hecke.NatOver.of_colourChains`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ}
  {hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g}
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g}
  {Z : ClassicalPrestack k} {τ σ : ColourOperation.{u + 1}}

/-- Maps of chains over colours are maps of chains with roots on discs. -/
theorem exists_inclRight_eq {A B : RootedColourChain.{u, u + 1} k H X}
    (x : (Collage.right (.inl A) : HeckeChain χ hχ) ⟶ Collage.right (.inl B)) :
    ∃ m : A ⟶ B, Collage.inclRight.map ((partColour k H X).map m) = x := by
  have hh : ∀ y : (Sum.inl A : PartChain k H X) ⟶ Sum.inl B,
      ∃ m : A ⟶ B, (partColour k H X).map m = y := by
    intro y
    cases y with
    | inl _ _ m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hh x
  exact ⟨m, hm⟩

omit [Algebra.FiniteType k H] in
/-- Moving a map of operations along equalities. -/
theorem eq_eqToHom_conj {x y z w : FactorisationOperation.{u + 1}} {o : x ⟶ y} {o' : z ⟶ w}
    (e : x = z) (e' : y = w) (h : eqToHom e.symm ≫ o ≫ eqToHom e' = o') :
    o = eqToHom e ≫ o' ≫ eqToHom e'.symm := by
  subst e e'
  simpa using h

/-- A map of chains over colours over a map of operations, as one of chains with roots. -/
theorem exists_point_map {g : τ ⟶ σ}
    {a : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj τ)}
    {b : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj σ)}
    {x : (Collage.right (.inl ⟨τ, a.1, a.2⟩) : HeckeChain χ hχ) ⟶
      Collage.right (.inl ⟨σ, b.1, b.2⟩)}
    (hx : IsMapOver (HeckeChain.toBase χ hχ) ((KeptOperation.toWhole algebraEmbedding).map g) x) :
    ∃ m : (⟨τ, a.1, a.2⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨σ, b.1, b.2⟩,
      Collage.inclRight.map ((partColour k H X).map m) = x ∧
        IsMapOver (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map g)
          m.point := by
  obtain ⟨m, rfl⟩ := exists_inclRight_eq x
  obtain ⟨ha, hb, hab, e⟩ := hx
  have hop : m.operation = g := by
    refine ((congrArg Prod.fst e).trans ?_ :)
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨m, rfl, a.2, b.2, hab, Prod.ext ?_ ?_⟩
  · exact eq_eqToHom_conj a.2 b.2
      (m.operation_eq.trans (congrArg ColourOperation.toFactorisation.map hop))
  · exact (congrArg Prod.snd e :)

/-- The chains with roots are fully faithfully chains over colours. -/
theorem existsUnique_colourPreimage
    {a b : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj τ)}
    (y : (colourChains χ hχ hlift hfac hR hR' τ).obj a ⟶
      (colourChains χ hχ hlift hfac hR hR' τ).obj b) :
    ∃! φ : a ⟶ b, (colourChains χ hχ hlift hfac hR hR' τ).map φ = y := by
  obtain ⟨m, hm⟩ := exists_inclRight_eq (A := (⟨τ, a.1, a.2⟩ : RootedColourChain.{u, u + 1} k H X))
    (B := ⟨τ, b.1, b.2⟩) y.1
  have hop : m.operation = 𝟙 τ := by
    have h := fiber_map_fst (HeckeChain.toBase χ hχ) y
    rw [← hm] at h
    exact h
  refine ⟨⟨m.point, IsHomLift.of_fac' _ _ _ a.2 b.2 (eq_eqToHom_conj a.2 b.2
    (m.operation_eq.trans ((congrArg ColourOperation.toFactorisation.map hop).trans
      (ColourOperation.toFactorisation.map_id τ))))⟩, ?_, fun φ h => Subtype.ext ?_⟩
  · exact Subtype.ext ((congrArg (fun z => Collage.inclRight.map ((partColour k H X).map z))
      (RootedColourChain.Hom.ext' (f := colourHom _) (g := m) hop.symm rfl)).trans hm)
  · have h' : colourHom φ = m := congrArg ULift.down ((congrArg Subtype.val h).trans hm.symm)
    exact congrArg RootedColourChain.Hom.point h'

/-- A vertical map moved along equalities, in the whole category. -/
theorem val_eqToHom_conj {a a' b b' :
      (operationFibre (HeckeChain.toBase χ hχ) hlift hfac τ.whole).toBasedCategory.obj}
    (e : a' = a) (e' : b' = b) (y : a ⟶ b) :
    (eqToHom e ≫ y ≫ eqToHom e'.symm).1 ≫ eqToHom (congrArg Subtype.val e') =
      eqToHom (congrArg Subtype.val e) ≫ y.1 := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **A morphism to the chains over colours comes from one to the chains with roots.** -/
theorem exists_colourLift
    (Ψ : Z.toBasedCategory ⥤ᵇ
      (operationFibre (HeckeChain.toBase χ hχ) hlift hfac τ.whole).toBasedCategory) :
    ∃ ψ : Z.toBasedCategory ⥤ᵇ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj τ)).toBasedCategory,
      NatOver (𝟙 τ.whole) (ψ.comp (colourChains χ hχ hlift hfac hR hR' τ)) Ψ := by
  let cc := colourChains χ hχ hlift hfac hR hR' τ
  have hobj : ∀ a, ∃ A, cc.obj A = Ψ.obj a := fun a => by
    obtain ⟨x, hx⟩ := Ψ.obj a
    rcases x with A | B | s
    · exact ((isEmpty_colour_to_module τ A.chain.operation).false (eqToHom hx.symm)).elim
    · obtain ⟨τ', P, hP⟩ := B
      obtain rfl : τ' = τ := colourOperation_eq_of_whole hx
      exact ⟨⟨P, hP⟩, rfl⟩
    · exact ((isEmpty_colour_to_scalar τ s.1).false (eqToHom hx.symm)).elim
  choose A hA using hobj
  choose m hm huniq using fun {a b} (φ : a ⟶ b) =>
    existsUnique_colourPreimage (χ := χ) (hχ := hχ) (hlift := hlift) (hfac := hfac)
      (a := A a) (b := A b) (eqToHom (hA a) ≫ Ψ.map φ ≫ eqToHom (hA b).symm)
  let F : _ ⥤ _ :=
    { obj := A
      map := fun φ => m φ
      map_id := fun a => (huniq (𝟙 a) _ ((cc.map_id _).trans (by
        refine Eq.symm ((congrArg (fun z => eqToHom (hA a) ≫ z ≫ eqToHom _)
          (Ψ.toFunctor.map_id a)).trans ?_)
        rw [Category.id_comp, eqToHom_trans, eqToHom_refl]))).symm
      map_comp := fun φ ψ => (huniq (φ ≫ ψ) _ (by
        refine (cc.map_comp _ _).trans ?_
        rw [hm φ, hm ψ]
        simp)).symm }
  have hF : F ⋙ cc.toFunctor = Ψ.toFunctor :=
    CategoryTheory.Functor.ext hA fun a b φ => hm φ
  refine ⟨⟨F, (congrArg (F ⋙ ·) cc.w).symm.trans ((Functor.assoc _ _ _).symm.trans
    ((congrArg (· ⋙ _) hF).trans Ψ.w))⟩, fun a => eqToHom (congrArg Subtype.val (hA a)),
    fun a => ?_, fun a b φ => ?_⟩
  · exact ⟨(cc.obj (A a)).2, (Ψ.obj a).2,
      congrArg (fun z => ((HeckeChain.toBase χ hχ).obj z.1).2) (hA a),
      (eqToHom_map (HeckeChain.toBase χ hχ) _).trans (Prod.ext
        ((eqToHom_fst _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
          (eqToHom_trans _ _)).symm) (eqToHom_snd _))⟩
  · change (cc.map (m φ)).1 ≫ eqToHom _ = eqToHom _ ≫ (Ψ.map φ).1
    exact ((congrArg (fun z => z.1 ≫ eqToHom _) (hm φ)).trans
      (val_eqToHom_conj (hA a) (hA b) (Ψ.map φ)) :)

/-- **Maps that join morphisms to the chains over colours naturally are maps of chains with
roots.** -/
theorem NatOver.of_colourChains {g : τ ⟶ σ}
    {ψ : Z.toBasedCategory ⥤ᵇ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj τ)).toBasedCategory}
    {ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj σ)).toBasedCategory}
    (h : NatOver ((KeptOperation.toWhole algebraEmbedding).map g)
      (ψ.comp (colourChains χ hχ hlift hfac hR hR' τ))
      (ψ'.comp (colourChains χ hχ hlift hfac hR hR' σ))) :
    NatOver (ColourOperation.toFactorisation.map g) ψ ψ' := by
  obtain ⟨x, hx, hn⟩ := h
  choose n hn₁ hn₂ using fun a => exists_point_map (χ := χ) (hχ := hχ) (g := g) (hx a)
  refine ⟨fun a => (n a).point, hn₂, fun a b φ => ?_⟩
  have h : colourHom (ψ.map φ) ≫ n b = n a ≫ colourHom (ψ'.map φ) :=
    congrArg ULift.down (show Collage.inclRight.map ((partColour k H X).map
        (colourHom (ψ.map φ) ≫ n b)) = Collage.inclRight.map ((partColour k H X).map
        (n a ≫ colourHom (ψ'.map φ))) from by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hn₁, hn₁]
      exact hn φ)
  exact congrArg RootedColourChain.Hom.point h

end LanglandsTheory.Hecke

end
