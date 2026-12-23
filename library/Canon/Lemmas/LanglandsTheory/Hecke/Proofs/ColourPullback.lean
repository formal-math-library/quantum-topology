import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourJoin
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor

/-!
# Pullback squares of chains with a colour as output

Chains of Hecke actions over an operation with a colour as output are the chains with roots on
discs over its operation of colours, and a morphism of the ones over a map of such operations is
one of the others over its map of operations of colours.  So a square of such operations is a
pullback of objects for the chains of Hecke actions when its square of operations of colours is
one for the chains with roots on discs.

## Main definitions and results

* `LanglandsTheory.Hecke.colourPartInclusion`: the chains over colours among all.
* `LanglandsTheory.Hecke.isObjectPullback_of_colours`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The chains over colours among all chains of Hecke actions. -/
abbrev colourPartInclusion : RootedColourChain.{u, u + 1} k H X ⥤ HeckeChain χ hχ :=
  partColour k H X ⋙ Collage.inclRight

/-- A chain over an operation with a colour as output is one over colours. -/
theorem exists_eq_colour {τ : ColourOperation.{u + 1}} {R : CommAlgCat.{u} k}
    {c : HeckeChain χ hχ}
    (h : (HeckeChain.toBase χ hχ).obj c = (τ.whole, R)) :
    ∃ (P : RootedChainPoint.{u, u + 1} k H X)
      (hP : P.chain.operation = ColourOperation.toFactorisation.obj τ),
      c = (colourPartInclusion χ hχ).obj ⟨τ, P, hP⟩ := by
  obtain ⟨h₁, -⟩ := Prod.ext_iff.1 h
  rcases c with A | B | s
  · exact ((isEmpty_colour_to_module τ A.chain.operation).false (eqToHom h₁.symm)).elim
  · obtain ⟨τ', P, hP⟩ := B
    obtain rfl : τ' = τ := colourOperation_eq_of_whole h₁
    exact ⟨P, hP, rfl⟩
  · exact ((isEmpty_colour_to_scalar τ s.1).false (eqToHom h₁.symm)).elim

/-- Every morphism of chains over colours is one of chains with roots on discs. -/
theorem exists_colourPartInclusion_map {A B : RootedColourChain.{u, u + 1} k H X}
    (φ : (colourPartInclusion χ hχ).obj A ⟶ (colourPartInclusion χ hχ).obj B) :
    ∃ m : A ⟶ B, (colourPartInclusion χ hχ).map m = φ := by
  have hh : ∀ x : (Sum.inl A : PartChain k H X) ⟶ Sum.inl B,
      ∃ m : A ⟶ B, (partColour k H X).map m = x := by
    intro x
    cases x with
    | inl _ _ m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := hh φ
  exact ⟨m, hm⟩

/-- The morphism of chains with roots on discs under a morphism over a map of operations lies over
the map of operations of colours. -/
theorem isHomLift_point {τ σ : ColourOperation.{u + 1}} (g : τ ⟶ σ) {R : CommAlgCat.{u} k}
    {P Q : RootedChainPoint.{u, u + 1} k H X}
    {hP : P.chain.operation = ColourOperation.toFactorisation.obj τ}
    {hQ : Q.chain.operation = ColourOperation.toFactorisation.obj σ}
    (m : (⟨τ, P, hP⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨σ, Q, hQ⟩)
    (hm : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom
      ((KeptOperation.toWhole algebraEmbedding).map g) (𝟙 R))
        ((colourPartInclusion χ hχ).map m)) :
    m.operation = g ∧ (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (ColourOperation.toFactorisation.map g) (𝟙 R)) m.point := by
  have hPR : P.chain.algebra = R :=
    congrArg Prod.snd (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm)
  have hQR : Q.chain.algebra = R :=
    congrArg Prod.snd (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm)
  have e := @IsHomLift.fac' _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm
  have hop : m.operation = g :=
    (congrArg Prod.fst e).trans
      (by simp; exact (Category.id_comp _).trans (Category.comp_id _))
  subst hPR
  refine ⟨hop, IsHomLift.of_fac' _ _ _ (Prod.ext hP rfl) (Prod.ext hQ hQR) (Prod.ext ?_ ?_)⟩
  · have he := m.operation_eq
    rw [hop] at he
    simp [← he]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (congrArg Prod.snd e).trans (by simp; rfl)

/-- A morphism of chains with roots on discs over a map of operations of colours gives one of
chains of Hecke actions over the map of operations. -/
theorem exists_colour_lift {τ σ : ColourOperation.{u + 1}} (g : τ ⟶ σ) {R : CommAlgCat.{u} k}
    {P Q : RootedChainPoint.{u, u + 1} k H X}
    (hP : P.chain.operation = ColourOperation.toFactorisation.obj τ)
    (hQ : Q.chain.operation = ColourOperation.toFactorisation.obj σ) (x : P ⟶ Q)
    (hx : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (ColourOperation.toFactorisation.map g) (𝟙 R)) x) :
    ∃ m : (⟨τ, P, hP⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨σ, Q, hQ⟩,
      m.operation = g ∧ m.point = x ∧ (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom
        ((KeptOperation.toWhole algebraEmbedding).map g) (𝟙 R))
          ((colourPartInclusion χ hχ).map m) := by
  have hPR : P.chain.algebra = R :=
    congrArg Prod.snd (@IsHomLift.domain_eq _ _ _ _ (RootedChainPoint.toBase k H X) _ _ _ _ _ _ hx)
  have hQR : Q.chain.algebra = R :=
    congrArg Prod.snd
      (@IsHomLift.codomain_eq _ _ _ _ (RootedChainPoint.toBase k H X) _ _ _ _ _ _ hx)
  have e := @IsHomLift.fac' _ _ _ _ (RootedChainPoint.toBase k H X) _ _ _ _ _ _ hx
  have key : ∀ {a b c d : FactorisationOperation.{u + 1}} (o : a ⟶ b) (o' : c ⟶ d)
      (e : a = c) (e' : b = d), o = eqToHom e ≫ o' ≫ eqToHom e'.symm →
        eqToHom e.symm ≫ o ≫ eqToHom e' = o' := by
    intro a b c d o o' e e' h
    subst e e'
    simpa using h
  refine ⟨⟨g, x, key _ _ hP hQ ((congrArg Prod.fst e).trans (by simp; rfl))⟩, rfl, rfl, ?_⟩
  subst hPR
  refine IsHomLift.of_fac' _ _ _ rfl (Prod.ext rfl hQR) (Prod.ext ?_ ?_)
  · simp
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (congrArg Prod.snd e).trans (by simp; rfl)

/-- **A commuting square of operations with colours as outputs is a pullback of chains of Hecke
actions when its square of operations of colours is one of chains with roots on discs.** -/
theorem isObjectPullback_of_colours {x y u' v' : ColourOperation.{u + 1}} (e : x ⟶ y)
    (f : x ⟶ u') (e' : u' ⟶ v') (f' : y ⟶ v') (hsq : f ≫ e' = e ≫ f')
    (hS : IsObjectPullback (RootedChainPoint.toBase k H X)
      (ColourOperation.toFactorisation.map e) (ColourOperation.toFactorisation.map f)
      (ColourOperation.toFactorisation.map e') (ColourOperation.toFactorisation.map f')) :
    IsObjectPullback (HeckeChain.toBase χ hχ)
      ((KeptOperation.toWhole algebraEmbedding).map e)
      ((KeptOperation.toWhole algebraEmbedding).map f)
      ((KeptOperation.toWhole algebraEmbedding).map e')
      ((KeptOperation.toWhole algebraEmbedding).map f') where
  exists_obj {R} hR U Y V ψu ψy hu hy := by
    obtain ⟨U, hU, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hu)
    obtain ⟨Y, hY, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hy)
    obtain ⟨V, hV, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hu)
    obtain ⟨mu, rfl⟩ := exists_colourPartInclusion_map χ hχ ψu
    obtain ⟨my, rfl⟩ := exists_colourPartInclusion_map χ hχ ψy
    obtain ⟨hmu, hu'⟩ := isHomLift_point χ hχ e' mu hu
    obtain ⟨hmy, hy'⟩ := isHomLift_point χ hχ f' my hy
    obtain ⟨P, φu, φy, hφu, hφy, w⟩ := hS.exists_obj hR mu.point my.point hu' hy'
    have hP : P.chain.operation = ColourOperation.toFactorisation.obj x := congrArg Prod.fst
      (@IsHomLift.domain_eq _ _ _ _ (RootedChainPoint.toBase k H X) _ _ _ _ _ _ hφu)
    obtain ⟨nu, hnu, hnu', lu⟩ := exists_colour_lift χ hχ f hP hU φu hφu
    obtain ⟨ny, hny, hny', ly⟩ := exists_colour_lift χ hχ e hP hY φy hφy
    refine ⟨_, (colourPartInclusion χ hχ).map nu, (colourPartInclusion χ hχ).map ny,
      lu, ly, ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (colourPartInclusion χ hχ).map (RootedColourChain.Hom.ext' ?_ ?_)
    · change nu.operation ≫ mu.operation = ny.operation ≫ my.operation
      rw [hnu, hny, hmu, hmy]
      exact hsq
    · change nu.point ≫ mu.point = ny.point ≫ my.point
      rw [hnu', hny']
      exact w
  existsUnique_hom {R} hR A A' U Y V φu φy ψu ψy m n hφu hφy hψu hψy w hm hn w' := by
    obtain ⟨A, hA, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm)
    obtain ⟨A', hA', rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hφu)
    obtain ⟨U, hU, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hφu)
    obtain ⟨Y, hY, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hφy)
    obtain ⟨V, hV, rfl⟩ := exists_eq_colour χ hχ
      (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hψu)
    obtain ⟨au, rfl⟩ := exists_colourPartInclusion_map χ hχ φu
    obtain ⟨ay, rfl⟩ := exists_colourPartInclusion_map χ hχ φy
    obtain ⟨mu, rfl⟩ := exists_colourPartInclusion_map χ hχ ψu
    obtain ⟨my, rfl⟩ := exists_colourPartInclusion_map χ hχ ψy
    obtain ⟨bu, rfl⟩ := exists_colourPartInclusion_map χ hχ m
    obtain ⟨by', rfl⟩ := exists_colourPartInclusion_map χ hχ n
    obtain ⟨hau, hau'⟩ := isHomLift_point χ hχ f au hφu
    obtain ⟨hay, hay'⟩ := isHomLift_point χ hχ e ay hφy
    obtain ⟨-, hmu'⟩ := isHomLift_point χ hχ e' mu hψu
    obtain ⟨-, hmy'⟩ := isHomLift_point χ hχ f' my hψy
    obtain ⟨hbu, hbu'⟩ := isHomLift_point χ hχ f bu hm
    obtain ⟨hby, hby'⟩ := isHomLift_point χ hχ e by' hn
    have hinj : ∀ {B B' : RootedColourChain.{u, u + 1} k H X} {s t : B ⟶ B'},
        (colourPartInclusion χ hχ).map s = (colourPartInclusion χ hχ).map t → s = t :=
      fun h => congrArg ULift.down h
    have wp : au.point ≫ mu.point = ay.point ≫ my.point :=
      congrArg RootedColourChain.Hom.point (hinj (s := au ≫ mu) (t := ay ≫ my) w)
    have wp' : bu.point ≫ mu.point = by'.point ≫ my.point :=
      congrArg RootedColourChain.Hom.point (hinj (s := bu ≫ mu) (t := by' ≫ my) w')
    obtain ⟨c, ⟨hc, hcu, hcy⟩, huniq⟩ := hS.existsUnique_hom hR au.point ay.point mu.point
      my.point bu.point by'.point hau' hay' hmu' hmy' wp hbu' hby' wp'
    obtain ⟨d, hd, hd', ld⟩ := exists_colour_lift χ hχ (𝟙 x) hA hA' c
      (by rwa [ColourOperation.toFactorisation.map_id])
    rw [(KeptOperation.toWhole algebraEmbedding).map_id] at ld
    refine ⟨(colourPartInclusion χ hχ).map d, ⟨ld, ?_, ?_⟩, ?_⟩
    · exact ((colourPartInclusion χ hχ).map_comp d au).symm.trans
        (congrArg (colourPartInclusion χ hχ).map
        (RootedColourChain.Hom.ext'
          (show d.operation ≫ au.operation = bu.operation by
            rw [hd, hau, hbu]; exact Category.id_comp f)
          (show d.point ≫ au.point = bu.point by rw [hd']; exact hcu)))
    · exact ((colourPartInclusion χ hχ).map_comp d ay).symm.trans
        (congrArg (colourPartInclusion χ hχ).map
        (RootedColourChain.Hom.ext'
          (show d.operation ≫ ay.operation = by'.operation by
            rw [hd, hay, hby]; exact Category.id_comp e)
          (show d.point ≫ ay.point = by'.point by rw [hd']; exact hcy)))
    · rintro χ' ⟨l, l₁, l₂⟩
      obtain ⟨d₁, rfl⟩ := exists_colourPartInclusion_map χ hχ χ'
      rw [← (KeptOperation.toWhole algebraEmbedding).map_id] at l
      obtain ⟨hd₁, hd₁'⟩ := isHomLift_point χ hχ (𝟙 x) d₁ l
      rw [ColourOperation.toFactorisation.map_id] at hd₁'
      have e₁ : d₁.point = c := huniq d₁.point ⟨hd₁',
        congrArg RootedColourChain.Hom.point (hinj (s := d₁ ≫ au) (t := bu) l₁),
        congrArg RootedColourChain.Hom.point (hinj (s := d₁ ≫ ay) (t := by') l₂)⟩
      exact congrArg (colourPartInclusion χ hχ).map
        (RootedColourChain.Hom.ext' (hd₁.trans hd.symm) (e₁.trans hd'.symm))

end LanglandsTheory.Hecke

end
