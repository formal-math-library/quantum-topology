/-
Coherence of the composition of 1-morphisms of the Morita 3-category of finitely cocomplete
categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.CompositeUnit
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorUniqueKelly
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.Dual.AssociatorPentagon
import Canon.Lemmas.TensorCat.Dual.AssociatorTriangle
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Quadruples
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorCongr

/-!
# Coherence of relative Deligne–Kelly products

Composition in `Alg₁(Cat_k)` is the relative Deligne–Kelly product. Its associativity equivalences
are natural and satisfy the triangle and the pentagon, up to isomorphism of bimodule functors.

* `HigherFusion.BimodCatC.Composite.exists_isInduced`,
  `HigherFusion.BimodCatC.Composite.IsInduced.iso_of_iso`: two 2-morphisms induce one, which is
  unique up to isomorphism.
* `HigherFusion.BimodCatC.Composite.IsAssociator.nonempty_iso_comp`,
  `HigherFusion.BimodCatC.Composite.IsAssociator.nonempty_iso_of_unit`,
  `HigherFusion.BimodCatC.Composite.IsAssociator.pentagon`: the coherence laws.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w

namespace HigherFusion.BimodCatC.Composite

variable {k : Type w} [Field k] {A B C D E : TensorCatC k}

section Induced

variable {M M' : BimodCatC k A B} {N N' : BimodCatC k B C} {P P' : BimodCatC k A C}

/-- Composition with the universal balanced functor of a composite is an equivalence. -/
instance (c : Composite M N P) (L : BimodCatC k D E) :
    (c.functor.postcompFunctor L.carrier).IsEquivalence :=
  c.isRelativeDeligneKellyProduct.isEquivalence L.carrier

/-- Two 2-morphisms induce one between composites. -/
theorem exists_isInduced (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') : ∃ H : P ⟶ P', c.IsInduced c' F G H :=
  exists_isInducedFunctor c.isRelativeDeligneKellyProduct c.isBimoduleBalanced c'.isBimoduleBalanced
    (fun γ => P.leftAction_bilinear.1 γ) (fun a => P.rightAction_bilinear.1 a)
    (fun γ => P'.leftAction_bilinear.1 γ) (fun a => P'.rightAction_bilinear.1 a) G F

/-- Isomorphic 2-morphisms induce isomorphic ones. -/
theorem IsInduced.iso_of_iso {c : Composite M N P} {c' : Composite M' N' P'} {F F' : M ⟶ M'}
    {G G' : N ⟶ N'} {H H' : P ⟶ P'} (h : c.IsInduced c' F G H) (h' : c.IsInduced c' F' G' H')
    (α : F ≅ F') (β : G ≅ G') : Nonempty (H ≅ H') :=
  nonempty_iso_of_isInducedFunctor c.isRelativeDeligneKellyProduct
    (fun γ => P.leftAction_bilinear.1 γ) (fun a => P.rightAction_bilinear.1 a)
    (fun γ => P'.leftAction_bilinear.1 γ) (fun a => P'.rightAction_bilinear.1 a)
    (IsInducedFunctor.congr c'.isBimoduleBalanced β α h) h'

end Induced

section Associator

variable {M M' : BimodCatC k A B} {N N' : BimodCatC k B C} {L L' : BimodCatC k C D}
  {R R' : BimodCatC k B D} {Q Q' : BimodCatC k A C} {X X' Y Y' : BimodCatC k A D}

/-- **The associativity equivalence is natural**, up to isomorphism. -/
theorem IsAssociator.nonempty_iso_comp {cR : Composite N L R} {cX : Composite M R X}
    {cQ : Composite M N Q} {cY : Composite Q L Y} {cR' : Composite N' L' R'}
    {cX' : Composite M' R' X'} {cQ' : Composite M' N' Q'} {cY' : Composite Q' L' Y'}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} (ha : IsAssociator cR cX cQ cY a)
    (ha' : IsAssociator cR' cX' cQ' cY' a') {F : M ⟶ M'} {G : N ⟶ N'} {H : L ⟶ L'}
    {GH : R ⟶ R'} {h : X ⟶ X'} {FG : Q ⟶ Q'} {v : Y ⟶ Y'} (hGH : cR.IsInduced cR' G H GH)
    (hh : cX.IsInduced cX' F GH h) (hFG : cQ.IsInduced cQ' F G FG)
    (hv : cY.IsInduced cY' FG H v) : Nonempty (h ≫ a' ≅ a ≫ v) := by
  obtain ⟨e, he⟩ := TensorCat.IsAssociator.exists_isAssociatorIso ha
  obtain ⟨e', he'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso ha'
  obtain ⟨ε, hε⟩ := hGH
  obtain ⟨η, hη⟩ := hh
  obtain ⟨θ, hθ⟩ := hFG
  obtain ⟨ρ, hρ⟩ := hv
  have hbQ := PrTensorLemmas.restrictBalanced_isBimoduleBalanced cQ'.functor G F
    cQ'.isBimoduleBalanced
  have hbY := PrTensorLemmas.restrictBalanced_isBimoduleBalanced cY'.functor H
    (BimoduleFunctor.id k C.carrier A.carrier Q'.carrier) cY'.isBimoduleBalanced
  have h₁ := IsAssociatorIso.precomp he' cX'.isBimoduleBalanced hε hη
  have h₂ := IsAssociatorIso.comp he hbY
    (PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso hθ) hθ.2.2.1 hθ.2.2.2
    (IsInducedFunctorIso.restrict_left hρ)
  exact nonempty_iso_of_isAssociator cR.isRelativeDeligneKellyProduct
    cX.isRelativeDeligneKellyProduct (fun γ => R.rightAction_bilinear.1 γ)
    (fun α => X.leftAction_bilinear.1 α) (fun d => X.rightAction_bilinear.1 d)
    (fun α => Y'.leftAction_bilinear.1 α) (fun d => Y'.rightAction_bilinear.1 d)
    ⟨cR.isBimoduleBalanced, cX.isBimoduleBalanced, hbQ, hbY, _, h₁⟩
    ⟨cR.isBimoduleBalanced, cX.isBimoduleBalanced, hbQ, hbY, _, h₂⟩

end Associator

/-- **The triangle**: the associativity equivalence of two 1-morphisms with an identity between them
is the comparison of two presentations of their composite. -/
theorem IsAssociator.nonempty_iso_of_unit {M : BimodCatC k A B} {N : BimodCatC k B C}
    {X Y : BimodCatC k A C} {cX : Composite M N X} {cY : Composite M N Y} {a h : X ⟶ Y}
    (ha : IsAssociator (rightUnit N) cX (leftUnit M) cY a) (hh : cX.IsInduced cY (𝟙 M) (𝟙 N) h) :
    Nonempty (a ≅ h) := by
  obtain ⟨ε, hε⟩ := isInducedFunctor_id (A := C.carrier) (C := B.carrier) (rightUnit N).functor
  obtain ⟨η, hη⟩ := hh
  exact nonempty_iso_of_isAssociator (rightUnit N).isRelativeDeligneKellyProduct
    cX.isRelativeDeligneKellyProduct (fun γ => N.rightAction_bilinear.1 γ)
    (fun α => X.leftAction_bilinear.1 α) (fun d => X.rightAction_bilinear.1 d)
    (fun α => Y.leftAction_bilinear.1 α) (fun d => Y.rightAction_bilinear.1 d) ha
    ⟨(rightUnit N).isBimoduleBalanced, cX.isBimoduleBalanced, (leftUnit M).isBimoduleBalanced,
      cY.isBimoduleBalanced, _, IsInducedFunctorIso.isAssociatorIso_rightUnit
        N.rightAction_bilinear M.leftAction_bilinear cY.isBimoduleBalanced hε hη⟩

/-- **The pentagon**: the two chains of associativity equivalences between the two extreme
bracketings of four 1-morphisms are isomorphic. -/
theorem IsAssociator.pentagon {M : BimodCatC k A B} {N : BimodCatC k B C} {K : BimodCatC k C D}
    {L : BimodCatC k D E} {P : BimodCatC k A C} {Q : BimodCatC k B D} {R : BimodCatC k C E}
    {X Y : BimodCatC k A D} {U S : BimodCatC k B E} {W O V T Z : BimodCatC k A E}
    {cP : Composite M N P} {cQ : Composite N K Q} {cR : Composite K L R} {cX : Composite P K X}
    {cY : Composite M Q Y} {cU : Composite Q L U} {cS : Composite N R S} {cW : Composite X L W}
    {cO : Composite P R O} {cV : Composite Y L V} {cT : Composite M U T} {cZ : Composite M S Z}
    {a₁ : Z ⟶ O} (h₁ : IsAssociator cS cZ cP cO a₁) {a₂ : O ⟶ W} (h₂ : IsAssociator cR cO cX cW a₂)
    {b₁ : S ⟶ U} (k₁ : IsAssociator cR cS cQ cU b₁) {f₁ : Z ⟶ T} (l₁ : cZ.IsInduced cT (𝟙 M) b₁ f₁)
    {b₂ : T ⟶ V} (k₂ : IsAssociator cU cT cY cV b₂) {b₃ : Y ⟶ X} (k₃ : IsAssociator cQ cY cP cX b₃)
    {f₃ : V ⟶ W} (l₃ : cV.IsInduced cW b₃ (𝟙 L) f₃) : Nonempty (f₁ ≫ b₂ ≫ f₃ ≅ a₁ ≫ a₂) := by
  obtain ⟨e₁, he₁⟩ := TensorCat.IsAssociator.exists_isAssociatorIso h₁
  obtain ⟨e₂, he₂⟩ := TensorCat.IsAssociator.exists_isAssociatorIso h₂
  obtain ⟨e₁', he₁'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₁
  obtain ⟨e₂', he₂'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₂
  obtain ⟨e₃', he₃'⟩ := TensorCat.IsAssociator.exists_isAssociatorIso k₃
  obtain ⟨η, hη⟩ := l₁
  obtain ⟨ρ, hρ⟩ := l₃
  exact IsQuadBracketingIso.nonempty_iso_of_universal (fun γ => R.rightAction_bilinear.1 γ)
    (fun d => S.rightAction_bilinear.1 d) (fun α => Z.leftAction_bilinear.1 α)
    (fun ε => Z.rightAction_bilinear.1 ε) (fun α => W.leftAction_bilinear.1 α)
    (fun ε => W.rightAction_bilinear.1 ε) (IsAssociatorIso.isQuadBracketingIso_whisker
      cT.isBimoduleBalanced cW.isBimoduleBalanced he₁' hη he₂' he₃' hρ)
    (IsAssociatorIso.isQuadBracketingIso_comp he₁ he₂)

end HigherFusion.BimodCatC.Composite
