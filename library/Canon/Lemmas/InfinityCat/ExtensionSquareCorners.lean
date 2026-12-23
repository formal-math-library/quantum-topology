import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ExtensionSquareChoices

/-!
# Change of the corners in an extension of a square

A transformation of a square lies over one of another square through maps at the corners and
identifications of the four functors.  Other maps at the corners, equivalent to the given ones,
amount to other identifications.  So a transformation is determined up to automorphisms of the four
functors by the square of left adjoints from which the other one comes, whatever maps at the
corners, adjoints and identifications are chosen.

## Main results

* `CategoryTheory.Bicategory.over_corners`: isomorphic maps at the corners.
* `InfinityCat.exists_twoCell_comp_eq_of_isExtensionOfSquare`: all choices changed at once.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {P X Z Y P₀ X₀ Z₀ Y₀ : B} {q : P ⟶ X} {f : X ⟶ Y} {p : P ⟶ Z}
  {g : Z ⟶ Y} {jP jP' : P ⟶ P₀} {jX jX' : X ⟶ X₀} {jZ jZ' : Z ⟶ Z₀} {jY jY' : Y ⟶ Y₀}
  {q₁ : P₀ ⟶ X₀} {f₁ : X₀ ⟶ Y₀} {p₁ : P₀ ⟶ Z₀} {g₁ : Z₀ ⟶ Y₀}

/-- The identification of a composite for isomorphic maps at the corners. -/
theorem pasted_corners (uP : jP ≅ jP') (uX : jX ≅ jX') (uY : jY ≅ jY') (θq : jP' ≫ q₁ ⟶ q ≫ jX')
    (θf : jX' ≫ f₁ ⟶ f ≫ jY') :
    pasted (uP.hom ▷ q₁ ≫ θq ≫ q ◁ uX.inv) (uX.hom ▷ f₁ ≫ θf ≫ f ◁ uY.inv) =
      uP.hom ▷ (q₁ ≫ f₁) ≫ pasted θq θf ≫ (q ≫ f) ◁ uY.inv := by
  calc
    _ = 𝟙 _ ⊗≫ uP.hom ▷ q₁ ▷ f₁ ⊗≫ θq ▷ f₁ ⊗≫ q ◁ (uX.inv ≫ uX.hom) ▷ f₁ ⊗≫ q ◁ θf ⊗≫
        q ◁ f ◁ uY.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [uX.inv_hom_id]
      bicategory

/-- A 2-cell that lies over another one does so for isomorphic maps at the corners. -/
theorem over_corners (uP : jP ≅ jP') (uX : jX ≅ jX') (uZ : jZ ≅ jZ') (uY : jY ≅ jY')
    {θq : jP' ≫ q₁ ⟶ q ≫ jX'} {θf : jX' ≫ f₁ ⟶ f ≫ jY'} {θp : jP' ≫ p₁ ⟶ p ≫ jZ'}
    {θg : jZ' ≫ g₁ ⟶ g ≫ jY'} {β : q₁ ≫ f₁ ⟶ p₁ ≫ g₁} {α : q ≫ f ⟶ p ≫ g}
    (h : pasted θq θf ≫ α ▷ jY' = jP' ◁ β ≫ pasted θp θg) :
    pasted (uP.hom ▷ q₁ ≫ θq ≫ q ◁ uX.inv) (uX.hom ▷ f₁ ≫ θf ≫ f ◁ uY.inv) ≫ α ▷ jY =
      jP ◁ β ≫ pasted (uP.hom ▷ p₁ ≫ θp ≫ p ◁ uZ.inv) (uZ.hom ▷ g₁ ≫ θg ≫ g ◁ uY.inv) := by
  rw [pasted_corners, pasted_corners]
  calc
    _ = uP.hom ▷ (q₁ ≫ f₁) ≫ pasted θq θf ≫ (q ≫ f) ◁ uY.inv ≫ α ▷ jY := by
      simp only [Category.assoc]
    _ = uP.hom ▷ (q₁ ≫ f₁) ≫ (pasted θq θf ≫ α ▷ jY') ≫ (p ≫ g) ◁ uY.inv := by
      simp only [whisker_exchange, Category.assoc]
    _ = (uP.hom ▷ (q₁ ≫ f₁) ≫ jP' ◁ β) ≫ pasted θp θg ≫ (p ≫ g) ◁ uY.inv := by
      rw [h]
      simp only [Category.assoc]
    _ = _ := by rw [← whisker_exchange, Category.assoc]

/-- **All choices changed at once**: two 2-cells over iterated mates of one square, for different
maps at the corners, adjoints and identifications of the four sides, differ by automorphisms of the
four sides. -/
theorem exists_comp_eq_of_over {lq : X₀ ⟶ P₀} {lf : Y₀ ⟶ X₀} {lp : Z₀ ⟶ P₀} {lg : Y₀ ⟶ Z₀}
    {q₂ : P₀ ⟶ X₀} {f₂ : X₀ ⟶ Y₀} {p₂ : P₀ ⟶ Z₀} {g₂ : Z₀ ⟶ Y₀}
    {aq : lq ⊣ q₁} {af : lf ⊣ f₁} {ap : lp ⊣ p₁} {ag : lg ⊣ g₁} {aq' : lq ⊣ q₂} {af' : lf ⊣ f₂}
    {ap' : lp ⊣ p₂} {ag' : lg ⊣ g₂} {t : lg ≫ lp ⟶ lf ≫ lq} (uP : jP ≅ jP') (uX : jX ≅ jX')
    (uZ : jZ ≅ jZ') (uY : jY ≅ jY') {θq : jP ≫ q₁ ⟶ q ≫ jX} {θf : jX ≫ f₁ ⟶ f ≫ jY}
    {θp : jP ≫ p₁ ⟶ p ≫ jZ} {θg : jZ ≫ g₁ ⟶ g ≫ jY} {θq' : jP' ≫ q₂ ⟶ q ≫ jX'}
    {θf' : jX' ≫ f₂ ⟶ f ≫ jY'} {θp' : jP' ≫ p₂ ⟶ p ≫ jZ'} {θg' : jZ' ≫ g₂ ⟶ g ≫ jY'}
    (hθ : IsIso θq ∧ IsIso θf ∧ IsIso θp ∧ IsIso θg)
    (hθ' : IsIso θq' ∧ IsIso θf' ∧ IsIso θp' ∧ IsIso θg') {α α' : q ≫ f ⟶ p ≫ g}
    (h : pasted θq θf ≫ α ▷ jY = jP ◁ mateEquiv aq ag (mateEquiv af ap t) ≫ pasted θp θg)
    (h' : pasted θq' θf' ≫ α' ▷ jY' =
      jP' ◁ mateEquiv aq' ag' (mateEquiv af' ap' t) ≫ pasted θp' θg')
    (hq : Function.Bijective fun m : q ⟶ q => m ▷ jX)
    (hf : Function.Bijective fun m : f ⟶ f => m ▷ jY)
    (hp : Function.Bijective fun m : p ⟶ p => m ▷ jZ)
    (hg : Function.Bijective fun m : g ⟶ g => m ▷ jY)
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => m ▷ jY) :
    ∃ (uq : q ≅ q) (uf : f ≅ f) (up : p ≅ p) (ug : g ≅ g),
      α ≫ up.hom ▷ g ≫ p ◁ ug.hom = uq.hom ▷ f ≫ q ◁ uf.hom ≫ α' := by
  obtain ⟨_, _, _, _⟩ := hθ
  obtain ⟨_, _, _, _⟩ := hθ'
  obtain ⟨uq, _, eq⟩ := exists_isIso_whiskerRight_eq hq
    (inv θq ≫ jP ◁ conjugateEquiv aq aq' (𝟙 _) ≫ uP.hom ▷ q₂ ≫ θq' ≫ q ◁ uX.inv)
  obtain ⟨uf, _, ef⟩ := exists_isIso_whiskerRight_eq hf
    (inv θf ≫ jX ◁ conjugateEquiv af af' (𝟙 _) ≫ uX.hom ▷ f₂ ≫ θf' ≫ f ◁ uY.inv)
  obtain ⟨up, _, ep⟩ := exists_isIso_whiskerRight_eq hp
    (inv θp ≫ jP ◁ conjugateEquiv ap ap' (𝟙 _) ≫ uP.hom ▷ p₂ ≫ θp' ≫ p ◁ uZ.inv)
  obtain ⟨ug, _, eg⟩ := exists_isIso_whiskerRight_eq hg
    (inv θg ≫ jZ ◁ conjugateEquiv ag ag' (𝟙 _) ≫ uZ.hom ▷ g₂ ≫ θg' ≫ g ◁ uY.inv)
  exact ⟨asIso uq, asIso uf, asIso up, asIso ug, comp_eq_of_over (by simp [eq]) (by simp [ef])
    (by simp [ep]) (by simp [eg]) (iteratedMate_comp af ap ag aq af' ap' ag' aq' t) h
    (over_corners uP uX uZ uY h') hj⟩

/-- Two squares that differ by automorphisms of their sides have mates that are invertible
together. -/
theorem isIso_mateEquiv_iff_of_comp_eq {p' : Z ⟶ P} {f' : Y ⟶ X} (adj₁ : p ⊣ p') (adj₂ : f ⊣ f')
    {α α' : q ≫ f ⟶ p ≫ g} (uq : q ≅ q) (uf : f ≅ f) (up : p ≅ p) (ug : g ≅ g)
    (h : α ≫ up.hom ▷ g ≫ p ◁ ug.hom = uq.hom ▷ f ≫ q ◁ uf.hom ≫ α') :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso (mateEquiv adj₁ adj₂ α') :=
  isIso_mateEquiv_iff_of_twist adj₁ adj₂ uq.hom uf.hom up.hom ug.hom h

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells Bicategory

variable {P X Z Y P₀ X₀ Z₀ Y₀ : SSet.QCat.{u}}
  {jP jP' : P ⟶ P₀} {jX jX' : X ⟶ X₀} {jZ jZ' : Z ⟶ Z₀} {jY jY' : Y ⟶ Y₀} {q : P ⟶ X} {f : X ⟶ Y}
  {p : P ⟶ Z} {g : Z ⟶ Y} {lq : X₀ ⟶ P₀} {lf : Y₀ ⟶ X₀} {lp : Z₀ ⟶ P₀} {lg : Y₀ ⟶ Z₀}
  {q₁ q₂ : P₀ ⟶ X₀} {f₁ f₂ : X₀ ⟶ Y₀} {p₁ p₂ : P₀ ⟶ Z₀} {g₁ g₂ : Z₀ ⟶ Y₀}
  {aq : InfinityCat.Adjunction lq q₁} {af : InfinityCat.Adjunction lf f₁}
  {ap : InfinityCat.Adjunction lp p₁} {ag : InfinityCat.Adjunction lg g₁}
  {aq' : InfinityCat.Adjunction lq q₂} {af' : InfinityCat.Adjunction lf f₂}
  {ap' : InfinityCat.Adjunction lp p₂} {ag' : InfinityCat.Adjunction lg g₂}
  {t : Y₀.obj ⊗ Δ[1] ⟶ P₀.obj} {γ γ' : X₀.obj ⊗ Δ[1] ⟶ Z₀.obj} {β β' : P₀.obj ⊗ Δ[1] ⟶ Y₀.obj}
  {θq θq' : P.obj ⊗ Δ[1] ⟶ X₀.obj} {θf θf' : X.obj ⊗ Δ[1] ⟶ Y₀.obj}
  {θp θp' : P.obj ⊗ Δ[1] ⟶ Z₀.obj} {θg θg' : Z.obj ⊗ Δ[1] ⟶ Y₀.obj} {α α' : P.obj ⊗ Δ[1] ⟶ Y.obj}

/-- **All choices changed at once.**  Let `α` and `α'` be transformations of one square that lie
over the two transformations which come from a square of left adjoints by exchanging adjoints twice,
for two choices of the maps at the corners up to equivalence, of the adjoints and of the
identifications of the four functors.  When composition with the maps at the corners is bijective on
the transformations in question, `α` and `α'` differ by automorphisms of the four functors. -/
theorem exists_twoCell_comp_eq_of_isExtensionOfSquare
    (eP : AreNaturallyEquivalent jP.hom jP'.hom) (eX : AreNaturallyEquivalent jX.hom jX'.hom)
    (eZ : AreNaturallyEquivalent jZ.hom jZ'.hom) (eY : AreNaturallyEquivalent jY.hom jY'.hom)
    (hγ : IsExchangeMap af ap lg lq t γ) (hβ : IsExchangeMap aq ag f₁ p₁ γ β)
    (hγ' : IsExchangeMap af' ap' lg lq t γ') (hβ' : IsExchangeMap aq' ag' f₂ p₂ γ' β')
    (h : IsExtensionOfSquare jP.hom jX.hom jZ.hom jY.hom q.hom f.hom p.hom g.hom q₁.hom f₁.hom
      p₁.hom g₁.hom θq θf θp θg α β)
    (h' : IsExtensionOfSquare jP'.hom jX'.hom jZ'.hom jY'.hom q.hom f.hom p.hom g.hom q₂.hom f₂.hom
      p₂.hom g₂.hom θq' θf' θp' θg' α' β')
    (hq : Function.Bijective fun m : q ⟶ q => Bicategory.whiskerRight m jX)
    (hf : Function.Bijective fun m : f ⟶ f => Bicategory.whiskerRight m jY)
    (hp : Function.Bijective fun m : p ⟶ p => Bicategory.whiskerRight m jZ)
    (hg : Function.Bijective fun m : g ⟶ g => Bicategory.whiskerRight m jY)
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => Bicategory.whiskerRight m jY) :
    ∃ (uq : q ≅ q) (uf : f ≅ f) (up : p ≅ p) (ug : g ≅ g),
      twoCell (f := q ≫ f) (g := p ≫ g) α h.2.2.2.2.1.1 h.2.2.2.2.1.2 ≫
          Bicategory.whiskerRight up.hom g ≫ Bicategory.whiskerLeft p ug.hom =
        Bicategory.whiskerRight uq.hom f ≫ Bicategory.whiskerLeft q uf.hom ≫
          twoCell α' h'.2.2.2.2.1.1 h'.2.2.2.2.1.2 := by
  have := P₀.property
  have := X₀.property
  have := Z₀.property
  have := Y₀.property
  have E := h.pasted_comp h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.2.1.1
    h.2.2.2.1.2.1 h.2.2.2.2.1.1 h.2.2.2.2.1.2 hβ.2.2.1 hβ.2.2.2.1
  have E' := h'.pasted_comp h'.1.1 h'.1.2.1 h'.2.1.1 h'.2.1.2.1 h'.2.2.1.1 h'.2.2.1.2.1 h'.2.2.2.1.1
    h'.2.2.2.1.2.1 h'.2.2.2.2.1.1 h'.2.2.2.2.1.2 hβ'.2.2.1 hβ'.2.2.2.1
  rw [twoCell_eq_iteratedMate hγ hβ] at E
  rw [twoCell_eq_iteratedMate hγ' hβ'] at E'
  exact Bicategory.exists_comp_eq_of_over (nonempty_iso_of_areNaturallyEquivalent eP).some
    (nonempty_iso_of_areNaturallyEquivalent eX).some
    (nonempty_iso_of_areNaturallyEquivalent eZ).some
    (nonempty_iso_of_areNaturallyEquivalent eY).some
    ⟨isIso_twoCell θq (f := jP ≫ q₁) (g := q ≫ jX) h.1.1 h.1.2.1 h.1.2.2,
      isIso_twoCell θf (f := jX ≫ f₁) (g := f ≫ jY) h.2.1.1 h.2.1.2.1 h.2.1.2.2,
      isIso_twoCell θp (f := jP ≫ p₁) (g := p ≫ jZ) h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2,
      isIso_twoCell θg (f := jZ ≫ g₁) (g := g ≫ jY) h.2.2.2.1.1 h.2.2.2.1.2.1 h.2.2.2.1.2.2⟩
    ⟨isIso_twoCell θq' (f := jP' ≫ q₂) (g := q ≫ jX') h'.1.1 h'.1.2.1 h'.1.2.2,
      isIso_twoCell θf' (f := jX' ≫ f₂) (g := f ≫ jY') h'.2.1.1 h'.2.1.2.1 h'.2.1.2.2,
      isIso_twoCell θp' (f := jP' ≫ p₂) (g := p ≫ jZ') h'.2.2.1.1 h'.2.2.1.2.1 h'.2.2.1.2.2,
      isIso_twoCell θg' (f := jZ' ≫ g₂) (g := g ≫ jY') h'.2.2.2.1.1 h'.2.2.2.1.2.1
        h'.2.2.2.1.2.2⟩ E E' hq hf hp hg hj

/-- Transformations of a square that differ by automorphisms of its four functors have exchange maps
that are invertible together. -/
theorem isExchangeEquivalence_iff_of_comp_eq {α₀ : ι₀ ≫ α = (q ≫ f).hom}
    {α₁ : ι₁ ≫ α = (p ≫ g).hom} {α₀' : ι₀ ≫ α' = (q ≫ f).hom} {α₁' : ι₁ ≫ α' = (p ≫ g).hom}
    {uq : q ≅ q} {uf : f ≅ f} {up : p ≅ p} {ug : g ≅ g}
    (h : twoCell α α₀ α₁ ≫ Bicategory.whiskerRight up.hom g ≫ Bicategory.whiskerLeft p ug.hom =
      Bicategory.whiskerRight uq.hom f ≫ Bicategory.whiskerLeft q uf.hom ≫ twoCell α' α₀' α₁')
    {p' : Z ⟶ P} {f' : Y ⟶ X} (adj : InfinityCat.Adjunction p p')
    (adj' : InfinityCat.Adjunction f f') :
    IsExchangeEquivalence adj adj' q g α ↔ IsExchangeEquivalence adj adj' q g α' := by
  rw [isExchangeEquivalence_iff_isIso adj adj' q g α α₀ α₁,
    isExchangeEquivalence_iff_isIso adj adj' q g α' α₀' α₁']
  exact Bicategory.isIso_mateEquiv_iff_of_comp_eq _ _ uq uf up ug h

end InfinityCat
