import Canon.Lemmas.GeometricCanonicalBasis.Mates
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardAssoc

/-!
# Base change maps

A commutative square of schemes has a base change map `g^* f_* K ⟶ f'_* g'^* K`. We relate the base
change map of a square that is composed of two squares to the base change maps of these squares.

## Main definitions

* `AdicComplex.baseChange`: the base change map.

## Main results

* `AdicComplex.baseChange_comp`: the base change map of two squares next to each other.
* `AdicComplex.baseChange_trans`: the base change map of two squares on top of each other.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- Two squares with an inverted side each, composed along a third one. -/
theorem comp_inv_comp_comp_inv_comp {C : Type*} [Category* C] {M N M₁ N₁ M₂ N₂ M' N' : C}
    {a : M ⟶ N} {b : M₁ ≅ N} {c : M₁ ⟶ N₁} {d : M₂ ≅ N₁} {e : M₂ ⟶ N₂} {x : M ⟶ M'} {y : M' ⟶ N'}
    {z : N₂ ≅ N'} {p : N ⟶ N'} {q : N₁ ⟶ N'} (h₁ : a ≫ p = x ≫ y) (h₂ : b.hom ≫ p = c ≫ q)
    (h₃ : e ≫ z.hom = d.hom ≫ q) :
    (a ≫ b.inv) ≫ (c ≫ d.inv) ≫ e = x ≫ y ≫ z.inv := by
  rw [← cancel_mono z.hom]
  simp only [Category.assoc, h₃, Iso.inv_hom_id_assoc, ← h₂, Iso.inv_hom_id, Category.comp_id, h₁]

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z W X' Y' Z' X'' Y'' : Scheme.{u}}

section Comp

/-- The direct image along a composition `k` of `g` and `f` is the composition of the direct
images. -/
noncomputable def pushforwardComp' {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    pushforward ℓ g ⋙ pushforward ℓ f ≅ pushforward ℓ k :=
  pushforwardComp ℓ g f ≪≫ eqToIso (congrArg _ w)

/-- The associativity law for the derived direct images. -/
theorem pushforwardComp'_assoc {h : W ⟶ Z} {g : Z ⟶ Y} {f : Y ⟶ X} {hg : W ⟶ Y} {gf : Z ⟶ X}
    {k : W ⟶ X} (w₁ : h ≫ g = hg) (w₂ : g ≫ f = gf) (w₃ : hg ≫ f = k) (w₄ : h ≫ gf = k)
    (K : AdicComplex ℓ W) :
    (pushforward ℓ f).map ((pushforwardComp' w₁).hom.app K) ≫ (pushforwardComp' w₃).hom.app K =
      (pushforwardComp' w₂).hom.app ((pushforward ℓ h).obj K) ≫
        (pushforwardComp' w₄).hom.app K := by
  subst w₁ w₂ w₃
  have h₁ {Z Y X : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (K : AdicComplex ℓ Z) :
      (pushforwardComp' (rfl : g ≫ f = g ≫ f)).hom.app K = (pushforwardComp ℓ g f).hom.app K :=
    Category.comp_id _
  have h₂ : (pushforwardComp' w₄).hom.app K = (pushforwardComp ℓ h (g ≫ f)).hom.app K :=
    Category.comp_id _
  rw [h₁, h₁, h₁, h₂]
  exact pushforwardComp_assoc ℓ h g f K

end Comp

/-- The direct images along the two sides of a commutative square. -/
noncomputable def pushforwardSquareIso {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    pushforward ℓ g' ⋙ pushforward ℓ f ≅ pushforward ℓ f' ⋙ pushforward ℓ g :=
  pushforwardComp' w ≪≫ (pushforwardComp' rfl).symm

/-- The base change map `g^* f_* K ⟶ f'_* g'^* K` of a commutative square. -/
noncomputable def baseChange {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    pushforward ℓ f ⋙ pullback ℓ g ⟶ pullback ℓ g' ⋙ pushforward ℓ f' :=
  mate (pullbackPushforwardAdjunction ℓ g') (pullbackPushforwardAdjunction ℓ g)
    (pushforwardSquareIso w).hom

/-- The base change map is the mate of the isomorphism between the two direct images. -/
theorem baseChange_eq {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    baseChange w = mate (pullbackPushforwardAdjunction ℓ g') (pullbackPushforwardAdjunction ℓ g)
      (pushforwardSquareIso w).hom :=
  rfl

section Comp

variable {f₁ : Z ⟶ Y} {f₂ : Y ⟶ X} {f : Z ⟶ X} {f₁' : Z' ⟶ Y'} {f₂' : Y' ⟶ X'} {f' : Z' ⟶ X'}
  {g'' : Z' ⟶ Z} {g' : Y' ⟶ Y} {g : X' ⟶ X} (h : f₁ ≫ f₂ = f) (h' : f₁' ≫ f₂' = f')
  (w₁ : g'' ≫ f₁ = f₁' ≫ g') (w₂ : g' ≫ f₂ = f₂' ≫ g) (w : g'' ≫ f = f' ≫ g)

/-- The isomorphism between the direct images for two squares next to each other. -/
theorem pushforwardSquareIso_comp (K : AdicComplex ℓ Z') :
    (pushforward ℓ f₂).map ((pushforwardSquareIso w₁).hom.app K) ≫
        (pushforwardSquareIso w₂).hom.app ((pushforward ℓ f₁').obj K) ≫
          (pushforward ℓ g).map ((pushforwardComp' h').hom.app K) =
      (pushforwardComp' h).hom.app ((pushforward ℓ g'').obj K) ≫
        (pushforwardSquareIso w).hom.app K := by
  have w₃ : (f₁' ≫ g') ≫ f₂ = f' ≫ g := by rw [← w₁, ← w, Category.assoc, h]
  have w₄ : f₁' ≫ f₂' ≫ g = f' ≫ g := by rw [← h', Category.assoc]
  have h₁ := pushforwardComp'_assoc w₁ h w₃ w K
  have h₂ := pushforwardComp'_assoc rfl w₂ w₃ w₄ K
  have h₃ := pushforwardComp'_assoc h' (rfl : f₂' ≫ g = _) rfl w₄ K
  rw [pushforwardSquareIso, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp]
  exact comp_inv_comp_comp_inv_comp
    (b := (pushforward ℓ f₂).mapIso ((pushforwardComp' (rfl : f₁' ≫ g' = _)).app K))
    (d := (pushforwardComp' (rfl : f₂' ≫ g = _)).app ((pushforward ℓ f₁').obj K))
    (z := (pushforwardComp' (rfl : f' ≫ g = _)).app K) h₁ h₂ h₃

/-- The base change map of two squares next to each other. -/
theorem baseChange_comp (K : AdicComplex ℓ Z) :
    (pullback ℓ g).map ((pushforwardComp' h).hom.app K) ≫ (baseChange w).app K =
      (baseChange w₂).app ((pushforward ℓ f₁).obj K) ≫
        (pushforward ℓ f₂').map ((baseChange w₁).app K) ≫
          (pushforwardComp' h').hom.app ((pullback ℓ g'').obj K) := by
  rw [baseChange_eq, baseChange_eq, baseChange_eq]
  exact mate_comp _ _ _ (pushforwardSquareIso_comp h h' w₁ w₂ w) K

include h h' in
/-- The base change map of two squares next to each other is invertible if and only if the one of
the second square is, provided that the one of the first square is. -/
theorem isIso_baseChange_comp_iff (K : AdicComplex ℓ Z) [IsIso ((baseChange w₁).app K)] :
    IsIso ((baseChange w).app K) ↔ IsIso ((baseChange w₂).app ((pushforward ℓ f₁).obj K)) := by
  have := baseChange_comp h h' w₁ w₂ w K
  rw [← isIso_comp_left_iff ((pullback ℓ g).map ((pushforwardComp' h).hom.app K)), this,
    isIso_comp_right_iff]

end Comp

section Trans

variable {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''} {g₁' : Y' ⟶ Y} {g₁ : X' ⟶ X}
  {g₂' : Y'' ⟶ Y'} {g₂ : X'' ⟶ X'} {g' : Y'' ⟶ Y} {g : X'' ⟶ X} (h' : g₂' ≫ g₁' = g')
  (h : g₂ ≫ g₁ = g) (w₁ : g₁' ≫ f = f' ≫ g₁) (w₂ : g₂' ≫ f' = f'' ≫ g₂) (w : g' ≫ f = f'' ≫ g)

/-- The isomorphism between the direct images for two squares on top of each other. -/
theorem pushforwardSquareIso_trans (K : AdicComplex ℓ Y'') :
    (pushforwardSquareIso w₁).hom.app ((pushforward ℓ g₂').obj K) ≫
        (pushforward ℓ g₁).map ((pushforwardSquareIso w₂).hom.app K) ≫
          (pushforwardComp' h).hom.app ((pushforward ℓ f'').obj K) =
      (pushforward ℓ f).map ((pushforwardComp' h').hom.app K) ≫
        (pushforwardSquareIso w).hom.app K := by
  have w₃ : (f'' ≫ g₂) ≫ g₁ = f'' ≫ g := by rw [← h, Category.assoc]
  have w₄ : g₂' ≫ f' ≫ g₁ = f'' ≫ g := by rw [← w, ← h', Category.assoc, w₁]
  have h₁ := pushforwardComp'_assoc h' w₁ w w₄ K
  have h₂ := pushforwardComp'_assoc w₂ (rfl : f' ≫ g₁ = _) w₃ w₄ K
  have h₃ := pushforwardComp'_assoc (rfl : f'' ≫ g₂ = _) h w₃ rfl K
  rw [pushforwardSquareIso, pushforwardSquareIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, Functor.map_comp]
  exact comp_inv_comp_comp_inv_comp
    (b := (pushforwardComp' (rfl : f' ≫ g₁ = _)).app ((pushforward ℓ g₂').obj K))
    (d := (pushforward ℓ g₁).mapIso ((pushforwardComp' (rfl : f'' ≫ g₂ = _)).app K))
    (z := (pushforwardComp' (rfl : f'' ≫ g = _)).app K) h₁.symm h₂.symm h₃.symm

/-- The inverse image along a composition `k` of `g` and `f` is the composition of the inverse
images. -/
noncomputable def pullbackComp' {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    pullback ℓ k ≅ pullback ℓ f ⋙ pullback ℓ g :=
  (conjugateIsoEquiv ((pullbackPushforwardAdjunction ℓ f).comp (pullbackPushforwardAdjunction ℓ g))
    (pullbackPushforwardAdjunction ℓ k)).symm (pushforwardComp' w)

/-- The isomorphism of the inverse images is conjugate to the one of the direct images. -/
theorem pullbackComp'_hom {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    (pullbackComp' (ℓ := ℓ) w).hom = (conjugateEquiv ((pullbackPushforwardAdjunction ℓ f).comp
      (pullbackPushforwardAdjunction ℓ g)) (pullbackPushforwardAdjunction ℓ k)).symm
        (pushforwardComp' w).hom :=
  rfl

/-- The base change map of two squares on top of each other. -/
theorem baseChange_trans (K : AdicComplex ℓ Y) :
    (baseChange w).app K ≫ (pushforward ℓ f'').map ((pullbackComp' h').hom.app K) =
      (pullbackComp' h).hom.app ((pushforward ℓ f).obj K) ≫
        (pullback ℓ g₂).map ((baseChange w₁).app K) ≫
          (baseChange w₂).app ((pullback ℓ g₁').obj K) := by
  rw [baseChange_eq, baseChange_eq, baseChange_eq, pullbackComp'_hom, pullbackComp'_hom]
  exact mate_trans _ _ _ _ _ _ (pushforwardSquareIso_trans h' h w₁ w₂ w) K

include h h' in
/-- The base change map of two squares on top of each other is invertible if and only if the inverse
image of the one of the first square is, provided that the one of the second square is. -/
theorem isIso_baseChange_trans_iff (K : AdicComplex ℓ Y)
    [IsIso ((baseChange w₂).app ((pullback ℓ g₁').obj K))] :
    IsIso ((baseChange w).app K) ↔ IsIso ((pullback ℓ g₂).map ((baseChange w₁).app K)) := by
  have := baseChange_trans h' h w₁ w₂ w K
  rw [← isIso_comp_right_iff _ ((pushforward ℓ f'').map ((pullbackComp' h').hom.app K)), this,
    isIso_comp_left_iff, isIso_comp_right_iff]

end Trans

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
