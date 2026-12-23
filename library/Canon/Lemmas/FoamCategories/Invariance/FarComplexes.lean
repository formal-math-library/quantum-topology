/-
Complexes of blocks of distant colours commute in the target of a 2-functor.
-/
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Invariance.FarTermExchange
import Canon.Lemmas.FoamCategories.Invariance.FarTotal
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal

/-!
# Complexes of blocks of distant colours commute

Two complexes of blocks of distant colours of the completed categorified quantum group of `gl_m`
can be composed in either order: in the target of a 2-functor the composites of their images are
isomorphic (`FoamCat.nonempty_hcompComplex_exchange`).
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory KacMoody Idempotents

noncomputable section

namespace FoamCat

section Target

variable {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C) {a b b' c : B}

section Plain

variable {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {g' g₁' : a ⟶ b'} {f' f₁' : b' ⟶ c}

/-- A 2-morphism fixed by idempotents, conjugated by the composition isomorphisms. -/
theorem map₂_conj_hcomp₂ {p : f ⟶ f} {q : g ⟶ g} {q' : g' ⟶ g'} {p' : f' ⟶ f'}
    (ε : f ≫ g ⟶ g' ≫ f') (h : hcomp₂ p q ≫ ε ≫ hcomp₂ q' p' = ε) :
    (hcomp₂ (F.map₂ p) (F.map₂ q) ≫ (F.mapComp f g).inv) ≫ F.map₂ ε ≫
        (F.mapComp g' f').hom ≫ hcomp₂ (F.map₂ q') (F.map₂ p') =
      (F.mapComp f g).inv ≫ F.map₂ ε ≫ (F.mapComp g' f').hom := by
  conv_rhs => rw [← h, F.map₂_comp, F.map₂_comp, map₂_hcomp₂, map₂_hcomp₂]
  simp

/-- A square with horizontal composites goes to one with horizontal composites. -/
theorem map₂_conj_natural (ε : f ≫ g ⟶ g' ≫ f') (ε₁ : f₁ ≫ g₁ ⟶ g₁' ≫ f₁') (η : f ⟶ f₁)
    (θ : g ⟶ g₁) (θ' : g' ⟶ g₁') (η' : f' ⟶ f₁')
    (h : hcomp₂ η θ ≫ ε₁ = ε ≫ hcomp₂ θ' η') :
    hcomp₂ (F.map₂ η) (F.map₂ θ) ≫
        (F.mapComp f₁ g₁).inv ≫ F.map₂ ε₁ ≫ (F.mapComp g₁' f₁').hom =
      ((F.mapComp f g).inv ≫ F.map₂ ε ≫ (F.mapComp g' f').hom) ≫
        hcomp₂ (F.map₂ θ') (F.map₂ η') := by
  have h' := congrArg (fun x => (F.mapComp f g).inv ≫ F.map₂ x ≫ (F.mapComp g₁' f₁').hom) h
  simp only [F.map₂_comp, map₂_hcomp₂, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] at h'
  simpa only [Category.assoc] using h'

end Plain

end Target

section Gl

variable {k : Type w} [CommRing k] {m : ℕ} {C : Type u} [Bicategory.{w, v} C]
  (Φ : Pseudofunctor (CategorifiedGl k m) C) {x y y' z : Fin m → ℤ}
  {P P' : GlCompletedHom (k := k) x y} {Q Q' : GlCompletedHom (k := k) y z}
  {Q₀ Q₀' : GlCompletedHom (k := k) x y'} {P₀ P₀' : GlCompletedHom (k := k) y' z}

/-- The image of an exchange of two composites. -/
def exchangeImageIso (e : karoubiHComp P Q ≅ karoubiHComp Q₀ P₀) :
    ((completedFunctor Φ x y).obj P ≫ (completedFunctor Φ y z).obj Q :
        completedObj Φ x ⟶ completedObj Φ z) ≅
      (completedFunctor Φ x y').obj Q₀ ≫ (completedFunctor Φ y' z).obj P₀ :=
  (completedFunctorCompIso Φ P Q).symm ≪≫ (completedFunctor Φ x z).mapIso e ≪≫
    completedFunctorCompIso Φ Q₀ P₀

/-- The 2-morphism of the image of an exchange. -/
theorem exchangeImageIso_hom_f (e : karoubiHComp P Q ≅ karoubiHComp Q₀ P₀) :
    (exchangeImageIso Φ e).hom.f = (Φ.mapComp P.X Q.X).inv ≫
      Φ.map₂ (e.hom.f : P.X ≫ Q.X ⟶ Q₀.X ≫ P₀.X) ≫ (Φ.mapComp Q₀.X P₀.X).hom :=
  map₂_conj_hcomp₂ Φ _ e.hom.comm

/-- The image of an exchange commutes with the images of 2-morphisms that it commutes with. -/
theorem exchangeImageIso_natural (e : karoubiHComp P Q ≅ karoubiHComp Q₀ P₀)
    (e' : karoubiHComp P' Q' ≅ karoubiHComp Q₀' P₀') (η : P.X ⟶ P'.X) (θ : Q.X ⟶ Q'.X)
    (θ' : Q₀.X ⟶ Q₀'.X) (η' : P₀.X ⟶ P₀'.X)
    (h : hcomp₂ η θ ≫ (e'.hom.f : P'.X ≫ Q'.X ⟶ Q₀'.X ≫ P₀'.X) =
      (e.hom.f : P.X ≫ Q.X ⟶ Q₀.X ≫ P₀.X) ≫ hcomp₂ θ' η') :
    hcomp₂ (Φ.map₂ η) (Φ.map₂ θ) ≫ (exchangeImageIso Φ e').hom.f =
      (exchangeImageIso Φ e).hom.f ≫ hcomp₂ (Φ.map₂ θ') (Φ.map₂ η') :=
  ((congrArg (fun u => hcomp₂ (Φ.map₂ η) (Φ.map₂ θ) ≫ u) (exchangeImageIso_hom_f Φ e')).trans
    (map₂_conj_natural Φ _ _ η θ θ' η' h)).trans
      (congrArg (fun u => u ≫ hcomp₂ (Φ.map₂ θ') (Φ.map₂ η')) (exchangeImageIso_hom_f Φ e).symm)

end Gl

section Blocks

variable (k : Type w) [CommRing k] {m : ℕ}

/-- A pattern of blocks of the colour `i` for `gl_m`. -/
abbrev GlBlockShape (i : Fin (m - 1)) :=
  BlockShape k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i

variable {k}

/-- A complex from `x` to `y` of the completed categorified `gl_m` with the pattern `S`. -/
abbrev GlBlockModel {i : Fin (m - 1)} (S : GlBlockShape k i) (x y : Fin m → ℤ)
    (K : CochainComplex (GlCompletedHom (k := k) x y) ℤ) :=
  BlockModel (C := QuantumGroup.glCartan m)
    (hα := fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (hQ0 := glQ_self k) (hQ := glQ_isWeightedHomogeneous k) S x y K

variable {i j : Fin (m - 1)} {S : GlBlockShape k i} {T : GlBlockShape k j} {x y y' z : Fin m → ℤ}
  {K : CochainComplex (GlCompletedHom (k := k) x y) ℤ}
  {L : CochainComplex (GlCompletedHom (k := k) y z) ℤ}
  {L' : CochainComplex (GlCompletedHom (k := k) x y') ℤ}
  {K' : CochainComplex (GlCompletedHom (k := k) y' z) ℤ}
  (M : GlBlockModel S x y K) (N : GlBlockModel T y z L) (N' : GlBlockModel T x y' L')
  (M' : GlBlockModel S y' z K') (hd : IsDistant (glQ k m) (QuantumGroup.glCartan m) i j)

/-- The exchange of the terms of two complexes of blocks in two degrees. -/
def glExchangeIso (p q : ℤ) : karoubiHComp (K.X p) (L.X q) ≅ karoubiHComp (L'.X q) (K'.X p) where
  hom := ⟨(blockExchangeIso M N N' M' hd p q).hom.f, by
    change hcomp₂ (K.X p).p (L.X q).p ≫ _ ≫ hcomp₂ (L'.X q).p (K'.X p).p = _
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact (blockExchangeIso M N N' M' hd p q).hom.comm⟩
  inv := ⟨(blockExchangeIso M N N' M' hd p q).inv.f, by
    change hcomp₂ (L'.X q).p (K'.X p).p ≫ _ ≫ hcomp₂ (K.X p).p (L.X q).p = _
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact (blockExchangeIso M N N' M' hd p q).inv.comm⟩
  hom_inv_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f (blockExchangeIso M N N' M' hd p q).hom_inv_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)
  inv_hom_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f (blockExchangeIso M N N' M' hd p q).inv_hom_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive C]
  (Φ : Pseudofunctor (CategorifiedGl k m) C)
  (hΦ : ∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).Additive)

/-- The image of a bounded complex. -/
abbrev imageComplex {a b : Fin m → ℤ} (J : CochainComplex (GlCompletedHom (k := k) a b) ℤ)
    (hJ : {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ a b).obj (J.X p))}.Finite) :
    BoundedHomComplex (completedObj Φ a) (completedObj Φ b) :=
  haveI := completedFunctor_additive Φ hΦ a b
  ⟨((completedFunctor Φ a b).mapHomologicalComplex (ComplexShape.up ℤ)).obj J, hJ⟩

include M N N' M' hd in
/-- **Complexes of blocks of distant colours commute** in the target of a 2-functor. -/
theorem nonempty_hcompComplex_exchange (hK hL hL' hK') :
    Nonempty ((hcompComplex (imageComplex Φ hΦ K hK) (imageComplex Φ hΦ L hL)).1 ≅
      (hcompComplex (imageComplex Φ hΦ L' hL') (imageComplex Φ hΦ K' hK')).1) := by
  let _ := KacMoody.U.grading k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b)
    (glQ_self k) (glQ_isWeightedHomogeneous k)
  refine ⟨hcompComplexExchangeIso _ _ _ _
    (fun p q => exchangeImageIso Φ (glExchangeIso M N N' M' hd p q)) (fun p p' q hp => ?_)
    fun p q q' hq => ?_⟩
  · refine Karoubi.hom_ext _ _ (exchangeImageIso_natural Φ (glExchangeIso M N N' M' hd p q)
      (glExchangeIso M N N' M' hd p' q) (K.d p p').f (L.X q).p (L'.X q).p (K'.d p p').f ?_)
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact congrArg Karoubi.Hom.f (blockExchangeIso_natural_left M N N' M' hd hp q)
  · refine Karoubi.hom_ext _ _ (exchangeImageIso_natural Φ (glExchangeIso M N N' M' hd p q)
      (glExchangeIso M N N' M' hd p q') (K.X p).p (L.d q q').f (L'.d q q').f (K'.X p).p ?_)
    rw [hcomp₂_eq_matCompMap, hcomp₂_eq_matCompMap]
    exact congrArg Karoubi.Hom.f (blockExchangeIso_natural_right M N N' M' hd p hq)

end Blocks

end FoamCat

end
