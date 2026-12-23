/-
Steps of split towers along natural maps that induce maps of derived functors.
-/
import Canon.Lemmas.FloerLinks.Homology.NatTransStep
import Canon.Lemmas.FloerLinks.Homology.ShiftEdge
import Canon.Lemmas.FloerLinks.Homology.SplitTowerShift

/-!
# Steps along maps of derived functors

Two functors of complexes that induce triangulated functors, and a natural map of the former that
induces one of the latter, give a step of split towers.  If the components of a tower are shifts of
maps between objects, those of its step are shifts of their images under either derived functor
and, from a piece to its copy one higher, of the map of the derived functors at its object.

## Main definitions

* `FloerLinks.DerivedStep`, `FloerLinks.DerivedStep.step`

## Main results

* `FloerLinks.DerivedStep.component_first`, `FloerLinks.DerivedStep.component_second`,
  `FloerLinks.DerivedStep.component_cross`
-/

universe w w' v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace FloerLinks

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (C' : Type u')
  [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']

/-- A natural map of exact functors of complexes that induces a map of derived functors. -/
structure DerivedStep where
  /-- The first functor of complexes. -/
  G₀ : CochainComplex C ℤ ⥤ CochainComplex C' ℤ
  /-- The second functor of complexes. -/
  L : CochainComplex C ℤ ⥤ CochainComplex C' ℤ
  additive₀ : G₀.Additive
  additiveL : L.Additive
  exact₀ : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G₀).ShortExact
  exactL : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map L).ShortExact
  /-- The natural map. -/
  η : G₀ ⟶ L
  /-- The first derived functor. -/
  F₀ : DerivedCategory C ⥤ DerivedCategory C'
  /-- The second derived functor. -/
  F₁ : DerivedCategory C ⥤ DerivedCategory C'
  /-- The first commutes with shifts. -/
  commShift₀ : F₀.CommShift ℤ
  /-- The second commutes with shifts. -/
  commShift₁ : F₁.CommShift ℤ
  additiveF₀ : F₀.Additive
  additiveF₁ : F₁.Additive
  /-- The first functor of complexes induces the first derived one. -/
  γ₀ : Q ⋙ F₀ ≅ G₀ ⋙ Q
  /-- The second functor of complexes induces the second derived one. -/
  γ₁ : Q ⋙ F₁ ≅ L ⋙ Q
  /-- Images of components under the first functor. -/
  maps₀ : ∀ {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)
    (x y : ι), (γ₀.app (T.piece x)).hom ≫ T.mappedComponent G₀ exact₀ x y =
      F₀.map (T.component x y) ≫ (F₀.commShiftIso (1 : ℤ)).hom.app _ ≫
        (γ₀.app (T.piece y)).hom⟦(1 : ℤ)⟧'
  /-- Images of components under the second functor. -/
  mapsL : ∀ {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)
    (x y : ι), (γ₁.app (T.piece x)).hom ≫ T.mappedComponent L exactL x y =
      F₁.map (T.component x y) ≫ (F₁.commShiftIso (1 : ℤ)).hom.app _ ≫
        (γ₁.app (T.piece y)).hom⟦(1 : ℤ)⟧'
  /-- The map of derived functors. -/
  θ : F₀ ⟶ F₁
  commShiftθ : @NatTrans.CommShift _ _ _ _ _ _ θ ℤ _ _ _ commShift₀ commShift₁
  compat : ∀ K, (γ₀.app K).hom ≫ Q.map (η.app K) = θ.app (Q.obj K) ≫ (γ₁.app K).hom

namespace DerivedStep

variable {C C'} (S : DerivedStep C C')

/-- The first functor of complexes is additive. -/
instance : S.G₀.Additive := S.additive₀

/-- The second functor of complexes is additive. -/
instance : S.L.Additive := S.additiveL

/-- The first derived functor is additive. -/
instance : S.F₀.Additive := S.additiveF₀

/-- The second derived functor is additive. -/
instance : S.F₁.Additive := S.additiveF₁

/-- The first derived functor commutes with shifts. -/
instance : S.F₀.CommShift ℤ := S.commShift₀

/-- The second derived functor commutes with shifts. -/
instance : S.F₁.CommShift ℤ := S.commShift₁

/-- The map of derived functors commutes with shifts. -/
instance : NatTrans.CommShift S.θ ℤ := S.commShiftθ

/-- The step of functors. -/
def step : FunctorStep C C' := FunctorStep.ofNatTrans S.η S.exact₀ S.exactL

variable {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)
  {x y : ι} {Z Z' : DerivedCategory C} {V V' : DerivedCategory C'} {a a' b b' : ℤ}
  (π : Q.obj (T.piece x) ≅ Z⟦a⟧) (π' : Q.obj (T.piece y) ≅ Z'⟦a'⟧)

/-- A piece of the step over the first functor. -/
def firstPiece (ψ : S.F₀.obj Z ≅ V) : Q.obj ((T.step S.step).piece (.inl x)) ≅ V⟦a⟧ :=
  mappedPiece S.F₀ (S.γ₀.app (T.piece x)) π ψ

/-- A piece of the step over the second functor. -/
def secondPiece (ψ : S.F₁.obj Z ≅ V) (hb : a + -1 = b) :
    Q.obj ((T.step S.step).piece (.inr x)) ≅ V⟦b⟧ :=
  shiftedPiece (-1 : ℤ) ((Q.commShiftIso (-1 : ℤ)).app (S.L.obj (T.piece x)))
    (mappedPiece S.F₁ (S.γ₁.app (T.piece x)) π ψ) hb

/-- The components over the second functor, before the pieces are read. -/
theorem component_inr_inr (x y : ι) :
    (T.step S.step).component (.inr x) (.inr y) =
      ((-1 : ℤ).negOnePow : ℤ) • ((Q.commShiftIso (-1 : ℤ)).hom.app (S.L.obj (T.piece x)) ≫
        (T.mappedComponent S.L S.exactL x y)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorComm _ (1 : ℤ) (-1)).hom.app _ ≫
          ((Q.commShiftIso (-1 : ℤ)).inv.app (S.L.obj (T.piece y)))⟦(1 : ℤ)⟧' ) :=
  (T.component_step_inr_inr S.step x y).trans
    ((T.map S.L S.exactL).map_shift_component (-1)
      (fun _ hS => FunctorStep.shortExact_shift (-1) hS) x y)

/-- No component over the first functor without an old one. -/
theorem component_first_eq_zero (h : T.component x y = 0) :
    (T.step S.step).component (.inl x) (.inl y) = 0 :=
  (T.component_step_inl_inl S.step x y).trans ((cancel_epi (S.γ₀.app (T.piece x)).hom).1
    ((S.maps₀ T x y).trans (((congrArg (fun t => S.F₀.map t ≫ _) h).trans
      ((congrArg (· ≫ _) (S.F₀.map_zero _ _)).trans zero_comp)).trans comp_zero.symm)))

/-- No component over the second functor without an old one. -/
theorem component_second_eq_zero (h : T.component x y = 0) :
    (T.step S.step).component (.inr x) (.inr y) = 0 := by
  have hz : T.mappedComponent S.L S.exactL x y = 0 :=
    (cancel_epi (S.γ₁.app (T.piece x)).hom).1 ((S.mapsL T x y).trans
      (((congrArg (fun t => S.F₁.map t ≫ _) h).trans
        ((congrArg (· ≫ _) (S.F₁.map_zero _ _)).trans zero_comp)).trans comp_zero.symm))
  refine (S.component_inr_inr T x y).trans ?_
  simp only [hz, Functor.map_zero, zero_comp, comp_zero, smul_zero]
  rfl

variable {g : Z ⟶ Z'} {g' : V ⟶ V'} {h : a' + 1 = a} {r : ℤ}

/-- **The components over the first functor are shifts of images.** -/
theorem component_first (ψ : S.F₀.obj Z ≅ V) (ψ' : S.F₀.obj Z' ≅ V')
    (hg : ψ.inv ≫ S.F₀.map g ≫ ψ'.hom = g')
    (hc : T.component x y = r • (π.hom ≫ shiftEdge g a a' h ≫ π'.inv⟦(1 : ℤ)⟧' )) :
    (T.step S.step).component (.inl x) (.inl y) =
      r • ((S.firstPiece T π ψ).hom ≫ shiftEdge g' a a' h ≫
        (S.firstPiece T π' ψ').inv⟦(1 : ℤ)⟧' ) := by
  subst hg
  exact (T.component_step_inl_inl S.step x y).trans
    (mapped_eq_shiftEdge S.F₀ ψ ψ' _ _ hc (S.maps₀ T x y))

/-- **The components over the second functor are shifts of images, up to sign.** -/
theorem component_second (ψ : S.F₁.obj Z ≅ V) (ψ' : S.F₁.obj Z' ≅ V') (hb : a + -1 = b)
    (hb' : a' + -1 = b') (hg : ψ.inv ≫ S.F₁.map g ≫ ψ'.hom = g')
    (hc : T.component x y = r • (π.hom ≫ shiftEdge g a a' h ≫ π'.inv⟦(1 : ℤ)⟧' )) :
    (T.step S.step).component (.inr x) (.inr y) =
      (((-1 : ℤ).negOnePow : ℤ) * r) • ((S.secondPiece T π ψ hb).hom ≫
        shiftEdge g' b b' (by omega) ≫ (S.secondPiece T π' ψ' hb').inv⟦(1 : ℤ)⟧' ) := by
  subst hg
  exact shifted_eq_shiftEdge (-1 : ℤ) _ _ hb hb'
    (mapped_eq_shiftEdge S.F₁ ψ ψ' _ _ hc (S.mapsL T x y)) (S.component_inr_inr T x y)

/-- **From a piece to its copy one higher the component is the map of the derived functors.** -/
theorem component_cross (ψ : S.F₀.obj Z ≅ V) (ψ' : S.F₁.obj Z ≅ V') (hb : a + -1 = b)
    (hg : ψ.inv ≫ S.θ.app Z ≫ ψ'.hom = g') :
    (T.step S.step).component (.inl x) (.inr x) =
      (S.firstPiece T π ψ).hom ≫
        shiftEdge g' a b ((congrArg (· + 1) hb.symm).trans (neg_add_cancel_right a 1)) ≫
        (S.secondPiece T π ψ' hb).inv⟦(1 : ℤ)⟧' := by
  subst hg
  exact (T.component_step_inl_inr S.step x).trans
    (crossed_eq_shiftEdge S.θ π (S.γ₀.app (T.piece x)) (S.γ₁.app (T.piece x)) ψ ψ'
      (S.compat (T.piece x)) ((Q.commShiftIso (-1 : ℤ)).app (S.L.obj (T.piece x))) hb
      (FunctorStep.triangleOfSESδ_ofNatTrans S.η S.exact₀ S.exactL (T.piece x)))

open Pretriangulated in
/-- The middle of the step, shifted by one, is a cone of the image of the natural map. -/
theorem exists_distTriang (K : CochainComplex C ℤ) :
    ∃ (j : Q.obj (S.L.obj K) ⟶ (Q.obj (S.step.GX.obj K))⟦(1 : ℤ)⟧)
      (p : (Q.obj (S.step.GX.obj K))⟦(1 : ℤ)⟧ ⟶ (Q.obj (S.G₀.obj K))⟦(1 : ℤ)⟧),
      Triangle.mk (Q.map (S.η.app K)) j p ∈ distTriang _ :=
  FunctorStep.exists_distTriang_ofNatTrans S.η S.exact₀ S.exactL K

end DerivedStep

end FloerLinks

end
