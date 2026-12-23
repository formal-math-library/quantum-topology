import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.EmbeddingComposition

/-!
# Inverse images on affine schemes

A smooth map from an affine scheme to a quotient stack gives an inverse image of Weil sheaves. It is
compatible with smooth maps of quotient stacks, and it is the direct image from the chart that is
given by the zero ideal.

## Main definitions

* `FurtherNotions.WebsterWilliamson.ofPointMapIso`: the inverse image of an inverse image.
* `FurtherNotions.WebsterWilliamson.ofPointChartIso`: the inverse image as a direct image from a chart.
-/

open CategoryTheory Functor RefinedNotions WebsterWilliamson Weil QuotientStack LisseEtale

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Isomorphic functors that are compatible with endofunctors give isomorphic functors of projective
systems. -/
def mapSystemIso {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D} {G H : C ⥤ D}
    {α : G ⋙ Q ≅ P ⋙ G} {β : H ⋙ Q ≅ P ⋙ H} (γ : G ≅ H)
    (h : ∀ X, Q.map (γ.hom.app X) ≫ β.hom.app X = α.hom.app X ≫ γ.hom.app (P.obj X)) :
    mapSystem G α ≅ mapSystem H β :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (isoWhiskerLeft V.obj.a γ) (NatTrans.ext (funext fun n ↦ by
      have h₁ := h (V.obj.a.obj n)
      have h₂ := γ.hom.naturality (V.obj.str.app n)
      dsimp [mapSystem] at h₁ h₂ ⊢
      rw [reassoc_of% h₁, Category.assoc, h₂]))))
    fun f ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
      γ.hom.naturality (f.hom.f.app n))))

variable {k : Type} [Field k] (F : Type) [Field F] [Algebra k F] {A : Type} [CommRing A]
  [Algebra k A]

section

variable [Algebra.IsSeparable k F] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  {x : S.Points A} (hx : IsSmooth x)

/-- A scheme over an affine scheme, as a scheme over the source and the target of a smooth map. -/
def ofPointMap (q : LisseEtale (affineStack k A) F) :
    (lisseMap F hφ).obj ((lisseMap F (isSmooth_ofPoint hx)).obj q) ⟶
      (lisseMap F (isSmooth_ofPoint (hφ hx))).obj q :=
  .mk (AlgHom.id k q.ring) (AlgHom.id_comp _) 1
    ((one_smul ..).trans ((φ.onPoints_mapPoint ..).trans (mapPoint_id _).symm))

instance (q : LisseEtale (affineStack k A) F) : IsIso (ofPointMap F hφ hx q) :=
  isIso_of_bijective _ Function.bijective_id

/-- The schemes over an affine scheme, as schemes over the source and the target of a smooth map. -/
def lisseOfPointIso : lisseMap F (isSmooth_ofPoint hx) ⋙ lisseMap F hφ ≅
    lisseMap F (isSmooth_ofPoint (hφ hx)) :=
  NatIso.ofComponents (fun q ↦ asIso (ofPointMap F hφ hx q)) fun {p _} _ ↦
    Hom.ext rfl (congrArg₂ (fun a b : T.Group p.ring ↦ a * b)
      ((map_one (mapGroup _)).trans (map_one (mapGroup _)).symm) (map_one (φ.onGroup _)))

variable (hx' : IsSmooth (mapPoint (Ideal.Quotient.mkₐ k (⊥ : Ideal A)) x))

/-- A scheme over an affine scheme, as the part over the closed subscheme of the zero ideal. -/
def chartFibreBot (q : LisseEtale (affineStack k A) F) :
    (chartFibre F hx').obj q ⟶ (lisseMap F (isSmooth_ofPoint hx)).obj q :=
  .mk (Ideal.Quotient.mkₐ k (q.ideal ⊥)) rfl 1 ((one_smul ..).trans
    ((mapPoint_comp (q.overQuotient ⊥) (Ideal.Quotient.mkₐ k ⊥) x).symm.trans
      (mapPoint_comp (Ideal.Quotient.mkₐ k (q.ideal ⊥)) q.ofAffine x)))

instance (q : LisseEtale (affineStack k A) F) : IsIso (chartFibreBot F hx hx' q) :=
  have h : Function.Bijective (Ideal.Quotient.mk (q.ideal ⊥)) :=
    (Ideal.Quotient.mk_bijective_iff_eq_bot _).2 Ideal.map_bot
  isIso_of_bijective _ h

/-- The schemes over an affine scheme are the parts over the closed subscheme of the zero ideal. -/
def chartFibreBotIso : chartFibre F hx' ≅ lisseMap F (isSmooth_ofPoint hx) :=
  NatIso.ofComponents (fun q ↦ asIso (chartFibreBot F hx hx' q)) fun {p _} _ ↦
    Hom.ext rfl (congrArg₂ (fun a b : S.Group (p.ring ⧸ p.ideal ⊥) ↦ a * b)
      ((map_one (mapGroup _)).trans (map_one (mapGroup _)).symm) rfl)

end

variable [Fintype k] [Algebra.IsAlgebraic k F] {S T : QuotientStack k} {φ : Map S T}
  (hφ : φ.IsSmooth) {x : S.Points A} (hx : IsSmooth x) (R : Type) [CommRing R]

/-- The inverse images on an affine scheme of the inverse image of a Weil sheaf. -/
def ofPointMapIso : Weil.inverseImage F (isSmooth_ofPoint (hφ hx)) R ≅
    Weil.inverseImage F hφ R ⋙ Weil.inverseImage F (isSmooth_ofPoint hx) R :=
  mapSystemComp (sheafPushforwardContinuousComp' (lisseOfPointIso F hφ hx) (ModuleCat.{0} R)
    (lisseEtaleTopology (affineStack k A) F) (lisseEtaleTopology S F) (lisseEtaleTopology T F)).symm
    fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))

/-- The inverse image on an affine scheme is the direct image from the chart that is given by the
zero ideal. -/
def ofPointChartIso (hx' : IsSmooth (mapPoint (Ideal.Quotient.mkₐ k (⊥ : Ideal A)) x)) :
    Weil.inverseImage F (isSmooth_ofPoint hx) R ≅ Weil.chartImage F hx' R :=
  mapSystemIso (sheafPushforwardContinuousIso (chartFibreBotIso F hx hx').symm (ModuleCat.{0} R)
    (lisseEtaleTopology (affineStack k A) F) (lisseEtaleTopology S F))
    fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))

end FurtherNotions.WebsterWilliamson
