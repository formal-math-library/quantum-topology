import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Systems
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# The image of a Weil sheaf on a chart and smooth base change

Let a chart of a quotient stack be a closed subscheme of the spectrum of `B`, and let `C` be smooth
over `B`. The part of the spectrum of `C` over the subscheme is a chart, too. The image of a Weil
sheaf on the spectrum of `C` is the inverse image of its image on the spectrum of `B`. The same is
true of the inverse image of the sheaf under a smooth map of quotient stacks, if the chart of the
source lies over that of the target.

## Main definitions

* `RefinedNotions.affineMap u`: the map of spectra for a map `u` of algebras.
* `RefinedNotions.chartImageBaseChange`: the isomorphism of the images.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale

noncomputable section

namespace RefinedNotions

section Map

variable {k : Type} [Field k] {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  (u : B →ₐ[k] C)

/-- The map of spectra that a map of algebras gives. -/
def affineMap : Map (affineStack k C) (affineStack k B) where
  onGroup _ _ _ := .id _
  onPoints y := AlgHom.comp y u
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable {u} (hu : u.toRingHom.FormallySmooth)
include hu

/-- The image of a smooth point in a smooth algebra is smooth. -/
theorem isSmooth_mapPoint {S : QuotientStack k} {x : S.Points B} (hx : IsSmooth x) :
    IsSmooth (mapPoint u x) := by
  intro D _ _ I hI y f g h
  rw [← mapPoint_comp] at h
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx D I hI y _ g h
  let : Algebra B C := u.toRingHom.toAlgebra
  let : Algebra B D := f₀.toRingHom.toAlgebra
  have : Algebra.FormallySmooth B C := hu
  obtain ⟨f₁, h₄⟩ := Algebra.FormallySmooth.comp_surjective B C I hI
    ⟨f.toRingHom, fun b ↦ congr($h₁ b).symm⟩
  have h₅ (b : B) : f₁ (u b) = f₀ b := f₁.commutes b
  refine ⟨⟨f₁.toRingHom, fun c ↦ ?_⟩, g', AlgHom.ext fun c ↦ congr($h₄ c), h₂, ?_⟩
  · rw [← u.commutes]
    exact (h₅ _).trans (f₀.commutes c)
  · rw [← h₃, ← mapPoint_comp]
    exact congrArg (g' • mapPoint · x) (AlgHom.ext h₅)

theorem isSmooth_affineMap : (affineMap u).IsSmooth := by
  intro A _ _ x hx D _ _ I hI (y : B →ₐ[k] D) f g h
  let f' : C →ₐ[k] D ⧸ I := f.comp x
  have h' : f'.comp u = (Ideal.Quotient.mkₐ k I).comp y := h
  let : Algebra B C := u.toRingHom.toAlgebra
  let : Algebra B D := y.toRingHom.toAlgebra
  have : Algebra.FormallySmooth B C := hu
  obtain ⟨f₁, h₁⟩ := Algebra.FormallySmooth.comp_surjective B C I hI
    ⟨f'.toRingHom, fun b ↦ congr($h' b)⟩
  have h₂ (b : B) : f₁ (u b) = y b := f₁.commutes b
  obtain ⟨f₂, g', h₃, h₄, h₅⟩ := hx D I hI (⟨f₁.toRingHom, fun c ↦ by
    rw [← u.commutes]
    exact (h₂ _).trans (y.commutes c)⟩ : C →ₐ[k] D) f g (AlgHom.ext fun c ↦ congr($h₁ c).symm)
  exact ⟨f₂, g', h₃, h₄, (congrArg (AlgHom.comp · u) h₅).trans (AlgHom.ext h₂)⟩

omit hu in
/-- A smooth homomorphism stays smooth modulo an ideal and its image. -/
theorem formallySmooth_quotientMap {B C : Type} [CommRing B] [CommRing C] {u : B →+* C}
    (hu : u.FormallySmooth) {I : Ideal B} {J : Ideal C} (h : I.map u = J) :
    (Ideal.quotientMap J u (Ideal.map_le_iff_le_comap.1 h.le)).FormallySmooth := by
  subst h
  let : Algebra B C := u.toAlgebra
  have : Algebra.FormallySmooth B C := hu
  have h : Algebra.FormallySmooth (B ⧸ I) (C ⧸ I.map (algebraMap B C)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).symm
  exact RingHom.formallySmooth_algebraMap.2 h

end Map

variable {k : Type} [Field k] (F : Type) [Field F] [Algebra k F] {B C : Type} [CommRing B]
  [CommRing C] [Algebra k B] [Algebra k C] {u : B →ₐ[k] C} (hu : u.toRingHom.FormallySmooth)
  {I : Ideal B} {J : Ideal C} (hJ : I.map u = J)

include hu in
/-- The part of a chart over the spectrum of a smooth algebra is a chart. -/
theorem isSmooth_mapPoint_quotientMap {S : QuotientStack k} {x : S.Points (B ⧸ I)}
    (hx : IsSmooth x) :
    IsSmooth (mapPoint (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) x) :=
  isSmooth_mapPoint (formallySmooth_quotientMap hu hJ) hx

section

variable [Algebra.IsSeparable k F] (q : LisseEtale (affineStack k C) F)

include hJ in
theorem ideal_lisseMap : ((lisseMap F (isSmooth_affineMap hu)).obj q).ideal I = q.ideal J :=
  (Ideal.map_mapₐ u q.ofAffine).symm.trans (congrArg (Ideal.map q.ofAffine) hJ)

/-- The functions on the part of a smooth scheme over the spectrum of `C` that lies over a closed
subscheme of the spectrum of `B`. -/
def fibreEquiv : (((lisseMap F (isSmooth_affineMap hu)).obj q).ring ⧸
    ((lisseMap F (isSmooth_affineMap hu)).obj q).ideal I) ≃ₐ[k] q.ring ⧸ q.ideal J :=
  let I' : Ideal q.ring := ((lisseMap F (isSmooth_affineMap hu)).obj q).ideal I
  show (q.ring ⧸ I') ≃ₐ[k] q.ring ⧸ q.ideal J from
    Ideal.quotientEquivAlgOfEq k (ideal_lisseMap F hu hJ q)

theorem fibreEquiv_comp : (fibreEquiv F hu hJ q).toAlgHom.comp
    (((lisseMap F (isSmooth_affineMap hu)).obj q).overQuotient I) = (q.overQuotient J).comp
      (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) :=
  Ideal.Quotient.algHom_ext _ rfl

variable {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth) {x : S.Points (B ⧸ I)}
  (hx : IsSmooth x) {y : T.Points (C ⧸ J)} (hy : IsSmooth y) {g : S.Group (C ⧸ J)}
  (hg : g • φ.onPoints y =
    mapPoint (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) x)

include hg in
theorem smul_onPoints_overQuotient :
    mapGroup (q.overQuotient J) g • φ.onPoints (mapPoint (q.overQuotient J) y) =
      mapPoint (fibreEquiv F hu hJ q).toAlgHom
        (mapPoint (((lisseMap F (isSmooth_affineMap hu)).obj q).overQuotient I) x) := by
  rw [← mapPoint_comp, fibreEquiv_comp, mapPoint_comp, ← hg, mapPoint_smul, φ.onPoints_mapPoint]

/-- The part of a smooth scheme over the spectrum of `C` that lies over a chart. -/
def chartFibreHom : (lisseMap F hφ).obj ((chartFibre F hy).obj q) ⟶
    (chartFibre F hx).obj ((lisseMap F (isSmooth_affineMap hu)).obj q) :=
  .mk (p := (lisseMap F hφ).obj ((chartFibre F hy).obj q))
    (q := (chartFibre F hx).obj ((lisseMap F (isSmooth_affineMap hu)).obj q))
      (fibreEquiv F hu hJ q).toAlgHom rfl (mapGroup (q.overQuotient J) g)
        (smul_onPoints_overQuotient F hu hJ q hg)

instance : IsIso (chartFibreHom F hu hJ q hφ hx hy hg) :=
  FurtherNotions.WebsterWilliamson.isIso_of_bijective (chartFibreHom F hu hJ q hφ hx hy hg)
    (fibreEquiv F hu hJ q).bijective

/-- The parts over a chart of the smooth schemes over the spectrum of `C`. -/
def chartFibreIso : chartFibre F hy ⋙ lisseMap F hφ ≅
    lisseMap F (isSmooth_affineMap hu) ⋙ chartFibre F hx :=
  NatIso.ofComponents (fun q ↦ asIso (chartFibreHom F hu hJ q hφ hx hy hg)) fun {p q} f ↦ by
    let f' : q.ring ⧸ q.ideal J →ₐ[k] p.ring ⧸ p.ideal J :=
      Ideal.quotientMapₐ _ f.algHom (Ideal.map_le_iff_le_comap.1 (map_ideal J f).le)
    have h : f'.comp (q.overQuotient J) = p.overQuotient J := Ideal.Quotient.algHom_ext _
      (AlgHom.ext fun c ↦ congrArg (Ideal.Quotient.mk _) congr($(algHom_comp_ofAffine f) c))
    have h' : mapGroup f' (mapGroup (q.overQuotient J) g) * φ.onGroup _ 1 =
        mapGroup (fibreEquiv F hu hJ p).toAlgHom 1 * mapGroup (p.overQuotient J) g := by
      rw [map_one, map_one, mul_one, one_mul, ← mapGroup_comp, h]
    exact Hom.ext (Ideal.Quotient.algHom_ext _ rfl) h'

end

section

variable [Algebra.IsSeparable k F] {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth)
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {y : T.Points (C ⧸ J)} (hy : IsSmooth y)
  {g : S.Group (C ⧸ J)} (hg : g • φ.onPoints y =
    mapPoint (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) x) (R : Type) [CommRing R]

/-- The image of a sheaf on a chart commutes with smooth base change. -/
def sheafChartBaseChange :
    sheafChartImage F hx R ⋙ sheafInverseImage F (isSmooth_affineMap hu) R ≅
      sheafInverseImage F hφ R ⋙ sheafChartImage F hy R :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
    (isoWhiskerRight (NatIso.op (chartFibreIso F hu hJ hφ hx hy hg)) K.obj)) fun f ↦
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ (f.hom.naturality _).symm))

variable (σ : F ≃ₐ[k] F) (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))

/-- Smooth schemes over the source of a smooth map, as smooth schemes over the target, and an
automorphism of `F`. -/
def lisseMapConj (q : LisseEtale T F) :
    (conj σ).obj ((lisseMap F hφ).obj q) ⟶ (lisseMap F hφ).obj ((conj σ).obj q) :=
  𝟙 ((conj σ).obj ((lisseMap F hφ).obj q))

/-- The part of a smooth scheme that lies over a chart, and an automorphism of `F`. -/
def chartFibreConj (q : LisseEtale (affineStack k B) F) :
    (conj σ).obj ((chartFibre F hx).obj q) ⟶ (chartFibre F hx).obj ((conj σ).obj q) :=
  𝟙 ((conj σ).obj ((chartFibre F hx).obj q))

theorem inverseImageConj_hom_app (q : LisseEtale T F) :
    ((inverseImageConj F hφ R σ).hom.app K).hom.app (.op q) =
      K.obj.map (lisseMapConj F hφ σ q).op :=
  (K.obj.map_id _).symm

theorem chartImageConj_hom_app (q : LisseEtale (affineStack k B) F) :
    ((chartImageConj F hx R σ).hom.app K).hom.app (.op q) =
      K.obj.map (chartFibreConj F hx σ q).op := by
  refine Eq.trans ?_ (K.obj.map_id (.op ((conj σ).obj ((chartFibre F hx).obj q)))).symm
  exact Category.id_comp _

theorem translation_lisseMapConj (q : LisseEtale T F) :
    (lisseMapConj F hφ σ q).translation = 1 := rfl

theorem translation_lisseMap_map {p q : LisseEtale T F} (f : p ⟶ q) :
    ((lisseMap F hφ).map f).translation = φ.onGroup _ f.translation := rfl

theorem translation_chartFibreConj (q : LisseEtale (affineStack k B) F) :
    (chartFibreConj F hx σ q).translation = 1 := rfl

theorem translation_chartFibre_map {p q : LisseEtale (affineStack k B) F} (f : p ⟶ q) :
    ((chartFibre F hx).map f).translation = 1 := rfl

/-- The parts over a chart are compatible with the automorphisms of `F`. -/
theorem chartFibreHom_conj (q : LisseEtale (affineStack k C) F) :
    lisseMapConj F hφ σ ((chartFibre F hy).obj q) ≫ (lisseMap F hφ).map (chartFibreConj F hy σ q) ≫
        chartFibreHom F hu hJ ((conj σ).obj q) hφ hx hy hg =
      (conj σ).map (chartFibreHom F hu hJ q hφ hx hy hg) ≫
        chartFibreConj F hx σ ((lisseMap F (isSmooth_affineMap hu)).obj q) ≫
          (chartFibre F hx).map (lisseMapConj F (isSmooth_affineMap hu) σ q) := by
  refine Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a ↦ ?_)) ?_
  · exact rfl
  · let t : S.Group (q.ring ⧸ q.ideal J) := mapGroup (q.overQuotient J) g
    have h : mapGroup (.id k _) (mapGroup (.id k _) t * 1) = 1 * t := by
      rw [mul_one, one_mul, mapGroup_id, mapGroup_id]
    rw [translation_comp, translation_comp, translation_comp, translation_comp,
      translation_lisseMapConj, translation_lisseMap_map, translation_chartFibreConj,
      translation_chartFibreConj, translation_chartFibre_map, map_one, map_one, mul_one]
    refine Eq.trans ?_ (h.trans ?_)
    · exact rfl
    · exact congrArg (· * _) ((congrArg _ (mul_one _)).trans (map_one _)).symm

end

section

variable [Fintype k] [Algebra.IsAlgebraic k F] {S T : QuotientStack k} {φ : Map T S}
  (hφ : φ.IsSmooth) {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {y : T.Points (C ⧸ J)}
  (hy : IsSmooth y) {g : S.Group (C ⧸ J)} (hg : g • φ.onPoints y =
    mapPoint (Ideal.quotientMapₐ J u (Ideal.map_le_iff_le_comap.1 hJ.le)) x) (R : Type) [CommRing R]

/-- Let `C` be a smooth algebra over `B`. The image on the spectrum of `B` of a Weil sheaf on a
chart has as its inverse image on the spectrum of `C` the image of the sheaf on the part of the
chart over the latter. -/
def chartImageBaseChange :
    Weil.chartImage F hx R ⋙ Weil.inverseImage F (isSmooth_affineMap hu) R ≅
      Weil.inverseImage F hφ R ⋙ Weil.chartImage F hy R :=
  FurtherNotions.WebsterWilliamson.mapSystemSquare (sheafChartBaseChange F hu hJ hφ hx hy hg R)
    fun K ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ by
      let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
      have h := congr(K.obj.map ($(chartFibreHom_conj F hu hJ hφ hx hy hg σ q.unop)).op)
      rw [op_comp, op_comp, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp] at h
      refine (congr_arg₂ (· ≫ ·) rfl (congr_arg₂ (· ≫ ·) (chartImageConj_hom_app F hy R σ _ q.unop)
        (inverseImageConj_hom_app F hφ R σ K _))).trans (((Category.assoc _ _ _).symm.trans
          (h.trans (Category.assoc _ _ _))).trans (Eq.symm ?_))
      refine congr_arg₂ (· ≫ ·) (inverseImageConj_hom_app F (isSmooth_affineMap hu) R σ _ q.unop) ?_
      exact congr_arg₂ (· ≫ ·) (chartImageConj_hom_app F hx R σ K _) rfl))

end

end RefinedNotions
