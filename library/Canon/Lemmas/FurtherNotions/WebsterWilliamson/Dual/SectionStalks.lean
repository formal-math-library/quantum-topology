import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PointFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SystemMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkGerms

/-!
# The stalks of sheaves with support in a closed subscheme

Let a functor from a lisse-étale site to that of the spectrum of `C` give back a scheme as the part
over a closed subscheme. If a Weil system has support there, then its composition with the functor
has no more weights than the system.

## Main results

* `WebsterWilliamson.PointFunctor.IsImage.mono_fiberMap`: when the maps of the stalks are injective.
* `WebsterWilliamson.vanishesAt_of_chartFibreIso`: sections that vanish near a point.
* `WebsterWilliamson.hasStalkWeights_of_chartFibreIso`: the weights.
-/

open CategoryTheory Limits Functor Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale GrothendieckTopology.Point

namespace PointFunctor.IsImage

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {U : PointFunctor S T F} {P : GeometricPoint S F}
  {ε : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber} (hε : U.IsImage ε)

include hε

theorem isImageUpToIso : U.IsImageUpToIso ε :=
  ⟨P, ε, Iso.refl _, Iso.refl _, hε, rfl⟩

variable [U.functor.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F)] {R : Type}
  [CommRing R] (K : Sheaf (lisseEtaleTopology T F) (ModuleCat.{0} R))

/-- The image of the germ of a section. -/
theorem fiberMap_germ {Q : GeometricPoint S F} (f : Q ⟶ P)
    (s : K.obj.obj (op (U.functor.obj Q.scheme))) :
    fiberMap ε K.obj (germ ((U.functor.sheafPushforwardContinuous _ _ _).obj K) f s) =
      germ K (U.point.map f) s :=
  congr($(toPresheafFiber_fiberMap ε K.obj
    (GeometricPoint.mapGerm (Over.mk f) (𝟙 Q.scheme))) s).trans
      congr((U.point.obj P).toPoint.toPresheafFiber _ $(hε (Over.mk f)) K.obj s)

/-- The map of the stalks is injective, if sections that vanish near the image of a point vanish
near the point. -/
theorem mono_fiberMap (h : ∀ (Q : GeometricPoint S F) (s : K.obj.obj (op (U.functor.obj Q.scheme))),
      Weil.VanishesAt K s (U.point.obj Q).prime →
        Weil.VanishesAt ((U.functor.sheafPushforwardContinuous _ (lisseEtaleTopology S F) _).obj K)
          (p := Q.scheme) s Q.prime) : Mono (fiberMap ε K.obj) := by
  refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  obtain ⟨Q, f, s, rfl⟩ :=
    exists_germ_eq (K := (U.functor.sheafPushforwardContinuous _ _ _).obj K) (P := P) x
  exact (germ_eq_zero_iff _ f s).2 (h Q s ((germ_eq_zero_iff K (U.point.map f) s).1
    ((hε.fiberMap_germ K f s).symm.trans hx)))

end PointFunctor.IsImage

section

open PrimeSpectrum

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {C : Type} [CommRing C] [Algebra k C] {J : Ideal C}
  {x : S.Points (C ⧸ J)} {hx : IsSmooth x} {b : LisseEtale S F ⥤ LisseEtale (affineStack k C) F}
  [b.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology (affineStack k C) F)]
  (j : b ⋙ chartFibre F hx ≅ 𝟭 _) {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology (affineStack k C) F) (ModuleCat.{0} R)}

/-- Let a sheaf have support in a closed subscheme. A section that vanishes near a point of the
subscheme vanishes there after the composition with the functor `b`. -/
theorem vanishesAt_of_chartFibreIso (hK : ∀ q, q.ideal J = ⊤ → Subsingleton (K.obj.obj (op q)))
    {p : LisseEtale S F} {s : K.obj.obj (op (b.obj p))} {P : PrimeSpectrum p.ring}
    (h : Weil.VanishesAt K s ((P.comap (j.inv.app p).algHom.toRingHom).comap
      (Ideal.Quotient.mk ((b.obj p).ideal J)))) : Weil.VanishesAt
        ((b.sheafPushforwardContinuous _ (lisseEtaleTopology S F) _).obj K) (p := p) s P := by
  obtain ⟨r, g, hg, ⟨Q, hQ⟩, hs⟩ := h
  have hJ : r.ideal J ≤ Q.asIdeal := by
    rw [← map_ideal J g, Ideal.map_le_iff_le_comap]
    refine le_trans ?_ (congrArg PrimeSpectrum.asIdeal hQ).ge
    exact (Ideal.mk_ker (I := (b.obj p).ideal J)).symm.le.trans (Ideal.ker_le_comap _)
  obtain ⟨Q', rfl⟩ := exists_comap_quotientMk_eq hJ
  let c := chartFibre F hx
  let f : c.obj r ⟶ p := c.map g ≫ j.hom.app p
  refine ⟨c.obj r, f, (isEtale_chartFibre_map hx hg).comp (GeometricPoint.isEtale_of_isIso _),
    ⟨Q', ?_⟩, Weil.eq_zero_of_vanishesAt (K := K) (p := b.obj (c.obj r)) fun T ↦ ?_⟩
  · have h₁ : Q'.comap (c.map g).algHom.toRingHom = P.comap (j.inv.app p).algHom.toRingHom :=
      comap_injective_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hQ
    exact (congrArg (comap (j.hom.app p).algHom.toRingHom) h₁).trans
      congr(P.comap ($(j.inv_hom_id_app p)).algHom.toRingHom)
  · have h₂ : c.map (b.map f) = j.hom.app (c.obj r) ≫ c.map g := by
      rw [← cancel_mono (j.hom.app p)]
      exact (j.hom.naturality f).trans (Category.assoc ..).symm
    have key {u v w : LisseEtale (affineStack k C) F} (f : u ⟶ v) (g : v ⟶ w)
        (s : K.obj.obj (op w)) : K.obj.map (f ≫ g).op s = K.obj.map f.op (K.obj.map g.op s) :=
      congr($(K.obj.map_comp g.op f.op) s)
    by_cases hT : (b.obj (c.obj r)).ideal J ≤ T.asIdeal
    · obtain ⟨T', rfl⟩ := exists_comap_quotientMk_eq hT
      let T₀ : PrimeSpectrum r.ring := (T'.comap (j.hom.app (c.obj r)).algHom.toRingHom).comap
        (Ideal.Quotient.mk (r.ideal J))
      obtain ⟨q, a, d, T₁, ha, w, h₁, -⟩ := hg.exists_pullback (f := b.map f)
        (T'.comap (Ideal.Quotient.mk ((b.obj (c.obj r)).ideal J))) T₀
          congr((T'.comap ($h₂).algHom.toRingHom).comap (Ideal.Quotient.mk _))
      refine ⟨q, a, ha, ⟨T₁, h₁⟩, (key a (b.map f) s).symm.trans ?_⟩
      rw [w, key, hs, map_zero]
    · obtain ⟨q, a, ha, hT, hq⟩ := exists_ideal_eq_top hT
      exact ⟨q, a, ha, hT, (hK q hq).elim _ _⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {C : Type} [CommRing C] [Algebra k C] {J : Ideal C} {x : S.Points (C ⧸ J)}
  {hx : IsSmooth x} {U : PointFunctor S (affineStack k C) F}
  [U.functor.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology (affineStack k C) F)]
  (j : U.functor ⋙ chartFibre F hx ≅ 𝟭 _) (hj : ∀ P : GeometricPoint S F, (U.point.obj P).prime =
    (P.prime.comap (j.inv.app P.scheme).algHom.toRingHom).comap
      (Ideal.Quotient.mk ((U.functor.obj P.scheme).ideal J)))
  (i : U.functor ⋙ frobeniusConj (affineStack k C) F ≅ frobeniusConj S F ⋙ U.functor)
  (hi : ∀ P : GeometricPoint S F, ((PointFunctor.conj (affineStack k C)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).value (U.point.obj P)).comp
      (i.hom.app P.scheme).algHom =
        U.value ((PointFunctor.conj S (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).point.obj P))
  {O : Type} [CommRing O] [IsDomain O] [CharZero O]

include hj hi

/-- Let a Weil system have support in a closed subscheme. The weights of its composition with the
functor are those of the system. -/
theorem hasStalkWeights_of_chartFibreIso {V : WeilSystem (affineStack k C) F O}
    (hV : ∀ m q, q.ideal J = ⊤ → Subsingleton ((V.obj.a.obj m).obj.obj (op q))) {X : Set ℤ}
    (h : HasStalkWeights V X) : HasStalkWeights
      ((Weil.mapSystem (U.functor.sheafPushforwardContinuous _ _ _) (siteConj i)).obj V) X := by
  intro P n f hn μ hμ
  obtain ⟨ε, hε⟩ := U.exists_isImage P
  obtain ⟨g, hg⟩ :=
    hε.isImageUpToIso.exists_systemStalk_hom (R := O) i hi (isGivenBy_siteConj i) f
  obtain ⟨φ, hφ⟩ := hg V
  refine h (U.point.obj P) n g hn μ (withEigenvalue_of_mono ((mapEndomorphism lim).map φ) ?_ hμ)
  have (m : ℕᵒᵖ) : Mono (φ.f.app m) := by
    rw [hφ]
    exact hε.mono_fiberMap (V.obj.a.obj m) fun Q s hs ↦ vanishesAt_of_chartFibreIso j (hV m)
      ((congrArg (Weil.VanishesAt (V.obj.a.obj m) s) (hj Q)).mp hs)
  have := NatTrans.mono_of_mono_app φ.f
  exact inferInstanceAs (Mono (lim.map φ.f))

end WebsterWilliamson
