import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# Direct images from a chart under a composite of closed embeddings

Let an affine scheme with a smooth map to a quotient stack be closed in the spectrum of `B`, and let
the spectrum of `B` be closed in that of `P`. The direct images on the spectrum of `P` are the
direct images of those on the spectrum of `B`.

## Main definitions

* `RefinedNotions.mapSystemComp`: the functor of projective systems of a composite.
* `RefinedNotions.embeddedPoint`: the spectrum of `B` as a closed subscheme of that of `P`.
* `RefinedNotions.chartFibreComp`: the parts of a smooth scheme over the spectrum of `P`.
* `RefinedNotions.chartImageComp`: the direct images of Weil systems.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section Systems

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {P : C ⥤ C} {Q : D ⥤ D}
  {R : E ⥤ E} {G : C ⥤ D} {G' : D ⥤ E} {H : C ⥤ E} {α : G ⋙ Q ≅ P ⋙ G} {α' : G' ⋙ R ≅ Q ⋙ G'}
  {β : H ⋙ R ≅ P ⋙ H}

/-- A composite of functors that is compatible with endofunctors gives a composite of functors of
projective systems. -/
def mapSystemComp (γ : H ≅ G ⋙ G') (h : ∀ X, R.map (γ.hom.app X) ≫ α'.hom.app (G.obj X) ≫
    G'.map (α.hom.app X) = β.hom.app X ≫ γ.hom.app (P.obj X)) :
    mapSystem H β ≅ mapSystem G α ⋙ mapSystem G' α' :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (isoWhiskerLeft V.obj.a γ) (NatTrans.ext (funext fun n ↦ by
      have h₁ := h (V.obj.a.obj n)
      have h₂ := γ.hom.naturality (V.obj.str.app n)
      dsimp [mapSystem] at h₁ h₂ ⊢
      rw [G'.map_comp, reassoc_of% h₁, Category.assoc, h₂]))))
    fun f ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
      γ.hom.naturality (f.hom.f.app n))))

end Systems

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {P B : Type} [CommRing P] [CommRing B] [Algebra k P] [Algebra k B]
  {J : Ideal P} {a : B ≃ₐ[k] P ⧸ J}

variable (a) in
/-- An isomorphism to the spectrum of `B` from a closed subscheme of the spectrum of `P`, as a point
of the spectrum of `B`. -/
def embeddedPoint : (affineStack k B).Points (P ⧸ J) := (a : B →ₐ[k] P ⧸ J)

/-- The isomorphism is smooth. -/
theorem isSmooth_embeddedPoint : IsSmooth (embeddedPoint a) := by
  intro D _ _ N _ (y : B →ₐ[k] D) f g (hy : f.comp a = (Ideal.Quotient.mkₐ k N).comp y)
  refine ⟨y.comp a.symm, g, ?_, rfl, AlgHom.ext fun c ↦ congrArg y (a.symm_apply_apply c)⟩
  rw [← AlgHom.comp_assoc, ← hy]
  exact AlgHom.ext fun c ↦ congrArg f (a.apply_symm_apply c)

variable (ha : IsSmooth (embeddedPoint a)) {I : Ideal B} {I' : Ideal P} {b : (P ⧸ I') ≃ₐ[k] B ⧸ I}
  (h : ∀ c, b (Ideal.Quotient.mk I' c) = Ideal.Quotient.mk I (a.symm (Ideal.Quotient.mk J c)))

section Site

include h

/-- A closed subscheme of the spectrum of `B` is given by functions on that of `P`. -/
theorem mem_of_quotient {c : P} : c ∈ I' ↔ a.symm (Ideal.Quotient.mk J c) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact (map_eq_zero_iff b b.injective).symm

/-- The equations for the part over the spectrum of `B ⧸ I` of a smooth scheme over that of `P`. -/
theorem ideal_chartFibre (q : LisseEtale (affineStack k P) F) :
    ((chartFibre F ha).obj q).ideal I = (q.ideal I').map (Ideal.Quotient.mk (q.ideal J)) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun i hi ↦ ?_)
    (Ideal.map_le_iff_le_comap.2 (Ideal.map_le_iff_le_comap.2 fun c hc ↦ ?_))
  · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (a i)
    exact (congrArg (· ∈ (q.ideal I').map (Ideal.Quotient.mk (q.ideal J)))
      (congrArg (q.overQuotient J) hc)).mp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem q.ofAffine
        ((mem_of_quotient h).2 (by rwa [hc, a.symm_apply_apply]))))
  · exact (congrArg (· ∈ ((chartFibre F ha).obj q).ideal I)
      (congrArg (q.overQuotient J) (a.apply_symm_apply _))).mp
        (Ideal.mem_map_of_mem ((chartFibre F ha).obj q).ofAffine ((mem_of_quotient h).1 hc))

end Site

variable {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {x' : S.Points (P ⧸ I')} (hx' : IsSmooth x')
  (hxx : mapPoint (b : (P ⧸ I') →ₐ[k] B ⧸ I) x' = x)

/-- The part of a smooth scheme over the spectrum of `P` that lies over the spectrum of `P ⧸ I'`,
from that over the spectrum of `B`. -/
def chartFibreMap (q : LisseEtale (affineStack k P) F) :
    (chartFibre F hx).obj ((chartFibre F ha).obj q) ⟶ (chartFibre F hx').obj q :=
  .mk (Ideal.quotientMapₐ (((chartFibre F ha).obj q).ideal I) (Ideal.Quotient.mkₐ k (q.ideal J))
      (Ideal.map_le_iff_le_comap.1 (ideal_chartFibre ha h q).ge)) (AlgHom.ext fun _ ↦ rfl) 1 (by
    refine (one_smul _ _).trans ((congrArg (mapPoint (((chartFibre F ha).obj q).overQuotient I))
      hxx.symm).trans (Eq.trans (mapPoint_comp _ _ x').symm (Eq.trans ?_ (mapPoint_comp _ _ x'))))
    exact congrArg (mapPoint · x') (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun c ↦
      (congrArg (((chartFibre F ha).obj q).overQuotient I) (h c)).trans
        (congrArg (fun d ↦ Ideal.Quotient.mk (((chartFibre F ha).obj q).ideal I)
          (q.overQuotient J d)) (a.apply_symm_apply _)))))

/-- The map of functions is bijective. -/
theorem bijective_chartFibreMap (q : LisseEtale (affineStack k P) F) :
    Function.Bijective (chartFibreMap ha h hx hx' hxx q).algHom := by
  have h₁ : q.ideal J ≤ q.ideal I' := Ideal.map_mono fun c hc ↦ (mem_of_quotient h).2 (by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hc, map_zero]
    exact zero_mem _)
  let I₁ := ((chartFibre F ha).obj q).ideal I
  have h₂ : q.ideal I' ≤ I₁.comap (Ideal.Quotient.mkₐ k (q.ideal J)) :=
    Ideal.map_le_iff_le_comap.1 (ideal_chartFibre ha h q).ge
  exact ⟨Ideal.quotientMap_injective' (I := I₁) (H := h₂) ((Ideal.comap_mono
    (ideal_chartFibre ha h q).le).trans (Ideal.comap_map_mk h₁).le),
      Ideal.quotientMap_surjective (I := I₁) (H := h₂) Ideal.Quotient.mk_surjective⟩

/-- The parts of the smooth schemes over the spectrum of `P` that lie over the spectrum of
`P ⧸ I'`. -/
def chartFibreComp : chartFibre F ha ⋙ chartFibre F hx ≅ chartFibre F hx' :=
  NatIso.ofComponents (fun q ↦
    have := isIso_of_bijective _ (bijective_chartFibreMap ha h hx hx' hxx q)
    asIso (chartFibreMap ha h hx hx' hxx q)) fun _ ↦
      Hom.ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ ↦ rfl))
        ((mul_one _).trans ((map_one (mapGroup (S := S) _)).trans
          ((mul_one _).trans (map_one (mapGroup (S := S) _))).symm))

/-- The direct images on the spectrum of `P` are the direct images of those on the spectrum of `B`,
for sheaves on the lisse-étale site. -/
def sheafChartImageComp (R : Type) [CommRing R] :
    sheafChartImage F hx' R ≅ sheafChartImage F hx R ⋙ sheafChartImage F ha R :=
  (sheafPushforwardContinuousComp' (chartFibreComp ha h hx hx' hxx) (ModuleCat.{0} R)
    (lisseEtaleTopology (affineStack k P) F) (lisseEtaleTopology (affineStack k B) F)
      (lisseEtaleTopology S F)).symm

/-- The direct images of Weil systems on the spectrum of `P` are the direct images of those on the
spectrum of `B`. -/
def chartImageComp [Fintype k] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    Weil.chartImage F hx' R ≅ Weil.chartImage F hx R ⋙ Weil.chartImage F ha R :=
  mapSystemComp (sheafChartImageComp ha h hx hx' hxx R) fun _ ↦ ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun ⟨⟨⟨_, _, _⟩, _⟩⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)))

end RefinedNotions
