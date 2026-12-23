import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Scheme
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataSupport

/-!
# Images from a chart are compatible with inverse images

Let a chart of a quotient stack be a closed subscheme of the spectrum of `B`. If a sheaf on the
stack is compatible with inverse images, then so is its direct image on the spectrum of `B`.

## Main results

* `RefinedNotions.isInverseImage_sheafChartImage`: the sheaves.
* `RefinedNotions.cohomologyProperty_cartesianSystem_chartImage`: the complexes.
-/

open CategoryTheory Opposite WebsterWilliamson Weil QuotientStack LisseEtale PrimeSpectrum
open StatementNotions.WebsterWilliamson

noncomputable section

namespace RefinedNotions

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x) {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p q : LisseEtale (affineStack k B) F}

/-- Sections of the direct image on the empty scheme are zero. -/
theorem subsingleton_sections (hp : p.ideal I = ⊤) :
    Subsingleton (K.obj.obj (op ((chartFibre F hx).obj p))) :=
  have : Subsingleton ((chartFibre F hx).obj p).ring := Ideal.Quotient.subsingleton_iff.2 hp
  ModuleCat.subsingleton_of_isZero
    (Sheaf.isTerminalOfBotCover K _ bot_mem_lisseEtaleTopology).isZero

/-- A section of the direct image vanishes near the points outside the closed subscheme. -/
theorem vanishesAt_sheafChartImage (s : K.obj.obj (op ((chartFibre F hx).obj p)))
    {T : PrimeSpectrum p.ring} (hT : ¬p.ideal I ≤ T.asIdeal) :
    VanishesAt ((sheafChartImage F hx R).obj K) (p := p) s T := by
  obtain ⟨q, f, hf, hf', hq⟩ := exists_ideal_eq_top hT
  exact ⟨q, f, hf, hf', (subsingleton_sections hx hq).elim _ _⟩

/-- A section of the direct image vanishes near a point of the closed subscheme, if and only if it
does so as a section there. -/
theorem vanishesAt_sheafChartImage_iff {s : K.obj.obj (op ((chartFibre F hx).obj p))}
    {T : PrimeSpectrum ((chartFibre F hx).obj p).ring} :
    VanishesAt ((sheafChartImage F hx R).obj K) (p := p) s
      (T.comap (Ideal.Quotient.mk (p.ideal I))) ↔ VanishesAt K s T := by
  constructor
  · rintro ⟨q, f, hf, ⟨Q, hQ⟩, h⟩
    have hI : q.ideal I ≤ Q.asIdeal := by
      rw [← map_ideal I f, Ideal.map_le_iff_le_comap]
      refine le_trans ?_ (congrArg PrimeSpectrum.asIdeal hQ).ge
      exact (Ideal.mk_ker (I := p.ideal I)).symm.le.trans (Ideal.ker_le_comap _)
    obtain ⟨Q', rfl⟩ := exists_comap_quotientMk_eq hI
    exact ⟨_, _, isEtale_chartFibre_map hx hf, ⟨Q', comap_injective_of_surjective
      (Ideal.Quotient.mk (p.ideal I)) Ideal.Quotient.mk_surjective hQ⟩, h⟩
  · rintro ⟨r, a, ha, ⟨Q, rfl⟩, h⟩
    obtain ⟨q, f, g, hf, e, Q', rfl⟩ := exists_isEtale_chartFibre ha Q
    refine ⟨q, f, hf, ⟨Q'.comap (Ideal.Quotient.mk (q.ideal I)), ?_⟩, ?_⟩
    · exact congrArg (fun a ↦ (Q'.comap a.algHom.toRingHom).comap
        (Ideal.Quotient.mk (p.ideal I))) e.symm
    · change K.obj.map ((chartFibre F hx).map f).op s = 0
      rw [← e, op_comp, K.obj.map_comp, ModuleCat.comp_apply, h, map_zero]

/-- **The direct image of a sheaf is compatible with inverse images**, if the sheaf is. -/
theorem isInverseImage_sheafChartImage {f : p ⟶ q}
    (hK : IsInverseImage K ((chartFibre F hx).map f)) :
    IsInverseImage ((sheafChartImage F hx R).obj K) f := fun p q c d f hc hd w T ↦ by
  replace hK := hK ((chartFibre F hx).map c) ((chartFibre F hx).map d) ((chartFibre F hx).map f)
    (isEtale_chartFibre_map hx hc) (isEtale_chartFibre_map hx hd) (by
      rw [← Functor.map_comp, w, Functor.map_comp])
  by_cases hT : p.ideal I ≤ T.asIdeal
  · obtain ⟨T, rfl⟩ := exists_comap_quotientMk_eq hT
    refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨r, q₀, a₀, b₀, g₀, s, ha₀, hb₀, ⟨R₀, rfl⟩, w, h⟩ := (hK T).1 t
      obtain ⟨q', b, i, hb, hi, Q, hQ⟩ := exists_isEtale_chartFibre hb₀
        (R₀.comap g₀.algHom.toRingHom)
      have hi' : IsEtale i := .of_comp hb₀ (hi ▸ isEtale_chartFibre_map hx hb)
      obtain ⟨r₁, c, d, R₁, hc, w₁, rfl, -⟩ := hi'.exists_pullback (f := g₀) R₀ Q hQ.symm
      obtain ⟨p₁, a₁, g₁, ha₁, hp₁⟩ := hb.exists_isBaseChange f
      obtain ⟨e, he, he'⟩ := (isBaseChange_chartFibre_map hx hp₁).isPullback.exists_lift (c ≫ a₀) d
        (by rw [Category.assoc, w, ← Category.assoc, w₁, Category.assoc, hi])
      have he₁ : IsEtale e := .of_comp (isEtale_chartFibre_map hx ha₁) (he ▸ hc.comp ha₀)
      obtain ⟨p', a₂, j, ha₂, hj, Q', rfl⟩ := exists_isEtale_chartFibre he₁ R₁
      have h₁ : (chartFibre F hx).map (a₂ ≫ a₁) = j ≫ c ≫ a₀ := by
        rw [Functor.map_comp, ← hj, Category.assoc, he]
      refine ⟨p', q', a₂ ≫ a₁, b, a₂ ≫ g₁, K.obj.map i.op s, ha₂.comp ha₁, hb,
        ⟨Q'.comap (Ideal.Quotient.mk (p'.ideal I)), ?_⟩, ?_, ?_⟩
      · exact congrArg (fun a ↦ (Q'.comap a.algHom.toRingHom).comap
          (Ideal.Quotient.mk (p.ideal I))) h₁
      · rw [Category.assoc, Category.assoc, hp₁.1]
      · change K.obj.map ((chartFibre F hx).map (a₂ ≫ a₁)).op t =
          K.obj.map ((chartFibre F hx).map (a₂ ≫ g₁)).op (K.obj.map i.op s)
        have h₂ : (chartFibre F hx).map (a₂ ≫ g₁) ≫ i = (j ≫ c) ≫ g₀ := by
          rw [Functor.map_comp, ← hj, Category.assoc, Category.assoc, reassoc_of% he', ← w₁,
            Category.assoc]
        have key {u v w : LisseEtale S F} (f : u ⟶ v) (g : v ⟶ w) (s : K.obj.obj (op w)) :
            K.obj.map (f ≫ g).op s = K.obj.map f.op (K.obj.map g.op s) :=
          congr($(K.obj.map_comp g.op f.op) s)
        rw [h₁, ← Category.assoc, ← key, h₂]
        exact (key _ a₀ t).trans ((congrArg _ h).trans (key _ g₀ s).symm)
    · exact (vanishesAt_sheafChartImage_iff hx).2
        ((hK T).2 s ((vanishesAt_sheafChartImage_iff hx).1 hs))
  · obtain ⟨p', a, ha, hT', hp'⟩ := exists_ideal_eq_top hT
    refine ⟨fun t ↦ ⟨p', q, a, 𝟙 q, a ≫ f, 0, ha, .id, hT', (Category.comp_id _).symm,
      (subsingleton_sections hx hp').elim _ _⟩, fun s hs ↦ vanishesAt_sheafChartImage hx s fun h ↦
        hT ?_⟩
    rw [← map_ideal I f]
    exact Ideal.map_le_iff_le_comap.2 h

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
  (hx : IsSmooth x) {R : Type} [CommRing R]

/-- The cohomology sheaves of the direct image of a complex are compatible with inverse images, if
those of the complex are. -/
theorem cohomologyProperty_cartesianSystem_chartImage {K : DerivedCategory.Plus (WeilSystem S F R)}
    (hK : cohomologyProperty (cartesianSystem S F R) K) :
    cohomologyProperty (cartesianSystem _ F R) ((chartImage F hx R).mapDerivedPlus.obj K) :=
  fun j m ↦ (IsCartesian _ F R).prop_of_iso ((member m).mapIso
    (((chartImage F hx R).mapDerivedPlusHomologyIso j).app K).symm)
      fun _ _ _ ↦ isInverseImage_sheafChartImage hx (hK j m _)

end RefinedNotions
