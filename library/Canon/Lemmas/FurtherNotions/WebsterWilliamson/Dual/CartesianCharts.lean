import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GeneratedCharts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeNaturality

/-!
# Étale charts and sheaves that are compatible with inverse images

## Main results

* `FurtherNotions.WebsterWilliamson.isGeneratedAlong_of_isCartesian`: the sections of a sheaf of modules
  on charts that is compatible with inverse images come étale locally from étale charts.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack QuotientStack.Chart Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

open QuotientStack.LisseEtale (chartMap chartMap_comp)

variable {q p : Chart S F}

theorem etale_algHom_of_isIso (f : q ⟶ p) [IsIso f] : f.algHom.toRingHom.Etale := by
  refine .of_bijective
    (Function.bijective_iff_has_inverse.2 ⟨(inv f).algHom, fun a ↦ ?_, fun a ↦ ?_⟩)
  · exact DFunLike.congr_fun (congrArg Hom.algHom (IsIso.inv_hom_id f)) a
  · exact DFunLike.congr_fun (congrArg Hom.algHom (IsIso.hom_inv_id f)) a

/-- Points of a chart, after a map. -/
theorem comap_comp (f : q ⟶ p) {r : Chart S F} (g : p ⟶ r) (T : PrimeSpectrum q.ring) :
    (T.comap f.algHom.toRingHom).comap g.algHom.toRingHom = T.comap (f ≫ g).algHom.toRingHom := rfl

variable (f : q ⟶ p)

/-- The scheme of a chart, with the power of a map. -/
def schemeIso (q : Chart S F) (n : ℤ) : q ≅ (q.scheme n).toChart q.level :=
  have := isIso_toScheme n (p := q) rfl
  asIso (q.toScheme n le_rfl)

/-- A map of charts as a map of schemes. -/
def onSchemes : q.scheme f.power ⟶ p.scheme 0 :=
  ofScheme (f ≫ (schemeIso p 0).hom) (add_zero f.power)

theorem onSchemes_comp :
    (schemeIso q f.power).hom ≫ chartMap (onSchemes f) f.level_le = f ≫ (schemeIso p 0).hom := by
  have h : chartMap (𝟙 _) f.level_le ≫ chartMap (onSchemes f) le_rfl =
      chartMap (onSchemes f) f.level_le := by
    rw [chartMap_comp, Category.id_comp]
  refine (congrArg ((schemeIso q f.power).hom ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ chartMap (onSchemes f) le_rfl)
    (q.toScheme_level f.power le_rfl f.level_le)).trans
      (toScheme_comp (f ≫ (schemeIso p 0).hom) (add_zero f.power))

theorem inv_comp_eq_onSchemes_comp : (schemeIso q f.power).inv ≫ f =
    chartMap (onSchemes f) f.level_le ≫ (schemeIso p 0).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, onSchemes_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable {f} {q₁ p₁ : LisseEtale S F} {a : q₁ ⟶ q.scheme f.power} {b : p₁ ⟶ p.scheme 0}
  {g : q₁ ⟶ p₁} {T : PrimeSpectrum q.ring}

theorem exists_etaleChartMap (ha : LisseEtale.IsEtale a)
    (hT : T.comap (schemeIso q f.power).hom.algHom.toRingHom ∈
      Set.range (PrimeSpectrum.comap a.algHom.toRingHom)) (h : a ≫ onSchemes f = g ≫ b) :
    ∃ (q' : Chart S F) (a' : q' ⟶ q) (e : q' ⟶ q₁.toChart q.level), IsEtale a' ∧
      T ∈ Set.range (PrimeSpectrum.comap a'.algHom.toRingHom) ∧
        e ≫ chartMap a le_rfl ≫ (schemeIso q f.power).inv = a' ∧
          a' ≫ f = (e ≫ chartMap g le_rfl) ≫ chartMap b f.level_le ≫ (schemeIso p 0).inv := by
  let c : q₁.toChart q.level ⟶ q := chartMap a le_rfl ≫ (schemeIso q f.power).inv
  obtain ⟨W, e, he⟩ := exists_etaleChart_iso c (RingHom.Etale.stableUnderComposition _ _
    (etale_algHom_of_isIso (schemeIso q f.power).inv) ha)
  have hl : W.2.1 = q.level := le_antisymm e.hom.level_le e.inv.level_le
  refine ⟨etaleChart q W, etaleChartMap q W, e.hom, ⟨rfl, hl, etale_etaleChartMap W⟩, ?_, he, ?_⟩
  · obtain ⟨U, hU⟩ := hT
    refine ⟨U.comap e.inv.algHom.toRingHom, ?_⟩
    have h₁ : e.inv ≫ etaleChartMap q W = c := (Iso.inv_comp_eq e).2 he.symm
    refine (comap_comp e.inv (etaleChartMap q W) U).trans ?_
    rw [h₁]
    refine (congrArg (PrimeSpectrum.comap (schemeIso q f.power).inv.algHom.toRingHom) hU).trans ?_
    refine (comap_comp (schemeIso q f.power).hom (schemeIso q f.power).inv T).trans ?_
    rw [Iso.hom_inv_id]
    rfl
  · rw [← he, Category.assoc, Category.assoc, Category.assoc, inv_comp_eq_onSchemes_comp,
      ← Category.assoc (chartMap a _), chartMap_comp, h, ← chartMap_comp g b le_rfl f.level_le,
      Category.assoc]

theorem comp_map_op {C D : Type*} [Category* C] [Category* D] (E : C ⥤ D)
    (G : Dᵒᵖ ⥤ ModuleCat.{0} R) {X Y : C} (f : X ⟶ Y) (x : G.obj (op (E.obj Y))) :
    (E.op ⋙ G).map f.op x = G.map (E.map f).op x :=
  rfl

theorem levelSheaf_map_apply (M : WeilSheaf S F R) (l : ℕ) {p q : LisseEtale S F} (a : p ⟶ q)
    (x : M.obj.obj (op (q.toChart l))) :
    (levelSheaf M l).obj.map a.op x = M.obj.map (chartMap a (le_refl l)).op x :=
  comp_map_op (LisseEtale.charts S F l) M.obj a x

/-- The values of a sheaf on charts that is compatible with inverse images come from étale
charts. -/
theorem isGeneratedAlong_of_isCartesian {M : WeilSheaf S F R}
    (hM : ∀ l, IsCartesian S F R (levelSheaf M l)) (f : q ⟶ p) : IsGeneratedAlong M.obj f where
  exists_map_eq T t := by
    obtain ⟨q₁, p₁, a, b, g, s, ha, hb, hT, h, h'⟩ := ((hM q.level (onSchemes f)).sections
      (T.comap (schemeIso q f.power).hom.algHom.toRingHom)).1
        (M.obj.map (schemeIso q f.power).inv.op t)
    obtain ⟨q', a', e, ha', hT', he, he'⟩ := exists_etaleChartMap ha hT h
    refine ⟨q', p₁.toChart q.level, a', chartMap b f.level_le ≫ (schemeIso p 0).inv,
      e ≫ chartMap g le_rfl, s, ha', RingHom.Etale.stableUnderComposition _ _
        (etale_algHom_of_isIso (schemeIso p 0).inv) hb, hT', he', ?_⟩
    have h₁ := (levelSheaf_map_apply M _ a _).symm.trans (h'.trans (levelSheaf_map_apply M _ g s))
    have h₂ := map_map_op M.obj (rfl : e ≫ chartMap g le_rfl = _) s
    have h₃ := map_map_op M.obj (rfl : chartMap a le_rfl ≫ (schemeIso q f.power).inv = _) t
    have h₄ := map_map_op M.obj he t
    rw [← h₂, ← h₁, h₃, h₄]
  exists_map_eq_zero T s hs := by
    let T₀ := T.comap (schemeIso q f.power).hom.algHom.toRingHom
    let c : (p.scheme 0).toChart q.level ⟶ p := chartMap (𝟙 _) f.level_le ≫ (schemeIso p 0).inv
    have hc {r : LisseEtale S F} (u : r ⟶ p.scheme 0) :
        chartMap u le_rfl ≫ c = chartMap u f.level_le ≫ (schemeIso p 0).inv := by
      rw [← Category.assoc, chartMap_comp, Category.comp_id]
    obtain ⟨p₁, b, hb, ⟨Q, hQ⟩, h₀⟩ := ((hM q.level (onSchemes f)).sections T₀).2
      (M.obj.map c.op s)
      ⟨_, 𝟙 _, .id, ⟨T₀, rfl⟩, by
        have h₁ := (map_map_op M.obj (hc (onSchemes f)) s).trans
          ((map_map_op M.obj (inv_comp_eq_onSchemes_comp f) s).symm.trans
            ((congrArg (M.obj.map (schemeIso q f.power).inv.op) hs).trans (map_zero _)))
        rw [levelSheaf_map_apply, h₁]
        exact map_zero _⟩
    obtain ⟨q₁, a, g, U, ha, h, hU, -⟩ := hb.exists_pullback T₀ Q hQ.symm
    obtain ⟨q', a', e, ha', hT', he, he'⟩ := exists_etaleChartMap ha ⟨U, hU⟩ h
    refine ⟨q', p₁.toChart q.level, a', chartMap b f.level_le ≫ (schemeIso p 0).inv,
      e ≫ chartMap g le_rfl, ha', RingHom.Etale.stableUnderComposition _ _
        (etale_algHom_of_isIso (schemeIso p 0).inv) hb, hT', he', ?_⟩
    have h₁ := (levelSheaf_map_apply M _ b _).symm.trans h₀
    have h₂ := map_map_op M.obj (hc b) s
    exact h₂.symm.trans h₁

end FurtherNotions.WebsterWilliamson
