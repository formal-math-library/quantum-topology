import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.EtaleSchemes
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# The étale schemes over a chart

The charts over a chart of a quotient stack are schemes over its scheme, with a level, and the maps
over the chart are the maps of schemes. So the étale schemes over the chart are a full subcategory.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.liftMap`: the map over a chart with given functions.
* `FurtherNotions.WebsterWilliamson.smallCharts p`: the étale schemes over the chart `p`.
* `FurtherNotions.WebsterWilliamson.exists_etaleChart_iso`: the charts with étale functions over `p`.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack QuotientStack.Chart

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q r : Chart S F}

/-- Maps of charts are equal, if their functions and their composites with a map are. -/
theorem hom_ext_of_comp {f g : r ⟶ q} (c : q ⟶ p) (h : f.algHom = g.algHom) (h' : f ≫ c = g ≫ c) :
    f = g := by
  refine Hom.ext h (add_right_cancel (congrArg Hom.power h')) ?_
  have h₁ := congrArg Hom.translation h'
  rw [translation_comp, translation_comp, h] at h₁
  exact mul_left_cancel h₁

section Lift

variable (c : q ⟶ p) (f : r ⟶ p) (ψ : q.ring →+* r.ring) (hψ : ∀ x, ψ (c.algHom x) = f.algHom x)
  (h : r.level ≤ q.level)

/-- The functions of a map over a chart. -/
def liftFunctions : q.ring →ₐ[k] r.ring :=
  ⟨ψ, fun x ↦ by rw [← c.algHom.commutes]; exact (hψ _).trans (f.algHom.commutes x)⟩

/-- The map over a chart with given functions. -/
def liftMap : r ⟶ q :=
  .mk (liftFunctions c f ψ hψ) (f.power - c.power) (fun x ↦ by
    have h₁ := c.algHom_frobenius ((frobenius k F ^ (f.power - c.power)) x)
    rw [← AlgEquiv.mul_apply, ← zpow_add, add_sub_cancel] at h₁
    rw [← h₁]
    exact (hψ _).trans (f.algHom_frobenius x))
    ((mapGroup (liftFunctions c f ψ hψ) c.translation)⁻¹ * f.translation) (by
    have h₁ : (liftFunctions c f ψ hψ).comp c.algHom = f.algHom := AlgHom.ext hψ
    rw [mul_smul, f.translation_smul, inv_smul_eq_iff, ← mapPoint_smul, c.translation_smul,
      ← mapPoint_comp, h₁]) h

theorem liftMap_comp : liftMap c f ψ hψ h ≫ c = f :=
  Hom.ext (AlgHom.ext hψ) (sub_add_cancel _ _) (mul_inv_cancel_left _ _)

end Lift

/-- A map of charts with bijective functions is an isomorphism, if it keeps the level. -/
theorem isIso_of_bijective_algHom (f : q ⟶ p) (hf : Function.Bijective f.algHom)
    (h : p.level ≤ q.level) : IsIso f := by
  let e : p.ring ≃ₐ[k] q.ring := AlgEquiv.ofBijective f.algHom hf
  let g : p ⟶ q := liftMap f (𝟙 p) e.symm.toRingHom e.symm_apply_apply h
  have hg : g ≫ f = 𝟙 p := liftMap_comp _ _ _ _ _
  refine ⟨g, hom_ext_of_comp f (AlgHom.ext e.apply_symm_apply) ?_, hg⟩
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

variable (p) in
/-- The chart of an étale scheme over a chart. -/
def etaleChart (Z : EtaleSchemes p.ring p.level) : Chart S F :=
  .mk (p.ofEtale Z.ring).ring (p.ofEtale Z.ring).point (p.ofEtale Z.ring).isSmooth Z.2

variable (p) in
/-- The map from an étale scheme over a chart. -/
def etaleChartMap (Z : EtaleSchemes p.ring p.level) : etaleChart p Z ⟶ p :=
  .mk (p := etaleChart p Z) (p.ofEtaleMap Z.ring).algHom 0 (p.ofEtaleMap Z.ring).algHom_frobenius 1
    (p.ofEtaleMap Z.ring).translation_smul Z.2.2

theorem etale_etaleChartMap (Z : EtaleSchemes p.ring p.level) :
    (etaleChartMap p Z).algHom.toRingHom.Etale :=
  (RingHom.etale_algebraMap (R := p.ring) (S := Z.ring)).2 inferInstance

/-- A map of étale schemes over a chart. -/
def etaleMap {Z Z' : EtaleSchemes p.ring p.level} (g : Z ⟶ Z') : etaleChart p Z ⟶ etaleChart p Z' :=
  liftMap (etaleChartMap p Z') (etaleChartMap p Z) (EtaleSchemes.functions g).toRingHom
    (EtaleSchemes.functions g).commutes g.2.le

theorem etaleMap_comp {Z Z' : EtaleSchemes p.ring p.level} (g : Z ⟶ Z') :
    etaleMap g ≫ etaleChartMap p Z' = etaleChartMap p Z :=
  liftMap_comp _ _ _ _ _

variable (p) in
/-- The étale schemes over a chart. -/
def smallCharts : EtaleSchemes p.ring p.level ⥤ Over p where
  obj Z := Over.mk (etaleChartMap p Z)
  map g := Over.homMk (etaleMap g) (etaleMap_comp g)
  map_id Z := Over.OverMorphism.ext (hom_ext_of_comp (etaleChartMap p Z) rfl
    ((etaleMap_comp _).trans (Category.id_comp _).symm))
  map_comp {_ _ Z''} g g' := Over.OverMorphism.ext (hom_ext_of_comp (etaleChartMap p Z'') rfl
    ((etaleMap_comp _).trans ((Category.assoc _ _ _).trans ((congrArg (etaleMap g ≫ ·)
      (etaleMap_comp g')).trans (etaleMap_comp g))).symm))

instance : (smallCharts p).Faithful where
  map_injective h := EtaleSchemes.hom_ext (AlgHom.ext fun x ↦ congr(($h).left.algHom x))

instance : (smallCharts p).Full where
  map_surjective {Z Z'} f := by
    let φ : Z'.ring →ₐ[p.ring] Z.ring :=
      ⟨f.left.algHom.toRingHom, fun c ↦ congr($(Over.w f).algHom c)⟩
    exact ⟨EtaleSchemes.homMk φ f.left.level_le, Over.OverMorphism.ext
      (hom_ext_of_comp (etaleChartMap p Z') rfl ((etaleMap_comp _).trans (Over.w f).symm))⟩

/-- A chart with an étale map of functions to a chart `p` is an étale scheme over `p`. -/
theorem exists_etaleChart_iso (f : q ⟶ p) (hf : f.algHom.toRingHom.Etale) :
    ∃ (Z : EtaleSchemes p.ring p.level) (e : etaleChart p Z ≅ q),
      e.hom ≫ f = etaleChartMap p Z := by
  let : Algebra p.ring q.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Etale p.ring q.ring := hf
  let Z : EtaleSchemes p.ring p.level := .of q.ring ⟨q.level, f.level_le⟩
  let a : q ⟶ etaleChart p Z :=
    liftMap (etaleChartMap p Z) f (RingHom.id q.ring) (fun _ ↦ rfl) le_rfl
  have : IsIso a := isIso_of_bijective_algHom a Function.bijective_id le_rfl
  exact ⟨Z, (asIso a).symm, (IsIso.inv_comp_eq a).2 (liftMap_comp _ _ _ _ _).symm⟩

/-- An étale map to an étale scheme over a chart comes from a map of étale schemes. -/
theorem exists_etaleMap {Z : EtaleSchemes p.ring p.level} (f : q ⟶ etaleChart p Z)
    (hf : f.algHom.toRingHom.Etale) : ∃ (Z' : EtaleSchemes p.ring p.level) (g : Z' ⟶ Z)
      (e : etaleChart p Z' ≅ q), e.hom ≫ f = etaleMap g := by
  obtain ⟨Z', e, he⟩ := exists_etaleChart_iso (f ≫ etaleChartMap p Z)
    (RingHom.Etale.stableUnderComposition _ _ (etale_etaleChartMap Z) hf)
  obtain ⟨g, hg⟩ := (smallCharts p).map_surjective (X := Z') (Y := Z)
    (Over.homMk (e.hom ≫ f) ((Category.assoc _ _ _).trans he))
  exact ⟨Z', g, e, congr(($hg).left).symm⟩

end FurtherNotions.WebsterWilliamson
