import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterPullback
import Canon.Lemmas.LanglandsStatement.Whittaker.PointValues

/-!
# Sections of the line of a character as functions on a chart

A section of a torsor over an affine open turns the sections of the line of a character over this
open into the functions on it. So a section over the intersection of two charts is a difference of
sections over the charts when its value is a difference of functions for the transition.

## Main results

* `LanglandsStatement.bijective_valueAt_lineFunction`: the sections.
* `LanglandsStatement.valueAt_sectionRes_left`, `LanglandsStatement.valueAt_sectionRes_right`: their
  restrictions to an intersection.
* `LanglandsStatement.exists_sub_eq_of_mem_range`: the differences.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.SplitTorus ClassicalLanglands ClassicalLanglands.CurveBridge HopfAlgebra
open BunUnipotent BunUnipotent.Cospan

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.torusGroup C} {α : X}

/-- The function of a section of the line of `α` is twisted by `α`. -/
theorem isCrossed_lineFunction {U : C.left.Opens}
    (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    F.IsCrossed (AddMonoidAlgebra.single α 1) 0 U (lineFunction s) := by
  have h := (SplitTorus.mem_equivariantSections_lineVector_iff F U α (lineFunction s)).1
    (tmul_lineFunction s ▸ (show equivariantSections C.hom F.proj.left F.schemeAct
      F.schemeAct_proj (FDComod.character k α) U from s).2)
  unfold SchemeTorsor.IsCrossed
  rw [map_zero, add_zero]
  exact h.symm

omit [IsAlgClosed k] in
/-- The chart of an affine open lies in it. -/
theorem top_le_preimage {U : C.left.Opens} {hU : IsAffineOpen U}
    {j : affineBase (chartAlg C.hom U) ⟶ C} (hj : j = chartι hU) : ⊤ ≤ j.left ⁻¹ᵁ U :=
  hj ▸ fun x _ ↦ hU.range_fromSpec.le ⟨x, rfl⟩

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The value of a function of the base at a section over an affine open is the function. -/
theorem valueAt_toTotal {G : Type u} [CommRing G] [HopfAlgebra k G] {E : SchemeTorsor
    ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) C} {U : C.left.Opens}
    (hU : IsAffineOpen U) {σ : affineBase (chartAlg C.hom U) ⟶ E.tot} (hσ : σ ≫ E.proj = chartι hU)
    (hx : ⊤ ≤ (σ ≫ E.proj).left ⁻¹ᵁ U) (o : Γ(C.left, U)) :
    valueAt σ hx (SquareRoot.toTotal C.hom E.proj.left U o) = o := by
  have h : SquareRoot.toTotal C.hom E.proj.left U o =
      overMap E.proj.left rfl (W' := E.proj.left ⁻¹ᵁ U) le_rfl o :=
    congrArg (fun φ ↦ φ.hom o) (Scheme.Hom.app_eq_appLE E.proj.left (U := U))
  have key {g : Spec Γ(C.left, U) ⟶ C.left} (hg : g = hU.fromSpec) (e : ⊤ ≤ g ⁻¹ᵁ U) :
      g.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(C.left, U)).inv := by
    subst hg
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
  refine (congrArg (valueAt σ hx) h).trans ((BunG.specPullback_overMap o).trans ?_)
  refine (BunG.bijective_toSpecSections_algebra (k := k)).1
    ((BunG.toSpecSections_specPullback _).trans ?_)
  exact congrArg (fun φ ↦ φ.hom o) (key (congrArg CommaMorphism.left hσ) hx)

/-- The values of sections of the line of `α` are linear over the functions. -/
theorem valueAt_lineFunction_smul {U : C.left.Opens} (hU : IsAffineOpen U)
    {σ : affineBase (chartAlg C.hom U) ⟶ F.tot} (hσ : σ ≫ F.proj = chartι hU)
    (hx : ⊤ ≤ (σ ≫ F.proj).left ⁻¹ᵁ U) (o : Γ(C.left, U))
    (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    valueAt σ hx (lineFunction (o • s)) =
      (show chartAlg C.hom U from o) * valueAt σ hx (lineFunction s) := by
  rw [lineFunction_smul, map_mul, valueAt_toTotal hU hσ]

/-- **Sections of the line of `α` over an affine open are the functions on it**, by their values at
a section of the torsor. -/
theorem bijective_valueAt_lineFunction {U : C.left.Opens} (hU : IsAffineOpen U)
    (σ : affineBase (chartAlg C.hom U) ⟶ F.tot) (hσ : σ ≫ F.proj = chartι hU)
    (hx : ⊤ ≤ (σ ≫ F.proj).left ⁻¹ᵁ U) :
    Function.Bijective fun s : Γ(F.associatedBundle (FDComod.character k α), U) ↦
      valueAt σ hx (lineFunction s) := by
  let L := F.associatedBundle (FDComod.character k α)
  have hσ' : (openToChart hU ≫ σ) ≫ F.proj = openι U :=
    (Category.assoc _ _ _).trans ((congrArg (openToChart hU ≫ ·) hσ).trans (openToChart_chartι hU))
  obtain ⟨g, hg, -⟩ := SplitTorus.existsUnique_translation_section F _ hσ'
  let e : Γ(L, U) := ⟨_, SplitTorus.frameFun_tmul_mem F hσ' hg α⟩
  have ht : Function.Bijective fun o : Γ(C.left, U) ↦ o • e := by
    have h := SplitTorus.isTrivializingSection_frame F hσ' hg α U le_rfl
    rwa [show L.presheaf.map _ e = e from Scheme.Modules.sectionRes_self L e] at h
  obtain ⟨v, hv⟩ : IsUnit (valueAt σ hx (lineFunction e)) := by
    refine IsUnit.map _ ?_
    rw [lineFunction_eq (a := SplitTorus.frameFun F g (-α)) rfl]
    exact IsUnit.of_mul_eq_one (SplitTorus.frameFun F g α)
      ((mul_comm _ _).trans (SplitTorus.charFun_mul_neg g α))
  refine (Function.Bijective.of_comp_iff _ ht).1 ?_
  rw [show (fun s ↦ valueAt σ hx (lineFunction s)) ∘ (fun o : Γ(C.left, U) ↦ o • e) =
    fun o : chartAlg C.hom U ↦ o * (v : chartAlg C.hom U) from funext fun o ↦
      (valueAt_lineFunction_smul hU hσ hx o e).trans (congrArg (o * ·) hv.symm)]
  exact Units.mulRight_bijective v

variable {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
  (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
  (c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
    (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)

/-- The value on the intersection of two charts of a section over the first one. -/
theorem valueAt_sectionRes_left
    (hx : ⊤ ≤ ((affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) ≫
      F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁))
    (hx₀ : ⊤ ≤ (c.sect₀ ≫ F.proj).left ⁻¹ᵁ U₀)
    (q : Γ(F.associatedBundle (FDComod.character k α), U₀)) :
    valueAt (affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) hx
        (lineFunction (Scheme.Modules.sectionRes _ inf_le_left q)) =
      chartAlgRes C.hom inf_le_left (valueAt c.sect₀ hx₀ (lineFunction q)) := by
  rw [lineFunction_res, valueAt_totalRes (hx := fun x _ ↦ (hx trivial).1)]
  exact valueAt_comp _ _ _

/-- The value on the intersection of two charts of a section over the second one. -/
theorem valueAt_sectionRes_right
    (hx : ⊤ ≤ ((affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) ≫
      F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁))
    (hx₁ : ⊤ ≤ (c.sect₁ ≫ F.proj).left ⁻¹ᵁ U₁)
    (q : Γ(F.associatedBundle (FDComod.character k α), U₁)) :
    valueAt (affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) hx
        (lineFunction (Scheme.Modules.sectionRes _ inf_le_right q)) =
      c.point (Multiplicative.ofAdd α) *
        chartAlgRes C.hom inf_le_right (valueAt c.sect₁ hx₁ (lineFunction q)) := by
  let y₀ := affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀
  let y₁ := affineMap (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) ≫ c.sect₁
  let β := AddMonoidAlgebra.lift k (chartAlg C.hom (U₀ ⊓ U₁)) X c.point
  have hy : lift y₀ (algHomEquivSpec β) ≫ F.act = y₁ := c.transition.symm
  have hy₁ : ⊤ ≤ (y₁ ≫ F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁) := by
    have h : y₁ ≫ F.proj = y₀ ≫ F.proj :=
      (congrArg (· ≫ F.proj) hy.symm).trans (F.lift_act_proj y₀ (algHomEquivSpec β))
    rw [h]
    exact hx
  have e₁ : valueAt y₁ hy₁ (lineFunction (Scheme.Modules.sectionRes _ inf_le_right q)) =
      chartAlgRes C.hom inf_le_right (valueAt c.sect₁ hx₁ (lineFunction q)) := by
    rw [lineFunction_res, valueAt_totalRes (hx := fun x _ ↦ (hy₁ trivial).2)]
    exact valueAt_comp _ _ _
  have e₂ := (isCrossed_lineFunction (Scheme.Modules.sectionRes _ inf_le_right q)).valueAt_act
    (x := y₀) (hx := hx) β (by rw [hy]; exact hy₁)
  rw [valueAt_congr hy hy₁, e₁, map_zero, add_zero] at e₂
  have hβ : β (AddMonoidAlgebra.single α 1) = c.point (Multiplicative.ofAdd α) :=
    (AddMonoidAlgebra.lift_single ..).trans (one_smul _ _)
  rw [← e₂, hβ, mul_comm]

include hc₀ in
/-- The section of the torsor on the first chart gives one on the intersection. -/
theorem sect₀_res_proj : (affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) ≫
    F.proj = chartι h₀₁ := by
  rw [Category.assoc, c.sect₀_proj, hc₀]
  exact chartRes_chartι h₀ h₀₁ inf_le_left

include h₀₁ hc₀ hc₁ in
/-- A section over the intersection of two charts is a Čech difference if its value is. -/
theorem exists_sub_eq_of_mem_range (q : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁))
    (hx : ⊤ ≤ ((affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) ≫
      F.proj).left ⁻¹ᵁ (U₀ ⊓ U₁))
    (hq : valueAt (affineMap (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) ≫ c.sect₀) hx
        (lineFunction q) ∈
      LinearMap.range (lineDifference (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
        (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) (c.point (Multiplicative.ofAdd α)))) :
    ∃ q₀ q₁, Scheme.Modules.sectionRes _ inf_le_left q₀ -
      Scheme.Modules.sectionRes _ inf_le_right q₁ = q := by
  obtain ⟨⟨p₀, p₁⟩, hp⟩ := hq
  have hs₀ : c.sect₀ ≫ F.proj = chartι h₀ := c.sect₀_proj.trans hc₀
  have hs₁ : c.sect₁ ≫ F.proj = chartι h₁ := c.sect₁_proj.trans hc₁
  obtain ⟨q₀, hq₀⟩ := (bijective_valueAt_lineFunction (α := α) h₀ _ hs₀ (top_le_preimage hs₀)).2 p₀
  obtain ⟨q₁, hq₁⟩ := (bijective_valueAt_lineFunction (α := α) h₁ _ hs₁ (top_le_preimage hs₁)).2 p₁
  have hs := sect₀_res_proj h₀ h₀₁ c hc₀
  refine ⟨q₀, q₁, (bijective_valueAt_lineFunction (α := α) h₀₁ _ hs hx).1 ?_⟩
  change valueAt _ hx (lineFunction (_ - _)) = valueAt _ hx (lineFunction q)
  rw [lineFunction_sub, map_sub, valueAt_sectionRes_left c hx (top_le_preimage hs₀),
    valueAt_sectionRes_right c hx (top_le_preimage hs₁), ← hp]
  exact (congrArg₂ (fun a b ↦ chartAlgRes C.hom inf_le_left a - c.point (Multiplicative.ofAdd α) *
    chartAlgRes C.hom inf_le_right b) hq₀ hq₁).trans (sub_eq_add_neg _ _)

end LanglandsStatement
