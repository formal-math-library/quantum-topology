/-
Regular functions and limits at complex points of a quotient.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ComplexPoints
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Functions at complex points of the quotient

Let charts modulo a group cover a stack over the complex numbers, and let a scheme be glued from
their quotients.  The functions on the quotient of a chart are the invariants of the chart.  So its
complex points are determined by the values of the invariants, and they converge exactly when these
values do.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.evalHom_point`: the functions at complex points.
* `AlgebraicGeometry.QuotientCharts.Quotient.point_eq_iff`: points of a chart with one image.
* `AlgebraicGeometry.QuotientCharts.Quotient.tendsto_point`: limits.
-/

noncomputable section

open CategoryTheory Filter RightComodule StatementNotions.SchemePoints Topology

namespace AlgebraicGeometry.QuotientCharts.Quotient

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type*} [Category Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type} {A : QuotientCharts H π ι} (Q : A.Quotient)

/-- The open part of the scheme that is the quotient of a chart. -/
def chartOpen (i : ι) : Q.pt.left.Opens :=
  Q.chartMap i ''ᵁ ⊤

/-- The quotient of a chart is affine. -/
theorem isAffineOpen_chartOpen (i : ι) : IsAffineOpen (Q.chartOpen i) :=
  (isAffineOpen_top _).image_of_isOpenImmersion _

/-- The functions on the quotient of a chart are the invariants. -/
def chartFunctions (i : ι) : A.invariants i ≃+* Γ(Q.pt.left, Q.chartOpen i) :=
  ((Scheme.ΓSpecIso (.of (A.invariants i))).symm ≪≫
    ((Q.chartMap i).appIso ⊤).symm).commRingCatIsoToRingEquiv

/-- The points of a chart lie over its quotient. -/
theorem point_mem_pointsIn (i : ι) (x : A.B i →ₐ[ℂ] ℂ) : Q.point i x ∈ pointsIn (Q.chartOpen i) :=
  mem_pointsIn_iff.2 ⟨_, trivial, rfl⟩

/-- The invariants are the functions at complex points. -/
theorem evalHom_point {i : ι} (x : A.B i →ₐ[ℂ] ℂ) (b : A.invariants i) :
    evalHom (Q.point i x) (Q.point_mem_pointsIn i x) (Q.chartFunctions i b) = x b := by
  let φ : CommRingCat.of (A.invariants i) ⟶ .of ℂ :=
    CommRingCat.ofHom (x.comp (A.invariants i).val).toRingHom
  have key : (Scheme.ΓSpecIso (.of (A.invariants i))).inv ≫ ((Q.chartMap i).appIso ⊤).inv ≫
      (Spec.map φ ≫ Q.chartMap i).appLE (Q.chartMap i ''ᵁ ⊤) ⊤ (Q.point_mem_pointsIn i x) ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom = φ := by
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) (Q.chartMap i) _ ⊤ ⊤
      (Scheme.Hom.preimage_image_eq _ _).ge le_top, ← Scheme.Hom.appIso_hom', Category.assoc,
      Iso.inv_hom_id_assoc]
    have h : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := Scheme.Hom.appLE_eq_app _
    rw [h, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact congr($key b)

/-- **Points of a chart with one image** have the same values at the invariants. -/
theorem point_eq_iff {i : ι} {x y : A.B i →ₐ[ℂ] ℂ} :
    Q.point i x = Q.point i y ↔ ∀ f ∈ (A.coaction i).invariants, x f = y f := by
  refine ⟨fun h f hf => ?_, fun h => ?_⟩
  · have h₁ : ∀ p (hp : p ∈ pointsIn (Q.chartOpen i)), p = Q.point i x →
        evalHom p hp (Q.chartFunctions i ⟨f, hf⟩) = x f := by
      rintro _ - rfl
      exact Q.evalHom_point x ⟨f, hf⟩
    rw [← h₁ _ (Q.point_mem_pointsIn i y) h.symm]
    exact Q.evalHom_point y ⟨f, hf⟩
  · have h₁ : x.comp (A.invariants i).val = y.comp (A.invariants i).val :=
      AlgHom.ext fun f => h f f.2
    exact Subtype.ext congr((algHomEquivSpec $h₁ ≫ Q.chart i).left)

/-- **Limits of points of a chart**: the invariants converge. -/
theorem tendsto_point {i : ι} {X : Type*} {F : Filter X} {f : X → A.B i →ₐ[ℂ] ℂ}
    {x : A.B i →ₐ[ℂ] ℂ} : Tendsto (fun t => Q.point i (f t)) F (𝓝 (Q.point i x)) ↔
      ∀ b ∈ (A.coaction i).invariants, Tendsto (fun t => f t b) F (𝓝 (x b)) := by
  refine ⟨fun h b hb => ?_, fun h => ?_⟩
  · have h₁ := ((continuous_evalHom (Q.chartFunctions i ⟨b, hb⟩)).tendsto
      ⟨Q.point i x, Q.point_mem_pointsIn i x⟩).comp (tendsto_subtype_rng.2 h :
        Tendsto (fun t => (⟨Q.point i (f t), Q.point_mem_pointsIn i (f t)⟩ :
          pointsIn (Q.chartOpen i))) F _)
    simpa only [Function.comp_def, evalHom_point] using h₁
  · refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
    rintro _ ⟨V, g, O, hO, rfl⟩ ⟨hV, hg⟩
    obtain ⟨a, b, hb, hab⟩ := StatementNotions.exists_eq_div (Q.isAffineOpen_chartOpen i) g
      (Q.point_mem_pointsIn i x) hV
    obtain ⟨a, rfl⟩ := (Q.chartFunctions i).surjective a
    obtain ⟨b, rfl⟩ := (Q.chartFunctions i).surjective b
    obtain ⟨_, hx⟩ := hab _ (Q.point_mem_pointsIn i x) hb
    rw [evalHom_point] at hb
    rw [evalHom_point, evalHom_point] at hx
    filter_upwards [((h a a.2).div (h b b.2) hb).eventually_mem (hO.mem_nhds (hx ▸ hg)),
      (h b b.2).eventually_ne hb] with t ht hbt
    obtain ⟨hV', e⟩ := hab _ (Q.point_mem_pointsIn i (f t)) (by rwa [evalHom_point])
    rw [evalHom_point, evalHom_point] at e
    exact ⟨hV', (congrArg (· ∈ O) e).mpr ht⟩

end AlgebraicGeometry.QuotientCharts.Quotient
