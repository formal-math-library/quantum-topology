import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints

/-!
# Values of functions at the rational points of the projective line

The coordinate of a chart of the projective line takes all values, while a global function takes one
value at all rational points.

## Main definitions

* `AlgebraicGeometry.projectiveLine.analyticChartPoint`: the rational point of a chart with a given
  coordinate.

## Main results

* `AlgebraicGeometry.projectiveLine.exists_evalHom_analyticChartPoint`: the coordinate of a chart.
* `AlgebraicGeometry.projectiveLine.exists_forall_evalHom_eq`: global functions are constant.
-/

open CategoryTheory MvPolynomial StatementNotions.SchemePoints

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry

/-- Extending a function from an open subscheme `X` to its image in `Y` and pulling it back along a
map that factors through `X` is pulling it back from `X`. -/
theorem appIso_inv_comp_appLE {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (g : Z ⟶ X)
    (h : ⊤ ≤ (g ≫ f) ⁻¹ᵁ (f ''ᵁ ⊤)) :
    (f.appIso ⊤).inv ≫ (g ≫ f).appLE (f ''ᵁ ⊤) ⊤ h = g.appTop := by
  rw [← Scheme.Hom.appLE_comp_appLE g f (f ''ᵁ ⊤) ⊤ ⊤ (f.preimage_image_eq ⊤).ge le_top,
    Scheme.Hom.appIso_inv_appLE_assoc]
  simpa [Scheme.Hom.appLE] using Category.comp_id (Scheme.Hom.app g ⊤)

variable {k : Type u} [Field k] [TopologicalSpace k]

/-- An element of the ring of an affine chart is a function on an open set, whose value at a point
of the chart is the value of the element. -/
theorem exists_evalHom_chart {Y : Over (Spec (CommRingCat.of k))} {R : Type u} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ Y.left) [IsOpenImmersion f] (r : R) :
    ∃ (V : Y.left.Opens) (s : Γ(Y.left, V)), ∀ (q : analyticPoints Y) (e : R →+* k),
      toHom q = Spec.map (CommRingCat.ofHom e) ≫ f → ∃ h : q ∈ pointsIn V, evalHom q h s = e r := by
  refine ⟨f ''ᵁ ⊤, (f.appIso ⊤).inv ((Scheme.ΓSpecIso (.of R)).inv r), fun q e hq => ?_⟩
  have hV : q ∈ pointsIn (f ''ᵁ ⊤) := by
    refine mem_pointsIn_iff.2 ?_
    rw [basePoint, hq]
    exact ⟨_, trivial, rfl⟩
  refine ⟨hV, ?_⟩
  have h1 : (f.appIso ⊤).inv ≫ (toHom q).appLE (f ''ᵁ ⊤) ⊤ (le_preimage hV) =
      (Spec.map (CommRingCat.ofHom e)).appTop := by
    simpa only [hq] using
      appIso_inv_comp_appLE f (Spec.map (CommRingCat.ofHom e)) (hq ▸ le_preimage hV)
  have h2 : (Scheme.ΓSpecIso (.of R)).inv ≫ ((f.appIso ⊤).inv ≫
      (toHom q).appLE (f ''ᵁ ⊤) ⊤ (le_preimage hV)) ≫ (Scheme.ΓSpecIso (.of k)).hom =
        CommRingCat.ofHom e := by
    rw [h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congr($h2 r)

namespace projectiveLine

variable (k)

/-- The rational point of a chart with coordinate `c`. -/
def analyticChartPoint (i : Fin 2) (c : k) : analyticPoints (projectiveLine k) :=
  ⟨chartPoint k i c, (chartPoint_hom k i c).trans (by simp)⟩

/-- The coordinate of a chart is a function on an open set: its value at the point with coordinate
`c` is `c`. -/
theorem exists_evalHom_analyticChartPoint (i : Fin 2) :
    ∃ (V : (projectiveLine k).left.Opens) (s : Γ((projectiveLine k).left, V)),
      ∀ c : k, ∃ h : analyticChartPoint k i c ∈ pointsIn V,
        evalHom (analyticChartPoint k i c) h s = c := by
  obtain ⟨V, s, h⟩ := exists_evalHom_chart (chart k i) (X 0)
  refine ⟨V, s, fun c => ?_⟩
  obtain ⟨h1, h2⟩ := h (analyticChartPoint k i c) (eval fun _ => c) rfl
  exact ⟨h1, h2.trans (eval_X _)⟩

/-- A global function has one value at all rational points. -/
theorem exists_forall_evalHom_eq (s : Γ((projectiveLine k).left, ⊤)) :
    ∃ c : k, ∀ (q : analyticPoints (projectiveLine k)) (h : q ∈ pointsIn ⊤),
      evalHom q h s = c := by
  obtain ⟨t, rfl⟩ := (bijective_appTop k).2 s
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom t, fun q h => ?_⟩
  have e := DFunLike.congr_fun (evalHom_comp_constHom q h) ((Scheme.ΓSpecIso (.of k)).hom t)
  refine Eq.trans (congrArg (evalHom q h) ?_) e
  have h1 : (projectiveLine k).hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = (projectiveLine k).hom.appTop :=
    Scheme.Hom.appLE_eq_app _
  change _ = ((projectiveLine k).hom.appLE ⊤ ⊤ (le_preimage_top ⊤)).hom
    ((Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom t))
  rw [h1]
  exact congrArg _ congr($((Scheme.ΓSpecIso (.of k)).hom_inv_id) t).symm

end projectiveLine

end AlgebraicGeometry
