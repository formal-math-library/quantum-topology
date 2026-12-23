/-
The bundle of the spaces `H¹(C, f^* O(-1))` as that of the cohomology of curves.
-/
import Canon.Lemmas.GromovWitten.PointSurface.ObstructionUnique

/-!
# The bundle of the spaces `H¹(C, f^* O(-1))` of stable maps of curves

A stable map `φ` from a complex curve `C` to the projective line has the cohomology space
`H¹(C, φ^* O(-1))`.  With a family of elements of it `φ` gives a point of the bundle of the spaces
`H¹(C, f^* O(-1))` of the stable maps of nodal Riemann surfaces.  The points of the bundle are the
isomorphism classes of such maps with families of elements.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.lineClasses φ`: the space `H¹(C, φ^* O(-1))`.
* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.ofClasses`: the point of the bundle.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.ofClasses_eq_ofClasses_iff`
* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.exists_ofClasses_eq`
-/

open CategoryTheory AlgebraicGeometry Set Function StableMappingClass.Moduli FurtherNotions.StableMap
open FurtherTheory (AnalyticPoints.map)
open RiemannSurface (Biholomorph pullForm_comp pullForm_id pullForm)
open StatementNotions
open StatementNotions.SchemePoints (toHom toHom_injective)
open StatementNotions.GromovWitten (IsStableMap)
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

section

variable {g d : ℕ} {X X' : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ}
  {φ' : X' ⟶ projectiveLine ℂ} {f f' : StableMap g 0 d} {q : f.curve.carrier → analyticPoints X}
  {q' : f'.curve.carrier → analyticPoints X'}

/-- The map of the complex points of an isomorphic morphism. -/
theorem IsPointMap.map_iso (h : IsPointMap φ f q) (e : X ≅ X') (he : e.hom ≫ φ' = φ) :
    IsPointMap φ' f fun x => AnalyticPoints.map e.hom (q x) :=
  ⟨h.isPointSurface.map_iso e, fun x => by
    rw [← h.map_apply, ← he]
    exact toHom_injective (Category.assoc _ _ _)⟩

/-- An isomorphism of the stable maps of complex points comes from the curves. -/
theorem IsPointMap.exists_iso_of_isIso [IsProper X.hom] [IsProper X'.hom]
    (hX : ∀ x, HasAxesChart X.hom x) (hX' : ∀ x, HasAxesChart X'.hom x)
    (h : IsPointMap φ f q) (h' : IsPointMap φ' f' q')
    {b : Biholomorph f.curve.carrier f'.curve.carrier} (hb : IsIso f f' b) :
    ∃ e : X ≅ X', e.hom ≫ φ' = φ ∧ ∀ x, q' (b.toEquiv x) = AnalyticPoints.map e.hom (q x) := by
  obtain ⟨e, he⟩ := h.isPointSurface.exists_iso hX hX' (h'.isPointSurface.comp_biholomorph b hb.1)
  have := isReduced_of_hasAxesChart hX
  refine ⟨e, FurtherNotions.ComplexVariety.map_injective (funext fun p => ?_),
    fun x => toHom_injective (he x).symm⟩
  obtain ⟨x, rfl⟩ := h.isPointSurface.surjective p
  refine Eq.trans ?_ (h.map_apply x).symm
  rw [← hb.2.2, ← h'.map_apply]
  refine toHom_injective ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ φ'.left) (he x)

/-- Every differential is the pull-back of one by an isomorphism of stable maps. -/
theorem IsIso.pullForms_surjective {b : Biholomorph f.curve.carrier f'.curve.carrier}
    (hb : IsIso f f' b) (l : ℤ) : Surjective (hb.pullForms l) := fun θ =>
  ⟨hb.symm.pullForms l θ, Subtype.ext (funext fun c => by
    refine (pullForm_comp b.mdifferentiable_toFun b.mdifferentiable_invFun
      (θ.2.1 c)).symm.trans (.trans ?_ (pullForm_id (θ.2.1 c)))
    exact congrArg (pullForm · _) (funext fun x => b.toEquiv.symm_apply_apply x))⟩

end

/-- An isomorphism of maps to the projective line as one of curves over `ℂ`. -/
def lineIso {φ φ' : Over (projectiveLine ℂ).left} (e : φ ≅ φ') :
    Over.mk (φ.hom ≫ (projectiveLine ℂ).hom) ≅ Over.mk (φ'.hom ≫ (projectiveLine ℂ).hom) :=
  Over.isoMk ((Over.forget _).mapIso e) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (projectiveLine ℂ).hom) (Over.w e.hom)))

theorem lineIso_hom_comp {φ φ' : Over (projectiveLine ℂ).left} (e : φ ≅ φ') :
    (lineIso e).hom ≫ lineHom φ' = lineHom φ :=
  Over.OverMorphism.ext (Over.w e.hom)

variable [∀ X : Scheme.{0}, HasDerivedCategory.{1} X.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] {ι : Type} {g d : ℕ}
  {φ φ' : Over (projectiveLine ℂ).left}

/-- The space `H¹(C, φ^* O(-1))` of a map `φ` from a curve `C` to the projective line. -/
abbrev lineClasses (φ : Over (projectiveLine ℂ).left) : ModuleCat.{0} ℂ :=
  Scheme.Modules.cohomologyModule (Over.mk (φ.hom ≫ (projectiveLine ℂ).hom)).hom
    (pullbackTautologicalLine (lineHom φ).left) 1

/-- The pull-back of classes by an isomorphism of maps to the projective line. -/
def pullClasses (e : φ ≅ φ') : lineClasses φ' →ₗ[ℂ] lineClasses φ :=
  lineCohomologyMap (lineIso e).hom (lineIso_hom_comp e)

/-- The classes of a stable map of curves are the obstructions of the map of its complex points. -/
def IsPointMap.classEquiv (hφ : IsStableMap φ.hom g d) {f : StableMap g 0 d}
    {q : f.curve.carrier → _} (h : IsPointMap (lineHom φ) f q) :
    lineClasses φ ≃ₗ[ℂ] f.Obstruction :=
  haveI : IsProper (Over.mk (φ.hom ≫ (projectiveLine ℂ).hom)).hom := hφ.isProper
  h.obstructionEquiv hφ.exists_etale

namespace ObstructionBundle

/-- A stable map `φ` of a curve `C` with a family of elements of `H¹(C, φ^* O(-1))`, as a point of
the bundle of these spaces. -/
def ofClasses (hφ : IsStableMap φ.hom g d) (v : ι → lineClasses φ) : ObstructionBundle ι g 0 d :=
  .mk fun i => (exists_isPointMap (φ := lineHom φ) hφ).choose_spec.choose_spec.classEquiv hφ (v i)

/-- Isomorphic maps with elements that correspond to each other give the same point. -/
theorem mk_classEquiv_pullClasses (hφ : IsStableMap φ.hom g d) (hφ' : IsStableMap φ'.hom g d)
    (e : φ ≅ φ') {f f' : StableMap g 0 d} {q q'} (h : IsPointMap (lineHom φ) f q)
    (h' : IsPointMap (lineHom φ') f' q') (v : ι → lineClasses φ') :
    mk (fun i => h.classEquiv hφ (pullClasses e (v i))) = mk fun i => h'.classEquiv hφ' (v i) := by
  have : IsProper (Over.mk (φ.hom ≫ (projectiveLine ℂ).hom)).hom := hφ.isProper
  have : IsProper (Over.mk (φ'.hom ≫ (projectiveLine ℂ).hom)).hom := hφ'.isProper
  obtain ⟨b, hb, hqb⟩ :=
    (h.isPointSurface.map_iso (lineIso e)).exists_biholomorph h'.isPointSurface
  have hbi : IsIso f f' b := ⟨hb, fun i => i.elim0, fun x => lineSphere.injective (by
    rw [← h'.map_apply, hqb, ← h.map_apply, ← lineIso_hom_comp e]
    exact toHom_injective (Category.assoc _ _ _))⟩
  exact Quotient.sound ⟨b, hbi, fun i θ => h.obstructionEquiv_lineCohomologyMap hφ.exists_etale
    hφ'.exists_etale h' (lineIso e) (lineIso_hom_comp e) hbi hqb (v i) θ⟩

/-- **The point of the bundle** is given by the map of complex points, whichever is taken. -/
theorem ofClasses_eq_mk (hφ : IsStableMap φ.hom g d) {f : StableMap g 0 d} {q}
    (h : IsPointMap (lineHom φ) f q) (v : ι → lineClasses φ) :
    ofClasses hφ v = mk fun i => h.classEquiv hφ (v i) := by
  have h₀ := (exists_isPointMap (φ := lineHom φ) hφ).choose_spec.choose_spec
  exact (mk_classEquiv_pullClasses hφ hφ (Iso.refl φ) h₀ h₀ v).symm.trans
    (mk_classEquiv_pullClasses hφ hφ (Iso.refl φ) h₀ h v)

/-- **Two stable maps with elements give the same point** exactly when they are isomorphic. -/
theorem ofClasses_eq_ofClasses_iff (hφ : IsStableMap φ.hom g d) (hφ' : IsStableMap φ'.hom g d)
    {v : ι → lineClasses φ} {v' : ι → lineClasses φ'} :
    ofClasses hφ v = ofClasses hφ' v' ↔ ∃ e : φ ≅ φ', ∀ i, pullClasses e (v' i) = v i := by
  have : IsProper (Over.mk (φ.hom ≫ (projectiveLine ℂ).hom)).hom := hφ.isProper
  have : IsProper (Over.mk (φ'.hom ≫ (projectiveLine ℂ).hom)).hom := hφ'.isProper
  have h := (exists_isPointMap (φ := lineHom φ) hφ).choose_spec.choose_spec
  have h' := (exists_isPointMap (φ := lineHom φ') hφ').choose_spec.choose_spec
  refine ⟨fun hv => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨b, hb, hv⟩ := Quotient.exact hv
    obtain ⟨e, he, hqb⟩ := h.exists_iso_of_isIso hφ.exists_etale hφ'.exists_etale h' hb
    refine ⟨Over.isoMk ((Over.forget (Spec (CommRingCat.of ℂ))).mapIso e)
      (congrArg CommaMorphism.left he), fun i => (h.classEquiv hφ).injective
        (LinearMap.ext fun θ => ?_)⟩
    obtain ⟨θ, rfl⟩ := hb.pullForms_surjective 1 θ
    exact (h.obstructionEquiv_lineCohomologyMap hφ.exists_etale hφ'.exists_etale h' _ _ hb hqb
      (v' i) θ).trans (hv i θ).symm
  · refine (congrArg _ (funext fun i => ?_)).trans (mk_classEquiv_pullClasses hφ hφ' e h h' v')
    rw [he]

/-- **Every point of the bundle** is that of a stable map of curves with elements. -/
theorem exists_ofClasses_eq (x : ObstructionBundle ι g 0 d) :
    ∃ (φ : Over (projectiveLine ℂ).left) (hφ : IsStableMap φ.hom g d) (v : ι → lineClasses φ),
      ofClasses hφ v = x := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨X, φ, q, hφ, hq⟩ := exists_isStableMap f
  have h := hq.map_iso (φ' := lineHom (Over.mk φ.left)) (Over.isoMk (Iso.refl _))
    (Over.OverMorphism.ext (Category.id_comp _))
  exact ⟨Over.mk φ.left, hφ, fun i => (h.classEquiv hφ).symm (v i), (ofClasses_eq_mk _ h _).trans
    (congrArg _ (funext fun i => (h.classEquiv hφ).apply_symm_apply (v i)))⟩

end ObstructionBundle

end GromovWitten.FixedMaps.StableMap
