/-
The pull back of the tautological line and of its cohomology.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffineClass
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomology
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalBaseChange

/-!
# The pull back of the cohomology of the tautological line

Let `g` be a morphism from `X'` to `X` over the projective line, for maps `φ'` and `φ`.  The pull
back of a section of `φ^* O(-1)` is a section of `φ'^* O(-1)`.  This gives the pull back of classes
from `H¹(X, φ^* O(-1))` to `H¹(X', φ'^* O(-1))`.

## Main definitions

* `GromovWitten.tautologicalPullbackHom`: the pull back of the sections.
* `GromovWitten.tautologicalPullback`: the map from the pull back of the tautological line.
* `GromovWitten.lineCohomologyMap`: the pull back of the classes.

## Main results

* `GromovWitten.sectionValues_tautologicalPullbackHom`: the values of the pull back of a section.
* `GromovWitten.lineCohomologyMap_cohomologyOneEquivTwoCech`: the pull back of a Čech class.
-/

open CategoryTheory AlgebraicGeometry LanglandsSatake StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions StatementNotions.SchemePoints
open FurtherTheory (AnalyticPoints.map)
open FurtherTheory.AnalyticPoints (evalHom_map map_mem_pointsIn)
open ClassicalLanglands (cocycleSections restrictFun)

noncomputable section

namespace GromovWitten

section

variable {k : Type} [Field k] {C C' : Scheme.{0}} {g : C' ⟶ C} {φ : C ⟶ (projectiveLine k).left}
  {φ' : C' ⟶ (projectiveLine k).left}

theorem preimage_standardChart_le (h : g ≫ φ = φ') (W : C.Opens) (i : Fin 2) :
    g ⁻¹ᵁ W ⊓ φ' ⁻¹ᵁ standardChart k i ≤ g ⁻¹ᵁ (W ⊓ φ ⁻¹ᵁ standardChart k i) := by
  subst h
  exact le_rfl

theorem appLE_tautologicalTransition (h : g ≫ φ = φ') {T : C'.Opens} (i j : Fin 2)
    (hi : T ≤ φ' ⁻¹ᵁ standardChart k i ⊓ φ' ⁻¹ᵁ standardChart k j)
    (hT : T ≤ g ⁻¹ᵁ (φ ⁻¹ᵁ standardChart k i ⊓ φ ⁻¹ᵁ standardChart k j)) :
    g.appLE _ T hT (tautologicalTransition φ i j) =
      restrictFun hi (tautologicalTransition φ' i j) := by
  subst h
  rw [← preimageCocycle_tautologicalTransition]
  rfl

theorem restrictFun_appLE {V : C.Opens} {B T : C'.Opens} (e : B ≤ g ⁻¹ᵁ V) (e' : T ≤ B)
    (a : Γ(C, V)) : restrictFun e' (g.appLE V B e a) = g.appLE V T (e'.trans e) a :=
  congrArg (fun m => m.hom a) (Scheme.Hom.appLE_map g e (homOfLE e').op)

/-- A section of the tautological line pulled back along a morphism over the projective line. -/
def tautologicalPullbackSection (h : g ≫ φ = φ') (W : C.Opens)
    (s : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) W) :
    cocycleSections (fun i => φ' ⁻¹ᵁ standardChart k i) (tautologicalTransition φ') (g ⁻¹ᵁ W) :=
  ⟨fun i => g.appLE _ _ (preimage_standardChart_le h W i) (s.1 i), fun i j T hW hi hj => by
    have hT : T ≤ g ⁻¹ᵁ (W ⊓ φ ⁻¹ᵁ standardChart k i ⊓ φ ⁻¹ᵁ standardChart k j) := by
      subst h
      exact le_inf (le_inf hW hi) hj
    have h1 := congrArg (g.appLE _ T hT) (s.2 i j _ (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right)
    rw [map_mul, appLE_restrictFun, appLE_restrictFun, appLE_restrictFun,
      appLE_tautologicalTransition h i j (le_inf hi hj)] at h1
    rw [restrictFun_appLE, restrictFun_appLE]
    exact h1⟩

/-- The pull back of the sections of the tautological line along a morphism over the projective
line. -/
def tautologicalPullbackHom (h : g ≫ φ = φ') :
    pullbackTautologicalLine φ ⟶ (Scheme.Modules.pushforward g).obj (pullbackTautologicalLine φ') :=
  Scheme.Modules.homOfSections (M := pullbackTautologicalLine φ)
    (N := (Scheme.Modules.pushforward g).obj (pullbackTautologicalLine φ'))
    (fun W => AddMonoidHom.mk' (fun s => tautologicalPullbackSection h W s) fun s t =>
      Subtype.ext (funext fun i => map_add (g.appLE _ _ (preimage_standardChart_le h W i)).hom
        ((show cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) W from
          s).1 i)
        ((show cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) W from
          t).1 i)))
    (fun _ _ => Subtype.ext (funext fun _ => (appLE_restrictFun g _ _ _).trans
      (restrictFun_appLE _ _ _).symm))
    (fun W r s => Subtype.ext (funext fun i =>
      (map_mul (g.appLE _ _ (preimage_standardChart_le h W i)).hom (restrictFun inf_le_left r)
        ((show cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tautologicalTransition φ) W from
          s).1 i)).trans (congrArg (· * _) (appLE_restrictFun g inf_le_left _ r))))

/-- The pull back of the tautological line along a morphism over the projective line. -/
def tautologicalPullback (h : g ≫ φ = φ') :
    (Scheme.Modules.pullback g).obj (pullbackTautologicalLine φ) ⟶ pullbackTautologicalLine φ' :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm (tautologicalPullbackHom h)

end

variable {X X' : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ}
  {φ' : X' ⟶ projectiveLine ℂ} {g : X' ⟶ X} {U V : X.left.Opens}
  {n : ℕ} {N : NodalCurve n} {q : N.carrier → analyticPoints X'}

/-- The values of a section that is pulled back. -/
theorem sectionValues_tautologicalPullbackHom (h : g.left ≫ φ.left = φ'.left)
    (s : Γ(pullbackTautologicalLine φ.left, U)) :
    sectionValues (φ := φ') (U := g.left ⁻¹ᵁ U) q ((tautologicalPullbackHom h).app U s) =
      sectionValues (fun x => AnalyticPoints.map g (q x)) s := by
  have hW (i : Fin 2) : g.left ⁻¹ᵁ U ⊓ φ'.left ⁻¹ᵁ standardChart ℂ i =
      g.left ⁻¹ᵁ (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ i) := by
    rw [← h]
    rfl
  funext b x
  by_cases hx : q x ∈ pointsIn (g.left ⁻¹ᵁ U ⊓ φ'.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
  · have h1 : AnalyticPoints.map g (q x) ∈ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) :=
      map_mem_pointsIn.2 (pointsIn_mono (hW _).le hx)
    refine (evalOrZero_of_mem _ hx).trans (Eq.trans ?_ (evalOrZero_of_mem _ h1).symm)
    exact (evalHom_res (hW _).le _ hx (g.left.app _ (frameCoefficient s b))).trans
      (evalHom_map g (q x) h1 _).symm
  · have h1 : AnalyticPoints.map g (q x) ∉ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) :=
      fun h' => hx (pointsIn_mono (hW _).ge (map_mem_pointsIn.1 h'))
    have h2 : sectionValues (fun x => AnalyticPoints.map g (q x)) s b x = 0 := dif_neg h1
    exact (dif_neg hx).trans h2.symm

section Cohomology

variable {k : Type} [Field k] {X X' : Over (Spec (CommRingCat.of k))} {φ : X ⟶ projectiveLine k}
  {φ' : X' ⟶ projectiveLine k} (g : X' ⟶ X) (h : g ≫ φ = φ')
  [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} X'.left.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} k)]

/-- The pull back of the first cohomology of the tautological line along a morphism over the
projective line. -/
def lineCohomologyMap :
    Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 →ₗ[k]
      Scheme.Modules.cohomologyModule X'.hom (pullbackTautologicalLine φ'.left) 1 :=
  let P := Scheme.Modules.cohomologyPullback X.hom X'.hom (φ := 𝟙 _) g.left
    ((Over.w g).trans (by rw [Spec.map_id, Category.comp_id])) (pullbackTautologicalLine φ.left) 1
  let u := (Scheme.Modules.cohomologyFunctor X'.hom 1).map
    (tautologicalPullback (congrArg CommaMorphism.left h))
  { toFun := fun a => u (P a)
    map_add' := fun a b => (congrArg u (map_add P.hom a b)).trans (map_add u.hom _ _)
    map_smul' := fun r a => (congrArg u (map_smul P.hom r a)).trans (map_smul u.hom r _) }

/-- **The pull back of Čech classes of the tautological line** is that of the sections. -/
theorem lineCohomologyMap_cohomologyOneEquivTwoCech [X.left.IsSeparated] [X'.left.IsSeparated]
    [(pullbackTautologicalLine φ.left).IsQuasicoherent]
    [(pullbackTautologicalLine φ'.left).IsQuasicoherent] {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (hU' : IsAffineOpen (g.left ⁻¹ᵁ U)) (hV' : IsAffineOpen (g.left ⁻¹ᵁ V))
    (hUV' : g.left ⁻¹ᵁ U ⊔ g.left ⁻¹ᵁ V = ⊤) (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V)) :
    letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
    letI := Scheme.Modules.sectionsModuleOver X'.hom (pullbackTautologicalLine φ'.left)
    lineCohomologyMap g h (Scheme.Modules.cohomologyOneEquivTwoCech X.hom _ hU hV hUV
        (Submodule.Quotient.mk s)) =
      Scheme.Modules.cohomologyOneEquivTwoCech X'.hom _ hU' hV' hUV' (Submodule.Quotient.mk
        ((tautologicalPullbackHom (congrArg CommaMorphism.left h)).app (U ⊓ V) s)) := by
  let _ := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  let _ := Scheme.Modules.sectionsModuleOver X'.hom (pullbackTautologicalLine φ'.left)
  have := ((isInvertible_pullbackTautologicalLine φ.left).pullback g.left).isQuasicoherent
  refine (congrArg ((Scheme.Modules.cohomologyFunctor X'.hom 1).map (tautologicalPullback _))
    (Scheme.Modules.cohomologyPullback_cohomologyOneEquivTwoCech X.hom X'.hom (φ := 𝟙 _) g.left _
      hU hV hUV hU' hV' hUV' s)).trans ?_
  refine (Scheme.Modules.cohomologyFunctor_map_cohomologyOneEquivTwoCech X'.hom _ hU' hV' hUV' hU'
    hV' hUV' le_rfl le_rfl _).trans (congrArg (fun t =>
      Scheme.Modules.cohomologyOneEquivTwoCech X'.hom _ hU' hV' hUV' (Submodule.Quotient.mk t)) ?_)
  refine (congrArg ((tautologicalPullback _).app (g.left ⁻¹ᵁ (U ⊓ V)))
    ((Scheme.Modules.res_self _).trans (Scheme.Modules.res_self _))).trans ?_
  exact Scheme.Modules.homEquiv_symm_app_pullbackSec g.left _ _ s

end Cohomology

end GromovWitten
