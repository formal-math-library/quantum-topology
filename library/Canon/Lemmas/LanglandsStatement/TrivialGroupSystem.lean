import Canon.LanglandsStatement.GysinMap
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Surjective
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Constants
import Canon.Lemmas.LanglandsStatement.AmbientLevelZero
import Canon.Lemmas.LanglandsStatement.GysinEquivalence
import Canon.Lemmas.LanglandsStatement.RationalPointModules
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth
import Canon.Lemmas.LanglandsStatement.TrivialGroup

/-!
# The functions on the affine Grassmannian of the trivial group

For the realisation of the trivial group by its representation of dimension zero every ambient is
a point and every inclusion an isomorphism. The functions on the levels form an object of the
Satake category, the isomorphisms between them are fundamental classes, the determinant classes
vanish, and the semi-infinite orbit of weight zero fills every level.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DerivedGeometry ClassicalLanglands TopologicalSpace Opposite

namespace LanglandsStatement.TrivialGroup

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt sectionsAlgebra

variable (k : Type u) [Field k]

/-- The realisation of the trivial group by its representation of dimension zero. -/
abbrev pointRealisation : MatrixRealisation k k :=
  ⟨1, fun _ => 0, fun _ a => a.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩,
    Subsingleton.elim _ _⟩

theorem isIso_pointFactor (n : ℕ) (j : Fin (pointRealisation k).count) :
    IsIso (latticeFactor k ((pointRealisation k).Slots j n)).hom :=
  have : IsEmpty ((pointRealisation k).Slots j n) := ⟨fun p => p.down.1.elim0⟩
  isIso_latticeFactor_hom_of_isEmpty k _

/-- Its ambient of each level is the terminal object. -/
def isTerminalPointAmbient (n : ℕ) : IsTerminal ((pointRealisation k).latticeAmbient n k) :=
  IsTerminal.ofUniqueHom
    (fun Y => Pi.lift fun j =>
      haveI := isIso_pointFactor k n j
      Over.homMk (Y.hom ≫ inv (latticeFactor k ((pointRealisation k).Slots j n)).hom) (by simp))
    fun Y m => Pi.hom_ext _ _ fun j => by
      have := isIso_pointFactor k n j
      refine Over.OverMorphism.ext
        ((cancel_mono (latticeFactor k ((pointRealisation k).Slots j n)).hom).1 ?_)
      exact (Over.w _).trans (Over.w _).symm

/-- Its ambients are points. -/
theorem isIso_pointAmbient_hom (n : ℕ) : IsIso ((pointRealisation k).latticeAmbient n k).hom := by
  let e := (isTerminalPointAmbient k n).uniqueUpToIso
    (Over.mkIdTerminal (X := Spec (CommRingCat.of k)))
  rw [← Over.w e.hom]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))

attribute [local instance] isIso_pointAmbient_hom

/-- The inclusions between the levels are isomorphisms. -/
theorem isIso_pointInclusion (n : ℕ) : IsIso ((pointRealisation k).ambientInclusion n k).left :=
  IsIso.of_isIso_fac_right (Over.w ((pointRealisation k).ambientInclusion n k))

attribute [local instance] isIso_pointInclusion

variable [CharZero k]

/-- Pushing forward to the next level is an equivalence. -/
theorem isEquivalence_pointPushforward (n : ℕ) :
    (pushforwardDModule ((pointRealisation k).ambientInclusion n k)).IsEquivalence :=
  isEquivalence_pushforwardDModule _ (Scheme.Hom.opensRange_of_isIso _)

/-- So it preserves finite limits. -/
theorem preservesFiniteLimits_pointPushforward (n : ℕ) :
    PreservesFiniteLimits (pushforwardDModule ((pointRealisation k).ambientInclusion n k)) :=
  have := isEquivalence_pointPushforward k n
  inferInstance

/-- So it preserves finite colimits. -/
theorem preservesFiniteColimits_pointPushforward (n : ℕ) :
    PreservesFiniteColimits (pushforwardDModule ((pointRealisation k).ambientInclusion n k)) :=
  have := isEquivalence_pointPushforward k n
  inferInstance

attribute [local instance] preservesFiniteLimits_pointPushforward
  preservesFiniteColimits_pointPushforward

/-- The pushforward of the functions is the functions. -/
def functionsIso (n : ℕ) :
    (pushforwardDModule ((pointRealisation k).ambientInclusion n k)).obj
      (structureModule ((pointRealisation k).latticeAmbient n k)) ≅
        structureModule ((pointRealisation k).latticeAmbient (n + 1) k) :=
  (nonempty_iso_pushforwardDModule_structureModule _ (Scheme.Hom.opensRange_of_isIso _)).some

/-- The class of one level in the next. -/
def levelClass (n : ℕ) : Ext (structureModule ((pointRealisation k).latticeAmbient (n + 1) k))
    ((pushforwardDModule ((pointRealisation k).ambientInclusion n k)).obj
      (structureModule ((pointRealisation k).latticeAmbient n k))) 0 :=
  Ext.mk₀ (functionsIso k n).inv

/-- It is a fundamental class. -/
theorem isFundamentalClass_levelClass (n : ℕ) : IsFundamentalClass (levelClass k n) :=
  have := isEquivalence_pointPushforward k n
  isFundamentalClass_mk₀_of_isIso (functionsIso k n).inv

/-- The determinant classes vanish. -/
theorem determinantClass_eq_zero (j : Fin (pointRealisation k).count) (n : ℕ) :
    (pointRealisation k).determinantClass j n = 0 :=
  RationalPoint.chernClass_eq_zero _ _ _

variable [IsAlgClosed k]

/-- The functions on all levels, a stable system. -/
def functionsSystem :
    StableSystemCat k fun n => pushforwardDModule ((pointRealisation k).ambientInclusion n k) :=
  ⟨fun n => structureModule ((pointRealisation k).latticeAmbient n k), 0,
    fun n _ => functionsIso k n⟩

/-- It is an object of the Satake category. -/
theorem functionsSystem_mem :
    (pointRealisation k).IsSatakeSystem (borelTorus k) (functionsSystem k) := by
  refine ⟨0, fun n _ => ?_⟩
  have := RationalPoint.subsingleton ((pointRealisation k).latticeAmbient n k)
  refine ⟨isHolonomicDModule_structureModule, ⟨{0}, fun V hV => ?_⟩, ?_⟩
  · have h1 : ∀ g : LoopGroup k k k,
        loopQuotientPoint k k (CommAlgCat.of k k) g ∈ (borelTorus k).arcOrbit 0 :=
      fun g => ⟨1, congrArg _ (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩
    obtain rfl : V = ⊥ := by
      by_contra hne
      obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty V).1 hne
      refine Set.disjoint_left.1 hV hx
        (Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self _, ?_⟩)
      rw [Subsingleton.elim x ((pointRealisation k).loopClosedPoint n 1)]
      exact subset_closure ⟨1, ⟨fun _ a => a.elim0, h1 1⟩, rfl⟩
    intro W hW
    obtain rfl := le_bot_iff.1 hW
    exact inferInstanceAs
      (Subsingleton Γ(((pointRealisation k).latticeAmbient n k).left, ⊥))
  · have e : (pointRealisation k).ambientAction n =
        (pointRealisation k).ambientProjection n (JetAlgebra k k (2 * n)) :=
      (isTerminalPointAmbient k n).hom_ext _ _
    rw [e]
    have : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
    have := (pointRealisation k).smooth_latticeAmbient_jets n
    exact isInvariantAlong_self_of_surjective_algebraMap _
      (RationalPoint.surjective_algebraMap ((pointRealisation k).latticeAmbient n k))

/-- The unit of the Satake category of the trivial group. -/
def unitObject : (pointRealisation k).SatakeCategory (borelTorus k) :=
  ⟨functionsSystem k, functionsSystem_mem k⟩

omit [CharZero k] in
/-- The closure of the semi-infinite orbit of weight zero is the whole point. -/
theorem semiInfiniteClosure_zero (n : ℕ) :
    (pointRealisation k).semiInfiniteClosure (borelTorus k) n 0 = Set.univ := by
  let := zariskiTopologyPoints (F := loopQuotient k k)
  have := RationalPoint.subsingleton ((pointRealisation k).latticeAmbient n k)
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((pointRealisation k).loopClosedPoint n 1)]
  exact subset_closure ⟨1, ⟨fun _ a => a.elim0, subset_closure ⟨1,
    fun a ha => by rw [(Submodule.mem_bot k).1 ha, map_zero],
    congrArg _ (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩⟩, rfl⟩

end LanglandsStatement.TrivialGroup
