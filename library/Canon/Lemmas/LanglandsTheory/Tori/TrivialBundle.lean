import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.Bun.TrivialTranslation
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# The trivial bundle as a point of the stack of bundles

The trivial bundles give a morphism from the final prestack to the stack of bundles, and a
morphism from the final prestack whose bundle over the ground ring has a section is isomorphic to
it.

## Main definitions

* `LanglandsTheory.trivialBundle`: the point.

## Main results

* `LanglandsTheory.nonempty_natTrans_base`: a map at the ground ring extends to the morphisms.
* `LanglandsTheory.nonempty_natTrans_trivialBundle`: bundles with a section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry
open scoped MonObj

namespace LanglandsTheory

/-- A map over the identity at the ground ring extends to morphisms out of the final prestack. -/
theorem nonempty_natTrans_base {k : Type u} [CommRing k] {Y : ClassicalPrestack k}
    (F G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (α : F.obj (CommAlgCat.of k k) ⟶ G.obj (CommAlgCat.of k k))
    [Y.p.IsHomLift (𝟙 (CommAlgCat.of k k)) α] : Nonempty (F ⟶ G) :=
  have : Y.p.IsHomLift (𝟙 ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k))) α :=
    ‹Y.p.IsHomLift (𝟙 (CommAlgCat.of k k)) α›
  ClassicalPrestack.nonempty_natTrans_of_isInitial (X := ClassicalPrestack.base k)
    (e := CommAlgCat.of k k) CommAlgCat.isInitialSelf F G α

/-- Projections with one factor changed compose. -/
theorem lift_comp_lift {B : Scheme.{u}} {G Y Y' Y'' : Over B} (a : Y'' ⟶ Y') (b : Y' ⟶ Y) :
    lift (fst Y'' G ≫ a) (snd Y'' G) ≫ lift (fst Y' G ≫ b) (snd Y' G) =
      lift (fst Y'' G ≫ a ≫ b) (snd Y'' G) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

variable {k : Type u} [CommRing k] (C G : Over (Spec (CommRingCat.of k))) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The map of trivial bundles over a map of algebras. -/
def trivialBundleMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (⟨R, SchemeTorsor.trivial G _⟩ : BunPoint C G) ⟶ ⟨S, SchemeTorsor.trivial G _⟩ :=
  ⟨f, (Bun.translation ((algSpec (CommRingCat.of k)).map f.op) (1 : C ⊗ _ ⟶ G)).map⟩

/-- It changes only the base. -/
theorem trivialBundleMap_hom {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (trivialBundleMap C G f).torsor.hom =
      lift (fst (C ⊗ (algSpec (CommRingCat.of k)).obj (op S)) G ≫
        (C ◁ (algSpec (CommRingCat.of k)).map f.op)) (snd _ G) := by
  refine (Bun.translation_hom _ _).trans ?_
  rw [MonObj.comp_one, one_mul]

/-- Trivial bundles change functorially: identities. -/
theorem trivialBundleMap_id (R : CommAlgCat.{u} k) : trivialBundleMap C G (𝟙 R) = 𝟙 _ :=
  BunPoint.Hom.ext rfl <| (trivialBundleMap_hom C G (𝟙 R)).trans (by
    change _ = 𝟙 ((C ⊗ (algSpec (CommRingCat.of k)).obj (op R)) ⊗ G)
    apply CartesianMonoidalCategory.hom_ext <;> simp)

/-- Trivial bundles change functorially: composites. -/
theorem trivialBundleMap_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    trivialBundleMap C G (f ≫ g) = trivialBundleMap C G f ≫ trivialBundleMap C G g :=
  BunPoint.Hom.ext rfl <| (trivialBundleMap_hom C G (f ≫ g)).trans (by
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (trivialBundleMap_hom C G g)
      (trivialBundleMap_hom C G f)).symm
    refine Eq.trans ?_ (lift_comp_lift _ _).symm
    rw [op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp])

/-- The trivial bundles, as a morphism from the final prestack to the stack of bundles. -/
def trivialBundle :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (bunStack C G).toBasedCategory where
  obj R := (⟨R, SchemeTorsor.trivial G _⟩ : BunPoint C G)
  map f := trivialBundleMap C G f
  map_id R := trivialBundleMap_id C G R
  map_comp f g := trivialBundleMap_comp C G f g
  w := rfl

variable {C G}

/-- A section gives a map from the trivial torsor over any map to the base. -/
theorem nonempty_mapOver_trivial {Y Y' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y}
    (g : Y' ⟶ Y) {σ : Y ⟶ Q.tot} (hσ : σ ≫ Q.proj = 𝟙 Y) :
    Nonempty (SchemeTorsor.MapOver g (SchemeTorsor.trivial G Y') Q) := by
  let h : Y' ⊗ G ⟶ Q.tot := lift (fst Y' G ≫ g ≫ σ) (snd Y' G) ≫ Q.act
  have hw : h ≫ Q.proj = fst Y' G ≫ g := by
    simp [h, Q.act_proj, hσ]
  have ha : (SchemeTorsor.trivial G Y').act ≫ h = lift (fst _ G ≫ h) (snd _ G) ≫ Q.act := by
    change lift (fst (Y' ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ h = _
    simp only [h, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
    rw [Q.action.act_mul]
  exact ⟨⟨h, SchemeTorsor.isPullback_of_equivariant (P := Q) (Q := SchemeTorsor.trivial G Y')
    h hw ha, ha⟩⟩

/-- A bundle with a section maps to the trivial bundle over any map of algebras. -/
theorem exists_hom_trivialBundle {q : BunPoint C G}
    {σ : C ⊗ (algSpec (CommRingCat.of k)).obj (op q.algebra) ⟶ q.torsor.tot}
    (hσ : σ ≫ q.torsor.proj = 𝟙 _) {R : CommAlgCat.{u} k} (f : q.algebra ⟶ R) :
    ∃ α : q ⟶ ⟨R, SchemeTorsor.trivial G _⟩, α.map = f :=
  (nonempty_mapOver_trivial (C ◁ (algSpec (CommRingCat.of k)).map f.op) hσ).elim
    fun m => ⟨⟨f, m⟩, rfl⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A morphism of points whose map of algebras is an identification has an inverse over the
identity. -/
theorem exists_hom_isHomLift_inv {q q' : BunPoint C G} {R : CommAlgCat.{u} k}
    (hq : q.algebra = R) (hq' : q'.algebra = R) (α : q ⟶ q')
    (hα : α.map = eqToHom (hq.trans hq'.symm)) :
    ∃ β : (q' : (bunStack C G).obj) ⟶ q, (bunStack C G).p.IsHomLift (𝟙 R) β := by
  let α' : (q : (bunStack C G).obj) ⟶ q' := α
  have hl : (bunStack C G).p.IsHomLift (𝟙 R) α' :=
    IsHomLift.of_fac' (bunStack C G).p (𝟙 R) α' hq hq' (by
      rw [Category.id_comp]
      exact hα.trans (eqToHom_trans _ _).symm)
  have : (bunStack C G).p.IsStronglyCocartesian (𝟙 R) α' :=
    (bunStack C G).isStronglyCocartesian_of_isHomLift _ _
  have hi : IsIso α' :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack C G).p (𝟙 R) α'
  exact ⟨inv α', @IsHomLift.lift_id_inv_isIso _ _ _ _ (bunStack C G).p R _ _ α' hi hl⟩

/-- A morphism from the final prestack whose bundle over the ground ring has a section is
isomorphic to the trivial bundle. -/
theorem nonempty_natTrans_trivialBundle
    (t : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (bunStack C G).toBasedCategory)
    {q : BunPoint C G} (hq : q = t.obj (CommAlgCat.of k k))
    {σ : C ⊗ (algSpec (CommRingCat.of k)).obj (op q.algebra) ⟶ q.torsor.tot}
    (hσ : σ ≫ q.torsor.proj = 𝟙 _) : Nonempty (trivialBundle C G ⟶ t) := by
  have hR : q.algebra = CommAlgCat.of k k := hq ▸ t.w_obj (CommAlgCat.of k k)
  obtain ⟨α, hα⟩ := exists_hom_trivialBundle hσ (eqToHom hR)
  obtain ⟨β, hβ⟩ := exists_hom_isHomLift_inv hR rfl α hα
  subst hq
  exact @nonempty_natTrans_base _ _ _ (trivialBundle C G) t β hβ

end LanglandsTheory

end
