import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Canon.Lemmas.FurtherNotions.GluedExcision.DiscFamilies

/-!
# The preimages of the disc-like subsets of an interval in a manifold

Let `p` be a continuous real function on a manifold `M` of a class under which the preimages of
the disc-like open subsets of `J` belong to the class.  The preimages of the members of finite
families of such subsets form a map to the symmetric monoidal ∞-category of the manifolds of the
class, and the inclusions in `M` form a cocone with vertex `M`.

## Main definitions

* `FurtherNotions.GluedExcision.preimages p hp`: the functor `U ↦ p ⁻¹' U`.
* `FurtherNotions.GluedExcision.preimageMap p hp`: its extension to finite families.
* `FurtherNotions.GluedExcision.preimageCone p hp`: the cocone of the inclusions in `M`.

## Main results

* `FurtherNotions.GluedExcision.preimageMap_comp_proj`: the extension keeps the index sets.
* `FurtherNotions.GluedExcision.ι₀_preimageCone`, `FurtherNotions.GluedExcision.ι₁_preimageCone`: the two
  ends of the cocone.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Set Topology InfinityCat
open FactorizationHomology (IntervalOp)
open FurtherTheory.GluedHomology

noncomputable section

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike)

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {J : Set ℝ} (p : C(M, ℝ))
  (hp : ∀ U, IsDiscLike J U → P.Mem (p ⁻¹' U))

/-- The functor that sends a disc-like open subset `U` of `J` to the manifold `p ⁻¹' U`. -/
def preimages : Disc.{u} J ⥤ Mfld P where
  obj U := ⟨TopCat.of (p ⁻¹' U.down.1), hp _ U.down.2⟩
  map a := ⟨⟨inclusion (preimage_mono a.down.down), continuous_inclusion _⟩,
    IsEmbedding.inclusion (preimage_mono a.down.down)⟩

/-- Disjoint subsets have disjoint preimages. -/
theorem keepsDisjoint_preimages : KeepsDisjoint (Mfld.forget P) (preimages p hp) where
  injective _ := Mfld.injective_forget_map _
  disjoint a a' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (h.preimage p) x.2 (congrArg Subtype.val hy ▸ y.2)

/-- The cocone of the inclusions in `M` of the preimages of the disc-like open subsets. -/
def preimagesCocone : Limits.Cocone (preimages p hp) where
  pt := M
  ι := { app := fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, IsEmbedding.subtypeVal⟩ }

/-- The map of the preimages: it sends a finite family of disc-like open subsets of `J` to the
family of their preimages under `p`, and an inclusion of pairwise disjoint subsets in a subset to
that of their preimages. -/
def preimageMap : (IntervalOp.{u} J).1 ⟶ MfldOp P :=
  nerveMap (onFamilies (keepsDisjoint_preimages p hp)) ≫ CoherentNerve.ofNerve _

/-- The cocone of the inclusions in `M`, in the ∞-category of manifolds. -/
def preimageCone : nerve (Disc.{u} J) ⊗ Δ[1] ⟶ MfldOp P :=
  nerveCocone (preimagesCocone p hp) ≫ MfldOp.ofNerve P

/-- The map of the preimages keeps the index sets. -/
theorem preimageMap_comp_proj : preimageMap p hp ≫ MfldOp.proj P = (IntervalOp.{u} J).2 := by
  ext d x
  refine (OperadicNerve.proj_ofNerve _ _ d _).trans ?_
  exact congrArg (fun F : IntervalOp.Fam.{u} J ⥤ FinPtd.{u + 1} =>
    (show ComposableArrows (IntervalOp.Fam.{u} J) d.unop.len from x) ⋙ F)
    (onFamilies_comp_indexFunctor (keepsDisjoint_preimages p hp))

/-- The cocone of the inclusions lies over the pointed set `⟨1⟩`. -/
theorem preimageCone_comp_proj :
    preimageCone p hp ≫ MfldOp.proj P = SSet.const (NFin.pt 1) := by
  rw [preimageCone, Category.assoc, MfldOp.ofNerve_comp_proj, SSet.comp_const]

/-- The cocone of the inclusions starts at the preimages. -/
theorem ι₀_preimageCone : SSet.ι₀ ≫ preimageCone p hp =
    nerveMap (Disc.single.{u} J) ≫ preimageMap p hp := by
  rw [preimageCone, ι₀_nerveCocone_assoc]
  rfl

/-- The cocone of the inclusions ends constantly at the manifold. -/
theorem ι₁_preimageCone : SSet.ι₁ ≫ preimageCone p hp = SSet.const (MfldOp.pt M) := by
  rw [preimageCone, ι₁_nerveCocone_assoc]
  exact SSet.const_comp _ _

end FurtherNotions.GluedExcision
