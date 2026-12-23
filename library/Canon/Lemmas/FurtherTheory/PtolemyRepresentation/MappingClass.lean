/-
Penner's representation of the mapping class group.
-/
import Canon.Lemmas.FurtherTheory.PtolemyRepresentation.Naturality
import Canon.Lemmas.Surface.MappingClassIsotopy
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Lemmas.Teichmuller.PtolemyInverse
import Mathlib.Algebra.Group.Action.End

/-!
# Penner's representation of the mapping class group

Fix an ideal triangulation of a punctured surface.  A mapping class carries positive numbers on its
arcs to numbers on the image triangulation, and composites of Ptolemy moves carry these back to the
first one.  These transformations represent the mapping class group, and they commute with the maps
that composites give between two triangulations.

## Main results

* `FurtherTheory.PtolemyRepresentation.existsUnique_isPtolemyComposite`: composites give one map
  between the numbers on any two ideal triangulations.
* `FurtherTheory.PtolemyRepresentation.existsUnique_monoidHom`: Penner's homomorphism.
* `FurtherTheory.PtolemyRepresentation.exists_monoidHom_natural`: the homomorphisms of all
  triangulations together, compatible with the composites.
-/

open Set Teichmuller Teichmuller.IsotopyClass

noncomputable section

namespace FurtherTheory.PtolemyRepresentation

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- Isotopic homeomorphisms act in the same way on isotopy classes. -/
theorem map_eq_of_isotopicB {m m' : S ≃ₜ S} (h : m.IsotopicB m') (c : IsotopyClass S) :
    IsotopyClass.map m c = IsotopyClass.map m' c := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  refine Quot.sound ⟨m.symm.trans m', ?_, ?_⟩
  · rw [← m.symm_trans_self]
    exact (Homeomorph.IsotopicB.refl m.symm).trans_homeomorph h.symm
  · rw [← image_comp]
    exact congrFun (congrArg image (funext fun x => congrArg m' (m.symm_apply_apply x))) A

/-- Isotopic homeomorphisms carry a weighted family to the same one. -/
theorem mapWeights_eq_of_isotopicB {m m' : S ≃ₜ S} (h : m.IsotopicB m')
    (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) : mapWeights m a = mapWeights m' a := by
  refine congrArg (pullWeights · a) (funext fun c => ?_)
  rw [← map_symm_map m' (IsotopyClass.map m.symm c), ← map_eq_of_isotopicB h, map_map_symm]

/-- The flips taken backwards invert a composite. -/
theorem isPtolemyComposite_symm {a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}}
    (h : IsPtolemyComposite a b) : IsPtolemyComposite b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih

/-- **Composites give one map between any two ideal triangulations.** -/
theorem existsUnique_isPtolemyComposite (hS : Surface.IsPuncturedSurface ι g n)
    {a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}} {τ : Set (IsotopyClass S)}
    (ha : IsIdealTriangulation a.1) (hτ : IsIdealTriangulation τ) :
    ∃! y : τ → {x : ℝ // 0 < x}, IsPtolemyComposite a ⟨τ, y⟩ := by
  have hcoord : DecoratedSpace.HasLambdaCoordinates ι := fun F E T => by
    obtain ⟨hfin, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
    refine ⟨hfin, ?_⟩
    convert Φ.bijective using 1
    exact funext fun h => funext fun e => Subtype.ext (hΦ h e).symm
  have hptol : DecoratedSpace.HasPtolemyRelation ι := fun _ _ _ T T' _ _ _ _ hne hex h =>
    DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne hex h
  obtain ⟨σ, x⟩ := a
  change IsIdealTriangulation σ at ha
  obtain ⟨h, rfl⟩ := (DecoratedSpace.lambdaCoord_bijective hS hcoord ha).2 x
  have key := DecoratedSpace.reflTransGen_isPtolemyMove_iff hS hptol ha hτ h
  exact ⟨_, (key _).2 rfl, fun y hy => (key y).1 hy⟩

/-- The image of a weighted ideal triangulation is one. -/
theorem isIdealTriangulation_mapWeights {a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}}
    (ha : IsIdealTriangulation a.1) (m : S ≃ₜ S) : IsIdealTriangulation (mapWeights m a).1 :=
  (mapWeights_fst m a).symm ▸ ha.map m

/-- **Penner's homomorphism.**  Let a mapping class carry the numbers on an ideal triangulation to
the image triangulation, and composites of Ptolemy moves carry them back.  This is a homomorphism
from the mapping class group to the transformations of the numbers. -/
theorem existsUnique_monoidHom (hS : Surface.IsPuncturedSurface ι g n)
    {τ : Set (IsotopyClass S)} (hτ : IsIdealTriangulation τ) :
    ∃! r : Homeomorph.MappingClassGroup S →* Equiv.Perm (τ → {x : ℝ // 0 < x}),
      ∀ (m : S ≃ₜ S) (x y : τ → {x : ℝ // 0 < x}),
        IsPtolemyComposite (mapWeights m ⟨τ, x⟩) ⟨τ, y⟩ ↔
          r (Homeomorph.MappingClassGroup.mk m) x = y := by
  choose f hf huniq using fun (m : S ≃ₜ S) (x : τ → {x : ℝ // 0 < x}) =>
    existsUnique_isPtolemyComposite hS (isIdealTriangulation_mapWeights (a := ⟨τ, x⟩) hτ m) hτ
  choose rep hrep using Homeomorph.MappingClassGroup.mk_surjective (X := S)
  have hmk : ∀ m, f (rep (Homeomorph.MappingClassGroup.mk m)) = f m := fun m => funext fun x => by
    refine huniq m x _ ?_
    rw [← mapWeights_eq_of_isotopicB (Homeomorph.MappingClassGroup.mk_eq_mk_iff.1 (hrep _))]
    exact hf _ x
  let r : Homeomorph.MappingClassGroup S →* Function.End (τ → {x : ℝ // 0 < x}) :=
    { toFun := fun a => f (rep a)
      map_one' := funext fun x => by
        refine (congrFun (hmk (Homeomorph.refl S)) x).trans (huniq _ x _ ?_).symm
        rw [mapWeights_refl]
        exact .refl
      map_mul' := fun a b => funext fun x => by
        have h := hmk ((rep b).trans (rep a))
        rw [Homeomorph.MappingClassGroup.mk_mul, hrep, hrep] at h
        refine (congrFun h x).trans (huniq _ x _ ?_).symm
        rw [mapWeights_trans]
        exact (isPtolemyComposite_mapWeights (hf (rep b) x) (rep a)).trans (hf (rep a) _) }
  have hr : ∀ (m : S ≃ₜ S) (x y : τ → {x : ℝ // 0 < x}),
      IsPtolemyComposite (mapWeights m ⟨τ, x⟩) ⟨τ, y⟩ ↔
        r.toHomPerm (Homeomorph.MappingClassGroup.mk m) x = y := fun m x y => by
    have h : r.toHomPerm (Homeomorph.MappingClassGroup.mk m) x = f m x := congrFun (hmk m) x
    rw [h]
    exact ⟨fun h => (huniq m x y h).symm, fun h => h ▸ hf m x⟩
  refine ⟨r.toHomPerm, hr, fun r' hr' => MonoidHom.ext fun a => Equiv.ext fun x => ?_⟩
  rw [← hrep a]
  exact (hr' _ x _).1 ((hr _ x _).2 rfl)

/-- **Penner's homomorphisms are natural**: those of all ideal triangulations commute with the maps
that composites give between two triangulations. -/
theorem exists_monoidHom_natural (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ r : ∀ τ : {τ : Set (IsotopyClass S) // IsIdealTriangulation τ},
        Homeomorph.MappingClassGroup S →* Equiv.Perm (τ.1 → {x : ℝ // 0 < x}),
      (∀ τ (m : S ≃ₜ S) x y, IsPtolemyComposite (mapWeights m ⟨τ.1, x⟩) ⟨τ.1, y⟩ ↔
        r τ (Homeomorph.MappingClassGroup.mk m) x = y) ∧
      ∀ σ τ a x y, IsPtolemyComposite ⟨σ.1, x⟩ ⟨τ.1, y⟩ →
        IsPtolemyComposite ⟨σ.1, r σ a x⟩ ⟨τ.1, r τ a y⟩ := by
  choose r hr _ using fun τ : {τ : Set (IsotopyClass S) // IsIdealTriangulation τ} =>
    existsUnique_monoidHom hS τ.2
  refine ⟨r, hr, fun σ τ a x y h => ?_⟩
  obtain ⟨m, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective a
  exact ((isPtolemyComposite_symm ((hr σ m x _).2 rfl)).trans
    (isPtolemyComposite_mapWeights h m)).trans ((hr τ m y _).2 rfl)

end FurtherTheory.PtolemyRepresentation

end
