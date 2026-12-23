/-
The coloured segments over the marked points of a coloured surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Mapped
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Posts

/-!
# The coloured segments over the marked points of a surface

The segments over the marked points of a coloured surface are coloured like these points.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.segments`: the coloured graph in the cylinder over the
  surface.
* `FurtherTheorems.GraphHQFT.LabelledSurface.postEnd`, `postColourIso`: its ends and their colours.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Restriction from a track of a segment to one of its ends, on the values of the action. -/
theorem splitIso_unitIso {b c : G} (h : 1 * b = c) (hb : b = 1) (hc : c = 1) {Y Z : C} (g : Y ≅ Z) :
    S.action.splitIso h Y ≪≫ S.action.unitIso.app _ ≪≫ (S.action.congrIso hb).app Y ≪≫
        S.action.unitIso.app Y ≪≫ g =
      (S.action.congrIso hc).app Y ≪≫ S.action.unitIso.app Y ≪≫ g := by
  subst hb hc
  have h := congrArg Iso.hom ((S.action.one_compIso h (S.action.splitIso h Y)
    (Iso.refl _)).symm.trans (S.action.compIso_splitIso h Y))
  ext
  simp at h
  simp [GroupAction.congrIso_hom_app, reassoc_of% h]

namespace LabelledSurface

variable (M : LabelledSurface S φ)

/-- The image in the target of the chosen track of a marked point, as a track of its segment. -/
def imageTrack (a : Fin M.marks) :
    Path.Homotopic.Quotient x (M.postGraph.map (M.postGraph.graph.copy (.inl a))) :=
  TiledSurface.image (M.track a).2

theorem imageDegree_imageTrack (a : Fin M.marks) : MappedGraph.imageDegree φ (M.imageTrack a) =
    TiledSurface.degree φ (M.track a).2 := by
  rw [TiledSurface.degree_eq_quot]
  rfl

/-- The segments have the colours of the marked points. -/
def postColours : Precolouring S φ M.postGraph.toGGraph :=
  .ofSystem φ S M.imageTrack M.colour fun a =>
    (congrArg (S.grading.component · (M.colour a)) (M.imageDegree_imageTrack a)).mpr
      (M.colour_mem a)

variable {M} {t : I} {a : Fin M.marks} {p : M.postGraph.Point}

theorem arc_of_carries {r : Fin M.marks × Bool} {γ : M.postGraph.TipTrack p r}
    (h : Carries (M.bare.slice t) (M.track a).2 γ) : r.1 = a := by
  obtain ⟨δ, δ', -, -, H⟩ := h
  have h := congrArg (fun w => (pair (M := M.bare) w).2) (H 1)
  rw [δ.target, δ'.target] at h
  have h₁ : ((1 / 2, 1) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  by_contra hr
  exact (M.tile_disjoint _ _ hr).ne_of_mem ⟨_, h₁, rfl⟩ ⟨_, h₁, rfl⟩ h

theorem image_track_of_carries {e : Bool} {γ : M.postGraph.TipTrack p (a, e)}
    (h : Carries (M.bare.slice t) (M.track a).2 γ) :
    MappedGraph.image γ.track = M.imageTrack a := by
  obtain ⟨δ, δ', hδ, rfl, H⟩ := h
  have h₁ : MappedGraph.image (P := M.postGraph) (.mk δ') = M.imageTrack a := by
    rw [imageTrack, ← hδ]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s =>
      congrArg M.charMap.1 (Subtype.ext (congrArg (fun w => (pair (M := M.bare) w).2) (H s)))))
  have h₂ : (Path.Homotopic.Quotient.mk (M.postGraph.graph.copyPath (.inl a)
      (RibbonGraph.endPlace e) RibbonGraph.centre)).map M.postGraph.map =
        .refl (M.charMap.1 (M.pushed a)) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => congrArg M.charMap.1
      (Subtype.ext (congrArg (M.tile a) (Prod.ext
        ((AffineMap.fst_lineMap _ _ _).trans (AffineMap.lineMap_same_apply _ _)) rfl)))))
  exact (MappedGraph.image_trans _ _).trans ((congrArg₂ Path.Homotopic.Quotient.trans h₁ h₂).trans
    (Path.Homotopic.Quotient.trans_refl _))

theorem quot_of_carries {r : Fin M.marks × Bool} {γ : M.postGraph.TipTrack p r}
    (h : Carries (M.bare.slice t) (M.track a).2 γ) :
    quot φ (MappedGraph.image γ.track) (M.imageTrack r.1) = 1 := by
  obtain ⟨r, e⟩ := r
  obtain rfl := arc_of_carries h
  exact (congrArg (quot φ · (M.imageTrack r)) (image_track_of_carries h)).trans (quot_self φ _)

theorem slice_tile (a : Fin M.marks) (o : Bool) (ht : (t : ℝ) = level o) (q : ℝ × ℝ) :
    M.bare.slice t (M.tile a q) = M.posts.arc a (q.1, level (M.sign a == o), q.2) := by
  have h : projIcc 0 1 zero_le_one (turned (M.sign a) (level (M.sign a == o))) = t := by
    rw [turned_level, show ((M.sign a == o) == M.sign a) = o by cases M.sign a <;> cases o <;> rfl,
      ← ht, projIcc_val]
  exact congrArg (fun t => M.bare.slice t (M.tile a q)) h.symm

variable (M) in
/-- The ends of the segments in the surface at the height `o`. -/
def postEnd (o : Bool) (ht : (t : ℝ) = level o) :
    Fin M.marks ≃ M.posts.TipIn (range (M.bare.slice t)) where
  toFun a := ⟨(a, M.sign a == o), M.tile a (1 / 2, 0), slice_tile a o ht _⟩
  invFun r := r.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, e⟩, m, hm⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    have h : t = projIcc 0 1 zero_le_one (turned (M.sign a) (level e)) :=
      congrArg (fun w => (pair (M := M.bare) w).1) hm
    rw [turned_level, ← Subtype.coe_inj, ht, projIcc_of_mem _ (RibbonGraph.level_mem _)] at h
    have key : ∀ ε : Bool, level o = level (e == ε) → (ε == o) = e := fun ε => by
      cases ε <;> cases o <;> cases e <;> simp [level]
    exact key _ (by simpa using h)

/-- The colour of a segment along the chosen track is that of the marked point. -/
def postColourIso {r : Fin M.marks × Bool} (γ : M.postGraph.TipTrack p r)
    (h : Carries (M.bare.slice t) (M.track a).2 γ) :
    M.postColours.colour γ.track ≅ M.colour a :=
  (S.action.congrIso (quot_of_carries h)).app (M.colour r.1) ≪≫ S.action.unitIso.app _ ≪≫
    eqToIso (congrArg M.colour (arc_of_carries h))

variable (M) [RightRigidCategory C]

/-- The coloured segments over the marked points. -/
def segments : ExactGraph S φ :=
  ColouredMappedGraph.toExactGraph
    { M.postGraph with
      colouring :=
        { M.postColours with
          hom := fun {_ c} => c.elim0
          hom_natural := fun {_ _ c} => c.elim0 } }

end LabelledSurface

end FurtherTheorems.GraphHQFT

end
