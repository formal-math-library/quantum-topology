/-
The coloured segments over the marked points of a disjoint union.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.HQFT.StateSum.Cylinder.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Segments

/-!
# The coloured segments over a disjoint union of surfaces

The coloured segments over the marked points of a disjoint union are the disjoint union of those
over both parts.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.LabelledSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

section

variable (S) {a b c d e : G} (h : a * b * d = e) (h₁ : a * c = e) (h₂ : b * d = c) {Y Z : C}
  (f : Y = Z)

theorem split_detour : S.action.splitIso h Y ≪≫
    (S.action.F (a * b)).mapIso ((S.action.F d).mapIso (eqToIso f)) =
      S.action.splitIso h₁ Y ≪≫ (S.action.F a).mapIso (S.action.splitIso h₂ Y ≪≫
        (S.action.F b).mapIso ((S.action.F d).mapIso (eqToIso f))) ≪≫ (S.action.γ a b).app _ := by
  subst f
  have h₀ := (S.action.splitIso_mul h h₁ h₂ Y).trans (S.action.compIso_rfl _ _)
  simpa using h₀

theorem split_detour' : S.action.splitIso h Y ≪≫
    (S.action.F (a * b)).mapIso ((S.action.F d).mapIso (eqToIso f)) =
      (S.action.splitIso h₁ Y ≪≫ (S.action.F a).mapIso ((S.action.F c).mapIso (eqToIso f))) ≪≫
        (S.action.F a).mapIso (S.action.splitIso h₂ Z) ≪≫ (S.action.γ a b).app _ := by
  subst f
  have h₀ := (S.action.splitIso_mul h h₁ h₂ Y).trans (S.action.compIso_rfl _ _)
  simpa using h₀

theorem unitIso_eq {b c : G} (h : 1 * b = c) (hb : b = 1) (hc : c = 1) {Y Z Y' Z' : C} (e : Y = Y')
    (f : Y = Z) (f' : Y' = Z') (g : Z' = Z) :
    (S.action.congrIso hc).app Y ≪≫ S.action.unitIso.app _ ≪≫ eqToIso f =
      (S.action.splitIso h Y ≪≫ (S.action.F 1).mapIso ((S.action.F b).mapIso (eqToIso e))) ≪≫
        S.action.unitIso.app _ ≪≫ ((S.action.congrIso hb).app Y' ≪≫ S.action.unitIso.app _ ≪≫
          eqToIso f') ≪≫ eqToIso g := by
  subst e f f'
  have h₀ := splitIso_unitIso (S := S) h hb hc (Iso.refl Y)
  simpa using h₀.symm

end

namespace IsPart

variable {i : M.M → L.M} (h : M.IsPart L i)

include h in
theorem charMap_eq (w : L.Off) (m : M.Off) (hw : (w : L.M) = i m) :
    L.charMap.1 w = M.charMap.1 m := by
  obtain ⟨_, hw'⟩ := w
  subst hw
  exact h.1 m hw'

theorem charMap_pushed (a : Fin M.marks) :
    L.charMap.1 (L.pushed (h.mark a)) = M.charMap.1 (M.pushed a) :=
  h.charMap_eq _ _ (h.tile_mark a ⟨by norm_num, by norm_num⟩)

theorem imageTrack_mark (a : Fin M.marks) :
    L.imageTrack (h.mark a) = (M.imageTrack a).cast rfl (h.charMap_pushed a) := by
  obtain ⟨δ, δ', hδ, hδ', H⟩ := h.carries_track a
  rw [imageTrack, imageTrack, ← hδ, ← hδ']
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => h.charMap_eq _ _ (H s)))

variable (hs : ∀ a, L.sign (h.mark a) = M.sign a)

include hs in
theorem isPart_segments : GGraph.IsPart M.postGraph.rep L.postGraph.rep
    (XManifold.cylinderProdMap (M := M.bare) (L := L.bare) i) h.mark
      (fun c : Fin 0 => c.elim0) := by
  refine ⟨fun c => c.elim0, fun c => c.elim0, fun r p hp => ⟨p.2.1, hp.2.1, ?_, .inl rfl⟩,
    fun w w' hw => h.charMap_eq _ _ (congrArg (fun w => (pair (M := L.bare) w).2) hw)⟩
  exact congrArg₂ (fun ε => L.bare.slice (projIcc 0 1 zero_le_one (turned ε p.2.1))) (hs r)
    (h.tile_mark r ⟨hp.1, hp.2.2⟩)

include h in
theorem mul_quot {q : L.postGraph.Point} {r' : Fin L.marks} {γ' : L.postGraph.Track q (.inl r')}
    {p : M.postGraph.Point} {r : Fin M.marks} {γ : M.postGraph.Track p (.inl r)}
    (hr : r' = h.mark r) {a : G} (ha : GGraph.DiffersBy φ L.postGraph.rep M.postGraph.rep γ' γ a) :
    a * quot φ (MappedGraph.image γ) (M.imageTrack r) =
      quot φ (MappedGraph.image γ') (L.imageTrack r') := by
  subst hr
  rw [h.imageTrack_mark]
  exact MappedGraph.DiffersBy.mul_quot ha (h.charMap_pushed r) (M.imageTrack r)

/-- The isomorphism of the colours of a segment in the part and in the surface. -/
def segmentIso {q : L.postGraph.Point} {r' : Fin L.marks} (γ' : L.postGraph.Track q (.inl r'))
    {p : M.postGraph.Point} {r : Fin M.marks} (γ : M.postGraph.Track p (.inl r))
    (hr : r' = h.mark r) (a : G) (ha : GGraph.DiffersBy φ L.postGraph.rep M.postGraph.rep γ' γ a) :
    L.postColours.colour γ' ≅ (S.action.F a).obj (M.postColours.colour γ) :=
  S.action.splitIso (h.mul_quot hr ha) (L.colour r') ≪≫ (S.action.F a).mapIso
    ((S.action.F _).mapIso (eqToIso ((congrArg L.colour hr).trans (h.colour_mark r))))

include h in
/-- The isomorphisms with the colours of the marked points agree. -/
theorem postColourIso_eq {t : I} {a : Fin M.marks} {b : Fin L.marks} (hc : L.colour b = M.colour a)
    {p : M.postGraph.Point} {r : Fin M.marks × Bool} (γ : M.postGraph.TipTrack p r)
    (hγ : Carries (M.bare.slice t) (M.track a).2 γ) {q : L.postGraph.Point}
    {r' : Fin L.marks × Bool} (γ' : L.postGraph.TipTrack q r')
    (hγ' : Carries (L.bare.slice t) (L.track b).2 γ')
    (hr : r'.1 = h.mark r.1)
    (h₁ : GGraph.DiffersBy φ L.postGraph.rep M.postGraph.rep γ'.track γ.track 1) :
    postColourIso γ' hγ' = h.segmentIso γ'.track γ.track hr 1 h₁ ≪≫ S.action.unitIso.app _ ≪≫
      postColourIso γ hγ ≪≫ eqToIso hc.symm :=
  unitIso_eq _ _ _ _ _ _ _ _

variable [RightRigidCategory C]

/-- The colours of the segments in the part and in the surface agree. -/
def colouringIso :
    (h.isPart_segments hs).ColouringIso M.segments.colouring L.segments.colouring where
  iso := fun {_ _} γ' {_ _} γ hr a ha => h.segmentIso γ' γ hr a ha
  iso_detour := fun {_ _ _} _ _ _ _ {_ _} _ _ _ _ _ _ _ => split_detour _ _ _ _ _
  iso_detour' := fun {_ _} _ {_ _ _} _ _ _ _ _ _ _ _ _ _ => split_detour' _ _ _ _ _
  hom_comp := fun {_ _ c} => c.elim0

end IsPart

/-- **The segments over a disjoint union** are the disjoint union of those over both parts. -/
def DisjointUnion.segments [RightRigidCategory C] (D : M.DisjointUnion N L) :
    ExactGraph.DisjointUnion M.segments N.segments L.segments where
  toManifoldUnion := D.toManifoldUnion.cylinder
  g₀ := ⟨M.postGraph.rep, fun _ => rfl, fun _ => rfl⟩
  g₁ := ⟨N.postGraph.rep, fun _ => rfl, fun _ => rfl⟩
  g := ⟨L.postGraph.rep, fun _ => rfl, fun _ => rfl⟩
  arc₀ := D.isPart_i.mark
  arc₁ := D.isPart_j.mark
  coupon₀ c := c.elim0
  coupon₁ c := c.elim0
  isPart₀ := D.isPart_i.isPart_segments D.sign_mark_i
  isPart₁ := D.isPart_j.isPart_segments D.sign_mark_j
  bijective_arc := D.bijective_mark
  bijective_coupon := ⟨fun c => c.elim (fun c => c.elim0) fun c => c.elim0, fun c => c.elim0⟩
  points_eq := ((congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_self ∅)).symm
  colouringIso₀ := D.isPart_i.colouringIso D.sign_mark_i
  colouringIso₁ := D.isPart_j.colouringIso D.sign_mark_j

end FurtherTheorems.GraphHQFT.LabelledSurface

end
