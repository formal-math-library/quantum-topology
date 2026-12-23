/-
Isomorphisms of coloured G-cobordisms.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.MapsTrack

/-!
# Isomorphisms of coloured `G`-cobordisms

Coloured `G`-cobordisms are isomorphic if an isomorphism of their coloured `G`-graphs carries the
identification of the boundary of one to that of the other.  This is an equivalence relation.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.carries_refl_iff`, `carries_iff`: it suffices to
  compare the colours of the tracks that the tracks of marked points determine.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_carriesEnds_refl`, `carriesEnds_symm`,
  `carriesEnds_trans`: the laws of an equivalence relation.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P Q R : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o}
  {s : M.EndIso Q o} {t : M.EndIso R o}

/-- One identification of an end is carried to another exactly if this holds for the colours of the
tracks that the tracks of marked points determine. -/
theorem carries_refl_iff {j : P.space.W → Q.space.W}
    {w : ∀ (p : P.Point) (q : Q.Point) (b : Fin P.graph.arcs) (b' : Fin Q.graph.arcs)
      (τ : P.Track p (.inl b)) (τ' : Q.Track q (.inl b')),
        (P.colouring.colour τ ≅ Q.colouring.colour τ') → Prop} :
    r.Carries s (.refl M rfl) j w ↔ (∀ m, s.toFun m = j (r.toFun m)) ∧
      ∀ {p : M.Point} {a : M.marks} (γ : M.Track p a) f, w _ _ _ _ (r.track γ) (s.track γ) f →
        s.colourIso γ (s.track γ) (s.mapsTrack_iff.2 rfl) =
          r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫ f := by
  refine and_congr Iff.rfl ⟨fun H p a γ f hf => ?_, ?_⟩
  · have key : ∀ (γ' : M.Track p a) (hγ : γ = γ')
        (h' : MarkedSurface.MapsTrack s.toFun γ' (s.track γ)),
        eqToIso (congrArg M.colour hγ) ≪≫ s.colourIso γ' (s.track γ) h' =
          s.colourIso γ (s.track γ) (s.mapsTrack_iff.2 rfl) := by
      rintro _ rfl h'
      exact Iso.refl_trans _
    have hγ := MarkedSurface.IsoOnto.track_refl (U := univ) rfl γ
    refine (key _ hγ.symm (hγ.symm ▸ s.mapsTrack_iff.2 rfl)).symm.trans ?_
    exact H γ (r.track γ) (r.mapsTrack_iff.2 rfl) (s.track γ) _ _ hf
  · rintro H m b γ p q τ h τ' h' f hf
    have key : ∀ (γ' : M.Track m b) (hγ : γ = γ') (h' : MarkedSurface.MapsTrack s.toFun γ' τ'),
        eqToIso (congrArg M.colour hγ) ≪≫ s.colourIso γ' τ' h' = r.colourIso γ τ h ≪≫ f := by
      rintro _ rfl h'
      obtain rfl := r.eq_point h
      obtain rfl : q = s.point m := s.eq_point h'
      obtain rfl := r.mapsTrack_iff.1 h
      obtain rfl := s.mapsTrack_iff.1 h'
      exact (Iso.refl_trans _).trans (H γ f hf)
    exact key _ (MarkedSurface.IsoOnto.track_refl rfl γ).symm h'

/-- An isomorphism of coloured `G`-graphs carries an identification of an end to another one exactly
if it does so with the colours of the tracks that the tracks of marked points determine. -/
theorem carries_iff {F : P.Iso Q} :
    r.Carries s (.refl M rfl) F.toDiffeomorph
        (fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h) ↔
      (∀ m, s.toFun m = F.toDiffeomorph (r.toFun m)) ∧
        ∀ {p : M.Point} {a : M.marks} (γ : M.Track p a) (hr h),
          s.colourIso γ (s.track γ) (s.mapsTrack_iff.2 rfl) =
            r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫
              F.colourIso hr (r.track γ) (s.track γ) h := by
  refine carries_refl_iff.trans (and_congr Iff.rfl
    ⟨fun H _ _ γ hr h => H γ _ ⟨hr, h, rfl⟩, fun H _ _ γ _ hg => ?_⟩)
  obtain ⟨hr, h, rfl⟩ := hg
  exact H γ hr h

/-- The identity keeps all identifications of ends. -/
theorem exists_carries_refl (P : ColouredXGraph S φ) : ∃ F : P.Iso P,
    ∀ {M : ColouredSurface S φ} {o : Bool} (r : M.EndIso P o), r.Carries r (.refl M rfl)
      F.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  obtain ⟨F, hF, H⟩ := P.exists_refl
  refine ⟨F, fun {M o} r => carries_iff.2 ⟨fun m => ?_, fun γ hr h => ?_⟩⟩
  · exact (congrArg (fun f : P.toXGraph.Iso P.toXGraph => f.toDiffeomorph (r.toFun m)) hF).symm
  · rw [H]
    exact (Iso.trans_refl _).symm

/-- The arc at a marked point is carried to the arc there. -/
theorem tip_fst_eq (F : P.Iso Q) (h : ∀ m, s.toFun m = F.toDiffeomorph (r.toFun m)) (a : M.marks) :
    (s.tip a).1 = F.arc (r.tip a).1 :=
  congrArg Prod.fst (r.tip_eq_map s F.toGraphIso h a)

/-- The inverse of an isomorphism carries identifications of ends back. -/
theorem carries_symm {F : P.Iso Q} (H : r.Carries s (.refl M rfl) F.toDiffeomorph
    fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h) :
    s.Carries r (.refl M rfl) F.symm.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.symm.colourIso hr τ τ' h := by
  rw [carries_iff] at H ⊢
  obtain ⟨h, H⟩ := H
  refine ⟨fun m => ?_, fun {p a} γ hr h' => ?_⟩
  · rw [h]
    exact (F.toDiffeomorph.symm_apply_apply _).symm
  · rw [H γ (tip_fst_eq F h a) (F.mapsTrack_symm_iff.1 h'), Iso.trans_assoc]
    exact ((congrArg (_ ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl _)).symm

/-- Composites of isomorphisms carry identifications of ends. -/
theorem carries_trans {F : P.Iso Q} {F' : Q.Iso R} (H : r.Carries s (.refl M rfl) F.toDiffeomorph
    fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h)
    (H' : s.Carries t (.refl M rfl) F'.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F'.colourIso hr τ τ' h) :
    r.Carries t (.refl M rfl) (F.trans F').toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = (F.trans F').colourIso hr τ τ' h := by
  rw [carries_iff] at H H' ⊢
  obtain ⟨h, H⟩ := H
  obtain ⟨h', H'⟩ := H'
  refine ⟨fun m => (h' m).trans (congrArg F'.toDiffeomorph (h m)), fun {p a} γ hr h₁ => ?_⟩
  have hγ := r.mapsTrack_track s F.toGraphIso h γ
  have hγ' := s.mapsTrack_track t F'.toGraphIso h' γ
  rw [H' γ (tip_fst_eq F' h' a) hγ', H γ (tip_fst_eq F h a) hγ, Iso.trans_assoc]
  exact congrArg (_ ≪≫ ·) (ColouredXGraph.Iso.colourIso_between F F' _ _ _ _ _ _ _ _)

end ColouredSurface.EndIso

namespace ColouredCobordism

variable {M N : ColouredSurface S φ}

/-- Every coloured `G`-cobordism is isomorphic to itself. -/
theorem exists_carriesEnds_refl (P : ColouredCobordism M N) :
    ∃ F : P.toColouredXGraph.Iso P.toColouredXGraph, P.CarriesEnds P F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  obtain ⟨F, H⟩ := ColouredSurface.EndIso.exists_carries_refl P.toColouredXGraph
  exact ⟨F, H P.source, H P.target⟩

variable {P Q R : ColouredCobordism M N} {F : P.toColouredXGraph.Iso Q.toColouredXGraph}
  (H : P.CarriesEnds Q F.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h)

include H

/-- The inverse of an isomorphism of coloured `G`-cobordisms is one. -/
theorem carriesEnds_symm : Q.CarriesEnds P F.symm.toDiffeomorph
    fun _ _ _ _ τ τ' g => ∃ hr h, g = F.symm.colourIso hr τ τ' h :=
  ⟨ColouredSurface.EndIso.carries_symm H.1, ColouredSurface.EndIso.carries_symm H.2⟩

/-- Composites of isomorphisms of coloured `G`-cobordisms are isomorphisms. -/
theorem carriesEnds_trans {F' : Q.toColouredXGraph.Iso R.toColouredXGraph}
    (H' : Q.CarriesEnds R F'.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F'.colourIso hr τ τ' h) :
    P.CarriesEnds R (F.trans F').toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = (F.trans F').colourIso hr τ τ' h :=
  ⟨ColouredSurface.EndIso.carries_trans H.1 H'.1, ColouredSurface.EndIso.carries_trans H.2 H'.2⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT
