/-
Every bordism with a ribbon graph has a foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.FoamGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Colours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Drawn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Ends
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Labels
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.MarkedTriangulation
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Exists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualUnion
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory

/-!
# Foams exist

Every surface with punctures has a skeleton, and skeleta of two surfaces make one of their union.
Every bordism with a ribbon graph has a foam between any two skeleta of its ends.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_skeleton`: skeleta exist.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isFoamification`: foams exist.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory Set
open Supplements (surfaceWithPunctures)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- **Skeleta of two surfaces make one of their union.** -/
theorem exists_skeleton_sum {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S)
    (G' : Skeleton S') : ∃ H : Skeleton (S.sum S'),
      (∃ a b, @OrderedTriangulation.IsSum _ S.surface S'.surface H.triangulation
        G.triangulation G'.triangulation a b) ∧ G.surface.sum G'.surface = H.surface := by
  classical
  have h := OrderedTriangulation.isSum_sum (τ₁ := G.triangulation) (τ₂ := G'.triangulation)
  have key : ∀ F : (G.triangulation.sum G'.triangulation).toTriangulation.Simplex 2, ∃ X,
      (∀ s, F.1 = s.1.image inlV → X = G.puncture s) ∧
        ∀ s, F.1 = s.1.image inrV → X = G'.puncture s := fun F => by
    rcases h.exists_of_mem F.2.1 with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · refine ⟨G.puncture ⟨r, hr, (Finset.card_image_of_injective r
        h.strictMono_left.injective).symm.trans ((congrArg _ e).trans F.2.2)⟩, fun s hs =>
          congrArg _ (Subtype.ext (Finset.image_injective h.strictMono_left.injective
            (e.trans hs))), fun s hs => ?_⟩
      obtain ⟨v, hv⟩ := TriangulationB.nonempty_of_mem _ s.1 s.2.1
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1
        (hs.symm.trans e.symm ▸ Finset.mem_image_of_mem _ hv)
      exact absurd hw (inlV_ne_inrV w v)
    · refine ⟨G'.puncture ⟨r, hr, (Finset.card_image_of_injective r
        h.strictMono_right.injective).symm.trans ((congrArg _ e).trans F.2.2)⟩, fun s hs => ?_,
          fun s hs => congrArg _ (Subtype.ext (Finset.image_injective h.strictMono_right.injective
            (e.trans hs)))⟩
      obtain ⟨v, hv⟩ := TriangulationB.nonempty_of_mem _ s.1 s.2.1
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1
        (hs.symm.trans e.symm ▸ Finset.mem_image_of_mem _ hv)
      exact absurd hw.symm (inlV_ne_inrV v w)
  choose x hl hr using key
  exact ⟨⟨_, x, (congrArg₂ (fun A B => MarkedPoint.inl '' A ∪ MarkedPoint.inr '' B) G.marks_eq
    G'.marks_eq).trans (FieldTheoryResults.Orbifold.union_dualPuncture h
      (c := fun s => {X | X ∈ G.puncture s}) (c' := fun s => {X | X ∈ G'.puncture s})
      (c'' := fun s => {X | X ∈ x s}) (fun s F hF => by rw [hl F s hF])
      fun s F hF => by rw [hr F s hF])⟩, ⟨_, _, h⟩,
    FieldTheoryResults.Orbifold.sum_surfaceWithPunctures h (fun s F hF => congrArg lineWith (hl F s hF))
      fun s F hF => congrArg lineWith (hr F s hF)⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Every surface has a skeleton.** -/
theorem nonempty_skeleton (S : DecoratedSurface D.CrossingObject) : Nonempty (Skeleton S) := by
  classical
  have := S.finite_marks.to_subtype
  obtain ⟨τ, s, hs, h⟩ := exists_orderedTriangulation_dualMark D S.toExtendedSurface
    (q := fun p : S.marks => p.1) fun p q h => Subtype.ext (S.injOn_pt p.2 q.2 h)
  refine ⟨⟨τ, Function.extend s (fun p => some p.1.colour) fun _ => none, Set.ext fun p =>
    ⟨fun hp => ⟨s ⟨p, hp⟩, p.colour, hs.extend_apply _ _ _, h ⟨p, hp⟩⟩, ?_⟩⟩⟩
  rintro ⟨F, X, hX, rfl⟩
  by_cases hF : ∃ q, s q = F
  · obtain ⟨q, rfl⟩ := hF
    rw [Option.mem_def, hs.extend_apply] at hX
    obtain rfl := Option.some_injective _ hX
    exact (h q).symm ▸ q.2
  · exact absurd ((Function.extend_apply' _ _ _ hF).symm.trans hX) (Option.some_ne_none _).symm

variable [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal}

/-- **Every bordism has a foam** between any two skeleta of its ends. -/
theorem exists_isFoamification (hL : D.IsCanonicalStructure θ' L)
    {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (G : Skeleton S)
    (G' : Skeleton S') :
    ∃ (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
      (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB),
      IsFoamification θ' L M t Γ := by
  classical
  obtain ⟨t, -⟩ := exists_bordismTriangulation M.toBordismB G.triangulation G'.triangulation
  obtain ⟨R₀, line₀, point₀, h₀, -⟩ := FurtherNotions.DualGraph.exists_isAlongDual D
    (S := S.toExtendedSurface) (S' := S'.toExtendedSurface) t
  have hm : ∀ {S : DecoratedSurface D.CrossingObject} (G : Skeleton S), ∀ p ∈ S.marks,
      ∃ s X, p = dualPuncture G.triangulation s X := fun G p hp => by
    obtain ⟨s, X, -, h⟩ := G.marks_eq.subset hp
    exact ⟨s, X, h⟩
  obtain ⟨R, line, point, hR, hcalc⟩ := exists_foamGraph (k := k) (θ := θ') line₀ point₀ h₀
    (fun p hp => by
      obtain ⟨s, X, rfl⟩ := hm G p hp
      exact ⟨_, ⟨s, rfl⟩, X, rfl⟩)
    (fun p hp => by
      obtain ⟨s, X, rfl⟩ := hm G' p hp
      exact ⟨_, ⟨s, rfl⟩, X, rfl⟩)
    (fun p hp => by
      obtain ⟨s, X, rfl⟩ := hm G p hp
      exact ⟨s, rfl⟩)
    (fun p hp => by
      obtain ⟨s, X, rfl⟩ := hm G' p hp
      exact ⟨s, rfl⟩) M.graph M.weight
  -- the ribbon diagram
  let x := Function.extend line (fun ρ => some (R.diagram.colouring.ribbon ρ)) fun _ => none
  have hx : ∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ) := line.injective.extend_apply _ _
  have hx' : ∀ F ∉ range line, x F = none := Function.extend_apply' _ _
  choose f hf using exists_coupon_eq hR hx hx'
  choose a ha using fun s => exists_isPointLabel hL (t.sign s) (fun i => x (s.face i)) (f s)
  obtain ⟨hin, hout⟩ := colour_eq_of_marks hR line.injective G.marks_eq G'.marks_eq hx hx'
  obtain ⟨Γ₀, line₁, point₁, h₁, hline, hpoint⟩ := exists_isAlongDual_of_colours h₀
    (fun F => lineWith (x F)) a (m := fun s => lineWith (G.puncture s))
    (m' := fun s => lineWith (G'.puncture s)) (fun s F h => congrArg lineWith (hin s F h))
    fun s F h => congrArg lineWith (hout s F h)
  obtain ⟨Γ, hΓ⟩ := SphereDual.exists_isRibbonisation_of_isAlongDual D (R := G.surface)
    (R' := G'.surface) (m := fun F => lineLabel (x F)) (a := fun s => Arrow.mk (a s))
    (D.discLabel t) h₁ hline hpoint
  exact ⟨t, Γ, isFoamification_iff.2 ⟨hL, R, hcalc, line, point, x, fun s => Arrow.mk (f s),
    fun s => Arrow.mk (a s), hR, hx, hx', fun c => (hf _).symm.trans (by
      rw [point.symm_apply_apply]), ha, hΓ⟩⟩

end FurtherTheorems.GeneralisedOrbifolds

end
