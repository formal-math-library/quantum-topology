/-
The scalars of a stage of which one family of circles moves.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageSide

/-!
# Moves of one family keep the scalar

Two stages with one placed surface differ by an isotopy or a handleslide of the circles of one
side. The scalars of the first stage are scalars of the second one: the circles are carried to the
surface of the second stage, where the one family moves while the other one stays.

## Main result

* `IsStageValue.familyStep`: the scalar of a stage stays when one family of circles moves.
-/

open Set Function CategoryTheory MonoidalCategory Manifold FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A A' : Stage X}
  {H₁ H₂ : Set X.carrier} {z : End (𝟙_ C)} {n m : ℕ}

/-- The scalar of circles on another stage with the same placed surface. -/
theorem HasPairValue.of_map_eq {a b : Fin n → Set A.diagram.Surface}
    (hz : HasPairValue P F A H₁ H₂ a b z) (hs : A'.side = A.side)
    {e : A.diagram.Surface → A'.diagram.Surface} (he : A'.map ∘ e = A.map)
    (hw : e '' range A.diagram.w = range A'.diagram.w) :
    HasPairValue P F A' H₁ H₂ (fun i => e '' a i) (fun i => e '' b i) z := by
  have himage : ∀ c : Fin n → Set A.diagram.Surface,
      (fun i => A'.map '' (e '' c i)) = fun i => A.map '' c i := fun c => funext fun i => by
    rw [← image_comp]
    exact congrFun (congrArg image he) _
  obtain ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hpt, hL⟩ := hz
  refine ⟨?_, F', h, α, β, χ, hF', hneg, hpos, ?_, ?_,
    Stage.isAtPoint_of_carried (F := id) hw he hpt, hL⟩
  · unfold IsSidePair
    rwa [hs]
  · rw [himage, hα]
  · rw [himage, hβ]

/-- **The scalar stays when the second family moves** by an isotopy or a handleslide. -/
theorem HasPairValue.of_move (hside : IsSide A.side) (hs : A'.side = A.side)
    (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ A'.diagram.Surface) (he : A'.map ∘ e = A.map)
    (hw : e '' range A.diagram.w = range A'.diagram.w) (hnm : n = m)
    {a b : Fin n → Circle → A.diagram.Surface} {a' b' : Fin m → Circle → A'.diagram.Surface}
    (ha : IsSystem (range A.diagram.w) a) (hb : IsSystem (range A.diagram.w) b)
    (hx : HeegaardFloer.CurveFamily.Crosses a b) (ha' : IsSystem (range A'.diagram.w) a')
    (hb' : IsSystem (range A'.diagram.w) b') (hx' : HeegaardFloer.CurveFamily.Crosses a' b')
    (hl : (range fun i => range (e ∘ a i)) = range (range ∘ a'))
    (hu : IsSmoothCircleIsotopy (range A'.diagram.w) (fun i => e ∘ b i) b' ∨
      IsSmoothHandleslide (range A'.diagram.w) (fun i => e ∘ b i) b')
    (hz : HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z) :
    HasPairValue P F A' H₁ H₂ (fun i => range (a' i)) (fun i => range (b' i)) z := by
  obtain rfl := hnm
  set φ := realDiffeomorph e
  have hφb : IsSystem (range A'.diagram.w) fun i => φ ∘ b i := hw ▸ hb.map φ
  have hxb : HeegaardFloer.CurveFamily.Crosses a' fun i => φ ∘ b i :=
    crosses_symm fun j i t s hts => by
      obtain ⟨i', hi'⟩ := hl.ge (mem_range_self i)
      exact HS.transverse_of_range_eq (hφb.isSmoothEmbedding j)
        ((ha.isSmoothEmbedding i').diffeomorph_comp φ) (ha'.isSmoothEmbedding i) hi'.symm
        (fun t s h => crosses_symm (crosses_comp φ (fun i => (ha.isSmoothEmbedding i).contMDiff)
          (fun i => (hb.isSmoothEmbedding i).contMDiff) hx) j i' t s h) hts
  have h1 : HasPairValue P F A' H₁ H₂ (fun i => range (a' i)) (fun i => range (φ ∘ b i)) z := by
    refine (hz.of_map_eq hs he hw).congr ?_ ?_
    · simp only [← range_comp]
      exact hl.symm
    · simp only [← range_comp]
      rfl
  exact hu.elim (fun hu => h1.isotopy (hs ▸ hside) ha'
    ⟨hφb.isSmoothEmbedding, hφb.disjoint, hφb.disjoint_avoid, hxb⟩
    ⟨hb'.isSmoothEmbedding, hb'.disjoint, hb'.disjoint_avoid, hx'⟩ hu) fun hu =>
      HasPairValue.slide (hs ▸ hside) ha' hφb hb' hxb hx' hu h1

attribute [local instance] Kuperberg.opHopfObj in
/-- **The scalar of a stage stays when one family of circles moves.** -/
theorem IsStageValue.familyStep [ConnectedSpace X.carrier] (h : IsStageValue P F A z)
    (hA : IsFamilyStep A A') : IsStageValue P F A' z := by
  obtain ⟨hs, e, he, hw, hm⟩ := hA
  have hd := d_eq_of_equiv e.toHomeomorph hw
  have hA := A.isSystemPair_self
  have hA' := A'.isSystemPair_self
  rw [isStageValue_iff, hs]
  rcases hm with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact (isStageValue_iff.1 h).of_move h.isSide hs e he hw hd hA.lower hA.upper hA.crosses
      hA'.lower hA'.upper hA'.crosses hl hu
  · exact hasPairValue_op_iff.1 ((hasPairValue_op_iff.2 (isStageValue_iff.1 h)).of_move h.isSide hs
      e he hw hd hA.upper hA.lower (crosses_symm hA.crosses) hA'.upper hA'.lower
      (crosses_symm hA'.crosses) hu hl)

end FurtherProofs.KuperbergFramed
