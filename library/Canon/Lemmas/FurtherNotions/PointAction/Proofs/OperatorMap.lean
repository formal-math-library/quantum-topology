/-
The operator space of a surface with coloured marked points acts on the space of the surface.
-/
import Canon.Lemmas.FurtherNotions.PointAction.IntervalShrink
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointMapConjugation
import Canon.Lemmas.QuantumRep.Homomorphism

/-!
# The operator space of a closed surface with coloured marked points and its vector space

The skeins of the thickened surface without the centres of the intervals of the banded points are
those of the thickened surface without the intervals, so they act on the vector space of the surface
with these points.  When the relations of the operator space act by zero, the operator space maps to
the endomorphisms of this vector space, and the action of the mapping class group on the operator
space becomes the conjugation by the operators of the quantum representation.

## Main definitions

* `FurtherNotions.PointAction.markedMap P`: the action of the skeins of the thickened surface without
  the centres.

## Main results

* `FurtherNotions.PointAction.markedMap_map_thickenedHomeo`: the quantum representation conjugates it.
* `FurtherNotions.PointAction.operatorMap_rep`: the same for the operator space.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein StatementNotions TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumRep (punctured thickenedHomeo)

variable {S : ExtendedSurface} (P : BandedPoints S)

/-- The orientation of the thickened surface without the centres of the intervals. -/
abbrev markedOrientation : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (punctured (markedPoints P) × ℝ) :=
  thickenedOrientation (S.surface.orientation.restrictOpens (punctured (markedPoints P)))

/-- The inclusion of the thickened surface without the intervals in the thickened surface without
their centres. -/
def offInclusion : punctured (intervalSet P) × ℝ → punctured (markedPoints P) × ℝ :=
  Prod.map (Opens.inclusion (punctured_intervalSet_le P)) id

/-- The skeins of the thickened surface without the intervals are those of the thickened surface
without their centres. -/
def offEquiv (A : ℂˣ) :
    SkeinModule (offOrientation P) ℂ A ≃ₗ[ℂ] SkeinModule (markedOrientation P) ℂ A :=
  LinearEquiv.ofBijective (SkeinModule.map (offOrientation P) (markedOrientation P) ℂ A
    (offInclusion P)) (bijective_map_punctured P ℂ A)

/-- The inclusion is smooth, injective and keeps the orientation. -/
theorem offInclusion_embedding :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (offInclusion P) ∧
      Injective (offInclusion P) ∧
      (offOrientation P).Preserves (markedOrientation P) (offInclusion P) := by
  have hι : ContMDiff (𝓡 2) (𝓡 2) ∞ (Opens.inclusion (punctured_intervalSet_le P)) :=
    contMDiff_inclusion _
  exact ⟨hι.prodMap contMDiff_id, (Set.inclusion_injective _).prodMap injective_id,
    Manifold.Orientation.Preserves.prodMap
      (SkeinModule.preserves_inclusion S.surface.orientation (punctured_intervalSet_le P))
      (Manifold.Orientation.Preserves.id _) (hι.mdifferentiable (by simp)) mdifferentiable_id⟩

variable {P} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

variable (P) in
/-- The action on the space of a surface with banded points of the skeins of the thickened surface
without the centres of the intervals. -/
def markedMap : SkeinModule (markedOrientation P) ℂ A →ₗ[ℂ] Module.End ℂ (PointStateSpace p A P) :=
  (pointMap hp hA P).comp (offEquiv P A).symm.toLinearMap

/-- A skein of the thickened surface without the intervals acts as it does there. -/
theorem markedMap_offEquiv (x : SkeinModule (offOrientation P) ℂ A) :
    markedMap P hp hA (offEquiv P A x) = pointMap hp hA P x :=
  congrArg (pointMap hp hA P) ((offEquiv P A).symm_apply_apply x)

/-- **Mapping classes conjugate the operators of skeins.**  Let a diffeomorphism of the surface
preserve the banded points and their centres.  The operators of its ribbon mapping class conjugate
the operator of a skein to that of its image. -/
theorem markedMap_map_thickenedHomeo
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : IsRibbonQuantumRepresentation p A P ρ)
    (f : Surface.diffeoGroup S.surface.orientation (markedPoints P)) (g : PreservingDiffeo P)
    (hfg : ∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) (n : ℤ)
    (x : SkeinModule (markedOrientation P) ℂ A) :
    markedMap P hp hA (SkeinModule.map (markedOrientation P) (markedOrientation P) ℂ A
        (thickenedHomeo (f : S.surface.carrier ≃ₜ S.surface.carrier) f.2.2) x) =
      (ρ (RibbonClass.mk g, n)).conj (markedMap P hp hA x) := by
  obtain ⟨y, rfl⟩ := (offEquiv P A).surjective x
  obtain ⟨hi, hii, hio⟩ := offInclusion_embedding P
  have hg := mem_diffeoGroup g
  have h1 := SkeinModule.map_comp (R := ℂ) (A := A)
    (QuantumRep.contMDiff_thickenedHomeo _ f.2.2 f.2.1.1.1) (thickenedHomeo _ f.2.2).injective
    (QuantumRep.preserves_thickenedHomeo S.surface.orientation _ f.2.2 f.2.1.1.1 f.2.1.1.2.2)
    hi hii hio
  have h2 := SkeinModule.map_comp (R := ℂ) (A := A) hi hii hio
    (QuantumRep.contMDiff_thickenedHomeo _ hg.2 hg.1.1.1) (thickenedHomeo _ hg.2).injective
    (QuantumRep.preserves_thickenedHomeo S.surface.orientation _ hg.2 hg.1.1.1 hg.1.1.2.2)
  have h3 : thickenedHomeo (f : S.surface.carrier ≃ₜ S.surface.carrier) f.2.2 ∘ offInclusion P =
      offInclusion P ∘ thickenedHomeo g.1.1.toHomeomorph hg.2 :=
    funext fun q => Prod.ext (Subtype.ext (hfg q.1).symm) rfl
  have h4 : SkeinModule.map (markedOrientation P) (markedOrientation P) ℂ A
      (thickenedHomeo (f : S.surface.carrier ≃ₜ S.surface.carrier) f.2.2) (offEquiv P A y) =
        offEquiv P A (SkeinModule.map (offOrientation P) (offOrientation P) ℂ A
          (thickenedHomeo g.1.1.toHomeomorph hg.2) y) :=
    LinearMap.congr_fun (h1.symm.trans ((congrArg _ h3).trans h2)) y
  rw [h4, markedMap_offEquiv, markedMap_offEquiv, pointMap_map_thickenedHomeo hp hA hρ]

variable {c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ}
  {d : S.surface.carrier → ℕ}

/-- The map from the operator space of the surface with coloured marked points to the endomorphisms
of the space of the surface with banded points at them, when the relations act by zero. -/
def operatorMap (h : QuantumRep.relations (markedOrientation P) A c d ≤
      LinearMap.ker (markedMap P hp hA)) :
    QuantumRep.OperatorSpace S.surface.orientation (markedPoints P) A c d →ₗ[ℂ]
      Module.End ℂ (PointStateSpace p A P) :=
  (QuantumRep.relations (markedOrientation P) A c d).liftQ (markedMap P hp hA) h

/-- The class of a framed link in the operator space acts as its skein. -/
theorem operatorMap_mk (h : QuantumRep.relations (markedOrientation P) A c d ≤
      LinearMap.ker (markedMap P hp hA))
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)) :
    operatorMap hp hA h (QuantumRep.OperatorSpace.mk _ _ A c d L) =
      markedMap P hp hA (SkeinModule.mk (markedOrientation P) ℂ A L) :=
  rfl

/-- **The action on links is the conjugation by the action on the vector space.**  Let a mapping
class of the surface with marked points have a representative which preserves the coloured banded
points.  Its action on the operator space becomes, on the endomorphisms of the space of the surface,
the conjugation by the operators of its ribbon classes. -/
theorem operatorMap_rep (h : QuantumRep.relations (markedOrientation P) A c d ≤
      LinearMap.ker (markedMap P hp hA))
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : IsRibbonQuantumRepresentation p A P ρ)
    (f : Surface.diffeoGroup S.surface.orientation (markedPoints P)) (g : PreservingDiffeo P)
    (hfg : ∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) (n : ℤ)
    (hf : QuantumRep.PreservesColours d
      (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P)))
    (x : QuantumRep.OperatorSpace S.surface.orientation (markedPoints P) A c d) :
    operatorMap hp hA h (QuantumRep.rep S.surface.orientation (markedPoints P) A c d
        (QuotientGroup.mk f) hf x) =
      (ρ (RibbonClass.mk g, n)).conj (operatorMap hp hA h x) := by
  refine LinearMap.congr_fun (f := (operatorMap hp hA h).comp (QuantumRep.rep S.surface.orientation
    (markedPoints P) A c d (QuotientGroup.mk f) hf).toLinearMap)
    (g := (ρ (RibbonClass.mk g, n)).conj.toLinearMap.comp (operatorMap hp hA h))
    (LinearMap.ext_on_range (QuantumRep.span_range_operatorSpace_mk _ _ A c d) fun L => ?_) x
  obtain ⟨L', hL'⟩ := QuantumRep.exists_shadow_eq_image f.2 L
  have h1 := QuantumRep.rep_mk_of_shadow (A := A) (c := c) hf f rfl hL'
  refine (congrArg (operatorMap hp hA h) h1).trans ?_
  rw [operatorMap_mk, ← QuantumRep.skeinMap_mk f.2 A hL']
  exact markedMap_map_thickenedHomeo hp hA hρ f g hfg n _

end FurtherNotions.PointAction
