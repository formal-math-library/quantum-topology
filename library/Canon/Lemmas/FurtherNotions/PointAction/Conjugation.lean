/-
Mapping classes conjugate the action of skeins on the space of a surface with banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.CylinderMap
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation

/-!
# The quantum representation conjugates the action of skeins

The skeins of the thickened surface without the intervals of the banded points act on the space of
the surface by gluing the cylinder with a framed link and the straight strands.  A diffeomorphism
which preserves the banded points moves framed links off the strands to such links, and its
operator of the quantum representation conjugates the action of a skein to that of the moved skein.

## Main results

* `FurtherNotions.PointAction.mem_diffeoGroup`: a diffeomorphism which preserves the banded points
  preserves the union of the intervals.
* `FurtherNotions.PointAction.map_thickenedHomeo_eq_conj`: the conjugation.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein StatementNotions WRT WRT.PointStateSpace

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- A diffeomorphism which preserves the banded points preserves the union of the intervals. -/
theorem image_intervalSet {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : P.IsPreserved f) : f '' intervalSet P = intervalSet P := by
  obtain ⟨σ, -, hσ⟩ := hf
  rw [intervalSet, image_iUnion, iUnion_congr fun i => (hσ i).1]
  exact σ.surjective.iUnion_comp fun i => P.interval i '' Icc (-1) 1

/-- A diffeomorphism which preserves the banded points is one of the surface marked by the union
of the intervals. -/
theorem mem_diffeoGroup (f : PreservingDiffeo P) :
    f.1.1.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (intervalSet P) := by
  refine ⟨⟨⟨f.1.1.contMDiff, f.1.1.symm.contMDiff, f.1.2⟩, fun x hx => ?_⟩, image_intervalSet f.2⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact hx.elim

variable {p : ℕ} {A : ℂˣ}

/-- The map of skeins induced by a diffeomorphism depends only on its ribbon class. -/
theorem skeinMap_eq_of_isotopic {f g : PreservingDiffeo P} (h : PreservingDiffeo.Isotopic f g) :
    SkeinModule.map (thickenedOrientation (S.surface.orientation.restrictOpens
        (QuantumRep.punctured (intervalSet P)))) (thickenedOrientation
        (S.surface.orientation.restrictOpens (QuantumRep.punctured (intervalSet P)))) ℂ A
        (QuantumRep.thickenedHomeo f.1.1.toHomeomorph (mem_diffeoGroup f).2) =
      SkeinModule.map (thickenedOrientation (S.surface.orientation.restrictOpens
        (QuantumRep.punctured (intervalSet P)))) (thickenedOrientation
        (S.surface.orientation.restrictOpens (QuantumRep.punctured (intervalSet P)))) ℂ A
        (QuantumRep.thickenedHomeo g.1.1.toHomeomorph (mem_diffeoGroup g).2) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact QuantumRep.skeinMap_eq_of_smoothIsotopicThrough (mem_diffeoGroup _) (mem_diffeoGroup _)
    ⟨fun t => (F t).1.1.toHomeomorph, fun t => mem_diffeoGroup (F t), hF, rfl, rfl⟩ A

/-- **Mapping classes conjugate the action of skeins.**  Let the skeins of the thickened surface
without the intervals act on the space of the surface with banded points by gluing: a framed link
sends the vector of a 3-manifold with a tangle to the vector of its gluing with the cylinder which
contains the squeezed link and the straight strands.  Then the operator of an extended ribbon
mapping class conjugates the action of a skein to the action of its image under `f × id`. -/
theorem map_thickenedHomeo_eq_conj
    {Φ : SkeinModule (thickenedOrientation (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P)))) ℂ A →ₗ[ℂ] Module.End ℂ (PointStateSpace p A P)}
    (hex : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
      (F : PointFilling P), ∃ (X : ExtendedBordismB F.1.1 S)
        (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
        F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂ ∧
        P.IsTangle X.toBordismB.outCollar (j₁ '' F.2.2.1 ∪
          j₂ '' (QuantumAction.squeeze S.surface '' QuantumRep.shadow L ∪ P.strands)))
    (hΦ : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
      (F : PointFilling P) (X : ExtendedBordismB F.1.1 S) (LX : Set X.toBordismB.carrier)
      (hLX : P.IsTangle X.toBordismB.outCollar LX)
      (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂ →
      LX = j₁ '' F.2.2.1 ∪
        j₂ '' (QuantumAction.squeeze S.surface '' QuantumRep.shadow L ∪ P.strands) →
      Φ (SkeinModule.mk _ ℂ A L) (mk p A F) = mk p A ⟨F.1, X, LX, hLX⟩)
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : IsRibbonQuantumRepresentation p A P ρ) (f : PreservingDiffeo P) (n : ℤ)
    (x : SkeinModule (thickenedOrientation (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P)))) ℂ A) :
    Φ (SkeinModule.map _ (thickenedOrientation (S.surface.orientation.restrictOpens
        (QuantumRep.punctured (intervalSet P)))) ℂ A
        (QuantumRep.thickenedHomeo f.1.1.toHomeomorph (mem_diffeoGroup f).2) x) =
      (ρ (RibbonClass.mk f, n)).conj (Φ x) := by
  obtain ⟨g, hgP, hfg⟩ := exists_isotopic_isCarried f
  rw [skeinMap_eq_of_isotopic hfg, show RibbonClass.mk f = RibbonClass.mk g from Quot.sound hfg]
  set T := ρ (RibbonClass.mk g, n)
  have hT : ∀ F, T (mk p A F) = mk p A (F.mapped g.1.2 hgP n) := apply_mk_of_isCarried hgP (hρ g n)
  suffices h : ∀ L L', QuantumRep.shadow L' = Prod.map g.1.1 id '' QuantumRep.shadow L →
      Φ (SkeinModule.mk _ ℂ A L') ∘ₗ T.toLinearMap =
        T.toLinearMap ∘ₗ Φ (SkeinModule.mk _ ℂ A L) by
    clear hex hΦ
    induction x using SkeinModule.induction_on with
    | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
    | hmk L =>
      obtain ⟨L', hL'⟩ := QuantumRep.exists_shadow_eq_image (mem_diffeoGroup g) L
      rw [QuantumRep.skeinMap_mk (mem_diffeoGroup g) A hL']
      refine LinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := T.surjective w
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun (h L L' hL') v
  intro L L' hL'
  refine hom_ext fun F => ?_
  obtain ⟨X, j₁, j₂, hX, hLX⟩ := hex L F
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ L F X _ hLX j₁ j₂ hX rfl]
  refine (congrArg _ (hT F)).trans (Eq.trans ?_ (hT _).symm)
  have hset : cylinderMap g.1.1 '' (QuantumAction.squeeze S.surface '' QuantumRep.shadow L ∪
      P.strands) = QuantumAction.squeeze S.surface '' QuantumRep.shadow L' ∪ P.strands := by
    rw [image_union, image_cylinderMap_strands hgP, hL', image_image, image_image]
    exact congrArg (· ∪ P.strands) (image_congr fun q _ => cylinderMap_squeeze q)
  refine hΦ L' _ _ _ _ j₁ _ (isGluing_mapped g.1.2 hgP hLX hX n)
    (congrArg (j₁ '' F.2.2.1 ∪ ·) ?_)
  rw [← hset]
  exact (image_congr fun q _ => congrArg j₂ ((cylinderMap g.1.1).symm_apply_apply q).symm).trans
    (image_image (j₂ ∘ (cylinderMap g.1.1).symm) (cylinderMap g.1.1) _).symm

end FurtherNotions.PointAction
