/-
An excision along tori from its collars and the identification of the complements.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# An excision from its cut

An excision along tori between two twisted links is given by the collars of the tori and by the
identification of their complements. If the identification is a bijection and a local diffeomorphism
that preserves orientation, then its inverse is smooth and preserves orientation too.

## Main results

* `FarTopology.Excision.exists_torusExcision_of_cut`
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FarTopology.Excision

/-- The two tori of a pair of collars form a closed set. -/
theorem IsCollarPair.isClosed_coreTori {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) : IsClosed (coreTori c) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range
    ((h.1 i).1.continuous.comp (continuous_id.prodMk continuous_const))).isClosed

/-- An excision from collars and an injective local diffeomorphism between the complements of the
tori. -/
theorem exists_torusExcision_of_cut {X X' : TwistedLink} (F : Finset (Circle × Circle))
    (c : Fin 2 → TorusLine → X.Y) (c' : Fin 2 → TorusLine → X'.Y) (cut : X.Y → X'.Y)
    (hF : Odd F.card) (hc : IsCollarPair X F c) (hc' : IsCollarPair X' F c')
    (hloc : ∀ y ∉ coreTori c, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ cut y ∧
      X.orientation.PreservesAt X'.orientation cut y)
    (hbij : BijOn cut (coreTori c)ᶜ (coreTori c')ᶜ)
    (hneg : ∀ i p s, s < 0 → cut (c i (p, s)) = c' i (p, s))
    (hpos : ∀ i p s, 0 < s → cut (c i (p, s)) = c' i.rev (p, s))
    (hlink : cut '' X.link = X'.link)
    (hcurve : ∀ y ∉ coreTori c, cut y ∈ X'.curve ↔ y ∈ X.curve) :
    ∃ E : TorusExcision X X', E.feet = F ∧ E.collar = c ∧ E.collar' = c' ∧ E.cut = cut := by
  have : Nonempty X.Y := ⟨c 0 ((1, 1), 0)⟩
  have hopen : IsOpen (coreTori c)ᶜ := hc.isClosed_coreTori.isOpen_compl
  have hinv : ∀ y ∉ coreTori c, Function.invFunOn cut (coreTori c)ᶜ (cut y) = y := fun y hy =>
    hbij.injOn.leftInvOn_invFunOn hy
  have hdiff : ∀ y ∉ coreTori c, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (Function.invFunOn cut (coreTori c)ᶜ) (cut y) := fun y hy =>
    Manifold.isLocalDiffeomorphAt_invFunOn hopen hbij.injOn hy (hloc y hy).1
  refine ⟨{
    feet := F
    collar := c
    collar' := c'
    cut := cut
    uncut := Function.invFunOn cut (coreTori c)ᶜ
    odd_feet := hF
    isCollarPair := hc
    isCollarPair' := hc'
    contMDiffOn_cut := fun y hy => (hloc y hy).1.contMDiffAt.contMDiffWithinAt
    contMDiffOn_uncut := ?_
    mapsTo_cut := hbij.mapsTo
    mapsTo_uncut := ?_
    uncut_cut := hinv
    cut_uncut := fun y hy => Function.invFunOn_eq (hbij.surjOn hy)
    preserves_cut := fun y hy => (hloc y hy).2
    preserves_uncut := ?_
    cut_neg := hneg
    cut_pos := hpos
    image_link := hlink
    cut_mem_curve_iff := hcurve }, rfl, rfl, rfl, rfl⟩
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hy'
    exact (hdiff y hy).contMDiffAt.contMDiffWithinAt
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hy'
    rwa [hinv y hy]
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn hy'
    refine (hloc y hy).2.of_comp_right ?_ ((hdiff y hy).contMDiffAt.mdifferentiableAt (by simp))
      ((hloc y hy).1.contMDiffAt.mdifferentiableAt (by simp))
    refine (Manifold.Orientation.preservesAt_id X.orientation y).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact (hinv z hz).symm

end FarTopology.Excision
