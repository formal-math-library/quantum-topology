/-
The knot group acts on the fundamental quandle, with the peripheral subgroup as stabiliser.
-/
import Canon.Knot.Quandle
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.TubeRetraction
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.Topology.MovingStartAugmentation

/-!
# The augmentation of the fundamental quandle of a knot

An oriented neighbourhood of a knot restricts to a tube of its image, the complement of the knot
retracts onto the exterior, and so the group of the knot, based on the boundary torus, acts
transitively on the fundamental quandle; the operation is given by an equivariant map to the
group that sends a base element to the meridian, and the stabiliser of that element is the image
of the group of the boundary torus.

## Main results

* `Knot.IsOrientedNeighbourhood.isTube`: the closed unit disc bundle is a tube.
* `Knot.IsOrientedNeighbourhood.exists_augmentation`: the augmentation.
-/

open Metric Set Topology unitInterval
open scoped Quandles

noncomputable section

namespace Knot.IsOrientedNeighbourhood

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- An oriented knot with an oriented neighbourhood is an embedded circle. -/
theorem isEmbedding_core (h : IsOrientedNeighbourhood k ν) : IsEmbedding k := by
  have h1 : k = ν ∘ fun z : Circle => (z, (0 : ℂ)) := funext fun z => (h.core z).symm
  rw [h1]
  exact h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The closed unit disc bundle of an oriented neighbourhood is a tube of the image of the
knot. -/
theorem isTube (h : IsOrientedNeighbourhood k ν) :
    IsTube (range k) fun q : Circle × closedBall (0 : ℂ) 1 => ν (q.1, (q.2 : ℂ)) := by
  refine ⟨h.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      refine ⟨z, (h.core z).symm.trans ?_⟩
      exact congrArg (fun u => ν (z, u)) (show (0 : ℂ) = w from hw.symm)
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, by simp⟩), rfl, h.core z⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨ν '' (univ ×ˢ ball 0 1),
      h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball), ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(z, 0), by simp, h.core z⟩
    · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, ball_subset_closedBall hw.2⟩), rfl⟩

/-- The open disc bundle in terms of the tube. -/
theorem neighbourhoodExterior_eq (_h : IsOrientedNeighbourhood k ν) :
    neighbourhoodExterior ν = ((fun q : Circle × closedBall (0 : ℂ) 1 => ν (q.1, (q.2 : ℂ))) ''
      {q | ‖(q.2 : ℂ)‖ < 1})ᶜ := by
  refine congrArg compl (Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw, rfl⟩
  · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨(z, (w : ℂ)), hw, rfl⟩

/-- The exterior lies in the complement of the knot. -/
theorem neighbourhoodExterior_subset_compl (h : IsOrientedNeighbourhood k ν) :
    neighbourhoodExterior ν ⊆ (range k)ᶜ :=
  fun _ hx ⟨z, hz⟩ => hx ⟨(z, 0), by simp, (h.core z).trans hz⟩

/-- The inclusion of the exterior into the complement of the knot is half of a homotopy
equivalence, and the exterior is path connected. -/
theorem exists_exteriorHomotopyEquiv (h : IsOrientedNeighbourhood k ν) :
    (∃ e : ContinuousMap.HomotopyEquiv (neighbourhoodExterior ν) ↥(range k)ᶜ,
      e.toFun = ContinuousMap.inclusion h.neighbourhoodExterior_subset_compl) ∧
      IsPathConnected (neighbourhoodExterior ν) := by
  obtain ⟨H, hH0, hH1, hHfix⟩ := h.isTube.exists_radial_retraction
  rw [← h.neighbourhoodExterior_eq] at hH1
  simp only [← h.neighbourhoodExterior_eq] at hHfix
  let J : C(neighbourhoodExterior ν, ↥(range k)ᶜ) :=
    ContinuousMap.inclusion h.neighbourhoodExterior_subset_compl
  let r : C(↥(range k)ᶜ, neighbourhoodExterior ν) :=
    ⟨fun y => ⟨(H (1, y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), hH1 y⟩,
      (continuous_subtype_val.comp (H.continuous.comp (by fun_prop))).subtype_mk _⟩
  refine ⟨⟨⟨J, r, ?_, ?_⟩, rfl⟩, ?_⟩
  · have hrJ : r.comp J = ContinuousMap.id _ := ContinuousMap.ext fun x =>
      Subtype.ext (congrArg Subtype.val (hHfix 1 (J x) x.2) :)
    rw [hrJ]
  · exact ⟨{ toFun := fun x => H (unitInterval.symm x.1, x.2)
             map_zero_left := fun y => by
               rw [unitInterval.symm_zero]
               exact Subtype.ext rfl
             map_one_left := fun y => by simp [hH0] }⟩
  · have hk := SingularHomology.isPathConnected_compl_range_circle_of_homeomorph_sphere (Homeomorph.refl _)
      le_rfl ⟨k, h.isEmbedding_core.continuous⟩ h.isEmbedding_core.injective
    have : PathConnectedSpace ↥(range k)ᶜ := isPathConnected_iff_pathConnectedSpace.1 hk
    have hr : range (fun y => (r y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        neighbourhoodExterior ν := by
      refine Subset.antisymm (range_subset_iff.2 fun y => (r y).2) fun x hx => ⟨J ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (hHfix 1 (J ⟨x, hx⟩) hx)
    rw [← hr]
    exact isPathConnected_range (continuous_subtype_val.comp r.continuous)

/-- The group of the knot, based on the boundary torus, acts transitively on the fundamental
quandle, through an equivariant map that gives the operation and takes the meridian as a value
at an element whose stabiliser is the image of the group of the boundary torus. -/
theorem exists_augmentation (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν) :
    ∃ (_ : MulAction (FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)))
        (FundamentalQuandle h p))
      (c : FundamentalQuandle h p →
        FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)))
      (x₀ : FundamentalQuandle h p),
      MulAction.IsPretransitive (FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)))
        (FundamentalQuandle h p) ∧
      (∀ a b : FundamentalQuandle h p, a ◃ b = c a • b) ∧
      (∀ (g : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)))
        (a : FundamentalQuandle h p), c (g • a) = g * c a * g⁻¹) ∧
      c x₀ = h.isTube.meridian (1, 1) ∧
      ∀ g : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)),
        g • x₀ = x₀ ↔ g ∈ (FundamentalGroup.map h.isTube.boundaryTorus (1, 1)).range := by
  obtain ⟨⟨e, he⟩, hX⟩ := h.exists_exteriorHomotopyEquiv
  have : PathConnectedSpace (neighbourhoodExterior ν) :=
    isPathConnected_iff_pathConnectedSpace.1 hX
  have : PathConnectedSpace (neighbourhoodBoundary ν) :=
    h.boundaryHomeomorph.surjective.pathConnectedSpace h.boundaryHomeomorph.continuous
  set q₀ : neighbourhoodBoundary ν := h.boundaryPoint (1, 1)
  obtain ⟨act, c, x₀, htr, hact, heq, hc, hstab⟩ := MovingStart.exists_augmentation
    h.meridianFamily h.meridianFamily_zero h.meridianFamily_one q₀
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (q₀ : neighbourhoodExterior ν) p))
  have hbij := FundamentalGroup.map_bijective_of_homotopyEquiv e (q₀ : neighbourhoodExterior ν)
  rw [he] at hbij
  let E : FundamentalGroup (neighbourhoodExterior ν) q₀ ≃*
      FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)) :=
    MulEquiv.ofBijective (FundamentalGroup.map
      (ContinuousMap.inclusion h.neighbourhoodExterior_subset_compl) q₀) hbij
  let act₀ : MulAction (FundamentalGroup (neighbourhoodExterior ν) q₀)
      (FundamentalQuandle h p) := act
  let act' : MulAction (FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)))
      (FundamentalQuandle h p) := MulAction.compHom _ E.symm.toMonoidHom
  refine ⟨act', fun x => E (c x), x₀, ⟨fun x y => ?_⟩, fun a b => ?_, fun g a => ?_, ?_,
    fun g => ?_⟩
  · obtain ⟨g, hg⟩ := htr.exists_smul_eq x y
    refine ⟨E g, ?_⟩
    change E.symm (E g) • x = y
    rw [E.symm_apply_apply]
    exact hg
  · change MovingStart.followedBy _ b = E.symm (E (c a)) • b
    rw [E.symm_apply_apply]
    exact hact a b
  · change E (c (E.symm g • a)) = _
    rw [show c (E.symm g • a) = _ from heq (E.symm g) a, map_mul, map_mul, map_inv,
      E.apply_symm_apply]
  · refine (congrArg E hc).trans ?_
    refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
    ext1; funext t
    refine Subtype.ext ?_
    have h1 : h.boundaryHomeomorph.symm q₀ = (1, 1) :=
      h.boundaryHomeomorph.symm_apply_eq.2 rfl
    change ((h.meridianFamily (q₀, t)).1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    simp only [meridianFamily, ContinuousMap.coe_mk, h1]
    rfl
  · change E.symm g • (x₀ : FundamentalQuandle h p) = x₀ ↔ _
    refine (hstab (E.symm g)).trans ?_
    constructor
    · rintro ⟨l, hl⟩
      rw [← E.apply_symm_apply g, ← hl]
      induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((l.map h.boundaryHomeomorph.symm.continuous).cast
          (h.boundaryHomeomorph.symm_apply_eq.2 rfl).symm
          (h.boundaryHomeomorph.symm_apply_eq.2 rfl).symm)), ?_⟩
      refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
      ext1; funext t
      refine Subtype.ext ?_
      exact congrArg (fun x => x.1.1) (h.boundaryHomeomorph.apply_symm_apply (l t))
    · rintro ⟨l, rfl⟩
      induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (l.map h.boundaryPoint.continuous)), ?_⟩
      rw [eq_comm, MulEquiv.symm_apply_eq]
      exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))

end Knot.IsOrientedNeighbourhood
