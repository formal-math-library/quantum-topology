/-
The complement of a lasagna filling in a connected closed four-manifold is connected.
-/
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Lasagna.SphereSquare.Position.Shrink
import Canon.Lemmas.Manifold.ComplementImage

/-!
# Supports of lasagna fillings

The support of a filling is the union of its surface and its balls.  In a connected manifold of
dimension four without boundary its complement is connected and nonempty: finitely many points
do not disconnect, the balls are shrunk off a connected set containing two given points, and a
surface has codimension two.

## Main definitions

* `Lasagna.Filling.support`: the surface and the balls.

## Main results

* `Lasagna.Filling.isPreconnected_compl_support`: the complement is connected and nonempty.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Metric

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- A surface is compact. -/
theorem Surface.isCompact_points (S : Surface I W) : IsCompact S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, hι, -, -, -, -, -, hc, -⟩ := S.exists_parametrization'
  exact hc ▸ isCompact_range hι.continuous

variable {bd : OrientedFramedLink I W} {κ : Type} [Finite κ] {L : κ → SphereLink}

/-- The support of a filling: its surface and its balls. -/
def Filling.support (F : Filling o bd L) : Set W := F.surface.carrier ∪ ⋃ i, (F.ball i).image

/-- The surface lies in the support. -/
theorem Filling.carrier_subset_support (F : Filling o bd L) : F.surface.carrier ⊆ F.support :=
  subset_union_left

/-- The balls lie in the support. -/
theorem Filling.image_subset_support (F : Filling o bd L) (i : κ) :
    (F.ball i).image ⊆ F.support :=
  (subset_iUnion (fun j => (F.ball j).image) i).trans subset_union_right

/-- The support is compact. -/
theorem Filling.isCompact_support (F : Filling o bd L) : IsCompact F.support :=
  F.surface.isCompact_points.union (isCompact_iUnion fun i => (F.ball i).isCompact_image)

/-- Finitely many points do not disconnect a connected manifold without boundary of dimension
four. -/
theorem isPreconnected_compl_of_finite [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4)
    [BoundarylessManifold I W] [PreconnectedSpace W] [Nonempty W] {F : Set W} (hF : F.Finite) :
    IsPreconnected Fᶜ ∧ Fᶜ.Nonempty := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp [isPreconnected_univ]
  | @insert a s _ hs ih =>
    have e : (insert a s)ᶜ = sᶜ \ {a} := by rw [sdiff_eq, ← compl_union, union_singleton]
    have h := Manifold.isPreconnected_sdiff_of_image (J := 𝓘(ℝ)) (S := ℝ) (I := I)
      (by simp [hE]) hs.isClosed.isOpen_compl ih.1
      (fun x _ => BoundarylessManifold.isInteriorPoint) (c := fun _ => a) contMDiff_const
      (G := {a}) fun x hx => ⟨0, (mem_singleton_iff.1 hx.1).symm⟩
    exact e ▸ ⟨h.1, h.2 ih.2⟩

/-- **The complement of a filling is connected**, and nonempty, in a connected manifold of
dimension four without boundary. -/
theorem Filling.isPreconnected_compl_support [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4)
    [BoundarylessManifold I W] [PreconnectedSpace W] [LocallyPathConnectedSpace W] [Nonempty W] (F : Filling o bd L) :
    IsPreconnected F.supportᶜ ∧ F.supportᶜ.Nonempty := by
  set V : Set W := (⋃ i, (F.ball i).image)ᶜ with hV
  have hVo : IsOpen V :=
    (isClosed_iUnion_of_finite fun i => (F.ball i).isCompact_image.isClosed).isOpen_compl
  -- the balls are shrunk off a connected set off the centres
  have hP := isPreconnected_compl_of_finite hE
    (finite_range fun i => (F.ball i).centre) (W := W) (I := I)
  have shrink : ∀ C O : Set W, IsClosed C → (∀ i, (F.ball i).centre ∉ C) → IsOpen O →
      (∀ i, (F.ball i).image ⊆ O) → ∃ f : W ≃ₜ W, EqOn f id Oᶜ ∧ f ⁻¹' C ⊆ V := by
    intro C O hC hc hO hb
    obtain ⟨ψ, -, hoff, hdis⟩ :=
      exists_isFixingIsotopy_balls_disjoint F.ball F.disjoint' hC hc hO hb
    refine ⟨(ψ 1).toHomeomorph, fun y hy => hoff 1 y hy, fun z hz hzb => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzb
    exact disjoint_left.1 (hdis i) (mem_image_of_mem _ hi) hz
  have hne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hP.2
    obtain ⟨f, -, hf⟩ := shrink {x} univ isClosed_singleton
      (fun i h => hx ⟨i, mem_singleton_iff.1 h⟩) isOpen_univ fun i => subset_univ _
    exact ⟨f.symm x, hf (by simp)⟩
  have hcV : ∀ x ∈ V, x ∈ (range fun i => (F.ball i).centre)ᶜ := by
    rintro _ hx ⟨i, rfl⟩
    exact hx (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩)
  have hVc : IsPreconnected V := by
    refine isPreconnected_of_forall_pair fun p hp q hq => ?_
    have hcp : IsPathConnected (range fun i => (F.ball i).centre)ᶜ := by
      exact ((finite_range _).isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
        ⟨hP.2, hP.1⟩
    obtain ⟨γ, hγ⟩ := hcp.joinedIn p (hcV p hp) q (hcV q hq)
    obtain ⟨f, hfix, hf⟩ := shrink (range γ) ({p, q}ᶜ) (isCompact_range γ.continuous).isClosed
      (fun i ⟨t, ht⟩ => hγ t ⟨i, ht.symm⟩) ((toFinite {p, q}).isClosed.isOpen_compl)
      fun i z hz hzp => by
        rcases hzp with rfl | rfl
        exacts [hp (mem_iUnion.2 ⟨i, hz⟩), hq (mem_iUnion.2 ⟨i, hz⟩)]
    have hfp : f p = p := hfix (by simp)
    have hfq : f q = q := hfix (by simp)
    exact ⟨f ⁻¹' range γ, hf, ⟨0, by simp [hfp]⟩, ⟨1, by simp [hfq]⟩,
      congrFun f.image_symm (range γ) ▸ (isPreconnected_range γ.continuous).image _
        f.symm.continuous.continuousOn⟩
  -- the surface
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, hι, -, -, -, -, -, hc, -⟩ :=
    F.surface.exists_parametrization'
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X
  have h := Manifold.isPreconnected_sdiff_of_image (J := 𝓡∂ 2) (S := X) (I := I)
    (by simp [hE]) hVo hVc (fun x _ => BoundarylessManifold.isInteriorPoint)
    (hι.of_le (by simp)) (G := F.surface.carrier) (inter_subset_left.trans hc.subset)
  have e : F.supportᶜ = V \ F.surface.carrier := by
    rw [Filling.support, compl_union, hV, Set.sdiff_eq, inter_comm]
  exact e ▸ ⟨h.1, h.2 hne⟩

end Lasagna

end
