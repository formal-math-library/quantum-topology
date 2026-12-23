/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Basic
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Change
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Pieces

/-!
# Isotopic markings and isotopic tripod forms

Two markings of a surface are isotopic exactly when their tripod forms are: the seams of a standard
marking and the edges of its tripod form determine each other up to isotopy.

## Main results

* `FurtherNotions.LegoGraph.toClass_eq_iff`: isotopy of markings and of their tripod forms.
* `FurtherNotions.LegoGraph.HasLegs.exists_isotopy`, `HasLegs.toClass_eq`: the two directions, with the
  tripods as sets of arcs.
-/

open Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings
open BordismPresentation.SeamOrientation (corner edge)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Surface.Marking X} {N N' : FurtherTheory.Marking X}

/-- The sets of `F` which meet a pair of pants of `M` are the legs of the tripod in a standard
chart of it. -/
def HasLegs (M : Surface.Marking X) (F : Set (Set S)) : Prop :=
  ∀ P, IsPants M P → ∃ φ, M.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P ∧
    seamsIn F P = range fun k => φ '' segment ℝ (-Complex.I) (corner k)

/-- The edges of a tripod form are tripods of standard charts. -/
theorem IsTripodForm.hasLegs (h : IsTripodForm M N) : HasLegs M N.edges := by
  rintro P hP
  obtain ⟨x, hxP⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨φ, hφ, hx, hl⟩ := h.2.2 x (subset_region hP hxP)
  have e : φ '' openHoledDisc 2 pantsHoles = P :=
    (eq_connectedComponentIn_of_mem hφ.1.2.2.1 hx).trans
      (eq_connectedComponentIn_of_mem hP hxP).symm
  refine ⟨φ, hφ, e, ?_⟩
  rw [← e, hl, ← PantsParity.range_corner, ← range_comp]
  rfl

variable [FiniteDimensional ℝ E]

/-- A homeomorphism carries the tripods of a marking to those of the image marking. -/
theorem HasLegs.image {F : Set (Set S)} (h : HasLegs M F)
    (g : homeoGroup X.orientation (∅ : Set S)) :
    HasLegs (imageMarking g M) ((fun A => (g : S ≃ₜ S) '' A) '' F) := by
  intro P hP
  obtain ⟨_, hx⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨y, hy, rfl⟩ : _ ∈ (g : S ≃ₜ S) '' region I M.curves :=
    (image_compl_cut g M.curves).superset (subset_region hP hx)
  obtain ⟨Q, hQ, hyQ⟩ := exists_isPants_mem M hy
  obtain ⟨φ, hφ, rfl, hl⟩ := h Q hQ
  have e : (g : S ≃ₜ S) '' (φ '' openHoledDisc 2 pantsHoles) = P :=
    (eq_connectedComponentIn_of_mem (isCutComponent_image g hQ) (mem_image_of_mem _ hyQ)).trans
      (eq_connectedComponentIn_of_mem hP hx).symm
  refine ⟨(g : S ≃ₜ S) ∘ φ, isStandardChart_comp g hφ, by rw [image_comp, e], ?_⟩
  rw [← e, seamsIn_image, hl, ← range_comp]
  exact congrArg range (funext fun k => (image_comp _ _ _).symm)

/-- **Two tripods in each pair of pants.**  An isotopy which fixes the curves and the boundary
carries the one to the other. -/
theorem HasLegs.exists_isotopy {F G : Set (Set S)} (hF : HasLegs M F) (hG : HasLegs M G)
    (hF' : ∀ A ∈ F, (A ∩ region I M.curves).Nonempty)
    (hG' : ∀ A ∈ G, (A ∩ region I M.curves).Nonempty) :
    ∃ k : homeoGroup X.orientation (∅ : Set S), IsIsotopy k ∧
      (∀ x ∉ region I M.curves, (k : S ≃ₜ S) x = x) ∧ (fun A => (k : S ≃ₜ S) '' A) '' F = G := by
  refine exists_isotopy_of_forall_isPants (fun A hA => ?_) hG' fun P hP => ?_
  · obtain ⟨x, hxA, hx⟩ := hF' A hA
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hx
    obtain ⟨φ, hφ, rfl, hl⟩ := hF P hP
    obtain ⟨k, rfl⟩ : A ∈ range fun k => φ '' segment ℝ (-Complex.I) (corner k) :=
      hl ▸ ⟨hA, x, hxA, hxP⟩
    refine ⟨_, hP, ⟨x, hxA, hxP⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (isPieceChart_mapsTo hφ.1 (leg_subset_holedDisc k hz)).imp_right fun h h' => h' h
  · obtain ⟨φ, hφ, hφP, hφF⟩ := hF P hP
    obtain ⟨ψ, hψ, hψP, hψG⟩ := hG P hP
    obtain ⟨k, hk, hk0, π, hk1⟩ := exists_isotopy_legs hφ hψ (hφP.trans hψP.symm)
    refine ⟨k, hk, hφP ▸ hk0, ?_⟩
    rw [hφF, hψG, ← range_comp]
    exact (congrArg range (funext hk1)).trans
      (π.surjective.range_comp fun k => ψ '' segment ℝ (-Complex.I) (corner k))

/-- **One tripod in each pair of pants determines the class.**  Two markings with the same curves
and points whose standard charts have the same tripods are isotopic. -/
theorem HasLegs.toClass_eq {F : Set (Set S)} (h : HasLegs M F) (h' : HasLegs M' F)
    (hc : M.curves = M'.curves) (hp : M.points = M'.points) : M.toClass = M'.toClass := by
  have hseams : ∀ {M : Surface.Marking X} {φ : ℂ → S}, M.IsStandardChart φ →
      seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) = range fun k => φ '' edge k := by
    intro M φ hφ
    rw [hφ.2, ← PantsParity.range_edge, ← range_comp]
    rfl
  have hmeet : ∀ A ∈ M.seams, ∃ P, IsPants M' P ∧ (A ∩ P).Nonempty ∧
      A ⊆ P ∪ (region I M'.curves)ᶜ := fun A hA => by
    obtain ⟨x, hxA, hx⟩ := M.seam_meets A hA
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hx
    obtain ⟨φ, hφ, rfl, -⟩ := h P hP
    obtain ⟨k, rfl⟩ : A ∈ range fun k => φ '' edge k := hseams hφ ▸ ⟨hA, x, hxA, hxP⟩
    refine ⟨_, show IsCutComponent I M'.curves _ from hc ▸ hP, ⟨x, hxA, hxP⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← hc]
    exact (isPieceChart_mapsTo hφ.1 (triangle_subset_holedDisc
      (SeamOrientation.edge_subset k hz))).imp_right fun h h' => h' h
  obtain ⟨k, hk, hk0, hk1⟩ := exists_isotopy_of_forall_isPants hmeet M'.seam_meets fun P hP => by
    obtain ⟨φ, hφ, hφP, hφF⟩ := h P (show IsCutComponent I M.curves P from hc ▸ hP)
    obtain ⟨ψ, hψ, rfl, hψF⟩ := h' P hP
    have hφ' : IsPieceChart X M'.curves (M'.points ∪ X.markedPoints) 2 pantsHoles φ :=
      hc ▸ hp ▸ hφ.1
    have hleg : ∀ k, ∃ l, φ '' segment ℝ (-Complex.I) (corner k) =
        ψ '' segment ℝ (-Complex.I) (corner l) := fun k => by
      obtain ⟨l, hl⟩ := (hφF.symm.trans hψF).subset (mem_range_self k)
      exact ⟨l, hl.symm⟩
    obtain ⟨k, hk, hk0, π, hk1⟩ := exists_isotopy_seams Subset.rfl hψ.1 hφ' hφP.symm hleg
    refine ⟨k, hk, hk0, ?_⟩
    rw [← hφP, hseams hφ, hφP, hseams hψ, ← range_comp]
    exact (congrArg range (funext hk1)).trans (π.surjective.range_comp fun k => ψ '' edge k)
  have hfix : ∀ A ⊆ ⋃₀ M'.curves, (k : S ≃ₜ S) '' A = A := fun A hA => by
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx => hk0 x fun h => h (Or.inr (hA hx))
  have himage : imageMarking k M = M' := by
    refine Surface.Marking.ext ?_ ?_ hk1
    · show (fun c => (k : S ≃ₜ S) '' c) '' M.curves = M'.curves
      rw [hc, image_congr fun c hc => hfix c (subset_sUnion_of_mem hc), image_id']
    · show (k : S ≃ₜ S) '' M.points = M'.points
      rw [hp, hfix _ M'.points_subset]
  rw [← himage, toClass_imageMarking hk]

/-- **Isotopic markings have isotopic tripod forms, and conversely.** -/
theorem toClass_eq_iff (h : IsTripodForm M N) (h' : IsTripodForm M' N') :
    M.toClass = M'.toClass ↔ ∃ k : Homeomorph.fixing (I.boundary S),
      k ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧
        N'.curves = (fun c => (k : S ≃ₜ S) '' c) '' N.curves ∧
          N'.points = (k : S ≃ₜ S) '' N.points ∧
            N'.edges = (fun A => (k : S ≃ₜ S) '' A) '' N.edges := by
  constructor
  · intro he
    obtain ⟨g, hg, rfl⟩ := exists_imageMarking_eq he
    obtain ⟨k, hk, hk0, hk1⟩ := (h.hasLegs.image g).exists_isotopy h'.hasLegs (by
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨x, hxA, hx⟩ := N.edge_meets A hA
      rw [h.1] at hx
      exact ⟨_, mem_image_of_mem _ hxA,
        (image_compl_cut g M.curves).subset (mem_image_of_mem _ hx)⟩)
      fun A hA => by
        have := N'.edge_meets A hA
        rwa [h'.1] at this
    have hfix : ∀ A ⊆ ⋃₀ (imageMarking g M).curves, (k : S ≃ₜ S) '' A = A := fun A hA => by
      conv_rhs => rw [← image_id A]
      exact image_congr fun x hx => hk0 x fun h => h (Or.inr (hA hx))
    have hcomp : ∀ A : Set S, ((k * g : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) '' A =
        (k : S ≃ₜ S) '' ((g : S ≃ₜ S) '' A) := fun A =>
      image_comp (k : S ≃ₜ S) (g : S ≃ₜ S) A
    refine ⟨⟨(k * g : homeoGroup X.orientation (∅ : Set S)), homeoGroup_le_fixing (k * g).2⟩,
      Homeomorph.mem_isotopicToOne.2 (hk.mul_one hg), ?_, ?_, ?_⟩
    · rw [h'.1, h.1]
      exact image_congr fun c hc =>
        ((hcomp c).trans (hfix _ (subset_sUnion_of_mem (mem_image_of_mem _ hc)))).symm
    · rw [h'.2.1, h.2.1]
      exact ((hcomp _).trans (hfix _ (imageMarking g M).points_subset)).symm
    · rw [← hk1, image_image]
      exact image_congr fun A _ => (hcomp A).symm
  · rintro ⟨k, hk, hc, hp, he⟩
    have hk' := Homeomorph.mem_isotopicToOne.1 hk
    let g : homeoGroup X.orientation (∅ : Set S) := ⟨k, mem_homeoGroup_of_isotopic hk'⟩
    rw [← toClass_imageMarking (h := g) hk' M]
    refine (h.hasLegs.image g).toClass_eq (he ▸ h'.hasLegs) ?_ ?_
    · rw [← h'.1, hc, h.1]
      rfl
    · rw [← h'.2.1, hp, h.2.1]
      rfl

end FurtherNotions.LegoGraph
