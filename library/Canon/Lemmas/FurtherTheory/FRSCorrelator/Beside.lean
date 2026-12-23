/-
A decorated cobordism from the empty surface with a closed manifold put beside it.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Closed manifolds beside decorated cobordisms

A closed manifold put beside a cobordism from the empty surface leaves both ends as they are; the
ribbon graph stays in the old part, and so does its figure.

## Main definitions

* `FurtherTheory.FRSCorrelator.besideBordism`: the bordism with the closed manifold beside it.
* `FurtherTheory.FRSCorrelator.besideGraph`: the ribbon graph in it.

## Main results

* `FurtherTheory.FRSCorrelator.image_figure_besideGraph_fst`,
  `FurtherTheory.FRSCorrelator.image_figure_besideGraph_snd`: maps that agree on the old part see
  the same figures.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  (P : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
  {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}

/-- The closed manifold `P` beside `W`, with the ends of `W`. -/
def besideBordism (W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface) :
    BordismB (DecoratedSurface.empty (C := C)).surface S.surface where
  carrier := P.carrier ⊕ W.carrier
  orientation := P.orientation.sum W.orientation
  inCollar := Sum.inr ∘ W.inCollar
  outCollar := Sum.inr ∘ W.outCollar
  isLocalDiffeomorph_inCollar p :=
    isLocalDiffeomorphAt_inr_comp_iff.2 (W.isLocalDiffeomorph_inCollar p)
  injective_inCollar := Sum.inr_injective.comp W.injective_inCollar
  preserves_inCollar :=
    (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2 W.preserves_inCollar
  isLocalDiffeomorph_outCollar p :=
    isLocalDiffeomorphAt_inr_comp_iff.2 (W.isLocalDiffeomorph_outCollar p)
  injective_outCollar := Sum.inr_injective.comp W.injective_outCollar
  reverses_outCollar := by
    have h := W.reverses_outCollar
    unfold Manifold.Orientation.Reverses at h ⊢
    rw [Manifold.Orientation.neg_sum]
    exact (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2 h
  disjoint_range := by
    rw [range_comp, range_comp, disjoint_image_iff Sum.inr_injective]
    exact W.disjoint_range
  boundary_eq := by
    have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstance
    have hP : (𝓡∂ (2 + 1)).boundary P.carrier = ∅ := by
      rw [P.boundary_eq, eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
        (ClosedOrientedManifold.empty 2).carrier | p.1.1 0 = 0}, image_empty, image_empty,
        union_empty]
    rw [ModelWithCorners.boundary_disjointUnion, hP, image_empty, empty_union, W.boundary_eq,
      image_union, ← image_comp, ← image_comp]

/-- The ribbon graph `T` of `W` beside `P`. -/
def besideGraph (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := S) (besideBordism P W) where
  bottom := T.bottom
  top := T.top
  diagram := T.diagram
  nhd := T.nhd
  chart h := Sum.inr ∘ T.chart h
  isOpen_nhd := T.isOpen_nhd
  support_subset_nhd := T.support_subset_nhd
  contMDiffOn_chart h := ContMDiff.inr.comp_contMDiffOn (T.contMDiffOn_chart h)
  injOn_chart h := Sum.inr_injective.comp_injOn (T.injOn_chart h)
  preservesAt_chart h p hp :=
    (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ p).2 (T.preservesAt_chart h p hp)
  bottom_end a ha := by
    obtain ⟨p, hp, -⟩ := T.bottom_end a ha
    exact (Set.notMem_empty p hp).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end a ha := by
    obtain ⟨p, hp, h, hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ :=
      T.top_end a ha
    exact ⟨p, hp, h, hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg,
      fun q hq u hu => ⟨(hφ q hq u hu).1, congrArg Sum.inr (hφ q hq u hu).2⟩⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ :=
      T.marks_top p hp
    exact ⟨a, ha, h, hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg,
      fun q hq u hu => ⟨(hφ q hq u hu).1, congrArg Sum.inr (hφ q hq u hu).2⟩⟩

variable (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  (e : (besideBordism P W).carrier → Y) (f : W.carrier → Y) (hf : ∀ w, e (Sum.inr w) = f w)

omit [TopologicalSpace Y] in
include hf in
/-- A map that agrees with `f` on the old part sees the coupons that `f` sees. -/
theorem image_figure_besideGraph_snd :
    (fun w => (e ∘ w.1, w.2)) '' (besideGraph P T).figure.2 =
      (fun w => (f ∘ w.1, w.2)) '' T.figure.2 := by
  by_cases h : T.nhd.Nonempty
  · rw [show (besideGraph P T).figure.2 = {w | ∃ w₀ ∈ T.diagram.figure.2, w.2 = w₀.2 ∧
        IsSameCoupon (((besideGraph P T).chart h) ∘ w₀.1) w.1} from congrArg Prod.snd (iSup_pos h),
      show T.figure.2 = {w | ∃ w₀ ∈ T.diagram.figure.2, w.2 = w₀.2 ∧
        IsSameCoupon ((T.chart h) ∘ w₀.1) w.1} from congrArg Prod.snd (iSup_pos h)]
    ext w
    constructor
    · rintro ⟨w', ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨(T.chart h ∘ w₀.1 ∘ ρ, w'.2), ⟨w₀, hw₀, hc, ρ, fun _ => rfl, hρ'⟩,
        Prod.ext (funext fun q => ((congrArg e (hρ q)).trans (hf _)).symm) rfl⟩
    · rintro ⟨w', ⟨w₀, hw₀, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨(Sum.inr ∘ w'.1, w'.2),
        ⟨w₀, hw₀, hc, ρ, fun q => congrArg Sum.inr (hρ q), hρ'⟩,
        Prod.ext (funext fun q => hf _) rfl⟩
  · rw [show (besideGraph P T).figure = ⊥ from iSup_neg h, show T.figure = ⊥ from iSup_neg h]
    exact (image_empty _).trans (image_empty _).symm

include hf in
/-- A map that agrees with `f` on the old part sees the ribbons that `f` sees. -/
theorem image_figure_besideGraph_fst :
    (fun z : Σ w : (besideBordism P W).carrier,
        TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C =>
      (⟨e z.1, mfderiv (𝓡∂ (2 + 1)) J e z.1 z.2.1, mfderiv (𝓡∂ (2 + 1)) J e z.1 z.2.2.1,
        z.2.2.2⟩ : Σ y : Y, TangentSpace J y × TangentSpace J y × C)) ''
        (besideGraph P T).figure.1 =
      (fun z : Σ w : W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C =>
        (⟨f z.1, mfderiv (𝓡∂ (2 + 1)) J f z.1 z.2.1, mfderiv (𝓡∂ (2 + 1)) J f z.1 z.2.2.1,
          z.2.2.2⟩ : Σ y : Y, TangentSpace J y × TangentSpace J y × C)) '' T.figure.1 := by
  obtain rfl : f = e ∘ Sum.inr := funext fun w => (hf w).symm
  by_cases h : T.nhd.Nonempty
  · rw [show (besideGraph P T).figure.1 = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨(besideGraph P T).chart h z.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((besideGraph P T).chart h) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((besideGraph P T).chart h) z.1 z.2.2.1,
          z.2.2.2⟩ : Σ w : (besideBordism P W).carrier,
            TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
          {z ∈ T.diagram.figure.1 | z.1 ∈ openCube} from congrArg Prod.fst (iSup_pos h),
      show T.figure.1 = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨T.chart h z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ w : W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
          {z ∈ T.diagram.figure.1 | z.1 ∈ openCube} from congrArg Prod.fst (iSup_pos h),
      image_image, image_image]
    refine image_congr fun z _ => ?_
    have hd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        ((Sum.inr : W.carrier → P.carrier ⊕ W.carrier) ∘ T.chart h) z.1 =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z.1 :=
      Manifold.mfderiv_inr_comp (T.chart h) z.1
    have he : mfderiv (𝓡∂ (2 + 1)) J (e ∘ Sum.inr) (T.chart h z.1) =
        mfderiv (𝓡∂ (2 + 1)) J e (Sum.inr (T.chart h z.1)) :=
      Manifold.mfderiv_comp_inr e (T.chart h z.1)
    exact Sigma.ext rfl (heq_of_eq (Prod.ext
      ((congrArg _ (congrArg (fun L => L z.2.1) hd)).trans
        (congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z.1 z.2.1))
          he).symm)
      (Prod.ext ((congrArg _ (congrArg (fun L => L z.2.2.1) hd)).trans
        (congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z.1 z.2.2.1))
          he).symm) rfl)))
  · rw [show (besideGraph P T).figure = ⊥ from iSup_neg h, show T.figure = ⊥ from iSup_neg h]
    exact (image_empty _).trans (image_empty _).symm

end FurtherTheory.FRSCorrelator

end
