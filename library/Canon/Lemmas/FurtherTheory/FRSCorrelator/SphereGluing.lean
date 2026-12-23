/-
Gluing two ribbon graphs in balls to a drawing in the 3-sphere.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FurtherTheory.FRSCorrelator.ClosingLift
import Canon.Lemmas.SingularCohomology.One

/-!
# Gluing two balls with ribbon graphs

A graph in a ball with the two ends of the diameter on its boundary and a graph in the ball read
backwards glue to a drawing in the 3-sphere as soon as, read in one lift of space, the drawing off
the unit sphere is the union of the two figures.

## Main results

* `FurtherTheory.FRSCorrelator.map_figure_eq`: the figure of a graph read in space.
* `FurtherTheory.FRSCorrelator.isGluing_of_image`: the gluing.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.ArcBall
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The part of a figure of space whose ribbons lie in the open cube. -/
def cubePart (F : Figure C) : Figure C :=
  ({z ∈ F.1 | z.1 ∈ openCube}, F.2)

/-- The figure of a graph, carried by a map `j` which near the drawing is a lift `L` of a map `g` of
space, is the lift of the image of the drawing under `g`. -/
theorem map_figure_eq {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (hne : T.nhd.Nonempty)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (2 + 1)) N]
    {j : W.carrier → N} (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j)
    {L : ℝ × ℝ × ℝ → N} (hL : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) L)
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ z ∈ (cubePart T.diagram.figure).1, DifferentiableAt ℝ g z.1)
    (he : ∀ z ∈ (cubePart T.diagram.figure).1, j ∘ T.chart hne =ᶠ[𝓝 z.1] L ∘ g)
    (hw : ∀ w ∈ T.diagram.figure.2, ∀ q, j (T.chart hne (w.1 q)) = L (g (w.1 q))) :
    T.figure.map j = Figure.image (𝓡∂ (2 + 1)) L ((cubePart T.diagram.figure).map g) := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · have h1 : T.figure.1 = (fun z => ⟨T.chart hne z.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne) z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne) z.1 z.2.2.1, z.2.2.2⟩) ''
          (cubePart T.diagram.figure).1 := congrArg Prod.fst (iSup_pos hne)
    show _ '' T.figure.1 = _ '' (_ '' (cubePart T.diagram.figure).1)
    rw [h1, image_image, image_image]
    refine image_congr fun z hz => ?_
    have hz' : z.1 ∈ T.nhd := T.support_subset_nhd
      ⟨T.diagram.support_eq_figure.symm ▸ Or.inl ⟨z, hz.1, rfl⟩, hz.2⟩
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne) z.1 :=
      ((T.contMDiffOn_chart hne).contMDiffAt (T.isOpen_nhd.mem_nhds hz')).mdifferentiableAt
        (by simp)
    have hd : ∀ v, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart hne z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart hne) z.1 v) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) L (g z.1) (fderiv ℝ g z.1 v) := fun v => by
      refine (mfderiv_comp_apply z.1 (hj _) hc v).symm.trans ?_
      refine (DFunLike.congr_fun (he z hz).mfderiv_eq v).trans ?_
      refine (mfderiv_comp_apply z.1 (hL _) (hg z hz).mdifferentiableAt v).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    exact Sigma.ext (he z hz).self_of_nhds (heq_of_eq (Prod.ext (hd _) (Prod.ext (hd _) rfl)))
  · refine (T.mem_figure_map_snd_iff j w).trans ⟨?_, ?_⟩
    · rintro ⟨_, w₀, hw₀, e, h⟩
      refine ⟨_, ⟨w₀, hw₀, rfl⟩, e, ?_⟩
      rwa [show j ∘ T.chart hne ∘ w₀.1 = L ∘ g ∘ w₀.1 from funext (hw w₀ hw₀)] at h
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, e, h⟩
      refine ⟨hne, w₀, hw₀, e, ?_⟩
      rwa [show j ∘ T.chart hne ∘ w₀.1 = L ∘ g ∘ w₀.1 from funext (hw w₀ hw₀)]

/-- The twist fixes the two ends of the diameter. -/
theorem radialTwist_endPoint (M : CGP.UnitBall.Model) {φ : ℝ → ℝ} (hR : ∀ t, 1 / 16 ≤ t → φ t = t)
    (h0 : φ 0 = 0) (i : Fin 2) :
    CGP.UnitBall.radialTwist φ (M.ι (M.W.outEnd (endPoint i))) = (ribbonSign i, 0, 0) := by
  have h : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hι : M.ι (M.W.outEnd (endPoint i)) = (ribbonSign i, 0, 0) := by
    refine (M.ι_outCollar (Manifold.halfLineMk 0) (by rw [h]; norm_num) (endPoint i)).trans ?_
    rw [h, coe_endPoint]
    simp
  obtain ⟨-, e1, -, e2⟩ := axisTwist_values hR h0 (a := 1 / 4) ⟨by norm_num, by norm_num⟩
  rcases ribbonSign_cases i with h | h <;> rw [hι, h, radialTwist_axis hR (by norm_num)]
  · rw [e1]
  · rw [e2]

variable {M : CGP.UnitBall.Model} {j₁ : M.W.carrier → (BordismB.sphere 2).carrier}
  {j₂ : M.W.reverse.carrier → (BordismB.sphere 2).carrier}

/-- **Two graphs in balls glue to a drawing in the 3-sphere** whose ribbons off the unit sphere and
whose coupons are theirs. -/
theorem isGluing_of_image {c : Fin 2 → C}
    {A : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := arcSphere c) M.W}
    {B : CobordismGraph (S := arcSphere c) (S' := (DecoratedSurface.empty : DecoratedSurface C))
      M.W.reverse}
    {T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := DecoratedSurface.empty) (BordismB.sphere 2)}
    (hglue : BordismB.IsGluing M.W M.W.reverse (BordismB.sphere 2) j₁ j₂)
    {L : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier} (hL : Function.Injective L)
    (hseam : ∀ v, L v ∈ range (j₁ ∘ M.W.outEnd) ↔ radSq v = 1)
    (hend : ∀ i, j₁ (M.W.outEnd (endPoint i)) = L (ribbonSign i, 0, 0))
    {F A' B' : Figure C} (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) L F)
    (hA : A.figure.map j₁ = Figure.image (𝓡∂ (2 + 1)) L A')
    (hB : B.figure.map j₂ = Figure.image (𝓡∂ (2 + 1)) L B')
    (h₁ : {z ∈ F.1 | radSq z.1 ≠ 1} = A'.1 ∪ B'.1) (h₂ : F.2 = A'.2 ∪ B'.2)
    (hends : ∀ p, (p ∈ Prod.fst '' F.1 ∧ radSq p = 1) ↔ ∃ i, p = (ribbonSign i, 0, 0)) :
    (⟨M.W, A, 0⟩ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      (arcSphere c)).IsGluing
        (⟨M.W.reverse, B, 0⟩ : DecoratedCobordism (arcSphere c) DecoratedSurface.empty)
        (⟨BordismB.sphere 2, T, 0⟩ : DecoratedCobordism DecoratedSurface.empty
          DecoratedSurface.empty) := by
  have hfig₁ : {z ∈ T.figure.1 | z.1 ∉ range (j₁ ∘ M.W.outEnd)} =
      (A.figure.map j₁).1 ∪ (B.figure.map j₂).1 := by
    rw [hA, hB, hT]
    refine Eq.trans ?_ ((congrArg (image _) h₁).trans (image_union ..))
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact ⟨p, ⟨hp, fun h => hz ((hseam _).2 h)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun hz => h ((hseam _).1 hz)⟩
  have hfig₂ : T.figure.2 = (A.figure.map j₁).2 ∪ (B.figure.map j₂).2 := by
    rw [hA, hB, hT]
    ext w
    simp only [Figure.image, h₂, mem_union, mem_ofPred_eq, or_and_right, exists_or]
  have hends' : ∀ y, j₁ (M.W.outEnd y) = j₂ (M.W.reverse.inEnd y) := fun y =>
    (hglue.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hpts : MarkedPoint.pt '' (arcSphere c).marks = range endPoint := (range_comp _ _).symm
  have hF : ∀ p, L p ∈ Sigma.fst '' T.figure.1 ↔ p ∈ Prod.fst '' F.1 := fun p => by
    rw [hT]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, he⟩ => ⟨q, hq, hL he⟩,
      fun ⟨q, hq, he⟩ => ⟨_, mem_image_of_mem _ hq, congrArg L he⟩⟩
  have hseamPts : Sigma.fst '' {z ∈ T.figure.1 | z.1 ∈ range (j₁ ∘ M.W.outEnd)} =
      j₁ '' (M.W.outEnd '' range endPoint) := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hs⟩, rfl⟩
      rw [hT] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      obtain ⟨i, hi⟩ := (hends q.1).1 ⟨mem_image_of_mem Prod.fst hq, (hseam _).1 hs⟩
      exact ⟨_, mem_image_of_mem _ (mem_range_self i), (hend i).trans (congrArg L hi.symm)⟩
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
      rw [hend]
      obtain ⟨hp, hp'⟩ := (hends _).2 ⟨i, rfl⟩
      obtain ⟨z, hz, he⟩ := (hF _).2 hp
      exact ⟨z, ⟨hz, he.symm ▸ (hseam _).2 hp'⟩, he⟩
  refine ⟨j₁, j₂, hglue, ?_, hfig₁, hfig₂, ?_⟩
  · show T.support = j₁ '' A.support ∪ j₂ '' B.support
    refine (support_eq_figure T).trans (Eq.trans ?_ (congrArg₂ (· ∪ ·)
      (congrArg (image j₁) (support_eq_figure A).symm)
      (congrArg (image j₂) (support_eq_figure B).symm)))
    have hempty : MarkedPoint.pt '' (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ :=
      image_empty _
    simp only [hempty, image_empty, union_empty, hpts]
    rw [image_union j₁, image_union j₂, image_points, image_points]
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) rfl
      (show j₂ '' (M.W.reverse.inEnd '' range endPoint) = j₁ '' (M.W.outEnd '' range endPoint) from
        ((image_image _ _ _).trans ((image_congr fun y _ => (hends' y).symm).trans
          (image_image _ _ _).symm))).symm))
    exact (image_union_split Sigma.fst T.figure.1 _ (fun w => range w.1) hfig₁ hfig₂).trans
      (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl hseamPts) (congrArg₂ (· ∪ ·) rfl hseamPts))
  · have : Subsingleton (singularCohomologyB ℝ (arcSphere c).surface.carrier ℝ 1) :=
      AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    obtain ⟨β, hβ, -⟩ := (arcSphere c).isLagrangian
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    show (0 : ℤ) = 0 + 0 - 0
    omega

end FurtherTheory.FRSCorrelator

end
