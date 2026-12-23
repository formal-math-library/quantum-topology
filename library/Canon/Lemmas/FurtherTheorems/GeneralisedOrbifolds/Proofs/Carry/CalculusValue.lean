/-
The class of a bordism with its graph up to graphical calculus.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Replace

/-!
# The class of a bordism with its graph

The class of a bordism with its graph up to graphical calculus is a local function: diagrams in one
column with a vanishing combination of values give graphs whose classes have vanishing combination.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.calculusClass`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isLocalFunction_calculusClass`.
-/

open BordismB CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type*} [CommRing k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  {S S' : DecoratedSurface V}

variable (k θ) in
/-- The class of a bordism with its graph up to graphical calculus. -/
def calculusClass (M : DecoratedCobordism S S') :
    (DecoratedCobordism S S' →₀ k) ⧸ skeinRelations k θ S S' :=
  Submodule.Quotient.mk (Finsupp.single M 1)

/-- Diffeomorphic bordisms with graphs have one class. -/
theorem calculusClass_congr {M M' : DecoratedCobordism S S'} (h : M.IsDiffeomorphic M') :
    calculusClass k θ M = calculusClass k θ M' :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨M, M', h, rfl⟩))

omit [Preadditive V] [Linear k V] [BraidedCategory V] in
/-- **The cube of a column.**  In the cube of the column the column figure of a diagram is the
diagram, and outside of it only the straight ribbons over the ends. -/
theorem part_diagramColumnFigure {W : BordismB S.surface S'.surface}
    {X Y : FreeMonoidalCategory (V × Bool)} {χ : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}
    (hcol : column ⊆ U) (hinj : InjOn χ U) {rest : BordismFigure V W.carrier}
    (hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    ManifoldFigure.part (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure F))
        (χ '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) χ F.figure ∧
      ManifoldFigure.part (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure F))
        (χ '' Icc 0 1)ᶜ =
      ManifoldFigure.part (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ
        ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 ∪
          ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab}, ∅))
        (χ '' Icc 0 1)ᶜ := by
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ columnSlab := fun p hp =>
    ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.1, hp.2.2.1⟩, (by norm_num : (-1 : ℝ) < 0).trans_le hp.1.2.2,
      hp.2.2.2.trans_lt (by norm_num)⟩
  have hcol' : columnSlab ⊆ column := fun p hp => columnSlab_subset_column hp
  have e : diagramColumnFigure F =
      ({z ∈ ((RibbonDiagramB.boundary X).cylinder.map (shift (-1))).1 ∪
        ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab}, ∅) ⊔
        F.figure := by
    refine Prod.ext (Set.ext fun z => ?_) (empty_union _).symm
    constructor
    · rintro ⟨(h | h) | h, hz⟩
      exacts [Or.inl ⟨Or.inl h, hz⟩, Or.inr h, Or.inl ⟨Or.inr h, hz⟩]
    · rintro (⟨h | h, hz⟩ | h)
      exacts [⟨Or.inl (Or.inl h), hz⟩, ⟨Or.inr h, hz⟩,
        ⟨Or.inl (Or.inr h), hcube (F.figure_subset_cube.1 z h)⟩]
  rw [e, SkeinStructure.GraphBasis.image_sup, ← sup_assoc]
  refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, F.figure_subset_cube.1 z hz, rfl⟩
  · rintro w ⟨w₀, hw₀, -, hs⟩ x hx
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube
      (F.figure_subset_cube.2 w₀ hw₀ q)), rfl⟩
  · rintro z (hz | ⟨z, ⟨hz, hs⟩, rfl⟩) ⟨p, hp, hpz⟩
    · exact absurd ⟨p, hcube hp, hpz⟩ (hrest z hz)
    obtain rfl : p = z.1 := hinj (hcol (hcol' (hcube hp))) (hcol (hcol' hs)) hpz
    refine ⟨z, ?_, rfl⟩
    obtain ⟨δ, hδ, -, -, hin, -⟩ := F.exists_collar_abs
    rcases hz with ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ |
      ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    · have h₀ : t + -1 = 0 := le_antisymm (by linarith [ht.2]) hp.1.2.2
      refine hin false _ ⟨a, ha, t + -1, ⟨h₀.ge, h₀.le.trans zero_le_one⟩, x, hx, y, hy, w, ?_⟩ ?_
      · simp [shift, FieldTheoryResults.Orbifold.Germs.fderiv_shift]
      · simpa [shift, level, h₀] using hδ.le
    · have h₁ : t + 1 = 1 := le_antisymm hp.2.2.2 (by linarith [ht.1])
      refine hin true _ ⟨a, ha, t + 1, ⟨zero_le_one.trans h₁.ge, h₁.le⟩, x, hx, y, hy, w, ?_⟩ ?_
      · simp [shift, FieldTheoryResults.Orbifold.Germs.fderiv_shift]
      · simpa [shift, level, h₁] using hδ.le
  · rintro w (hw | ⟨w₀, hw₀, -⟩)
    · refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ h
      exact hrest' w hw q (image_mono (hcube.trans hcol') h)
    · exact hw₀.elim

/-- **The class up to graphical calculus is a local function.** -/
theorem isLocalFunction_calculusClass :
    IsLocalFunction k θ (calculusClass k θ (S := S) (S' := S')) where
  congr := calculusClass_congr
  substitution {ι} _ X Y E F hF c hc W hW := by
    obtain ⟨B, χ, U, rest, n, hU, hcol, hs, hinj, hpos, hrest, hrest', hmem⟩ := hW
    choose ψ hψ hn hfig using hmem
    have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ column := fun p hp =>
      ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.1, hp.2.2.1⟩, (by norm_num : (-1 : ℝ) ≤ 0).trans hp.1.2.2,
        hp.2.2.2.trans (by norm_num)⟩
    obtain ⟨σ, hσ, hσd, hσid, hσU⟩ :=
      LatticeConjectures.Skein.exists_cubeSquash hU (hcube.trans hcol)
    set R : ι → CobordismGraph (S := S) (S' := S') B := fun a => (W a).graph.map (ψ a) (hψ a)
    have hR : ∀ a, (R a).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (diagramColumnFigure (F a)) :=
      fun a => ((W a).graph.figure_map (ψ a) (hψ a)).trans (hfig a)
    have hclass : ∀ a, calculusClass k θ (W a) = calculusClass k θ ⟨B, R a, n⟩ := fun a =>
      calculusClass_congr ⟨ψ a, hψ a, ((W a).graph.figure_map (ψ a) (hψ a)).symm, hn a⟩
    have himage : (χ ∘ σ) '' Icc 0 1 = χ '' Icc 0 1 := by
      rw [image_comp]
      exact congrArg (χ '' ·)
        ((image_congr fun p hp => (hσid p hp).self_of_nhds).trans (image_id _))
    have hfigure : ∀ a, Figure.image (𝓡∂ (2 + 1)) (χ ∘ σ) (F a).figure =
        Figure.image (𝓡∂ (2 + 1)) χ (F a).figure := fun a => by
      have hmem := (F a).figure_subset_cube
      rw [← image_map χ _ (fun z _ => hσ.differentiable (by simp) z.1) fun z _ =>
        (hs.contMDiffAt (hU.mem_nhds (hσU z.1))).mdifferentiableAt (by simp)]
      refine congrArg _ (Figure.map_eq_self (fun z hz => ?_) fun w hw q => ?_)
      · have h := hσid z.1 (hmem.1 z hz)
        exact ⟨h.self_of_nhds, by rw [h.fderiv_eq, fderiv_id]⟩
      · exact (hσid _ (interior_subset (openCube_subset_interior_cube
          (hmem.2 w hw q)))).self_of_nhds
    let e := Fintype.equivFin ι
    have hrel : IsSkeinRelation θ (c ∘ e.symm) (R ∘ e.symm) := by
      refine ⟨χ ∘ σ, X, Y, F ∘ e.symm, E ∘ e.symm, ⟨hs.comp_contMDiff hσ.contMDiff hσU,
        fun p => (hpos _ (hσU p)).comp (preservesAt_space_of_det3_pos (hσd p))
          ((hs.contMDiffAt (hU.mem_nhds (hσU p))).mdifferentiableAt (by simp))
          (hσ.differentiable (by simp) p).mdifferentiableAt, fun p hp q hq h => ?_⟩,
        fun i j => ?_, fun i => ?_, fun i => hF _, ?_⟩
      · have := hinj (hσU p) (hσU q) h
        rwa [(hσid p hp).self_of_nhds, (hσid q hq).self_of_nhds] at this
      · rw [himage, Function.comp_apply, Function.comp_apply, hR, hR,
          (part_diagramColumnFigure hcol hinj hrest hrest' _).2,
          (part_diagramColumnFigure hcol hinj hrest hrest' _).2]
      · rw [himage, Function.comp_apply, hR, Function.comp_apply, hfigure]
        exact (part_diagramColumnFigure hcol hinj hrest hrest' _).1
      · exact (Equiv.sum_comp e.symm fun a => c a • (E a).eval θ).trans hc
    have h := (Submodule.Quotient.mk_eq_zero (skeinRelations k θ S S')).2
      (Submodule.subset_span (Or.inr ⟨B, n, _, _, _, hrel, rfl⟩))
    refine Eq.trans ?_ ((congrArg Submodule.Quotient.mk (Equiv.sum_comp e.symm fun a =>
      Finsupp.single (⟨B, R a, n⟩ : DecoratedCobordism S S') (c a))).symm.trans h)
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hclass, calculusClass, ← Submodule.mkQ_apply, ← map_smul, Finsupp.smul_single_one]

end FurtherTheorems.GeneralisedOrbifolds

end
