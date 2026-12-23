/-
The value of closed pieces in disjoint regions.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.UnionIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.ClosedValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Unknot

/-!
# Closed pieces in disjoint regions

A graph made of finitely many pieces in disjoint regions, each of which can be moved inside its
region to a closed expression of scalar evaluation drawn in a cube, is valued by an invariant with
the product of these scalars times the value of the empty graph. In space this computes the value.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_eq_prod_smul`: the pieces and an invariant.
* `LatticeConjectures.Skein.spaceVal_eq_prod_smul`: the value of the pieces in space.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} [Fintype ι]
  {D : ι → RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {d : ι → k}

/-- **Closed pieces in disjoint regions** are valued by an invariant with the product of their
scalars times the value of the empty graph. -/
theorem IsRegionInvariant.map_eq_prod_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X] {U : Set M}
    {f : InManifold C o → X} (hf : IsRegionInvariant k θ U f) (hθ : TensorCat.IsRibbon θ)
    {W : ι → Set M} (hW : Pairwise fun i j => Disjoint (W i) (W j)) (hWU : ∀ i, W i ⊆ U)
    {K L : ι → InManifold C o} (hK : ∀ i, (K i).support ⊆ W i)
    (hKL : ∀ i, IsLooseIsotopic (W i) (K i) (L i)) {β : ι → ℝ × ℝ × ℝ → M}
    (hβ : ∀ i, IsOrientedCube o (β i)) (hβW : ∀ i, β i '' Icc 0 1 ⊆ W i)
    (hL : ∀ i, (L i).figure = Figure.image I (β i) (D i).figure)
    (hd : ∀ i, RibbonDiagramB.eval θ (D i) = d i • 𝟙 _) {T : InManifold C o}
    (hT : T.figure = ⨆ i, (K i).figure) : f T = (∏ i, d i) • f (InManifold.void o) := by
  classical
  suffices key : ∀ s : Finset ι, ∃ T₀ : InManifold C o, T₀.figure = ⨆ i ∈ s, (K i).figure ∧
      T₀.support ⊆ ⋃ i ∈ s, W i ∧ f T₀ = (∏ i ∈ s, d i) • f (InManifold.void o) by
    obtain ⟨T₀, h₀, -, h⟩ := key Finset.univ
    rw [InManifold.ext_figure (T' := T₀) (hT.trans (by simp [h₀]))]
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨InManifold.void o, ?_, ?_, by simp⟩
    · rw [InManifold.void_figure]
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      rfl
    · simp [InManifold.support_eq_figure, InManifold.void]
  | @insert a s ha ih =>
    obtain ⟨T₀, hfig, hsupp, hval⟩ := ih
    have hdis : Disjoint (W a) T₀.support := by
      refine Disjoint.mono_right hsupp ?_
      simp only [disjoint_iUnion_right]
      exact fun i hi => hW fun e => ha (e ▸ hi)
    have hT₀U : T₀.support ⊆ U := hsupp.trans (iUnion₂_subset fun i _ => hWU i)
    have hLW : (L a).support ⊆ W a := (hKL a).support_subset_iff.1 (hK a)
    refine ⟨unionGraph (K a) T₀, ?_, ?_, ?_⟩
    · rw [figure_unionGraph (hdis.mono_left (hK a)), hfig, Finset.iSup_insert]
    · rw [support_unionGraph (hdis.mono_left (hK a)), Finset.set_biUnion_insert]
      exact union_subset_union (hK a) hsupp
    · have hmove : f (unionGraph (K a) T₀) = f (unionGraph (L a) T₀) :=
        (hf.comp_unionGraph hT₀U (hWU a) hdis).map_isotopic (hKL a)
      rw [hmove, hf.map_sup_eq_smul hθ (hβ a) ((hβW a).trans (hWU a)) hT₀U
        (hdis.mono_left (hβW a)).symm (hd a) (T' := unionGraph (L a) T₀)
        (by rw [figure_unionGraph (hdis.mono_left hLW), hL, sup_comm]),
        hval, Finset.prod_insert ha, smul_smul]

/-- **The value of closed pieces in disjoint regions of space** is the product of their
scalars. -/
theorem spaceVal_eq_prod_smul (hθ : TensorCat.IsRibbon θ) {W : ι → Set (ℝ × ℝ × ℝ)}
    (hW : Pairwise fun i j => Disjoint (W i) (W j))
    {K L : ι → InManifold C spaceManifoldOrientation} (hK : ∀ i, (K i).support ⊆ W i)
    (hKL : ∀ i, IsLooseIsotopic (W i) (K i) (L i)) {β : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hβ : ∀ i, IsOrientedCube spaceManifoldOrientation (β i)) (hβW : ∀ i, β i '' Icc 0 1 ⊆ W i)
    (hL : ∀ i, (L i).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (β i) (D i).figure)
    (hd : ∀ i, RibbonDiagramB.eval θ (D i) = d i • 𝟙 _)
    {T : InManifold C spaceManifoldOrientation} (hT : T.figure = ⨆ i, (K i).figure) :
    spaceVal hθ T = (∏ i, d i) • 𝟙 (Boundary.empty : Boundary C).evalObj := by
  rw [(isRegionInvariant_spaceVal (k := k) hθ univ).map_eq_prod_smul hθ hW
    (fun _ => subset_univ _) hK hKL hβ hβW hL hd hT, spaceVal_void hθ]

end LatticeConjectures.Skein
