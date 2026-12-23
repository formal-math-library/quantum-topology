/-
The tetrahedral points of the composite of two foams.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartLifts
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints

/-!
# The tetrahedral points of a composite

The composite of two cobordisms has the tetrahedral points of its parts: these are the points which
are strata of the bifold, and near its middle slice the composite is a cylinder.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_isConical`
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps

section Strata

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [T1Space X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] [T1Space X'] {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

omit [T1Space X] in
/-- Local diffeomorphisms keep the points which are strata. -/
private theorem isClopenOnStrata_of_isLift (he : IsLift j x e)
    (h : IsClopenOnStrata I ({j x} : Set X)) : IsClopenOnStrata I' ({x} : Set X') := fun y => by
  by_cases hy : y = x
  · subst hy
    refine ((h (j y)).preimage he).congr ((j.open_source.eventually_mem he.mem_source).mono
      fun z hz => ?_)
    exact j.injOn.eq_iff hz he.mem_source
  · exact isClopenOnStratumAt ((isOpen_compl_singleton.eventually_mem hy).mono fun z hz =>
      iff_of_false hz hy)

private theorem isClopenOnStrata_iff (he : IsLift j x e) :
    IsClopenOnStrata I ({j x} : Set X) ↔ IsClopenOnStrata I' ({x} : Set X') := by
  refine ⟨isClopenOnStrata_of_isLift he, fun h => isClopenOnStrata_of_isLift he.symm ?_⟩
  rwa [j.left_inv he.mem_source]

end Strata

namespace Composite

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {d : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation d.metric d.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation d.metric d.perturbation S₃ U₃ w₃}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hY : ∀ i, Convex ℝ (Y.atlas.domain i)}
  {hZ : ∀ i, Convex ℝ (Z.atlas.domain i)} {ι ι₁ ι₂ : Type} {q₁ : ι₁ → Bifold X.atlas}
  {q₂ : ι₂ → Bifold Y.atlas} {q : ι → Bifold Z.atlas}

local instance : BorelSpace M := ⟨rfl⟩

variable {N₀ : ModTwoSlice}
  {e₁ : ι₁ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r₁ : ι₁ → ℝ}
  {e₂ : ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r₂ : ι₂ → ℝ}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Z.atlas)} {r : ι → ℝ}
  {O₁ : Opens (Bifold X.atlas)} {O₂ : Opens (Bifold Y.atlas)} {O : Opens (Bifold Z.atlas)}
  {C₁ : Set (Bifold X.atlas)} {C₂ : Set (Bifold Y.atlas)} {C : Set (Bifold Z.atlas)} {ν : ℕ}

omit [ConnectedSpace M] in
/-- The tetrahedral points are the points which are strata. -/
private theorem isClopenOnStrata_iff_mem_range (h : Z.IsConical hZ N₀ q c r O C ν)
    (x : Bifold Z.atlas) : IsClopenOnStrata 𝓘(ℝ, Coord 4) {x} ↔ x ∈ range q := by
  refine ⟨fun hx => by_contra fun hxq => h.not_isClopenOnStrata x ((h.mem_iff x).2 fun i hi =>
    hxq ⟨i, hi.symm⟩) hx, ?_⟩
  rintro ⟨i, rfl⟩
  exact h.isClopenOnStrata i

omit [IsManifold (𝓡 3) ∞ M] in
/-- No point of the middle slice is a stratum. -/
private theorem not_isClopenOnStrata_middle (h : Composite X Y Z) (y : M) :
    ¬IsClopenOnStrata (X := Bifold Z.atlas) 𝓘(ℝ, Coord 4) {((h.middle 0, y) : ℝ × M)} := by
  intro hx
  let f := Official.IsPiece.map h.isPiece_middle
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have h1 : (1 / 2 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have h2 := (mem_iff_of_isClopenOnStratumAt (I := 𝓘(ℝ, Coord 3)) (X := Bifold b.atlas)
    (U := f ⁻¹' {((h.middle 0, y) : ℝ × M)}) isPreconnected_Ioo (x := y) (fun t ht => by
      obtain ⟨-, -, e, -, -, he, -⟩ := h.isPiece_middle.exists_isLift ht y
      exact (hx (f (t, y))).preimage he) h0 h1).1 rfl
  have h3 : ((1 / 2 : ℝ), y) = (0, y) :=
    h.isPiece_middle.injOn ⟨h1, mem_univ y⟩ ⟨h0, mem_univ y⟩ h2
  exact one_half_pos.ne' (congrArg Prod.fst h3)

/-- **The tetrahedral points of a composite** are those of its parts. -/
theorem exists_isConical (h : Composite X Y Z) (hcX : X.IsConical hX N₀ q₁ e₁ r₁ O₁ C₁ ν)
    (hcY : Y.IsConical hY N₀ q₂ e₂ r₂ O₂ C₂ ν) (hcZ : Z.IsConical hZ N₀ q c r O C ν) :
    ∃ (e : ι₁ ⊕ ι₂ → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Z.atlas))
      (r' : ι₁ ⊕ ι₂ → ℝ),
      Z.IsConical hZ N₀ (Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)) e r' O C
        ν := by
  have : T2Space (Bifold X.atlas) := inferInstanceAs (T2Space (ℝ × M))
  have : T2Space (Bifold Y.atlas) := inferInstanceAs (T2Space (ℝ × M))
  have : T2Space (Bifold Z.atlas) := inferInstanceAs (T2Space (ℝ × M))
  set p := Sum.elim (h.isPart_early.map ∘ q₁) (h.isPart_late.map ∘ q₂)
  have hl (x) : h.isPart_early.map x ∈ range q ↔ x ∈ range q₁ := by
    obtain ⟨-, -, e, -, -, he, -⟩ := h.isPart_early.exists_isLift x
    rw [← isClopenOnStrata_iff_mem_range hcZ, isClopenOnStrata_iff he,
      isClopenOnStrata_iff_mem_range hcX]
  have hr (x) : h.isPart_late.map x ∈ range q ↔ x ∈ range q₂ := by
    obtain ⟨-, -, e, -, -, he, -⟩ := h.isPart_late.exists_isLift x
    rw [← isClopenOnStrata_iff_mem_range hcZ, isClopenOnStrata_iff he,
      isClopenOnStrata_iff_mem_range hcY]
  have h1 (i) : p i ∈ range q := by
    rcases i with i | i
    exacts [(hl _).2 ⟨i, rfl⟩, (hr _).2 ⟨i, rfl⟩]
  have h2 (i) : q i ∈ range p := by
    obtain ⟨⟨t, y⟩, hx⟩ : ∃ x : ℝ × M, q i = x := ⟨_, rfl⟩
    rcases lt_trichotomy t (h.middle 0) with ht | rfl | ht
    · obtain ⟨s, rfl⟩ := h.range_early.ge ht
      obtain ⟨k, hk⟩ := (hl (s, y)).1 ⟨i, hx⟩
      exact ⟨.inl k, (congrArg h.isPart_early.map hk).trans hx.symm⟩
    · exact (h.not_isClopenOnStrata_middle y (hx ▸ hcZ.isClopenOnStrata i)).elim
    · obtain ⟨s, rfl⟩ := h.range_late.ge ht
      obtain ⟨k, hk⟩ := (hr (s, y)).1 ⟨i, hx⟩
      exact ⟨.inr k, (congrArg h.isPart_late.map hk).trans hx.symm⟩
  choose σ hσ using h1
  refine ⟨c ∘ σ, r ∘ σ, hcZ.isMarkedRegion, hcZ.isLink, ?_, fun hB _ _ _ _ hT hF i =>
    hσ i ▸ hcZ.isConeAt hB hT hF (σ i), fun i => hσ i ▸ hcZ.isClopenOnStrata (σ i), fun x => ?_,
    hcZ.hasIndexStep, hcZ.not_isClopenOnStrata, fun i => hσ i ▸ hcZ.notMem (σ i)⟩
  · refine (h.isPart_early.injective.comp hcX.injective).sumElim
      (h.isPart_late.injective.comp hcY.injective) fun i k hik => ?_
    exact ((h.range_early.le ⟨_, rfl⟩).trans (h.range_late.le ⟨_, rfl⟩)).ne (congrArg Prod.fst hik)
  · refine (hcZ.mem_iff x).trans ⟨fun hx i hi => hx (σ i) (hi.trans (hσ i).symm), fun hx i hi => ?_⟩
    obtain ⟨k, hk⟩ := h2 i
    exact hx k (hi.trans hk.symm)

end Composite

end FurtherProofs.FoamMaps
