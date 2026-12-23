/-
Partial diffeomorphisms between the symmetric products of the models of two necks.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.TupleMap
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckCollapse

/-!
# From one neck to another

Near the split tuples the models of two necks are both images of the disjoint union of the surface
and the torus.  The map between them takes the tori to the tori and the generators to the
generators, and commutes with the collapse of the torus and the neck.

## Main definitions

* `FurtherTheory.FloerNaturality.IsNeckTransfer`: these properties, with two paths which the map
  intertwines.

## Main results

* `FurtherTheory.FloerNaturality.exists_isNeckTransfer`: the map.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {D : PointedDiagram} {c₁ c : BoundaryCoordinates D.Surface 1}
  {hc₁ : (c₁.coord 0).target = ball 0 4}
  {hdis₁ : Disjoint (c₁.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The properties of a map between parts of the symmetric products of the models of two necks that
carries the path `F` of the first to the path `P` of the second. -/
structure IsNeckTransfer (c₀ : BoundaryCoordinates D.Surface 1)
    (F : MinusContinuation.DiagramPath (modelDiagram D c₁ hc₁ hdis₁))
    (P : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
    (T : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c₁) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))) : Prop where
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ T T.source
  /-- So is its inverse. -/
  contMDiffOn_symm :
    ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ T.symm T.target
  /-- It carries one path to the other. -/
  intertwines : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ T.source, ∀ v : Fin (D.d + 1) → ℂ,
    mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) T y (F s y v) =
      P s (T y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) T y v)
  /-- It carries the lower torus to the lower torus. -/
  lower_iff : ∀ y ∈ T.source, T y ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ↔
    y ∈ torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower)
  /-- It carries the upper torus to the upper torus. -/
  upper_iff : ∀ y ∈ T.source, T y ∈ torus (range ∘ (modelDiagram D c hc hdis).upper) ↔
    y ∈ torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)
  /-- The generators are in its domain. -/
  generator_mem : ∀ x : D.Generator, (modelGenerator hc₁ hdis₁ x).1 ∈ T.source
  /-- It takes generators to the corresponding ones. -/
  map_generator : ∀ x : D.Generator,
    T (modelGenerator hc₁ hdis₁ x).1 = (modelGenerator hc hdis x).1
  /-- It commutes with the collapse. -/
  map_modelCollapse : ∀ y ∈ T.source, SymmetricProductSpace.map (modelCollapse c c₀) (T y) =
    SymmetricProductSpace.map (modelCollapse c₁ c₀) y

variable {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {S : StabSetup D A J}
  {l₁ r₁ l r : ℝ} {β₁ β : ℂ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {Θ₁ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c₁) (D.d + 1))}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **The map between the models of two necks** on a set of split tuples at which it carries one
path to the other. -/
theorem exists_isNeckTransfer (h₁ : IsTupleMap c₁ S.coord l₁ r₁ β₁ O Θ₁)
    (h : IsTupleMap c S.coord l r β O Θ) (hs₁ : IsShrunkCoordinate c₁ S.coord l₁)
    (hs : IsShrunkCoordinate c S.coord l) (hlr₁ : 4 * l₁ ≤ r₁) (hr₁ : 2 * r₁ < 4)
    (hl₁ : 4 * l₁ ≤ 1) (hlr : 4 * l ≤ r) (hr : 2 * r < 4) (hl : 4 * l ≤ 1)
    {W : Set (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))} (hW : IsOpen W)
    (hW₁ : W ⊆ Θ₁.source) (hWs : W ⊆ Θ.source)
    (hgen : ∀ x : D.Generator, sumTuple x.1 (AngleTorus.mk 1 1) ∈ W)
    (hcol₁ : ∀ y ∈ W, SymmetricProductSpace.map (modelCollapse c₁ S.coord) (Θ₁ y) =
      SymmetricProductSpace.map (Sum.elim (squashDisc S.coord) fun _ => S.coord.point 0) y)
    (hcol : ∀ y ∈ W, SymmetricProductSpace.map (modelCollapse c S.coord) (Θ y) =
      SymmetricProductSpace.map (Sum.elim (squashDisc S.coord) fun _ => S.coord.point 0) y)
    {F : MinusContinuation.DiagramPath (modelDiagram D c₁ hc₁ hdis₁)}
    {P : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
    (hint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ∀ v : Fin (D.d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (Θ₁.symm.trans Θ) (Θ₁ y)
          (F s (Θ₁ y) v) =
        P s (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
          (Θ₁.symm.trans Θ) (Θ₁ y) v)) :
    ∃ T, IsNeckTransfer S.coord F P T ∧ T.source = Θ₁ '' W ∧ T.target = Θ '' W := by
  have hWo : IsOpen (Θ₁ '' W) := Θ₁.isOpen_image_of_subset_source hW hW₁
  set T := (Θ₁.symm.trans Θ).restrOpen (Θ₁ '' W) hWo with hT
  have hval : ∀ w ∈ W, T (Θ₁ w) = Θ w := fun w hw => congrArg Θ (Θ₁.left_inv (hW₁ hw))
  have hsrc : T.source = Θ₁ '' W := by
    rw [hT, OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Θ₁.map_source (hW₁ hw), ?_⟩
    show Θ₁.symm (Θ₁ w) ∈ Θ.source
    rw [Θ₁.left_inv (hW₁ hw)]
    exact hWs hw
  have htgt : T.target = Θ '' W := by
    rw [← T.image_source_eq_target, hsrc, image_image]
    exact image_congr hval
  have hsub : T.source ⊆ (Θ₁.symm.trans Θ).source := by
    rw [hT, OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_left
  have hsubt : T.target ⊆ (Θ₁.symm.trans Θ).target := by
    rw [← T.image_source_eq_target]
    rintro _ ⟨y, hy, rfl⟩
    exact (Θ₁.symm.trans Θ).map_source (hsub hy)
  refine ⟨T, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsrc, htgt⟩
  · exact h.contMDiffOn.comp (h₁.contMDiffOn_symm.mono fun y hy => (hsub hy).1)
      fun y hy => (hsub hy).2
  · exact h₁.contMDiffOn.comp (h.contMDiffOn_symm.mono fun y hy => (hsubt hy).1)
      fun y hy => (hsubt hy).2
  · intro s hs' y hy v
    rw [hsrc] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hval w hw]
    exact hint s hs' w hw v
  · intro y hy
    rw [hsrc] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hval w hw]
    exact (h.torus_iff hs hlr hr hl (hWs hw)).1.trans
      (h₁.torus_iff hs₁ hlr₁ hr₁ hl₁ (hW₁ hw)).1.symm
  · intro y hy
    rw [hsrc] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hval w hw]
    exact (h.torus_iff hs hlr hr hl (hWs hw)).2.trans
      (h₁.torus_iff hs₁ hlr₁ hr₁ hl₁ (hW₁ hw)).2.symm
  · intro x
    rw [hsrc, ← h₁.map_generator hs₁ hr₁ (hc := hc₁) (hdis := hdis₁)]
    exact mem_image_of_mem _ (hgen x)
  · intro x
    rw [← h₁.map_generator hs₁ hr₁ (hc := hc₁) (hdis := hdis₁), hval _ (hgen x)]
    exact h.map_generator hs hr x
  · intro y hy
    rw [hsrc] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hval w hw]
    exact (hcol w hw).trans (hcol₁ w hw).symm

end FurtherTheory.FloerNaturality

end
