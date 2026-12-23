/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellGroups
import Canon.Lemmas.KTheory.FHT.CellTwist

/-!
# The shifts from the origin to coordinate subspaces

Shifting the degree along a list of distinct coordinates leads from a coordinate subspace to the
whole coordinate space.  The composite is bijective and commutes with the maps of fields of
projections, with multiplication by characters and with changes of group.  So the classes of the
whole space are those of the origin with the same weights.

## Main definitions

* `KTheory.CompactOperatorBundle.shiftsDown`: the composite of the shifts.

## Main results

* `KTheory.CompactOperatorBundle.bijective_shiftsDown`: it is bijective.
* `KTheory.CompactOperatorBundle.IsInvariantProjection.lineK_shiftsDown`,
  `shiftsDown_twistPart`, `IsBundleMapAlong.coordPull_shiftsDown`: naturality.
-/

open Topology Set Function

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G ι H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [Finite ι] [DecidableEq ι]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q)

/-- **The shifts of degree along a list of distinct coordinates.** -/
def shiftsDown : ∀ (l : List ι), l.Nodup → ∀ j,
    σ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length) →+
      σ.PartK (coordBox (axisBox ∅ univ)) j
  | [], _, j => σ.boxCast (by rw [List.toFinset_nil]) j
  | a :: l, h, j =>
    (shiftsDown l (List.nodup_cons.1 h).2 j).comp
      ((shiftDown (Z := l.toFinset) (i := a)
        (fun ha => (List.nodup_cons.1 h).1 (List.mem_toFinset.1 ha)) (j + l.length)).comp
        (σ.boxCast (by rw [List.toFinset_cons]) (j + l.length + 1)))

/-- **The shifts are bijective.** -/
theorem bijective_shiftsDown (hσ : σ.HalfBoxesVanish) :
    ∀ (l : List ι) (h : l.Nodup) (j : ℕ), Bijective (σ.shiftsDown l h j)
  | [], _, _ => by
    rw [shiftsDown]
    exact σ.bijective_boxCast _ _
  | a :: l, h, j => by
    rw [shiftsDown, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
    exact (bijective_shiftsDown hσ l _ j).comp
      ((bijective_shiftDown hσ _ _).comp (σ.bijective_boxCast _ _))

variable {ν : G →* ℂ} (hν : Continuous ν)

/-- The shifts commute with multiplication by a character. -/
theorem shiftsDown_twistPart :
    ∀ (l : List ι) (h : l.Nodup) (j : ℕ)
      (x : σ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length)),
      σ.shiftsDown l h j (twistPart hν σ _ _ x) = twistPart hν σ _ _ (σ.shiftsDown l h j x)
  | [], _, _, x => by
    simp only [shiftsDown, boxCast]
    exact boxPush_twistPart σ hν _ _ _ x
  | a :: l, h, j, x => by
    simp only [shiftsDown, boxCast, AddMonoidHom.comp_apply]
    exact ((congrArg (σ.shiftsDown l _ j)
      (((congrArg (shiftDown _ (j + l.length)) (boxPush_twistPart σ hν _ _ _ x))).trans
        (shiftDown_twistPart σ hν _ _ _))).trans (shiftsDown_twistPart l _ j _))

end KTheory.CompactOperatorBundle

namespace KTheory.CompactOperatorBundle.IsInvariantProjection

variable {G ι H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q] [Finite ι]
  [DecidableEq ι] {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) ℂ Q}
  {τ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H P} {E : P → H →L[ℂ] H}
  (hE : τ.IsInvariantProjection E)
include hE

omit [DecidableEq ι] in
/-- The map of a field commutes with extensions between boxes. -/
theorem lineK_boxPush {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    hE.lineK σ (coordBox s') j (σ.boxPush h ho j x) =
      τ.boxPush h ho j (hE.lineK σ (coordBox s) j x) :=
  (hE.lineK_pushK hE σ.isBundleMap_id τ.isBundleMap_id (fun _ => rfl) _ _ j x).symm

/-- The map of a field commutes with the shift from a point of a line. -/
theorem lineK_upperBoundary {s : ι → Set ℝ} {k : ι} (hs : ∀ i, i ≠ k → IsCellCoord (s i))
    (a : ℝ) (j : ℕ) (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    hE.lineK σ _ j (σ.upperBoundary hs a j x) =
      τ.upperBoundary hs a j (hE.lineK σ _ (j + 1) x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  simp only [upperBoundary, AddMonoidHom.comp_apply]
  rw [hE.lineK_boxPush, hE.lineK_boundary]

/-- The map of a field commutes with the shift of degree. -/
theorem lineK_shiftDown {Z : Finset ι} {i : ι} (h : i ∉ Z) (j : ℕ)
    (x : σ.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1)) :
    hE.lineK σ _ j (shiftDown h j x) = shiftDown h j (hE.lineK σ _ (j + 1) x) := by
  simp only [shiftDown, boxCast, AddMonoidHom.comp_apply]
  rw [hE.lineK_boxPush, hE.lineK_upperBoundary, hE.lineK_boxPush]

/-- **The map of a field commutes with the shifts.** -/
theorem lineK_shiftsDown :
    ∀ (l : List ι) (h : l.Nodup) (j : ℕ)
      (x : σ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length)),
      hE.lineK σ _ j (σ.shiftsDown l h j x) = τ.shiftsDown l h j (hE.lineK σ _ _ x)
  | [], _, _, x => by
    simp only [shiftsDown, boxCast]
    exact hE.lineK_boxPush _ _ _ x
  | a :: l, h, j, x => by
    simp only [shiftsDown, boxCast, AddMonoidHom.comp_apply]
    exact (lineK_shiftsDown l _ j _).trans (congrArg (τ.shiftsDown l _ j)
      ((hE.lineK_shiftDown _ _ _).trans
        (congrArg (shiftDown _ (j + l.length)) (hE.lineK_boxPush _ _ _ x))))

end KTheory.CompactOperatorBundle.IsInvariantProjection

namespace KTheory.CompactOperatorBundle.IsBundleMapAlong

variable {G K ι H Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {σ' : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H Q'}
  {φ : K →* G} {F : Q' → Q}
  (hb : IsBundleMapAlong φ σ' σ
    (fun y : WithTrivialAction K (ι → ℝ) => WithTrivialAction.mk y.out) F) (hφ : Continuous φ)
include hb hφ

/-- **The change of group commutes with the shifts.** -/
theorem coordPull_shiftsDown :
    ∀ (l : List ι) (h : l.Nodup) (j : ℕ)
      (x : σ.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length)),
      hb.coordPull hφ (axisBox ∅ univ) j (σ.shiftsDown l h j x) =
        σ'.shiftsDown l h j (hb.coordPull hφ _ _ x)
  | [], _, _, x => by
    simp only [shiftsDown, boxCast]
    exact hb.coordPull_boxPush hφ _ _ _ x
  | a :: l, h, j, x => by
    simp only [shiftsDown, boxCast, AddMonoidHom.comp_apply]
    exact (coordPull_shiftsDown l _ j _).trans (congrArg (σ'.shiftsDown l _ j)
      ((hb.coordPull_shiftDown hφ _ _ _).trans
        (congrArg (shiftDown _ (j + l.length)) (hb.coordPull_boxPush hφ _ _ _ x))))

end KTheory.CompactOperatorBundle.IsBundleMapAlong
