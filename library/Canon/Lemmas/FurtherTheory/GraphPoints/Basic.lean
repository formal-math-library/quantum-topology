/-
States of banded graphs whose univalent vertices are points.
-/
import Canon.Lemmas.Skein.Relative.TransverseToBoundary
import Canon.Skein.StripGraph

/-!
# Graphs that end in points

Elementary properties of `Skein.StripGraph.IsTangleState` and of
`Skein.StripGraph.IsColouredRelSkein`.  Without univalent vertices tangle states are states.  The
number of framed points is the sum of the colours at the univalent vertices.  A graph coloured by
zeros has only the empty tangle.  No strand turns back at a vertex which is not a point.

## Main results

* `FurtherTheory.GraphPoints.isTangleState_iff_isState`
* `FurtherTheory.GraphPoints.isColouredRelSkein_zero_iff`
* `FurtherTheory.GraphPoints.not_isColouredRelSkein_of_single`
-/

open scoped Manifold ContDiff
open Set Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.GraphPoints

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE}

/-- Without univalent vertices nothing is cut off. -/
theorem pointSurface_eq_support (hG : ∀ v, (G.halfEdges v).card ≠ 1) :
    G.pointSurface = G.support := by
  simp [pointSurface, support, hG]

/-- Without univalent vertices the tangle states are the states. -/
theorem isTangleState_iff_isState (hG : ∀ v, (G.halfEdges v).card ≠ 1) (colour : Fin nE → ℕ)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F) :
    G.IsTangleState colour D C ↔ G.IsState colour D C := by
  simp [IsTangleState, IsState, pointSurface_eq_support hG, hG]

/-- The framed points are counted by the colours at the univalent vertices. -/
theorem card_of_isPointCable {colour : Fin nE → ℕ} {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    (h : G.IsPointCable colour ξ) : k = ∑ e ∈ G.pointEnds, colour e.1 := by
  obtain ⟨φ, -⟩ := h
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Fintype.card (Σ e : G.pointEnds, Fin (colour e.1.1)) := Fintype.card_congr φ
    _ = ∑ e : G.pointEnds, colour e.1.1 := by simp
    _ = ∑ e ∈ G.pointEnds, colour e.1 :=
      Finset.sum_coe_sort G.pointEnds fun e => colour e.1

/-- Colours zero at all ends leave no framed points, whatever the maps. -/
theorem isPointCable_zero_iff {k : ℕ} (ξ : Fin k → ℝ → F × ℝ) :
    G.IsPointCable (fun _ => 0) ξ ↔ k = 0 := by
  refine ⟨fun h => (card_of_isPointCable h).trans Finset.sum_const_zero, ?_⟩
  rintro rfl
  exact ⟨⟨fun i => i.elim0, fun s => s.2.elim0, fun i => i.elim0, fun s => s.2.elim0⟩,
    fun i => i.elim0⟩

/-- The only tangle state of a graph coloured by zeros is the empty set. -/
theorem isTangleState_zero_iff (D : Fin nE → TemperleyLiebB.Diagram 0 0) (C : Set F) :
    G.IsTangleState (fun _ => 0) D C ↔ C = ∅ := by
  constructor
  · intro hC
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases hC.1 hx with hd | hs
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hd
      obtain ⟨_, _, _, _, _, k, -⟩ := hC.2.2.2 v hv x ⟨hx, hxv⟩
      exact k.elim0
    · obtain ⟨e, he⟩ := mem_iUnion.1 hs
      obtain ⟨a, -⟩ := hC.2.2.1 e x ⟨hx, he⟩
      exact a.elim (·.elim0) (·.elim0)
  · rintro rfl
    exact ⟨empty_subset _, fun e b => by simp, fun e x hx => hx.1.elim,
      fun v _ x hx => hx.1.elim⟩

/-- At a vertex which is not a point, a half-edge that alone has a positive colour leaves no
tangle state. -/
theorem not_isTangleState_of_single (colour : Fin nE → ℕ) {v : Fin nV} {h : Fin nE × Bool}
    (hv : (G.halfEdges v).card ≠ 1) (hh : h ∈ G.halfEdges v) (hpos : 0 < colour h.1)
    (hother : ∀ h' ∈ G.halfEdges v, h' ≠ h → colour h'.1 = 0)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) (C : Set F) :
    ¬ G.IsTangleState colour D C := by
  intro hC
  have hk : Skein.cableCentre (colour h.1) ⟨0, hpos⟩ ∈ Icc (-1 : ℝ) 1 := by
    have h1 : (1 : ℝ) ≤ colour h.1 := by exact_mod_cast hpos
    have h2 : 0 ≤ (1 : ℝ) / colour h.1 := by positivity
    have h3 : (1 : ℝ) / colour h.1 ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    constructor <;> simp [Skein.cableCentre] at h2 h3 ⊢
    linarith
  have hend : G.endPoint colour h.1 h.2 ⟨0, hpos⟩ ∈
      C ∩ (fun s => G.strip h.1 (if h.2 then 1 else 0, s)) '' Icc (-1) 1 :=
    (hC.2.1 h.1 h.2).symm ▸ mem_range_self _
  have hdisc : G.endPoint colour h.1 h.2 ⟨0, hpos⟩ ∈ G.disc v := by
    have hm : G.endPoint colour h.1 h.2 ⟨0, hpos⟩ ∈
        {x | ∃ b, G.ends h.1 b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
          G.strip h.1 (if b then 1 else 0, s) = x} :=
      ⟨h.2, (Finset.mem_filter.1 hh).2, _, hk, rfl⟩
    rw [← G.strip_inter_disc] at hm
    exact hm.2
  obtain ⟨h₁, hh₁, h₂, hh₂, hne, k₁, k₂, -⟩ := hC.2.2.2 v hv _ ⟨hend.1, hdisc⟩
  have hz : ∀ h' ∈ G.halfEdges v, Fin (colour h'.1) → h' = h := fun h' hh' k => by
    by_contra hne'
    exact absurd (hother h' hh' hne') (Fin.pos k).ne'
  exact hne ((hz h₁ hh₁ k₁).trans (hz h₂ hh₂ k₂).symm)

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- Such a colouring gives no element, whatever the framed points. -/
theorem not_isColouredRelSkein_of_single (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    (colour : Fin nE → ℕ) {v : Fin nV} {h : Fin nE × Bool} (hv : (G.halfEdges v).card ≠ 1)
    (hh : h ∈ G.halfEdges v) (hpos : 0 < colour h.1)
    (hother : ∀ h' ∈ G.halfEdges v, h' ≠ h → colour h'.1 = 0) {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A) :
    ¬ G.IsColouredRelSkein o A colour ξ x := by
  rintro ⟨-, L, hL, -⟩
  obtain ⟨-, C, hC, -⟩ := hL fun e => TemperleyLiebB.Diagram.id (colour e)
  exact not_isTangleState_of_single colour hv hh hpos hother _ C hC

/-- A framing of no curves is empty. -/
theorem eq_empty_of_isRelFramingOf {W : Type*} [TopologicalSpace W] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N L : Set W}
    {k : ℕ} {ξ : Fin k → ℝ → W} (h : IsRelFramingOf I N ξ L ∅) : L = ∅ := by
  obtain ⟨-, n, m, b, a, -, rfl, hK⟩ := h
  have hn : ∀ i : Fin n, False := fun i => by
    have : b i (0, 0) ∈ ({x | (∃ i s, b i (s, 0) = x) ∨
        ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} : Set W) := Or.inl ⟨i, 0, rfl⟩
    rw [← hK] at this
    exact this
  have hm : ∀ j : Fin m, False := fun j => by
    have : a j (0, 0) ∈ ({x | (∃ i s, b i (s, 0) = x) ∨
        ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x} : Set W) :=
      Or.inr ⟨j, 0, le_rfl, zero_le_one, rfl⟩
    rw [← hK] at this
    exact this
  refine eq_empty_of_forall_notMem ?_
  rintro x (h | ⟨j, -⟩)
  · simp [bandSet] at h
    obtain ⟨i, -⟩ := h
    exact hn i
  · exact hm j

/-- A graph coloured by zeros is the empty tangle, and has no other element. -/
theorem isColouredRelSkein_zero_iff (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    {ξ : Fin 0 → ℝ → F × ℝ}
    (x : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A) :
    G.IsColouredRelSkein o A (fun _ => 0) ξ x ↔
      x = RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A ∅ :=
    by
  have hsub : Subsingleton (TemperleyLiebB.Diagram 0 0) :=
    ⟨fun a b => Subtype.ext (funext fun i => i.elim (·.elim0) (·.elim0))⟩
  have key : ∀ L : (∀ _ : Fin nE, TemperleyLiebB.Diagram 0 0) → Set (F × ℝ), (∀ D, L D = ∅) →
      (∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) 0).repr
          (TemperleyLiebB.jonesWenzl ℂ _ 0) (D e)) •
        RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
          (L D)) =
      RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A ∅ := by
    intro L hL
    rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 0), hL,
      Finset.prod_eq_one fun e _ => ?_, one_smul]
    show (Finsupp.single (TemperleyLiebB.Diagram.id 0) (1 : ℂ)) (TemperleyLiebB.Diagram.id 0) = 1
    exact Finsupp.single_eq_same
  constructor
  · rintro ⟨-, L, hL, rfl⟩
    refine key L fun D => ?_
    obtain ⟨-, C, hC, hf⟩ := hL D
    obtain rfl := (isTangleState_zero_iff D C).1 hC
    rw [empty_prod] at hf
    exact eq_empty_of_isRelFramingOf hf
  · rintro rfl
    refine ⟨(isPointCable_zero_iff ξ).2 rfl, fun _ => ∅, fun D => ⟨empty_subset _, ∅,
      (isTangleState_zero_iff D ∅).2 rfl, ?_⟩, (key _ fun _ => rfl).symm⟩
    have hp : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
        (fun i : Fin 0 => i.elim0) (fun j : Fin 0 => j.elim0) :=
      ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
        fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0,
        fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
    have he : (∅ : Set (F × ℝ)) = bandSet (fun i : Fin 0 => i.elim0) ∪
        arcSet (fun j : Fin 0 => j.elim0) := by
      ext x
      simp [bandSet, arcSet]
    refine ⟨⟨0, 0, _, _, hp.isRelBandSystem (isTransverseToBoundary_of_isEmpty _ _), he⟩, 0, 0, _,
      _, hp, he, ?_⟩
    ext x
    simp

end FurtherTheory.GraphPoints

end
