/-
The components of relative framed links with framed points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Topology.FinitePieces
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Components with framed points

The rectangles of a relative framed link are components of it, and each of them has two framed
points.  If two tangles on the two sides of a surface pair off the strands in the same way, every
arc of one of them and the arc of the other at the same strands make a component of their union.

## Main results

* `FurtherTheorems.GraphLikeBasis.mem_component_iff`: the framed points of a rectangle.
* `FurtherTheorems.GraphLikeBasis.connectedComponentIn_union`: the components of the union of tangles.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  {k n m : ℕ} {ξ : Fin k → ℝ → W} {L : Set W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The bands of a system are disjoint closed sets. -/
theorem isClosed_pieces (h : IsBandSystem I b a) :
    bandSystemSet b a = ⋃ i, Sum.elim (band b) (fun j => a j '' bandRect) i ∧
      (∀ i, IsClosed (Sum.elim (band b) (fun j => a j '' bandRect) i)) ∧
      Pairwise (Disjoint on Sum.elim (band b) fun j => a j '' bandRect) := by
  refine ⟨by rw [iUnion_sum, bandSystemSet, bandSet_eq_iUnion]; rfl, ?_, ?_⟩
  · rintro (i | j)
    · exact (h.1.isCompact_band i).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (h.2.1 j).continuousOn).isClosed
  · rintro (i | j) (i' | j') hne
    · exact h.1.pairwise_disjoint_band fun h => hne (h ▸ rfl)
    · exact h.2.2.2.2.2.mono ((bandSet_eq_iUnion b).symm ▸ subset_iUnion (band b) i)
        (subset_iUnion (fun j => a j '' bandRect) j')
    · exact (h.2.2.2.2.2.mono ((bandSet_eq_iUnion b).symm ▸ subset_iUnion (band b) i')
        (subset_iUnion (fun j => a j '' bandRect) j)).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h'⟩
      exact hne (congrArg _ (h.2.2.2.1 _ _ _ hp _ hp' h'.symm).1)

/-- The rectangles of a system of bands are components of it. -/
theorem connectedComponentIn_arc (h : IsBandSystem I b a) (j : Fin m) {q : ℝ × ℝ}
    (hq : q ∈ bandRect) : connectedComponentIn (bandSystemSet b a) (a j q) = a j '' bandRect := by
  obtain ⟨hCU, hcl, hd⟩ := isClosed_pieces h
  have hj : a j q ∈ a j '' bandRect := ⟨q, hq, rfl⟩
  have hsub := hCU ▸ subset_iUnion (Sum.elim (band b) fun j => a j '' bandRect) (Sum.inr j)
  exact subset_antisymm
    (FinitePieces.subset_of_inter_nonempty hcl hd isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans hCU.subset) (i := Sum.inr j)
      ⟨_, mem_connectedComponentIn (hsub hj), hj⟩)
    ((isPreconnected_bandRect.image _ (h.2.1 j).continuousOn).subset_connectedComponentIn hj hsub)

/-- A system of bands without a rectangle is closed. -/
theorem isClosed_diff_arc (h : IsBandSystem I b a) (j : Fin m) :
    IsClosed (bandSystemSet b a \ a j '' bandRect) := by
  obtain ⟨hCU, hcl, hd⟩ := isClosed_pieces h
  refine cast (congrArg IsClosed ?_)
    (isClosed_iUnion_of_finite fun i : {i // i ≠ Sum.inr j} => hcl i.1)
  rw [hCU]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨mem_iUnion.2 ⟨i.1, hi⟩, disjoint_left.1 (hd i.2) hi⟩
  · rintro ⟨hx, hj⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨i, fun h => hj (h ▸ hi :)⟩, hi⟩

variable [IsManifold I ∞ W]

/-- The component of a framed point is a rectangle with this end. -/
theorem exists_component_eq (h : IsRelLinkParam I univ ξ b a) (hξ : Injective fun i => ξ i 0)
    (i : Fin k) : ∃ (j : Fin m) (i₀ i₁ : Fin k),
      (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i₀ (-t) ∧ a j (1, t) = ξ i₁ t) ∧ (i = i₀ ∨ i = i₁) ∧
        connectedComponentIn (bandSystemSet b a) (ξ i 0) = a j '' bandRect := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
  obtain ⟨i₀, i₁, hi⟩ := h.2.2.2.2.2.2.2.1 j
  refine ⟨j, i₀, i₁, hi, ?_, ?_⟩
  · rw [(hi 0 h0).1, (hi 0 h0).2, neg_zero] at hj
    exact hj.imp (fun h => (hξ h).symm) fun h => (hξ h).symm
  · rcases hj with hj | hj
    · exact hj ▸ connectedComponentIn_arc h.isBandSystem j ⟨by norm_num, h0⟩
    · exact hj ▸ connectedComponentIn_arc h.isBandSystem j ⟨by norm_num, h0⟩

/-- The framed points on a rectangle are its two ends. -/
theorem mem_arc_iff (h : IsRelLinkParam I univ ξ b a) (hξ : Injective fun i => ξ i 0) {j : Fin m}
    {i₀ i₁ : Fin k} (hj : ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i₀ (-t) ∧ a j (1, t) = ξ i₁ t)
    {i : Fin k} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t ∈ a j '' bandRect ↔ i = i₀ ∨ i = i₁ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
  have key : ∀ {j i₀ i₁}, (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i₀ (-t) ∧ a j (1, t) = ξ i₁ t) →
      i = i₀ ∨ i = i₁ → ξ i t ∈ a j '' bandRect := by
    rintro j i₀ i₁ hj (rfl | rfl)
    · exact ⟨(0, -t), ⟨by norm_num, ht'⟩, by rw [(hj _ ht').1, neg_neg]⟩
    · exact ⟨(1, t), ⟨by norm_num, ht⟩, (hj t ht).2⟩
  refine ⟨fun hi => ?_, key hj⟩
  obtain ⟨j', l₀, l₁, hl, hil, -⟩ := exists_component_eq h hξ i
  obtain ⟨q, hq, hq'⟩ := hi
  obtain ⟨q', hq₂, hq₂'⟩ := key hl hil
  obtain rfl := (h.2.2.2.2.1 _ _ q hq q' hq₂ (hq'.trans hq₂'.symm)).1
  have e₀ : l₀ = i₀ := hξ (by simpa using (hl 0 h0).1.symm.trans (hj 0 h0).1)
  have e₁ : l₁ = i₁ := hξ ((hl 0 h0).2.symm.trans (hj 0 h0).2)
  rwa [e₀, e₁] at hil

/-- **Arcs have two ends.**  If the components of the framed points pair these off, the component of
a framed point contains no others. -/
theorem mem_component_iff (hL : Directed.IsRelLink I univ ξ L) (hξ : Injective fun i => ξ i 0)
    {τ : Fin k → Fin k} (hτ : ∀ i, τ i ≠ i)
    (hττ : ∀ i, ξ (τ i) 0 ∈ connectedComponentIn L (ξ i 0)) {i i' : Fin k} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i' t ∈ connectedComponentIn L (ξ i 0) ↔ i' = i ∨ i' = τ i := by
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  rw [← bandSystemSet_eq_bandSet_union_arcSet] at hττ ⊢
  obtain ⟨j, i₀, i₁, hj, hi, hc⟩ := exists_component_eq h hξ i
  have h1 := hττ i
  have h2 := hτ i
  rw [hc, mem_arc_iff h hξ hj (by norm_num)] at h1
  rw [hc, mem_arc_iff h hξ hj ht]
  rcases hi with rfl | rfl <;> rcases h1 with h1 | h1 <;> grind

/-- The component of a framed point and the rest of the link are closed. -/
theorem isClosed_component (hL : Directed.IsRelLink I univ ξ L) (hξ : Injective fun i => ξ i 0)
    (i : Fin k) : IsClosed (connectedComponentIn L (ξ i 0)) ∧
      IsClosed (L \ connectedComponentIn L (ξ i 0)) := by
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  rw [← bandSystemSet_eq_bandSet_union_arcSet]
  obtain ⟨j, -, -, -, -, hc⟩ := exists_component_eq h hξ i
  exact hc ▸ ⟨(isClosed_pieces h.isBandSystem).2.1 (Sum.inr j), isClosed_diff_arc h.isBandSystem j⟩

end Link

section Gluing

variable {R S T : ExtendedSurface} {P : BandedPoints S} {M : BordismB R.surface S.surface}
  {D : BordismB S.surface T.surface} {Z : BordismB R.surface T.surface}
  {j₁ : M.carrier → Z.carrier} {j₂ : D.carrier → Z.carrier} {L : Set M.carrier} {W : Set D.carrier}

/-- The centres of the strands are different points of the boundary. -/
theorem injective_centre {X : Type*} {c : EuclideanHalfSpace 1 × S.surface.carrier → X}
    (hc : Injective c) : Injective fun i => c (halfLineMk 0, P.cable i 0) :=
  fun _ _ h => (BandedPoints.cable_eq_cable (by norm_num) (by norm_num)
    (Prod.ext_iff.1 (hc h)).2).1

/-- **Arcs of two tangles that pair off the strands in the same way** make closed components. -/
theorem connectedComponentIn_union (h : IsGluing M D Z j₁ j₂) (hL : P.IsTangle M.outCollar L)
    (hW : P.IsTangle D.inCollar W) {τ : Fin P.strandCount → Fin P.strandCount} (hτ : ∀ i, τ i ≠ i)
    (hLτ : ∀ i, M.outCollar (halfLineMk 0, P.cable (τ i) 0) ∈
      connectedComponentIn L (M.outCollar (halfLineMk 0, P.cable i 0)))
    (hWτ : ∀ i, D.inCollar (halfLineMk 0, P.cable (τ i) 0) ∈
      connectedComponentIn W (D.inCollar (halfLineMk 0, P.cable i 0))) (i : Fin P.strandCount) :
    connectedComponentIn (j₁ '' L ∪ j₂ '' W) (j₁ (M.outCollar (halfLineMk 0, P.cable i 0))) =
      j₁ '' connectedComponentIn L (M.outCollar (halfLineMk 0, P.cable i 0)) ∪
        j₂ '' connectedComponentIn W (D.inCollar (halfLineMk 0, P.cable i 0)) := by
  have hiL := injective_centre (P := P) M.injective_outCollar
  have hiW := injective_centre (P := P) D.injective_inCollar
  have hmL := fun i' t ht =>
    mem_component_iff (i := i) (i' := i') (t := t) hL.isRelLink hiL hτ hLτ ht
  have hmW := fun i' t ht =>
    mem_component_iff (i := i) (i' := i') (t := t) hW.isRelLink hiW hτ hWτ ht
  obtain ⟨cA, cA'⟩ := isClosed_component hL.isRelLink hiL i
  obtain ⟨cB, cB'⟩ := isClosed_component hW.isRelLink hiW i
  have hx := (hmL i 0 (by norm_num)).2 (Or.inl rfl)
  have hy := (hmW i 0 (by norm_num)).2 (Or.inl rfl)
  have hAL := connectedComponentIn_subset L (M.outCollar (halfLineMk 0, P.cable i 0))
  have hBW := connectedComponentIn_subset W (D.inCollar (halfLineMk 0, P.cable i 0))
  have hA := isPreconnected_connectedComponentIn (F := L)
    (x := M.outCollar (halfLineMk 0, P.cable i 0))
  have hB := isPreconnected_connectedComponentIn (F := W)
    (x := D.inCollar (halfLineMk 0, P.cable i 0))
  set A := connectedComponentIn L (M.outCollar (halfLineMk 0, P.cable i 0))
  set B := connectedComponentIn W (D.inCollar (halfLineMk 0, P.cable i 0))
  -- the tangles meet in the strands, and these lie in both arcs or in none
  have key : ∀ x ∈ L, ∀ y, j₁ x = j₂ y → (x ∈ A ↔ y ∈ B) := by
    intro x hx y hxy
    obtain ⟨s, rfl, rfl⟩ := (h.eq_iff _ _).1 hxy
    obtain ⟨ε, hε, hεL⟩ := hL.2
    obtain ⟨i', t, ht, rfl⟩ := (hεL _ (by simpa using hε)).1 hx
    exact (hmL i' t ht).trans (hmW i' t ht).symm
  refine connectedComponentIn_eq_of_isClosed (Z := j₁ '' A ∪ j₂ '' B)
    (Z' := j₁ '' (L \ A) ∪ j₂ '' (W \ B)) ?_
    ((cA.isCompact.image h.continuous_left).union (cB.isCompact.image h.continuous_right)).isClosed
    ((cA'.isCompact.image h.continuous_left).union
      (cB'.isCompact.image h.continuous_right)).isClosed ?_ ?_ (Or.inl ⟨_, hx, rfl⟩)
  · exact (hA.image _ h.continuous_left.continuousOn).union _ ⟨_, hx, rfl⟩
      ⟨_, hy, ((h.eq_iff _ _).2 ⟨_, rfl, rfl⟩).symm⟩ (hB.image _ h.continuous_right.continuousOn)
  · exact inter_eq_right.2 (union_subset_union (image_mono hAL) (image_mono hBW))
  · ext z
    constructor
    · rintro ⟨hz, ⟨x, ⟨hx, hxA⟩, rfl⟩ | ⟨y, ⟨hy, hyB⟩, rfl⟩⟩
      · refine ⟨hz, ?_⟩
        rintro (⟨x', hx', he⟩ | ⟨y, hy, he⟩)
        · exact hxA (h.injective_left he ▸ hx')
        · exact hxA ((key x hx y he.symm).2 hy)
      · refine ⟨hz, ?_⟩
        rintro (⟨x, hx, he⟩ | ⟨y', hy', he⟩)
        · exact hyB ((key x (hAL hx) y he).1 hx)
        · exact hyB (h.injective_right he ▸ hy')
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩, hz⟩
      · exact ⟨Or.inl ⟨x, hx, rfl⟩, Or.inl ⟨x, ⟨hx, fun h => hz (Or.inl ⟨x, h, rfl⟩)⟩, rfl⟩⟩
      · exact ⟨Or.inr ⟨y, hy, rfl⟩, Or.inr ⟨y, ⟨hy, fun h => hz (Or.inr ⟨y, h, rfl⟩)⟩, rfl⟩⟩

end Gluing

end FurtherTheorems.GraphLikeBasis
