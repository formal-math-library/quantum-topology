/-
The linear maps of the tangles drawn in the strips over banded points.
-/
import Canon.Bridge.Proofs.Skein.ChartMove
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedCylinders
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue

/-!
# Drawn tangles and their middle lines

The linear map of a tangle drawn in the strips over the banded points depends on the middle lines
of the drawing only.  One drawing on top of another one gives the composite of their maps.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.throughMap_eq`: equal middle lines give equal maps.
* `FurtherTheorems.GraphLikeBasis.throughMap_stack`: the composition law.
-/

noncomputable section

open Function Set BordismB GilmerMasbaum FurtherNotions.PointAction
open Canon.BHMVPlanar (slabMap)
open Canon.Skein (IsPositiveEmbedding)
open FurtherTheorems.IntegralForm (isPositiveEmbedding_change isPositiveEmbedding_slab)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {B : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {c c' c'' : Fin B.count → ℕ}
  {T T' : Fin B.count → Set (ℝ × ℝ)} {V V' V'' : Set (BordismB.cylinder S.surface).carrier}

/-- Near the edges of the strip the lines of a drawing are straight. -/
theorem edge_stripLines {m n : ℕ} {T : Set (ℝ × ℝ)} (hT : ∀ z ∈ T, |z.2| ≤ 43 / 2) :
    ∀ z ∈ stripLines m n T, |z.2| ≤ 43 / 2 ∨
      z ∈ strandLines m (Icc (-24) (-21)) ∪ strandLines n (Icc 21 24) := by
  rintro z ((hz | ⟨hl, r, hr⟩) | ⟨hl, r, hr⟩)
  · exact Or.inl (hT z hz)
  · rcases le_total z.2 (-21) with h | h
    · exact Or.inr (Or.inl ⟨⟨hl.1, h⟩, r, hr⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith, by linarith [hl.2]⟩)
  · rcases le_total 21 z.2 with h | h
    · exact Or.inr (Or.inr ⟨⟨h, hl.2⟩, r, hr⟩)
    · exact Or.inl (abs_le.2 ⟨by linarith [hl.1], by linarith⟩)

/-- **Equal middle lines give equal maps.** -/
theorem IsDrawnTangle.throughMap_eq (hT : ∀ l, ∀ z ∈ T l, |z.2| ≤ 43 / 2)
    (h : IsDrawnTangle B c c' T V) (h' : IsDrawnTangle B c c' T V') :
    throughMap hp hA (M := cylinder S) h.isThrough =
      throughMap hp hA (M := cylinder S) h'.isThrough := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 (cylinder S)
  have hX := h.isThrough.isTangle (M := cylinder S) hj
  have hX' := h'.isThrough.isTangle (M := cylinder S) hj
  rw [throughMap_rawMk hp hA h.isThrough hX hj rfl, throughMap_rawMk hp hA h'.isThrough hX' hj rfl]
  refine rawMk_eq hp hA fun t => ?_
  obtain ⟨Y, g₁, g₂, hY⟩ := ExtendedBordismB.exists_extendedGluing X t.2.1
  obtain ⟨E, hEs, hEi, hEd, hEo, hE⟩ := exists_intervalCharts B
  obtain ⟨hθ, hθτ⟩ := stripLevel_spec
  have hφ : ∀ l, IsPositiveEmbedding (BordismB.cylinder S.surface).toOther.orientation
      ((BordismB.cylinder S.surface).toOtherDiffeomorph ∘ (spotMap (E l) ∘ slabMap id)) :=
    fun l => isPositiveEmbedding_change
      (isPositiveEmbedding_spotMap (hEs l).contMDiff (hEi l) (hEo l)) isPositiveEmbedding_slab
  obtain ⟨O, W, -, -, hlink⟩ := exists_throughLinks B (θ := fun _ => stripLevel) (fun _ => hθ) hφ
    (fun l l' h => (disjoint_range_spotMap (hEd h)).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _))
    (fun l p => isInteriorPoint_spotMap _) (fun l z hz => spotMap_flatPt hθ hθτ (hE l) hz)
    c c' F t X hj hY
  have := F.1.2
  have := t.1.2
  obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA Y
  have key : ∀ {U : Set (BordismB.cylinder S.surface).carrier}, IsDrawnTangle B c c' T U →
      ∃ L : Canon.FramedLink (Canon.collarModel 2) Y.toBordismB.toOther.carrier,
        WRT.IsSwept Y L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' U) ∪ g₂ '' t.2.2.1) ∧
        L.support = O ∪ (fun z => (⟨z, W z⟩ :
          TangentBundle (Canon.collarModel 2) Y.toBordismB.toOther.carrier)) ''
            (Y.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂ '' ⋃ l, pictureChart B stripLevel l ''
              stripLines (c l) (c' l) (T l)) := by
    rintro U ⟨N, M, b, a, hpic, rfl⟩
    have he : Skein.bandSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (BordismB.cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    have hc : Canon.Skein.BoxAlgebra.coreSet
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (BordismB.cylinder S.surface).carrier)) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
    obtain ⟨L, h1, h2⟩ := hlink hpic (fun l => edge_stripLines (hT l)) (W₀ := fun _ => 0)
      (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) (fun j => j.elim0) fun i => he ▸ empty_disjoint _
    rw [he, empty_union] at h1
    rw [hc, image_empty, image_empty, union_empty] at h2
    exact ⟨L, h1, h2⟩
  obtain ⟨L, hL, hs⟩ := key h
  obtain ⟨L', ⟨n, b, hb, hU, hb'⟩, hs'⟩ := key h'
  have hi : ∀ K : Canon.FramedLink (Canon.collarModel 2) Y.toBordismB.toOther.carrier,
      Skein.OtherBridge.IsInterior K := fun K x _ => by
    obtain ⟨y, rfl⟩ := Y.toBordismB.toOtherDiffeomorph.surjective x
    refine ((Y.toBordismB.toOtherDiffeomorph.isLocalDiffeomorph y).isInteriorPoint_iff
      (by simp)).1 (((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hy => ?_)
    rcases Y.toBordismB.boundary_eq.le hy with ⟨q, -⟩ | ⟨q, -⟩
    exacts [isEmptyElim q.2, isEmptyElim q.2]
  have hLL' : L.IsIsotopic L' := isIsotopic_of_linkClass_eq (hi _) (hi _)
    (Skein.OtherBridge.linkClass_eq_of_support_eq (hi _) (hs.trans hs'.symm))
  exact (testValue_eq_of_isSwept (G := ⟨F.1, X, _, hX⟩) hp hA hY hev hL).trans
    (testValue_eq_of_isSwept (G := ⟨F.1, X, _, hX'⟩) hp hA hY hev
      ⟨n, b, hb, hU, hLL'.trans _ _ _ hb'⟩).symm

/-- The lines of a cable under a change of the levels. -/
theorem image_strandLines {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) (n : ℕ) {u v : ℝ}
    (huv : u ≤ v) :
    Prod.map id g '' strandLines n (Icc u v) = strandLines n (Icc (g u) (g v)) := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, r, hr⟩, rfl⟩
    exact ⟨⟨hm.monotone hw.1, hm.monotone hw.2⟩, r, hr⟩
  · rintro ⟨hz, r, hr⟩
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc huv hg.continuousOn hz
    exact ⟨(z.1, w), ⟨hw, r, hr⟩, Prod.ext rfl e⟩

/-- The lines of two stacked drawings. -/
theorem stack_stripLines {g₁ g₂ : ℝ → ℝ} (hg : IsStacking g₁ g₂)
    (hm : ∀ v ∈ Icc (-2 : ℝ) 9, g₁ v = -2 + 5 / 11 * (v + 2) ∧ g₂ v = 4 + 5 / 11 * (v + 2))
    {m n k : ℕ} {T T' : Set (ℝ × ℝ)} (hT : ∀ z ∈ T, z.2 ∈ Icc (-2 : ℝ) 9)
    (hT' : ∀ z ∈ T', z.2 ∈ Icc (-2 : ℝ) 9) :
    Prod.map id g₁ '' stripLines m n T ∪ Prod.map id g₂ '' stripLines n k T' =
      stripLines m k (stackDrawing n T T') := by
  have i₁ := fun n {u v} => image_strandLines hg.contDiff_lower.continuous hg.strictMono_lower n
    (u := u) (v := v)
  have i₂ := fun n {u v} => image_strandLines hg.contDiff_upper.continuous hg.strictMono_upper n
    (u := u) (v := v)
  obtain ⟨e1, e2⟩ := hm (-2) (by norm_num)
  obtain ⟨e3, e4⟩ := hm 9 (by norm_num)
  norm_num at e1 e2 e3 e4
  have e5 := hg.lower_eq (-24) (by norm_num)
  have e6 := hg.upper_eq 24 (by norm_num)
  have h3 : (3 : ℝ) ≤ g₁ 24 := e3 ▸ hg.strictMono_lower.monotone (by norm_num)
  have h4 : g₁ 24 ≤ (4 : ℝ) := e2 ▸ hg.edge_eq ▸ hg.strictMono_upper.monotone (by norm_num)
  have hmid : strandLines n (Icc 3 4) = strandLines n (Icc 3 (g₁ 24)) ∪
      strandLines n (Icc (g₁ 24) 4) := by
    ext z
    simp only [strandLines, ← Icc_union_Icc_eq_Icc h3 h4, mem_union, mem_ofPred_eq, or_and_right]
  have t₁ : Prod.map id g₁ '' T = (fun p : ℝ × ℝ => (p.1, -2 + 5 / 11 * (p.2 + 2))) '' T :=
    image_congr fun z hz => Prod.ext rfl (hm _ (hT z hz)).1
  have t₂ : Prod.map id g₂ '' T' = (fun p : ℝ × ℝ => (p.1, 4 + 5 / 11 * (p.2 + 2))) '' T' :=
    image_congr fun z hz => Prod.ext rfl (hm _ (hT' z hz)).2
  rw [stripLines, stripLines, stripLines, stackDrawing, image_union, image_union, image_union,
    image_union, t₁, t₂, i₁ m (by norm_num), i₁ n (by norm_num), i₂ n (by norm_num),
    i₂ k (by norm_num), e1, e2, e3, e4, e5, e6, hg.edge_eq, hmid]
  ac_rfl

/-- **One drawing on top of another one gives the composite.** -/
theorem throughMap_stack (hT : ∀ l, ∀ z ∈ T l, z.2 ∈ Icc (-2 : ℝ) 9)
    (hT' : ∀ l, ∀ z ∈ T' l, z.2 ∈ Icc (-2 : ℝ) 9) (h : IsDrawnTangle B c c' T V)
    (h' : IsDrawnTangle B c' c'' T' V')
    (h'' : IsDrawnTangle B c c'' (fun l => stackDrawing (c' l) (T l) (T' l)) V'') :
    throughMap hp hA (M := cylinder S) h''.isThrough =
      throughMap hp hA (M := cylinder S) h.isThrough ∘ₗ
        throughMap hp hA (M := cylinder S) h'.isThrough := by
  obtain ⟨hθ, hθτ⟩ := stripLevel_spec
  obtain ⟨g₁, g₂, κ, κ', hg, hm, hk, hlev⟩ := exists_isGluing_stacking S hθ (by
      rw [hθτ _ (by norm_num)]
      exact le_trans (by rw [Real.sigmoid_zero]; norm_num)
        (Real.sigmoid_strictMono.monotone (show (0 : ℝ) ≤ 7 / 2 - -20 by norm_num))) (by
      rw [hθτ _ (by norm_num), Real.sigmoid_def]
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      linarith [Real.add_one_le_exp (-(7 / 2 - 20 : ℝ))])
  have hW : IsDrawnTangle B c c'' (fun l => stackDrawing (c' l) (T l) (T' l))
      (κ '' V' ∪ κ' '' V) := by
    obtain ⟨N₁, M₁, b₁, a₁, h₁, rfl⟩ := h
    obtain ⟨N₂, M₂, b₂, a₂, h₂, rfl⟩ := h'
    choose N M b a hp hset using fun l => (h₁ l).stack hg (h₂ l)
    refine ⟨N, M, b, a, fun l => stack_stripLines hg hm (hT l) (hT' l) ▸ hp l, ?_⟩
    rw [image_iUnion, image_iUnion, ← iUnion_union_distrib]
    refine iUnion_congr fun l => ?_
    rw [hset, image_union (pictureChart B stripLevel l) (Prod.map id g₁ '' _), union_comm,
      image_image, image_image, image_image, image_image]
    refine congrArg₂ _ (image_congr fun z hz => ?_) (image_congr fun z hz => ?_)
    · exact (hlev z.2 ((h₁ l).subset_window hz).2 _).2
    · exact (hlev z.2 ((h₂ l).subset_window hz).2 _).1
  rw [← throughMap_comp hp hA hk h'.isThrough h.isThrough hW.isThrough rfl]
  refine h''.throughMap_eq hp hA (fun l z hz => ?_) hW
  have h0 : z.2 ∈ Icc (-2 : ℝ) 9 := by
    rcases hz with (⟨w, hw, rfl⟩ | ⟨hz, -⟩) | ⟨w, hw, rfl⟩
    · constructor <;> linarith [(hT l w hw).1, (hT l w hw).2]
    · constructor <;> linarith [hz.1, hz.2]
    · constructor <;> linarith [(hT' l w hw).1, (hT' l w hw).2]
  exact abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩

end FurtherTheorems.GraphLikeBasis
