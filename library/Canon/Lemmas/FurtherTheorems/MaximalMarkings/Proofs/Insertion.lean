/-
A disc may be cut off in a piece of a maximal marking which is a disc or an annulus.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DiscIsotopy
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Removal

/-!
# Insertion of cuts

A disc or an annulus without a disc in it has at most three holes.  So the boundary of any embedded
disc in such a piece may be added to the cuts.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_insertion`: the insertion of a cut.
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {P : Set S} {M : Marking X}

/-- **Insertion.**  A disc may be cut off in a piece which is a disc or an annulus. -/
theorem exists_insertion (hM : IsMaximal M) {k : ℕ} (hk : k ≤ 1)
    (hP : HasHoles X M.curves (M.points ∪ X.markedPoints) P k) {ψ : ℂ → S}
    (hψ : IsOpenEmbedding ψ) (hψP : range ψ ⊆ P) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = insert (ψ '' sphere 0 1) M.curves ∧
      IsJoined M N := by
  classical
  have hC := isCutSystem M
  obtain ⟨R₀, a₀, φ₀, hR₀, ha₀, -, rfl, h₀, rfl⟩ := hP
  obtain ⟨x, hx, hax⟩ := exists_real_subset hR₀ ha₀ hk
  obtain ⟨φ, hφ, hφU, -⟩ := exists_centredChart h₀ hx hax (r := 6) (by norm_num)
  set a := a₀.image fun w => w - (x : ℂ) with ha
  rw [← hφU] at hψP
  have ha0 : ∀ w ∈ a, w = 0 := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_singleton.1 (hax hv), sub_self]
  have hcard : (a.image Complex.re).card ≤ 1 :=
    Finset.card_image_le.trans (Finset.card_image_le.trans hk)
  have hfilter : ∀ p : ℝ → Prop, ((a.image Complex.re).filter p).card ≤ 1 := fun p =>
    (Finset.card_filter_le _ _).trans hcard
  have hcut : IsRoundCut 6 a 3 1 := isRoundCut_of_norm (fun w hw => by rw [ha0 w hw]; norm_num)
    (fun z hz w hw hzw => absurd ((ha0 z hz).trans (ha0 w hw).symm) hzw) one_pos (by norm_num)
    fun w hw => Or.inr (by rw [ha0 w hw]; norm_num)
  obtain ⟨M₁, N₁, hM₁, hN₁, hNc, hNp, hMc, -, h⟩ := hcut.exists_circleRemoval hC hφ (by norm_num)
    ((Finset.card_image_le.trans hk).trans one_le_two) ((hfilter _).trans one_le_two)
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hfilter _)))
    (fun w hw => by rw [ha0 w hw]; norm_num) fun U hU _ => ⟨_, _, hM U hU⟩
  have hj : IsJoined M M₁ := isMoveRelation_isJoined.trans
    (isJoined_of_curves_points hM hN₁ hNc.symm hNp.symm)
    (isMoveRelation_isJoined.symm (isMoveRelation_isJoined.removal hM₁ hN₁ h))
  -- the round disc is moved to the given one
  obtain ⟨f, hf, hfU, hfS, -⟩ := hcut.exists_disc (Finset.filter_eq_empty_iff.2 fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [ha0 w hw]
    norm_num) hφ
  obtain ⟨h', hh, hfix, hS, -⟩ := exists_disc_isotopy X (hC.isOpen_piece Subset.rfl hφ.2.2.1)
    (isConnected_of_isCutComponent hφ.2.2.1).isPreconnected
    (disjoint_left.2 fun x hx => (mem_region.1 (subset_region hφ.2.2.1 hx)).1) hf hfU hψ hψP
  rw [hfS] at hS
  refine ⟨image h' M₁, hM₁.image h', ?_, isMoveRelation_isJoined.trans hj (hM₁.isJoined_image hh)⟩
  rw [curves_image, hMc, image_insert_eq, hS]
  congr 1
  refine (image_congr fun c hc => ?_).trans (image_id _)
  refine (image_congr fun y hy => hfix y fun hyP => ?_).trans (image_id _)
  exact (mem_region.1 (subset_region hφ.2.2.1 hyP)).2 c hc hy

end FurtherTheorems.MaximalMarkings
