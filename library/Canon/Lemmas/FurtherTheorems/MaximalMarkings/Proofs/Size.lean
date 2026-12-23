/-
A number which counts the cuts that a marking still admits.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Components
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.AnnulusStars
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.OneHoledPiece
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PieceCount

/-!
# The size of a marking

A sphere with `k` holes is cut into pairs of pants by `k - 3` curves.  The sum of these numbers over
the pieces of a marking does not change under isotopies, and it falls when a cut is added which
leaves at least three boundary circles on both sides.

## Main results

* `FurtherTheorems.MaximalMarkings.size_eq_of_isSame`
* `FurtherTheorems.MaximalMarkings.size_eq_zero_iff`
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.size_add`: the size after a round cut.
* `FurtherTheorems.MaximalMarkings.size_eq_of_sphere`: the size after a cut in a closed sphere.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings TopologicalSpace
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The holes of a row lie inside or outside a round circle, and the disc in it counts as a hole. -/
theorem IsRoundCut.card_add_card {R b r : ℝ} {a : Finset ℂ} (h : IsRoundCut R a b r) :
    (innerHoles a b r).card + (outerHoles a b r).card = a.card + 1 := by
  have hinj : Set.InjOn Complex.re (a : Set ℂ) := fun z hz w hw e =>
    Complex.ext e ((h.hole z hz).1.trans (h.hole w hw).1.symm)
  have hout : (a.image Complex.re).filter (fun y => r < |y - b|) =
      (a.image Complex.re).filter fun y => ¬ |y - b| < r := by
    refine Finset.filter_congr fun y hy => ⟨fun hr => not_lt.2 hr.le, fun hr => ?_⟩
    rcases h.bounds.2 y (h.mem_image_re.1 hy) with h' | h' <;> linarith
  rw [innerHoles, outerHoles, Finset.card_insert_of_notMem (by simp [h.pos.le]), hout, ← add_assoc,
    Finset.card_filter_add_card_filter_not, Finset.card_image_of_injOn hinj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {U : Set S} {n : ℕ}

/-- The number of holes of an open sphere with holes. -/
def holeNumber (U : Set S) : ℕ :=
  sInf {n | IsOfType U 0 0 n}

omit [ChartedSpace H S] in
theorem holeNumber_eq (h : IsOfType U 0 0 n) : holeNumber U = n := by
  have : {m | IsOfType U 0 0 m} = {n} :=
    Set.ext fun m => ⟨fun hm => (hm.type_unique h).2.2, fun hm => hm ▸ h⟩
  rw [holeNumber, this, csInf_singleton]

omit [IsManifold I ∞ S] in
/-- The pieces off an open and closed set are the same when a curve in this set is added. -/
theorem isCutComponent_insert_of_disjoint {C : Set (Set S)} {c K V : Set S} (hK : IsClopen K)
    (hc : c ⊆ K) (hV : Disjoint V K) :
    IsCutComponent I (insert c C) V ↔ IsCutComponent I C V := by
  let L : Opens S := ⟨Kᶜ, hK.compl.2⟩
  have hL : IsClosed (L : Set S) := hK.compl.1
  have hVL : (Subtype.val '' (Subtype.val ⁻¹' V : Set L) : Set S) = V :=
    (Subtype.image_preimage_val _ _).trans
      (inter_eq_right.2 (subset_compl_iff_disjoint_right.2 hV))
  have h : ∀ {D : Set (Set S)}, (Subtype.val ⁻¹' ⋃₀ D : Set L) = Subtype.val ⁻¹' ⋃₀ C →
      (IsCutComponent I D V ↔ IsCutComponent I {(Subtype.val ⁻¹' ⋃₀ C : Set L)}
        (Subtype.val ⁻¹' V : Set L)) := fun hD => by
    rw [← isCutComponent_image_iff hL (hD.trans (sUnion_singleton _).symm), hVL]
  refine (h ?_).trans (h rfl).symm
  rw [sUnion_insert, preimage_union, union_eq_right]
  exact fun x hx => absurd (hc hx) x.2

/-- How many cuts lead from a marking to one into pairs of pants. -/
def size (M : Marking X) : ℕ :=
  ∑ᶠ U ∈ {U | IsCutComponent I M.curves U}, (holeNumber U - 3)

/-- The size does not change under isotopies and changes of the distinguished edges. -/
theorem size_eq_of_isSame [FiniteDimensional ℝ E] (h : IsSame M N) : size M = size N := by
  obtain ⟨M', ⟨k, hk, hM'⟩, hc, -, -⟩ := h
  let g : homeoGroup X.orientation (∅ : Set S) :=
    ⟨k, mem_homeoGroup_of_isotopic (Homeomorph.mem_isotopicToOne.1 hk)⟩
  have hcg : N.curves = (fun c => (g : S ≃ₜ S) '' c) '' M.curves := hc ▸ hM'.1
  have hp : {U | IsCutComponent I N.curves U} =
      (fun U => (g : S ≃ₜ S) '' U) '' {U | IsCutComponent I M.curves U} := by
    ext V
    rw [mem_ofPred_eq, hcg]
    exact ⟨exists_piece_of_image g, fun ⟨U, hU, e⟩ =>
      e ▸ BordismPresentation.isCutComponent_image g hU⟩
  rw [size, size, hp, finsum_mem_image (image_injective.2 (g : S ≃ₜ S).injective).injOn]
  refine finsum_congr fun U => finsum_congr fun hU => ?_
  have : {n | IsOfType ((g : S ≃ₜ S) '' U) 0 0 n} = {n | IsOfType U 0 0 n} := Set.ext fun n =>
    ⟨fun h => h.of_homeomorph ((g : S ≃ₜ S).image U).symm,
      fun h => h.of_homeomorph ((g : S ≃ₜ S).image U)⟩
  rw [holeNumber, holeNumber, this]

/-- The size of a marking into spheres with at most three holes is zero. -/
theorem size_eq_zero_iff :
    size M = 0 ↔ ∀ U, IsCutComponent I M.curves U → ∃ n ≤ 3, IsOfType U 0 0 n := by
  have hf := (isCutSystem M).finite_pieces X
  rw [size, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_eq_zero_iff]
  refine forall_congr' fun U => ?_
  rw [hf.mem_toFinset, mem_ofPred_eq]
  refine imp_congr_right fun hU => ?_
  obtain ⟨n, hn⟩ := exists_isOfType_piece M hU
  rw [holeNumber_eq hn, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => ⟨n, h, hn⟩, fun ⟨m, h, hm⟩ => (hn.type_unique hm).2.2 ▸ h⟩

/-- **The size after a round cut.** -/
theorem IsDrawnCut.size_add {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S}
    (h : IsDrawnCut R a φ b r N M) : size N + (a.card - 2) =
      size M + ((innerHoles a b r).card - 2) + ((outerHoles a b r).card - 2) := by
  have hφ := h.isLowerChart.isPieceChart
  have hc := h.isRoundCut
  set O := φ '' openHoledDisc R a with hO
  set U₁ := φ '' (openHoledDisc R a ∩ ball (b : ℂ) r) with hU₁
  set U₂ := φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) with hU₂
  have hTO : IsOfType O 0 0 (a.card + 1) :=
    have h := h.isLowerChart.isRowDisc
    Marking.isOfType_image (by linarith [h.half_lt]) (fun z hz => (h.mem z hz).2) h.pairwise hφ
  have hT₁ := hc.isOfType_inner hφ
  have hT₂ := hc.isOfType_outer hφ
  set F := {U | IsCutComponent I M.curves U ∧ U ≠ O} with hF
  have hFfin : F.Finite := ((isCutSystem M).finite_pieces X).subset fun U hU => hU.1
  have hM : {U | IsCutComponent I M.curves U} = insert O F := by
    ext U
    by_cases e : U = O
    · simpa [e] using hφ.2.2.1
    · simp [hF, e]
  have hN : {U | IsCutComponent I N.curves U} = insert U₁ (insert U₂ F) := by
    ext U
    rw [mem_ofPred_eq, h.curves, hc.isCutComponent_iff hφ]
    simp only [mem_insert_iff, hF, mem_ofPred_eq]
    tauto
  have hsub : ∀ V ⊆ O, V.Nonempty → V ∉ F := fun V hV hne hVF =>
    hne.ne_empty (((eq_or_disjoint hφ.2.2.1 hVF.1).resolve_left hVF.2).eq_bot_of_le hV)
  have hne₁ : U₁.Nonempty :=
    (isConnected_of_isCutComponent ((hc.isCutComponent_iff hφ).2 (.inr (.inl rfl)))).nonempty
  have hne₂ : U₂.Nonempty :=
    (isConnected_of_isCutComponent ((hc.isCutComponent_iff hφ).2 (.inr (.inr rfl)))).nonempty
  have h12 : U₁ ≠ U₂ := fun e => by
    obtain ⟨_, z, hz, -⟩ := id hne₁
    obtain ⟨w, hw, hwz⟩ := e.subset (mem_image_of_mem φ hz)
    exact hw.2 (ball_subset_closedBall (hφ.2.1 hw.1 hz.1 hwz ▸ hz.2))
  rw [size, size, hM, hN, finsum_mem_insert _ (fun h => h.2 rfl) hFfin,
    finsum_mem_insert _ (by simpa [h12] using hsub U₁ (image_mono inter_subset_left) hne₁)
      (hFfin.insert _), finsum_mem_insert _ (hsub U₂ (image_mono sdiff_subset) hne₂) hFfin,
    holeNumber_eq hTO, holeNumber_eq hT₁, holeNumber_eq hT₂]
  omega

/-- **The size falls** when a cut is added which leaves three boundary circles on both sides. -/
theorem IsDrawnCut.size_lt {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} (h : IsDrawnCut R a φ b r N M)
    (h₁ : 2 ≤ (innerHoles a b r).card) (h₂ : 2 ≤ (outerHoles a b r).card) : size N < size M := by
  have := h.size_add
  have := h.isRoundCut.card_add_card
  omega

/-- **The size after a cut in a closed sphere** is the same. -/
theorem size_eq_of_sphere [T2Space S] (hU : IsCutComponent I M.curves U) (hT : IsOfType U 0 0 0)
    {c : Set S} (hc : c ⊆ U) (h : N.curves = insert c M.curves) : size N = size M := by
  have hUo := (isCutSystem M).isOpen_piece Subset.rfl hU
  have hUc : IsClopen U := ⟨(isCompact_iff_compactSpace.2 hT.compactSpace).isClosed, hUo⟩
  let K : Opens S := ⟨U, hUo⟩
  have hK : IsClosed (K : Set S) := hUc.1
  have hcN : (restrict hK N).curves ⊆ {Subtype.val ⁻¹' c} := fun d hd => by
    rcases h.subset hd with e | hdM
    · exact mem_singleton_iff.2 (e ▸ (preimage_image_eq _ Subtype.val_injective).symm)
    · obtain ⟨_, x, hx, rfl⟩ := nonempty_of_mem (M := M) (Or.inl hdM)
      exact absurd (mem_image_of_mem _ hx) ((mem_region.1 (subset_region hU x.2)).2 _ hdM)
  have h0 : ∀ V, IsCutComponent I N.curves V → V ⊆ U → holeNumber V - 3 = 0 := fun V hV hVU => by
    obtain ⟨n, hn⟩ := exists_isOfType_piece N hV
    have hVK : (Subtype.val '' (Subtype.val ⁻¹' V : Set K) : Set S) = V :=
      (Subtype.image_preimage_val _ _).trans (inter_eq_right.2 hVU)
    obtain ⟨J, _, W, g, k, -, hW, hTW, hk, -⟩ :=
      (isCutSystem (restrict hK N)).exists_pieces (part X K hK) hT
    have hV' : IsCutComponent I (restrict hK N).curves (Subtype.val ⁻¹' V : Set K) :=
      (isCutComponent_image_iff hK (preimage_sUnion hK fun d hd =>
        (N.isSimpleClosedCurve d hd).isConnected.isPreconnected)).1 (hVK.symm ▸ hV)
    obtain ⟨j, hj⟩ := (hW _).1 hV'
    have e : IsOfType V (g j) 0 (k j) := (hj ▸ hTW j).of_homeomorph
      ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hVK))
    have hkj := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ j)
    have := (ncard_le_ncard hcN).trans_eq (ncard_singleton _)
    rw [holeNumber_eq hn, (hn.type_unique e).2.2]
    omega
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun V => and_congr_left fun hV => ?_)
  have hd : ∀ {C : Set (Set S)}, IsCutComponent I C V → V ⊆ U ∨ Disjoint V U := fun hV => by
    have := (isConnected_of_isCutComponent hV).isPreconnected
    by_cases hVU : (V ∩ U).Nonempty
    · exact .inl (this.subset_isClopen hUc hVU)
    · exact .inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hVU))
  rw [mem_ofPred_eq, mem_ofPred_eq, h]
  constructor
  · exact fun hVN => (isCutComponent_insert_of_disjoint hUc hc
      ((hd hVN).resolve_left fun hVU => hV (h0 V (h ▸ hVN) hVU))).1 hVN
  · intro hVM
    have : V ≠ U := fun e => hV (by simp [e, holeNumber_eq hT])
    exact (isCutComponent_insert_of_disjoint hUc hc
      ((eq_or_disjoint hU hVM).resolve_left this)).2 hVM

end FurtherTheorems.MaximalMarkings
