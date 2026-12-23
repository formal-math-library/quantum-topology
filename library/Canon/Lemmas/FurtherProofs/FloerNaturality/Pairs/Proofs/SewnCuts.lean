/-
Cuts of a surface that is sewn to a torus.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PieceCollapse

/-!
# Cuts of a sewn surface

A surface with a torus in the place of a disc has two collapses, to the surface and to the torus.
Cuts of the surface off the disc, with one cut of the torus, are cuts of the sewn surface.

## Main definitions

* `FurtherProofs.FloerNaturality.oldCollapse`, `FurtherProofs.FloerNaturality.newCollapse`: the
  collapses.
* `FurtherProofs.FloerNaturality.sewnCuts`: the cuts.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)

/-- The sewn surface, with the torus at the centre of the disc. -/
abbrev oldCollapse (c : BoundaryCoordinates X 1) : ModelSurface c → X := pieceCollapse c (oldMap c)

/-- The sewn surface, with the old surface at the puncture of the torus. -/
abbrev newCollapse (c : BoundaryCoordinates X 1) : ModelSurface c → AngleTorus :=
  pieceCollapse torusCoordinates (newMap c)

include hc in
omit [RiemannSurface X] in
/-- Points outside the disc of radius one are outside that of radius one quarter. -/
theorem farSet_subset_compl : farSet c 1 ⊆ ((c.coord 0).symm '' closedBall 0 (1 / 4))ᶜ := by
  rintro _ hx ⟨v, hv, rfl⟩
  have hvt : v ∈ (c.coord 0).target := hc ▸ closedBall_subset_ball (by norm_num) hv
  have h := hx ((c.coord 0).map_target hvt)
  rw [(c.coord 0).right_inv hvt] at h
  linarith [mem_closedBall_zero_iff.1 hv]

include hc in
/-- Points outside the disc are in the old piece. -/
theorem farSet_subset_oldMap : farSet c 1 ⊆ (oldMap c).source := by
  rw [oldMap_source]
  exact farSet_subset_compl hc

include hc in
omit [RiemannSurface X] in
/-- Points outside the disc are in the piece of the torus. -/
theorem farSet_subset_newMap : farSet torusCoordinates 1 ⊆ (newMap c).source := by
  rw [newMap_source c hc]
  exact farSet_subset_compl torusCoordinates_target

include hc in
/-- The old surface is at the puncture. -/
theorem newCollapse_oldMap {x : X} (hx : x ∈ farSet c 1) :
    newCollapse c (oldMap c x) = torusCenter :=
  pieceCollapse_eq_point fun y hy h he => by
    obtain ⟨h1, h2, h3, h4⟩ := coord_of_oldMap_eq_newMap c (farSet_subset_oldMap hc hx)
      (farSet_subset_newMap hc hy) he.symm
    have h5 := inv_le_one_of_one_le₀ (hx h1)
    rw [← norm_inv, ← h4] at h5
    exact h.elim (fun h => h.not_ge h5) fun h => h h3

include hc in
/-- The torus is at the centre of the disc. -/
theorem oldCollapse_newMap {y : AngleTorus} (hy : y ∈ farSet torusCoordinates 1) :
    oldCollapse c (newMap c y) = c.point 0 :=
  pieceCollapse_eq_point fun x hx h he => by
    obtain ⟨h1, h2, h3, h4⟩ := coord_of_oldMap_eq_newMap c (farSet_subset_oldMap hc hx)
      (farSet_subset_newMap hc hy) he
    have h5 := inv_le_one_of_one_le₀ (hy h3)
    rw [h4, norm_inv, inv_inv] at h5
    exact h.elim (fun h => h.not_ge h5) fun h => h h1

/-- The preimage of a set off the disc is its image. -/
theorem preimage_pieceCollapse {S Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace Y] {c : BoundaryCoordinates S 1}
    (hc : (c.coord 0).target = ball 0 4) {j : OpenPartialHomeomorph S Y}
    (hj : farSet c 1 ⊆ j.source) {C : Set S} (hC : Disjoint (c.coord 0).source C) :
    pieceCollapse c j ⁻¹' C = j '' C := by
  have hq : ∀ x ∈ C, x ∉ (c.coord 0).symm '' closedBall 0 2 := fun x hx =>
    notMem_disc hc (by norm_num) fun hs => disjoint_left.1 hC hs hx
  ext y
  refine ⟨fun hy => ⟨_, hy, ((pieceCollapse_eq_iff hj (hq _ hy)).1 rfl).symm⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact show pieceCollapse c j (j x) ∈ C from
    ((pieceCollapse_eq_iff hj (hq x hx)).2 rfl).symm ▸ hx

variable [CompactSpace X] {d : ℕ} (F : CutFamily X (Fin d))
  (hF : Disjoint (c.coord 0).source F.union) {γ : Circle → AngleTorus} {G : AngleTorus → ℝ}
  (hG : IsCutFunction (range γ) G) (hγc : Continuous γ)
  (hγ : ∀ t, γ t ∉ (torusCoordinates.coord 0).source)

/-- **Cuts of the sewn surface**: those of the old surface and one of the torus. -/
def sewnCuts : CutFamily (ModelSurface c) (Fin (d + 1)) where
  curve := Fin.snoc (α := fun _ => Set (ModelSurface c)) (fun i => oldCollapse c ⁻¹' F.curve i)
    (newCollapse c ⁻¹' range γ)
  cut := Fin.snoc (α := fun _ => ModelSurface c → ℝ) (fun i => F.cut i ∘ oldCollapse c)
    (G ∘ newCollapse c)
  isCut i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      exact isCutFunction_pieceCollapse torusCoordinates_target (farSet_subset_newMap hc) hG
        (disjoint_right.2 (forall_mem_range.2 hγ))
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact isCutFunction_pieceCollapse hc (farSet_subset_oldMap hc) (F.isCut i)
        (hF.mono_right (subset_iUnion F.curve i))
  disjoint i k hik := by
    have hold : ∀ i, Disjoint (oldCollapse c ⁻¹' F.curve i) (newCollapse c ⁻¹' range γ) := by
      intro i
      rw [preimage_pieceCollapse hc (farSet_subset_oldMap hc)
        (hF.mono_right (subset_iUnion F.curve i)), disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ h
      have hx' : x ∉ (c.coord 0).source := fun hs => disjoint_left.1 hF hs (F.mem_union.2 ⟨i, hx⟩)
      rw [mem_preimage, newCollapse_oldMap hc fun hs => absurd hs hx'] at h
      obtain ⟨t, ht⟩ := h
      exact hγ t (ht ▸ torusCoordinates.point_mem 0)
    beta_reduce
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hik
      | cast k =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hold k).symm
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hold i
      | cast k =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (F.disjoint fun h => hik (congrArg _ h)).preimage _
  isConnected i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, preimage_pieceCollapse torusCoordinates_target (farSet_subset_newMap hc)
        (disjoint_right.2 (forall_mem_range.2 hγ))]
      exact (isConnected_range hγc).image _ ((newMap c).continuousOn.mono (by
        rintro _ ⟨t, rfl⟩
        exact farSet_subset_newMap hc fun hs => absurd hs (hγ t)))
    | cast i =>
      have hi := hF.mono_right (subset_iUnion F.curve i)
      rw [Fin.snoc_castSucc, preimage_pieceCollapse hc (farSet_subset_oldMap hc) hi]
      exact (F.isConnected i).image _ ((oldMap c).continuousOn.mono fun x hx =>
        farSet_subset_oldMap hc fun hs => absurd hx (disjoint_left.1 hi hs))

/-- Points on them. -/
theorem mem_union_sewnCuts {y : ModelSurface c} : y ∈ (sewnCuts hc F hF hG hγc hγ).union ↔
    oldCollapse c y ∈ F.union ∨ newCollapse c y ∈ range γ := by
  simp only [CutFamily.mem_union, sewnCuts, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    mem_preimage]

/-- Their union. -/
theorem union_sewnCuts : (sewnCuts hc F hF hG hγc hγ).union =
    oldMap c '' F.union ∪ newMap c '' range γ := by
  rw [← preimage_pieceCollapse hc (farSet_subset_oldMap hc) hF, ← preimage_pieceCollapse
    torusCoordinates_target (farSet_subset_newMap hc) (disjoint_right.2 (forall_mem_range.2 hγ))]
  exact ext fun _ => mem_union_sewnCuts hc F hF hG hγc hγ

/-- Their combinations. -/
theorem combo_sewnCuts (n : Fin (d + 1) → ℤ) (y : ModelSurface c) :
    (sewnCuts hc F hF hG hγc hγ).combo n y = F.combo (fun i => n i.castSucc) (oldCollapse c y) +
      n (Fin.last d) * G (newCollapse c y) := by
  simp only [CutFamily.combo, Fin.sum_univ_castSucc, sewnCuts, Fin.snoc_castSucc, Fin.snoc_last,
    comp_apply]

end FurtherProofs.FloerNaturality

end
