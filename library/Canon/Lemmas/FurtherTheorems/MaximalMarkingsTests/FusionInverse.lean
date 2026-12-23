/-
An A-move after another one leads back.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnFusion
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionPath

/-!
# The inverse of an A-move

In a sphere with four holes the A-move exchanges the cut around the first two holes of a row for the
cut around the last two.  When the last hole is put outside, the latter cut surrounds the first two
holes of the new row, and the former the last two.  So a second A-move leads back.

## Main result

* `FurtherTheorems.MaximalMarkings.IsAMove.exists_equiv`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The new row when the last one of three holes is put outside. -/
theorem turnedHoles_four (κ : ℝ) : turnedHoles 4 {-2, 0, 2} (2 : ℝ) κ =
    {((κ * (-1 / 6) : ℝ) : ℂ), ((κ * (16 / 63) : ℝ) : ℂ), ((κ * (8 / 15) : ℝ) : ℂ)} := by
  have h₁ : ({-2, 0, 2} : Finset ℂ).erase ((2 : ℝ) : ℂ) = {-2, 0} := by
    ext z
    simp only [Complex.ofReal_ofNat, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by tauto, ?_⟩
    rintro (rfl | rfl) <;> norm_num
  rw [turnedHoles, otherCircles, h₁]
  simp [Finset.image_insert, invertedCircle, power]
  norm_num

/-- The positions of the two cuts in the new row. -/
theorem card_turnedHoles_four {κ : ℝ} (hκ : 0 < κ) :
    (turnedHoles 4 {-2, 0, 2} 2 κ).card = 3 ∧
    ((leftHoles (turnedHoles 4 {-2, 0, 2} 2 κ) (κ * (invertedCircle 2 (-1, 2)).1)
      (κ * (invertedCircle 2 (-1, 2)).2)).card = 1 ∧
    (innerHoles (turnedHoles 4 {-2, 0, 2} 2 κ) (κ * (invertedCircle 2 (-1, 2)).1)
      (κ * (invertedCircle 2 (-1, 2)).2)).card = 2) ∧
    leftHoles (turnedHoles 4 {-2, 0, 2} 2 κ) (κ * (invertedCircle 2 (1, 2)).1)
      (κ * (invertedCircle 2 (1, 2)).2) = ∅ ∧
    (innerHoles (turnedHoles 4 {-2, 0, 2} 2 κ) (κ * (invertedCircle 2 (1, 2)).1)
      (κ * (invertedCircle 2 (1, 2)).2)).card = 2 := by
  have hre : (turnedHoles 4 {-2, 0, 2} 2 κ).image Complex.re =
      {κ * (-1 / 6), κ * (16 / 63), κ * (8 / 15)} := by
    simp only [turnedHoles_four, Finset.image_insert, Finset.image_singleton, Complex.ofReal_re]
  have e₁ : invertedCircle 2 (-1, 2) = (3 / 5, 2 / 5) := by
    norm_num [invertedCircle, power]
  have e₂ : invertedCircle 2 (1, 2) = (-1 / 3, 2 / 3) := by
    norm_num [invertedCircle, power]
  rw [e₁, e₂]
  simp only [leftHoles, innerHoles, hre, Finset.filter_insert, Finset.filter_singleton, ← mul_sub,
    abs_mul, abs_of_pos hκ, mul_lt_mul_iff_right₀ hκ]
  have h₁ : κ * (-1 / 6) ≠ κ * (16 / 63) := fun h => by linarith
  have h₂ : κ * (-1 / 6) ≠ κ * (8 / 15) := fun h => by linarith
  have h₃ : κ * (16 / 63) ≠ κ * (8 / 15) := fun h => by linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [turnedHoles_four]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => h₃ (Complex.ofReal_injective h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_inj, not_or]
      exact ⟨h₁, h₂⟩
  all_goals norm_num [abs_of_pos, abs_of_neg, h₁, h₂, h₃]
  exact Finset.card_pair fun h => by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X}

/-- An A-move may be followed by another one which leads back, up to the choice of distinguished
edges. -/
theorem IsAMove.exists_isSame (h : IsAMove M M') :
    ∃ K K' : Marking X, IsSame M' K ∧ IsSame M K' ∧ IsAMove K K' := by
  obtain ⟨L, φ, hM, hM'⟩ := h.exists_isDrawnCut
  have hL := hM.isLowerChart
  have hq : ((2 : ℝ) : ℂ) ∈ ({-2, 0, 2} : Finset ℂ) := by simp
  obtain ⟨B, p, hB, he⟩ := hL.exists_isLowerStar
  have hv : ((2 : ℝ) : ℂ) - Complex.I / 2 ∈ vertices 4 {-2, 0, 2} := .inr ⟨_, hq, rfl⟩
  have hs := hB.subset_lowerHalf hL.isRowDisc hv
  have hc := (hB.isArc _ hv).isPreconnected
  have hr := (hB.isArc _ hv).right_mem
  obtain ⟨κ, ρ, hκ, h₁, h₂, hρ, hρ₀, hρs, hρp, -⟩ :=
    exists_isRowMap_inversion hL.isRowDisc hM.isRoundCut hq
  obtain ⟨κ', ρ', hκ', h₁', h₂', hρ', hρ₀', hρs', hρp', -⟩ :=
    exists_isRowMap_inversion hL.isRowDisc hM'.isRoundCut hq
  obtain ⟨c₁, ⟨c₂, c₃⟩, -⟩ := card_turnedHoles_four hκ
  obtain ⟨c₁', -, c₂', c₃'⟩ := card_turnedHoles_four hκ'
  refine (hρ'.isDrawnCut h₁' h₂' hρs' (by simpa using hρp') hM').exists_isAMove_of_isRoot
    (hρ.isDrawnCut h₁ h₂ hρs (by simpa using hρp) hM)
    (by rw [hρ'.image_openHoledDisc, hρ.image_openHoledDisc]) (he.superset ⟨_, hv, rfl⟩).1
    (hρ'.isRoot_image h₁' hs hc (hρ₀' ▸ hr)) (hρ.isRoot_image h₁ hs hc (hρ₀ ▸ hr))
    c₁' c₁ c₂' c₃' c₂ c₃

omit [FiniteDimensional ℝ E] in
/-- When the distinguished edges are drawn to the only cut of a connected surface, they are the
edges which end there. -/
theorem IsDrawnBelow.distinguished_eq {n : ℕ} (hS : IsOfType S 0 n 0) {R : ℝ} {a : Finset ℂ}
    {K : Set ℂ} {q w : ℂ} {φ : ℂ → S} (h : IsDrawnBelow M R a {K} {s | q ∈ s} φ) (hq : q ∈ K)
    (hw : w ∈ openHoledDisc R a) (hwK : w ∉ K) (hM : M.curves.ncard = 1) :
    M.distinguished = {A ∈ M.edges | (A ∩ M.points).Nonempty} := by
  have hp := h.mem_points hq hw hwK
  obtain ⟨-, hφ, hK, hc, he⟩ := h
  rw [sUnion_singleton] at hK
  rw [image_singleton] at hc
  obtain ⟨c, hMc⟩ := ncard_eq_one.1 hM
  obtain rfl : φ '' K = c := hMc.subset (hc.superset rfl).1
  have h₀ : {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} = ∅ := by
    rw [hMc]
    exact eq_empty_of_forall_notMem fun c hc => hc.2 (hc.1 ▸ image_mono hK)
  rw [h₀] at hφ
  have hU := (isCutComponent_empty_iff X hS).1 hφ.2.2.1
  have hall : ∀ A ∈ M.edges, A ∈ seamsIn M.edges (φ '' openHoledDisc R a) := fun A hA => by
    refine ⟨hA, (M.edge_meets A hA).mono fun x hx => ⟨hx.1, ?_⟩⟩
    rw [hU, ← ModelWithCorners.compl_boundary]
    exact fun h => hx.2 (.inl h)
  ext A
  refine ⟨fun hA => ⟨M.distinguished_subset hA, ?_⟩, fun ⟨hA, x, hxA, hx⟩ => ?_⟩
  · obtain ⟨s, -, -, rfl, hs⟩ := he A (hall A (M.distinguished_subset hA))
    exact ⟨φ q, mem_image_of_mem φ (hs.1 hA), hp⟩
  · obtain ⟨s, hsl, -, rfl, hs⟩ := he A (hall A hA)
    obtain ⟨d, hd, hxd⟩ := M.points_subset hx
    obtain rfl : d = φ '' K := hMc.subset hd
    obtain rfl := (M.existsUnique_point _ hd).unique ⟨hx, hxd⟩ ⟨hp, mem_image_of_mem φ hq⟩
    obtain ⟨z, hz, e⟩ := hxA
    have hzo := BordismPresentation.Markings.mem_open_of_apply_mem hφ (hsl hz).1
      (e ▸ mem_image_of_mem φ (hK hq))
    exact hs.2 (hφ.2.1 hzo (hK hq) e ▸ hz)

omit [FiniteDimensional ℝ E] in
/-- In a sphere with four holes and one cut the distinguished edges at both ends of an A-move are
those which lead to the cut. -/
theorem IsAMove.distinguished_eq (hS : IsOfType S 0 4 0) (h : IsAMove M M')
    (hM : M.curves.ncard = 1) : M'.curves.ncard = 1 ∧
      M.distinguished = {A ∈ M.edges | (A ∩ M.points).Nonempty} ∧
      M'.distinguished = {A ∈ M'.edges | (A ∩ M'.points).Nonempty} := by
  obtain ⟨φ, hA, h₁, h₂⟩ := h
  have hw : (7 / 2 : ℂ) ∈ openHoledDisc 4 {-2, 0, 2} := by
    refine mem_openHoledDisc_iff.2 ⟨by norm_num, ?_⟩
    simp
    norm_num
  have hM' : M'.curves.ncard = 1 := by
    have key : ∀ {N : Marking X} {D : Set (Set ℂ)} {K : Set ℂ},
        IsDrawnBelow N 4 {-2, 0, 2} {K} D φ → N.curves.ncard =
          {c ∈ N.curves | ¬ c ⊆ φ '' openHoledDisc 4 {-2, 0, 2}}.ncard + 1 := fun {N D K} h => by
      have hK := h.2.2.1
      rw [sUnion_singleton] at hK
      have hc : φ '' K ∉ {c ∈ N.curves | ¬ c ⊆ φ '' openHoledDisc 4 {-2, 0, 2}} := fun hc =>
        hc.2 (image_mono hK)
      rw [← ncard_insert_of_notMem hc (N.finite_curves.subset (sep_subset _ _)), ← h.curves_eq]
    rw [key h₂, ← hA.2.2.1, ← key h₁, hM]
  exact ⟨hM', h₁.distinguished_eq hS (by simp [sub_eq_add_neg, add_comm]) hw
    (by rw [mem_sphere, dist_eq_norm]; norm_num) hM, h₂.distinguished_eq hS (by simp) hw
    (by rw [mem_sphere, dist_eq_norm]; norm_num) hM'⟩

/-- **A second A-move leads back.**  In a sphere with four holes and one cut an A-move from the end
of another one leads to its beginning, up to isotopy. -/
theorem IsAMove.exists_equiv (hS : IsOfType S 0 4 0) (h : IsAMove M M')
    (hM : M.curves.ncard = 1) : ∃ K K' : Marking X, M' ≈ K ∧ M ≈ K' ∧ IsAMove K K' := by
  obtain ⟨K, K', hK, hK', hA⟩ := h.exists_isSame
  obtain ⟨hM', h₁, h₂⟩ := h.distinguished_eq hS hM
  have key : ∀ {N L : Marking X}, IsSame N L →
      N.distinguished = {A ∈ N.edges | (A ∩ N.points).Nonempty} →
      L.distinguished = {A ∈ L.edges | (A ∩ L.points).Nonempty} → N ≈ L := by
    rintro N L ⟨N', hN, hc, hp, he⟩ hN' hL
    obtain rfl : N' = L := by
      obtain ⟨k, -, -, kp, ke, kd⟩ := hN
      refine Marking.ext hc hp he ?_
      rw [hL, ← he, ← hp, kd, hN', ke, kp]
      ext A
      constructor
      · rintro ⟨A, ⟨hA, hAp⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hA, ?_⟩
        rw [← image_inter (k : S ≃ₜ S).injective]
        exact hAp.image _
      · rintro ⟨⟨A, hA, rfl⟩, hAp⟩
        rw [← image_inter (k : S ≃ₜ S).injective, image_nonempty] at hAp
        exact ⟨A, ⟨hA, hAp⟩, rfl⟩
    exact hN
  have hcard : K.curves.ncard = 1 := by
    obtain ⟨N, ⟨k, -, kc, -⟩, hc, -⟩ := hK
    rw [← hc, kc, ncard_image_of_injective _ (image_injective.2 (k : S ≃ₜ S).injective), hM']
  obtain ⟨-, h₃, h₄⟩ := hA.distinguished_eq hS hcard
  exact ⟨K, K', key hK h₂ h₃, key hK' h₁ h₄, hA⟩

end FurtherTheorems.MaximalMarkings
