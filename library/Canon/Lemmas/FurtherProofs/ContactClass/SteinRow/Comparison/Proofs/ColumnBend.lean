/-
The lower half of an open book with a column comes from the lower half by a bend.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnGraph

/-!
# The lower half with a column

Let columns over the page of angle `π / 2` of an open book go through this page over a disc, and let
a part of the page join the disc to the binding.  Then the lower half of the open book with the
columns comes from the lower half by one bend and an isotopy, both of which fix any closed set that
the columns miss and that the turn of the pages keeps off the joining part.

## Main results

* `FurtherProofs.ContactClass.IsColumnHeight.exists_isBendOff`: the bend.
-/

open Set Function Filter Metric OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {G : ℂ → M}

/-- The points that go to the unit disc when the plane is mapped to a larger disc. -/
theorem norm_univBall_le_one_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖univBall (0 : ℂ) r z‖ ≤ 1 ↔ (r ^ 2 - 1) * ‖z‖ ^ 2 ≤ 1 := by
  have h0 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : univBall (0 : ℂ) r z = r • (√(1 + ‖z‖ ^ 2))⁻¹ • z := by
    rw [univBall, dif_pos hr]
    exact add_zero _
  rw [h1, ← sq_le_one_iff₀ (norm_nonneg _), norm_smul, norm_smul, mul_pow, mul_pow, norm_inv,
    inv_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h0.le,
    ← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_one h0]
  constructor <;> intro h <;> linarith

/-- A neighbourhood of the unit disc of a plane, opened to a plane. -/
theorem IsPagePlane.exists_range_subset (hG : IsPagePlane L π G) {N : Set M} (hN : IsOpen N)
    (hGN : G '' closedBall 0 1 ⊆ N) :
    ∃ F, IsPagePlane L π F ∧ range F ⊆ N ∧ F '' {z | 2 * ‖z‖ ^ 2 ≤ 1} = G '' closedBall 0 1 := by
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hN.preimage hG.contMDiff.continuous) (image_subset_iff.1 hGN)
  rw [thickening_closedBall hδ zero_le_one] at hδN
  have hr0 : 0 < δ + 1 := add_pos hδ zero_lt_one
  have hr1 : 0 < (δ + 1) ^ 2 - 1 := by nlinarith
  have hs : 0 < √(2 / ((δ + 1) ^ 2 - 1)) := Real.sqrt_pos.2 (div_pos two_pos hr1)
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 _ hs.ne')
  have hball : ∀ z, univBall (0 : ℂ) (δ + 1) z ∈ ball (0 : ℂ) (δ + 1) := fun z =>
    (univBall_target 0 hr0).le ((univBall 0 (δ + 1)).map_source (by simp))
  have he : ∀ z, ‖univBall (0 : ℂ) (δ + 1) (e z)‖ ≤ 1 ↔ 2 * ‖z‖ ^ 2 ≤ 1 := fun z => by
    rw [norm_univBall_le_one_iff hr0, show e z = √(2 / ((δ + 1) ^ 2 - 1)) • z from rfl, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), ← mul_assoc,
      mul_div_cancel₀ _ hr1.ne']
  refine ⟨_, (isPagePlane_comp_univBall hr0 hG.contMDiff.contMDiffOn
    (fun z _ => hG.injective_mfderiv z) hG.injective.injOn fun z _ => hG.mem_page z).comp_equiv e,
    range_subset_iff.2 fun z => hδN (hball _), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mem_closedBall_zero_iff.2 ((he z).2 hz), rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : univBall 0 (δ + 1) (e (e.symm ((univBall (0 : ℂ) (δ + 1)).symm w))) = w := by
      rw [e.apply_symm_apply, (univBall 0 (δ + 1)).right_inv
        ((univBall_target (0 : ℂ) hr0).ge (closedBall_subset_ball (lt_add_of_pos_left _ hδ) hw))]
    exact ⟨_, (he _).1 ((congrArg norm h1).trans_le (mem_closedBall_zero_iff.1 hw)), congrArg G h1⟩

/-- **The lower half with a column comes from the lower half by a bend** and an isotopy that fix a
closed set which the column misses. -/
theorem IsColumnHeight.exists_isBendOff [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {c : M → ℝ} (hc : IsColumnHeight L π H c) (h : IsSmoothTurn π T H) (hG : IsPagePlane L π G)
    (hGc : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → (1 ≤ c x ↔ x ∈ G '' closedBall 0 1))
    {K : Set M} (hK : IsClosed K) (hcK : ∀ x ∈ K, c x = 0) {S : Set M} (hS : IsPreconnected S)
    (hSp : ∀ x ∈ S, x ∉ (⋃ i, range (L i)) ∧ π x = Complex.I ∧
      ∀ s, |s| ≤ Real.pi / 2 → H s x ∉ K) (hGS : (G '' closedBall 0 1 ∩ S).Nonempty) {i : Fin n}
    {t₀ : ℝ} (hiS : T i (t₀, 0) ∈ closure S) (hiK : T i (t₀, 0) ∉ K) :
    ∃ V, HandleCalculus.IsBendOff K {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0} V ∧
      IsMovedFixing K V {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < c x} := by
  have hN : IsOpen {x | ∀ s, |s| ≤ Real.pi / 2 → H s x ∉ K} :=
    isOpen_iff_mem_nhds.2 fun x hx => h.eventually_turn_notMem hK hx
  obtain ⟨a, ha, hca⟩ := hc.turn
  obtain ⟨F, hF, hFN, hFG⟩ := hG.exists_range_subset hN <| by
    rintro _ ⟨z, hz, rfl⟩ s hs hsK
    obtain ⟨h1, h2⟩ := hG.mem_page z
    have h3 := (hGc _ h1 h2).2 (mem_image_of_mem G hz)
    rw [← hca _ h1 h2 s (hs.trans ha.le), hcK _ hsK] at h3
    exact h3.not_gt one_pos
  have hFK : ∀ z s, |s| ≤ Real.pi / 2 → H s (F z) ∉ K := fun z => hFN (mem_range_self z)
  obtain ⟨k, hk, hkK, hkF, hkV⟩ := hF.exists_isColumnHeight h hK hFK
  obtain ⟨_, hx, hxS⟩ := hGS
  obtain ⟨z, -, rfl⟩ := hFG.superset hx
  obtain ⟨V, hV, hVk⟩ := h.exists_isBendOff_columnSide hK hF hFK hS hSp hxS hiS hiK
  exact ⟨V, hV, (hkV ▸ hVk).trans (hk.isMovedFixing hc h (fun x hx hπ => by
    rw [hkF x hx hπ, hGc x hx hπ, hFG]) fun x hx => (hkK x hx).trans (hcK x hx).symm)⟩

end FurtherProofs.ContactClass

end
