/-
Convex discs with three convex holes are discs with three round holes.
-/
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Manifold3.Handlebody

/-!
# Discs with three convex holes

A closed convex region without three convex open holes about three equally spaced points of the
real axis, each in a convex room of its own, is carried onto the disc with three holes by a
homeomorphism of the plane: each hole is rounded inside its room and then the rim is rounded
outside a convex set containing the rooms.

## Main results

* `HandleCalculus.DiagramModels.exists_homeomorph_threeHoles`.
* `HandleCalculus.DiagramModels.frontier_eq_of_escape`: the frontier of a closed set, from an
  open part and an escape from each other point.
-/

open Set Metric Filter Topology

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The centres of the three holes, at distance `c` from each other. -/
def holeCentre (c : ℝ) (i : Fin 3) : ℂ := ((c * ((i : ℕ) - 1) : ℝ) : ℂ)

/-- A convex hole is exchanged for a round one inside a convex room. -/
theorem exists_homeomorph_hole {p : ℂ} {r : ℝ} {K C : Set ℂ} (hr : 0 < r) (hK : IsOpen K)
    (hKc : Convex ℝ K) (hp : p ∈ K) (hKC : closure K ⊆ C) (hC : IsOpen C) (hCc : Convex ℝ C)
    (hCb : Bornology.IsBounded C) (hrC : closedBall p r ⊆ C) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ w, w ∉ C → Φ w = w) ∧ (∀ w, Φ w ∈ C ↔ w ∈ C) ∧
      ∀ w, Φ w ∈ ball p r ↔ w ∈ K := by
  set σ : ℂ ≃ₜ ℂ := Homeomorph.addRight p with hσ
  have hin : ∀ X : Set ℂ, IsOpen X → Convex ℝ X → p ∈ X → closure X ⊆ C →
      NestedConvex (σ ⁻¹' X) (σ ⁻¹' C) := fun X hX hXc hpX hXC =>
    { convex_inner := hXc.translate_preimage_left p
      nhds_inner := (hX.preimage σ.continuous).mem_nhds (by simpa [hσ] using hpX)
      convex_outer := hCc.translate_preimage_left p
      isBounded_outer := by
        obtain ⟨R, hR⟩ := hCb.subset_closedBall p
        exact (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw => by
          simpa [hσ, dist_eq_norm] using hR hw
      closure_subset := by
        rw [← σ.preimage_closure, (hC.preimage σ.continuous).interior_eq]
        exact preimage_mono hXC }
  obtain ⟨Φ₀, h1, h2, -, -⟩ := NestedConvex.exists_homeomorph_inner (hin K hK hKc hp hKC)
    (hin (ball p r) isOpen_ball (convex_ball p r) (mem_ball_self hr)
      (closure_ball_subset_closedBall.trans hrC))
  rw [(hC.preimage σ.continuous).interior_eq] at h1
  rw [(hK.preimage σ.continuous).interior_eq, (isOpen_ball.preimage σ.continuous).interior_eq] at h2
  set Φ := σ.symm.trans (Φ₀.trans σ) with hΦ
  have hfix : ∀ w, w ∉ C → Φ w = w := fun w hw => by
    have : Φ₀ (σ.symm w) = σ.symm w := h1 _ (by simpa using hw)
    simp [hΦ, this]
  refine ⟨Φ, hfix, fun w => ⟨fun h => ?_, fun h => ?_⟩, fun w => ?_⟩
  · by_contra hw
    exact hw (hfix w hw ▸ h)
  · by_contra hw
    exact hw (by rw [Φ.injective (hfix _ hw)]; exact h)
  · simpa [hΦ] using h2 (σ.symm w)

/-- A closed convex region without three convex holes in separate rooms is carried onto the disc
with three holes by a homeomorphism of the plane. -/
theorem exists_homeomorph_threeHoles {c : ℝ} (hc : 0 < c) {O A : Set ℂ} (hO : IsClosed O)
    (hAO : NestedConvex A O) (hA : IsClosed A) (hAball : A ⊆ ball (-(c : ℂ)) (4 * c))
    {K C : Fin 3 → Set ℂ} (hK : ∀ i, IsOpen (K i) ∧ Convex ℝ (K i) ∧ holeCentre c i ∈ K i ∧
      closure (K i) ⊆ C i)
    (hC : ∀ i, IsOpen (C i) ∧ Convex ℝ (C i) ∧ C i ⊆ A ∧
      closedBall (holeCentre c i) (c / 4) ⊆ C i)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ w, Φ w ∈ Manifold3.discWithHoles 3 ↔ w ∈ O ∧ ∀ i, w ∉ K i := by
  have hbA : Bornology.IsBounded A := isBounded_ball.subset hAball
  choose Φ hfix hmem hball using fun i => exists_homeomorph_hole (div_pos hc four_pos) (hK i).1
    (hK i).2.1 (hK i).2.2.1 (hK i).2.2.2 (hC i).1 (hC i).2.1 (hbA.subset (hC i).2.2.1) (hC i).2.2.2
  have hnot : ∀ {i j}, i ≠ j → ∀ {w}, w ∈ C i → w ∉ C j := fun hij _ hw =>
    disjoint_left.1 (hd _ _ hij) hw
  set Ψ := (Φ 0).trans ((Φ 1).trans (Φ 2)) with hΨ
  have hΨin : ∀ i w, w ∈ C i → Ψ w = Φ i w := fun i w hw => by
    have h' := (hmem i w).2 hw
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · simp [hΨ, hfix 1 _ (hnot (by decide) h'), hfix 2 _ (hnot (by decide) h')]
    · simp [hΨ, hfix 0 _ (hnot (by decide) hw), hfix 2 _ (hnot (by decide) h')]
    · simp [hΨ, hfix 0 _ (hnot (by decide) hw), hfix 1 _ (hnot (by decide) hw)]
  have hΨout : ∀ w, (∀ i, w ∉ C i) → Ψ w = w := fun w hw => by
    simp [hΨ, hfix 0 _ (hw 0), hfix 1 _ (hw 1), hfix 2 _ (hw 2)]
  have hΨball : ∀ i w, Ψ w ∈ ball (holeCentre c i) (c / 4) ↔ w ∈ K i := fun i w => by
    by_cases h : ∃ j, w ∈ C j
    · obtain ⟨j, hj⟩ := h
      rw [hΨin j w hj]
      by_cases hij : i = j
      · subst hij
        exact hball i w
      · exact iff_of_false
          (fun h => hnot hij ((hC i).2.2.2 (ball_subset_closedBall h)) ((hmem j w).2 hj))
          fun h => hnot hij ((hK i).2.2.2 (subset_closure h)) hj
    · push Not at h
      rw [hΨout w h]
      exact iff_of_false (fun h' => h i ((hC i).2.2.2 (ball_subset_closedBall h')))
        fun h' => h i ((hK i).2.2.2 (subset_closure h'))
  have hΨO : ∀ w, Ψ w ∈ O ↔ w ∈ O := fun w => by
    by_cases h : ∃ j, w ∈ C j
    · obtain ⟨j, hj⟩ := h
      rw [hΨin j w hj]
      have hCO : C j ⊆ O := (hC j).2.2.1.trans hAO.subset
      exact iff_of_true (hCO ((hmem j w).2 hj)) (hCO hj)
    · push Not at h
      rw [hΨout w h]
  have hB : NestedConvex A (closedBall (-(c : ℂ)) (4 * c)) :=
    { convex_inner := hAO.convex_inner
      nhds_inner := hAO.nhds_inner
      convex_outer := convex_closedBall _ _
      isBounded_outer := isBounded_closedBall
      closure_subset := by
        rw [hA.closure_eq, interior_closedBall _ (by positivity : (4 * c) ≠ 0)]
        exact hAball }
  obtain ⟨Ω, hΩfix, hΩO, -, hΩA⟩ := NestedConvex.exists_homeomorph_outer hAO hB
  rw [hA.closure_eq] at hΩfix hΩA
  rw [hO.closure_eq, isClosed_closedBall.closure_eq] at hΩO
  have hΩball : ∀ i w, Ω w ∈ ball (holeCentre c i) (c / 4) ↔ w ∈ ball (holeCentre c i) (c / 4) :=
    fun i w => by
    have hsub : ball (holeCentre c i) (c / 4) ⊆ A :=
      ball_subset_closedBall.trans ((hC i).2.2.2.trans (hC i).2.2.1)
    by_cases hw : w ∈ A
    · rw [hΩfix w hw]
    · exact iff_of_false (fun h => hw ((hΩA w).1 (hsub h))) fun h => hw (hsub h)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨Ψ.trans (Ω.trans ((Homeomorph.mulLeft₀ ((c : ℂ)⁻¹) (inv_ne_zero hc')).trans
    (Homeomorph.addLeft 1))), fun w => ?_⟩
  simp only [Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addLeft]
  rw [← hΨO, ← hΩO]
  rw [forall_congr' fun i => not_congr ((hΨball i w).symm.trans (hΩball i _).symm)]
  generalize Ω (Ψ w) = v
  have e : ∀ (z : ℂ) (ρ : ℝ), ρ ≤ ‖1 + (c : ℂ)⁻¹ * v - z‖ ↔ c * ρ ≤ ‖v - c * (z - 1)‖ :=
    fun z ρ => by
    have : 1 + (c : ℂ)⁻¹ * v - z = (c : ℂ)⁻¹ * (v - c * (z - 1)) := by field_simp; ring
    rw [this, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_eq_div,
      le_div_iff₀' hc]
  have e' : ‖1 + (c : ℂ)⁻¹ * v‖ ≤ 4 ↔ ‖v + c‖ ≤ 4 * c := by
    have : 1 + (c : ℂ)⁻¹ * v = (c : ℂ)⁻¹ * (v + c) := by field_simp; ring
    rw [this, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_eq_div,
      div_le_iff₀ hc]
  show (_ ∧ ∀ k : ℕ, k < 3 → 1 / 4 ≤ _) ↔ _
  rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  refine and_congr (by norm_num [e']) ⟨fun h i => ?_, fun h k hk => (e _ _).2 ?_⟩
  · rw [mem_ball, dist_eq_norm, not_lt]
    have h' := (e _ _).1 (h i i.isLt)
    simp only [holeCentre]
    push_cast
    linarith
  · have h' := h ⟨k, hk⟩
    rw [mem_ball, dist_eq_norm, not_lt] at h'
    simp only [holeCentre] at h'
    push_cast at h'
    linarith

/-- The frontier of a closed set with an open part: if every other point of it can be left by a
path, it is the complement of that part. -/
theorem frontier_eq_of_escape {X : Type*} [TopologicalSpace X] {S U : Set X} (hS : IsClosed S)
    (hU : IsOpen U) (hUS : U ⊆ S)
    (h : ∀ x ∈ S \ U, ∃ γ : ℝ → X, ContinuousAt γ 0 ∧ γ 0 = x ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S) :
    frontier S = S \ U := by
  rw [hS.frontier_eq]
  refine Subset.antisymm (sdiff_subset_sdiff_right (interior_maximal hUS hU)) fun x hx => ?_
  refine ⟨hx.1, fun hi => ?_⟩
  obtain ⟨γ, hγ, h0, hout⟩ := h x hx
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S :=
    hγ.preimage_mem_nhds (h0.symm ▸ mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hm : min (δ / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine hout _ hm (hball ?_)
  rw [dist_eq_norm, sub_zero, Real.norm_of_nonneg hm.1.le]
  exact (min_le_left _ _).trans_lt (by linarith)

end HandleCalculus.DiagramModels

end
