/-
The two sides of the sphere along which webs are glued.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.GluingExists
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover

/-!
# The sides of a sphere round a vertex

Two balls round vertices of a web are removed and the spheres round them are glued.  This sphere
does not separate the manifold.  If one removes the balls from two manifolds instead, then the
sphere bounds its outside.

## Main results

* `FurtherProofs.WebHomology.isPreconnected_of_isGluing`: the sphere does not separate.
* `FurtherProofs.WebHomology.exists_isOpen_side`: the sphere is a boundary.
-/

open Set Metric Topology Function

namespace FurtherProofs.WebHomology

open TightWeb

private theorem exists_point_eq {z : Space} (hz : ‖z‖ = 1) : ∃ s : Turnover, s.point = z :=
  ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

variable {ρ : ℝ → ℝ}

/-- The points of the spheres with the radii `ρ t`. -/
private theorem exists_smul_point_eq (hρ : Continuous ρ) {a b : ℝ} (hab : a ≤ b) (ha : 0 < ρ a)
    {z : Space} (hz : ‖z‖ ∈ Icc (ρ a) (ρ b)) :
    ∃ t ∈ Icc a b, ∃ s : Turnover, ρ t • s.point = z := by
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hab hρ.continuousOn hz
  have h0 : ‖z‖ ≠ 0 := (ha.trans_le hz.1).ne'
  obtain ⟨s, hs⟩ := exists_point_eq (z := ‖z‖⁻¹ • z) (by simp [norm_smul, h0])
  exact ⟨t, ht, s, by rw [htz, hs, smul_inv_smul₀ h0]⟩

variable (hρ : StrictMono ρ)
include hρ

/-- **The sphere does not separate** the glued web. -/
theorem isPreconnected_of_isGluing {N N' : Type*} [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace Space N] [TopologicalSpace N'] [ChartedSpace Space N']
    {K V : Set N} {K' V' : Set N'} {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}
    (hq : IsGluing K V K' V' b A q) (hρc : Continuous ρ) (hρ2 : ∀ t, ρ t ∈ Ioo (1 / 2 : ℝ) 2) :
    IsPreconnected {x : N' | ∀ t (s : Turnover), q (b false (ρ t • s.point)) = x → 1 < |t|} := by
  have h0 (t) : 0 < ρ t := one_half_pos.trans (hρ2 t).1
  -- larger balls round the two vertices
  let R (s : Bool) : ℝ := cond s (ρ (-1))⁻¹ (ρ 1)
  have hR (s) : 1 / 2 < R s := by
    cases s
    · exact (hρ2 1).1
    · exact (one_div (2 : ℝ)).trans_lt ((inv_lt_inv₀ two_pos (h0 _)).2 (hρ2 _).2)
  have hR0 (s) : 0 < R s := one_half_pos.trans (hR s)
  let Z : Set N := (⋃ s, b s '' closedBall 0 (R s))ᶜ
  have hZ : IsPreconnected Z := by
    have h1 (s) : 2 * R s ≠ 0 := (mul_pos two_pos (hR0 s)).ne'
    have h2 := (isConnected_outside (b := fun s z => b s ((2 * R s) • z))
      (fun s => (hq.isConeChart s).isOpenEmbedding.comp
        (Homeomorph.smulOfNeZero _ (h1 s)).isOpenEmbedding)
      (hq.disjoint.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))).isPreconnected
    convert h2 using 1
    refine congrArg compl (iUnion_congr fun s => ?_)
    rw [← image_image (b s) fun z => (2 * R s) • z, image_smul, _root_.smul_closedBall _ _
      one_half_pos.le, smul_zero, Real.norm_of_nonneg (mul_pos two_pos (hR0 s)).le]
    congr 2
    ring
  have hZo : Z ⊆ outside b := compl_subset_compl.2
    (iUnion_mono fun s => image_mono (closedBall_subset_closedBall (hR s).le))
  have hmem (r : Bool → ℝ) {s : Bool} {z : Space} :
      b s z ∈ (⋃ s, b s '' closedBall 0 (r s))ᶜ ↔ r s < ‖z‖ := by
    rw [← not_le, ← mem_closedBall_zero_iff]
    refine not_congr (mem_iUnion.trans ⟨fun ⟨s', w, hw, h⟩ => ?_, fun h => ⟨s, z, h, rfl⟩⟩)
    obtain rfl := eq_of_chart_eq hq.disjoint h
    exact (hq.isConeChart s').isOpenEmbedding.injective h ▸ hw
  convert hZ.image q (hq.isLocalDiffeomorphOn.contMDiffOn.continuousOn.mono hZo) using 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ : x ∈ q '' outside b := hq.image_outside.symm ▸ trivial
    by_cases hyZ : y ∈ Z
    · exact mem_image_of_mem q hyZ
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hyZ)
    rw [mem_closedBall_zero_iff] at hz
    have hz0 := (hmem fun _ => 1 / 2).1 hy
    have h1 {w : Space} (h : q (b false w) = q (b s z)) (hw : ρ (-1) ≤ ‖w‖) : ρ 1 < ‖w‖ := by
      by_contra! h2
      obtain ⟨t, ht, s, rfl⟩ := exists_smul_point_eq hρc (by norm_num) (h0 _) ⟨hw, h2⟩
      exact (hx t s h).not_ge (abs_le.2 ht)
    cases s
    · have h2 : ‖z‖ < ρ (-1) := not_le.1 fun h => (h1 rfl h).not_ge hz
      have h3 : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := ⟨hz0, h2.trans (hρ2 _).2⟩
      refine ⟨b true (turn A z), (hmem R).2 ?_, (hq.eq_iff _ ((hmem fun _ => 1 / 2).2
        (norm_turn_mem h3).1) _ hy).2 (.inr ⟨z, h3, .inr ⟨rfl, rfl⟩⟩)⟩
      rw [norm_turn]
      exact (inv_lt_inv₀ (h0 _) (one_half_pos.trans hz0)).2 h2
    · have h3 : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 := ⟨hz0, hz.trans_lt
        (inv_lt_of_inv_lt₀ two_pos ((one_div (2 : ℝ)).symm.trans_lt (hρ2 _).1))⟩
      have h4 := norm_turn_mem (A := A.symm) h3
      have h5 : q (b false (turn A.symm z)) = q (b true z) := (hq.eq_iff _
        ((hmem fun _ => 1 / 2).2 h4.1) _ hy).2 (.inr ⟨_, h4, .inl ⟨rfl, congrArg (b true)
          (turn_turn_symm A (ne_zero_of_norm_mem h3)).symm⟩⟩)
      refine ⟨_, (hmem R).2 (h1 h5 ?_), h5⟩
      rw [norm_turn]
      exact (le_inv_comm₀ (one_half_pos.trans hz0) (h0 _)).1 hz
  · rintro ⟨y, hy, rfl⟩ t s h
    by_contra! ht
    rw [abs_le] at ht
    have h1 : ‖ρ t • s.point‖ = ρ t := by
      rw [norm_smul, s.norm_point, mul_one, Real.norm_of_nonneg (h0 t).le]
    obtain rfl | ⟨z, hz, ⟨h2, rfl⟩ | ⟨-, h2⟩⟩ := (hq.eq_iff _ ((hmem fun _ => 1 / 2).2
      ((hρ2 t).1.trans_eq h1.symm)) _ (hZo hy)).1 h
    · exact ((hmem R).1 hy).not_ge (h1.trans_le (hρ.monotone ht.2))
    · rw [← (hq.isConeChart false).isOpenEmbedding.injective h2] at hy
      have h3 := (hmem R).1 hy
      rw [norm_turn, h1] at h3
      exact ((inv_lt_inv₀ (h0 _) (h0 _)).1 h3).not_ge (hρ.monotone ht.1)
    · exact Bool.false_ne_true (eq_of_chart_eq hq.disjoint h2)

/-- **The sphere round a vertex** is the boundary of its outside. -/
theorem exists_isOpen_side {M N Y : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    [TopologicalSpace Y] {i : N → Y} {j : M → Y} (hi : IsOpenMap i) (hj : IsOpenMap j)
    (hij : Bijective (Sum.elim i j)) {c : Space → M} (hc : IsOpenEmbedding c) (hρ0 : ρ 0 = 1)
    (hρ2 : ∀ t, 0 < ρ t) {w : ℝ × Turnover → Y} (hw : ∀ t s, w (t, s) = j (c (ρ t • s.point))) :
    ∃ D : Set Y, IsOpen D ∧ IsOpen {x | x ∉ D ∧ ∀ s, w (0, s) ≠ x} ∧
      ∀ t s, w (t, s) ∈ D ↔ 0 < t := by
  have hji : Injective j := hij.1.comp Sum.inr_injective
  have hne (n : N) (m : M) : j m ≠ i n := fun h => Sum.inr_ne_inl (hij.1 h)
  have h1 (z : Space) : j (c z) ∈ j '' (c '' closedBall 0 1)ᶜ ↔ 1 < ‖z‖ := by
    rw [hji.mem_set_image, mem_compl_iff, hc.injective.mem_set_image, mem_closedBall_zero_iff,
      not_le]
  have h2 (t : ℝ) (s : Turnover) : ‖ρ t • s.point‖ = ρ t := by
    rw [norm_smul, s.norm_point, mul_one, Real.norm_of_nonneg (hρ2 t).le]
  refine ⟨j '' (c '' closedBall 0 1)ᶜ,
    hj _ ((isCompact_closedBall _ _).image hc.continuous).isClosed.isOpen_compl, ?_, fun t s => by
      rw [hw, h1, h2, ← hρ0, hρ.lt_iff_lt]⟩
  convert hi.isOpen_range.union (hj _ (hc.isOpenMap _ (isOpen_ball (x := 0) (ε := 1)))) using 1
  ext x
  constructor
  · rintro ⟨h3, h4⟩
    obtain ⟨n | m, rfl⟩ := hij.2 x
    · exact .inl (mem_range_self n)
    · obtain ⟨z, hz, rfl⟩ : m ∈ c '' closedBall 0 1 := by_contra fun h => h3 (mem_image_of_mem j h)
      refine .inr (mem_image_of_mem j (mem_image_of_mem c ?_))
      refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => ?_)
      obtain ⟨s, rfl⟩ := exists_point_eq h
      exact h4 s (by rw [hw, hρ0, one_smul]; rfl)
  · rintro (⟨n, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact ⟨fun ⟨m, _, h⟩ => hne n m h, fun s h => hne n _ ((hw 0 s).symm.trans h)⟩
    · rw [mem_ball_zero_iff] at hz
      refine ⟨(h1 z).not.2 hz.not_gt, fun s h => hz.ne ?_⟩
      rw [← hc.injective (hji ((hw 0 s).symm.trans h)), h2, hρ0]

end FurtherProofs.WebHomology
