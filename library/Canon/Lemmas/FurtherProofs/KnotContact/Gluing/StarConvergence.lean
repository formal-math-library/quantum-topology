/-
Curves near the glued maps of a building converge to the building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitNear
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMotion

/-!
# Convergence to buildings

The maps near a building of framed discs depend on the length of the necks.  Holomorphic curves that
come nearer and nearer to these maps, while the necks get longer, converge to the building.

## Main results

* `KnotContact.Gluing.StarMap.tendstoDisc_top`, `KnotContact.Gluing.StarMap.tendstoDisc_lower`: the
  upper disc and the lower ones are the limits.
* `KnotContact.Gluing.StarMap.tendstoStar`: the building is the limit.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting TendstoStar TendstoDisc relDist relDist_scaleFibre)

namespace MarkedDisc

variable {k n : ℕ} {D : MarkedDisc k n}

/-- Small motions of a disc are near the identity. -/
theorem IsSpread.exists_closedPiece_map (h : D.IsSpread) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ θ : Fin k × Fin 2 ⊕ Unit → ℝ, ‖θ‖ ≤ ε → (∀ z z', ‖D.closedPiece.motion.map θ z -
      D.closedPiece.motion.map θ z' - (z - z')‖ ≤ η * ‖z - z'‖) ∧
        ‖D.closedPiece.motion.map θ 0‖ ≤ η := by
  obtain ⟨l, hl, hl'⟩ := exists_norm_discMotion_le (x := D.point) h.radius_pos
    (inv_pos.2 h.radius_pos)
  have h0 := h.radius_pos
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 ≤ c ∧ c = 2 * D.radius * Fintype.card (Fin k × Fin 2) :=
    ⟨_, by positivity, rfl⟩
  refine ⟨η / (l + c + 1), by positivity, fun θ hθ => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hθ
  refine ⟨fun z z' => (hl' θ z z').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)), ?_⟩
  · nlinarith [norm_nonneg θ, mul_nonneg (norm_nonneg θ) hc]
  · have h1 := norm_endMotion_map_sub_le (x := D.point) h.radius_pos (fun j => θ (.inl j)) 0
    have h2 : ∑ j, |θ (.inl j)| ≤ Fintype.card (Fin k × Fin 2) * ‖θ‖ := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => norm_le_pi_norm θ (.inl j)
    refine (congrArg norm (discMotion_map_eq θ 0)).trans_le ?_
    rw [mul_zero, add_zero]
    rw [sub_zero] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * D.radius)
    rw [← mul_assoc, ← hc'] at h3
    nlinarith [norm_nonneg θ, mul_nonneg (norm_nonneg θ) hl]

/-- The same for motions that are the identity far out. -/
theorem IsSpread.exists_openPiece_map (h : D.IsSpread) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ θ : Fin k × Fin 2 → ℝ, ‖θ‖ ≤ ε → (∀ z z', ‖D.openPiece.motion.map θ z -
      D.openPiece.motion.map θ z' - (z - z')‖ ≤ η * ‖z - z'‖) ∧
        ‖D.openPiece.motion.map θ 0‖ ≤ η := by
  obtain ⟨ε, hε, hε'⟩ := h.exists_closedPiece_map hη
  refine ⟨ε, hε, fun θ hθ => ?_⟩
  have h1 (z : ℂ) : D.closedPiece.motion.map (Sum.elim θ 0) z = D.openPiece.motion.map θ z := by
    refine (discMotion_map_eq _ z).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Complex.ofReal_zero, add_zero]
    rfl
  simpa only [h1] using hε' (Sum.elim θ 0) ((pi_norm_le_iff_of_nonneg hε.le).2
    (Sum.rec (fun j => (norm_le_pi_norm θ j).trans hθ) fun _ => by simpa using hε.le))

end MarkedDisc

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} [Fintype ι] [DecidableEq ι]
  {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

namespace StarMap

section Near

variable (G : StarMap 𝒯 L N V δ δ₀ D E p e T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
  {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {v : ℕ → ℂ → Vec} {q : ℕ → StarParameter k k' → ℝ}
  {g : ℕ → ℂ → Phase}
  (hg : ∀ ε > 0, ∀ᶠ m in atTop, (starPiece D E p δ (G.scale (s m)) (T (s m))
    (G.map (s m))).IsNearCurve L N ε (v m) (q m) (g m))
include hV hN hs hg

/-- Curves that come nearer and nearer to the glued maps, and their motions. -/
theorem eventually_near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
    (∀ i, IsSmallScale G.size G.radius G.margin (G.scale (s m) i)) ∧
    (∀ z, ‖(starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).motion.part z (q m)‖ ≤ ε) ∧
    (∀ z, ‖D.closedPiece.motion.part z fun j => q m (.inl j)‖ ≤ ε) ∧
    (∀ i z, ‖(E i).openPiece.motion.part z fun j => G.scale (s m) i ^ δ * q m (.inr ⟨i, j⟩)‖ ≤ ε) ∧
    (∀ z ∈ upperHalf \ (starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).marks,
      (G.map (s m) z).2 ≠ 0 ∧
      relDist (g m ((starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).motion.map (q m) z))
        (G.map (s m) z) ≤ ε) ∧
    IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) (G.scale (s m))
      (fun _ => Real.exp (-s m)) G.radius G.size G.margin ε δ (T (s m)) (G.map (s m)) := by
  obtain ⟨ρ, hρ, K, hK, h1⟩ := G.exists_relDist_le hV hN
  obtain ⟨m₀, C, M, h2⟩ := G.exists_isFramed
  have h3 : ∀ᶠ s in atTop, ∀ i, IsSmallScale G.size G.radius G.margin (G.scale s i) :=
    eventually_all.2 fun i => by
      obtain ⟨l, hl, h⟩ := exists_isSmallScale G.size G.margin G.radius_pos.1
      exact ((G.tendsto_scale i).eventually_lt_const hl).mono fun s hs => h _ (G.scale_pos s i) hs
  have hε' : 0 < min ρ (min ε (ε / (K + 1))) := by positivity
  filter_upwards [hs.eventually h1, hs.eventually h2, hs.eventually h3, hg _ hε',
    hs.eventually (G.isGluedMap ε hε)] with m h1 h2 h3 h4 h5
  have h0 z := (h4.norm_part_le z).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := G.isNest.norm_part_le G.radius_pos.1 (fun i => ⟨(h3 i).pos,
    (h3 i).two_mul_le (zero_lt_one.trans G.one_lt_margin).le G.radius_pos.1.le⟩) hε.le h0
  refine ⟨h3, h0, h6.1, h6.2, fun z hz => ⟨h2.isBoundedMap.fibre_ne_zero z hz, ?_⟩, h5⟩
  refine (h1 _ _ _ _ (min_le_left _ _) h4 z hz).trans ?_
  have h7 := (min_le_right ρ _).trans (min_le_right ε (ε / (K + 1)))
  rw [le_div_iff₀ (by positivity)] at h7
  linarith

variable {c : ν} {e' : ∀ i, Fin (k' i) → ν} (h : IsStar 𝒯 L R V N δ D E p c e e' T)
include h

/-- **The upper disc is the limit** outside the half circles on the necks. -/
theorem tendstoDisc_top : TendstoDisc (fun m => {z | z ∈ upperHalf ∧ ∀ i, z ≠ starPlace D (q m) i ∧
    Function.extend p (fun i => √(G.scale (s m) i)) 0 i ≤ ‖z - starPlace D (q m) i‖})
      (fun m => starPlace D (q m)) g D.point D.map := by
  obtain ⟨_, C, _, hF⟩ := h.isFramed
  have hD := h.isSpread.1
  have hφ (q : StarParameter k k' → ℝ) (i : Fin k) :
      D.closedPiece.motion.map (fun j => q (.inl j)) (D.point i) = starPlace D q i := by
    rw [MarkedDisc.closedPiece_map_eq (j := i) hD _ (by simpa using hD.radius_pos.le), starPlace]
    push_cast
    ring
  refine tendstoDisc_of_motion h.isSpread.2.injective (fun m z hz => hz.1) D.nonempty_marks
    (fun x => MarkedDisc.im_neg_or_eq_of_mem_marks) hF.isBoundedMap
    (φ := fun m => D.closedPiece.motion.map fun j => q m (.inl j)) (fun η hη => ?_) fun ε hε => ?_
  · obtain ⟨ε, hε, hε'⟩ := hD.exists_closedPiece_map hη
    filter_upwards [G.eventually_near hV hN hs hg hε] with m hm
    have h1 := hε' _ (norm_le_of_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos)
      hD.abs_lt hε.le hm.2.2.1)
    exact ⟨h1.1, h1.2, hφ _⟩
  · obtain ⟨ε₁, hε₁, h1⟩ := hD.exists_closedPiece_map one_half_pos
    have hε₂ : 0 < min (min ε₁ (1 / 4)) (ε / 3) := by positivity
    filter_upwards [G.eventually_near hV hN hs hg hε₂] with m ⟨h2, _, h3, h4, h5, h6⟩ y hy
    have hle : min (min ε₁ (1 / 4)) (ε / 3) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hle' : min (min ε₁ (1 / 4)) (ε / 3) ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨z, hz, rfl⟩ := (hD.isMotion_closedPiece.bijOn _ fun z => (h3 z).trans hle').surjOn hy.1
    have hlip := (h1 _ (norm_le_of_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos)
      hD.abs_lt hε₁.le fun z => (h3 z).trans hle)).1
    have hzD : z ∉ D.marks := fun hzD => by
      obtain h7 | ⟨i, rfl⟩ := MarkedDisc.im_neg_or_eq_of_mem_marks hzD
      · exact absurd hz (not_le.2 h7)
      · exact (hy.2 i).1 (hφ _ i)
    have hfar i : Real.exp (-G.margin) * √(G.scale (s m) i) < ‖z - D.point (p i)‖ := by
      have h7 := (hy.2 (p i)).2
      rw [h.injective.extend_apply, ← hφ] at h7
      have h8 := norm_le_insert' (D.closedPiece.motion.map (fun j => q m (.inl j)) z -
        D.closedPiece.motion.map (fun j => q m (.inl j)) (D.point (p i))) (z - D.point (p i))
      have h9 : Real.exp (-G.margin) < 1 / 2 :=
        (Real.exp_lt_exp.2 (neg_lt_neg G.one_lt_margin)).trans Real.exp_neg_one_lt_half
      have h10 := Real.sqrt_pos.2 (h2 i).pos
      nlinarith [hlip z (D.point (p i))]
    have hzG : z ∉ (starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).marks := fun h7 => by
      obtain h7 | ⟨i, h7⟩ := Piece.mem_marks_glue.1 h7
      · exact hzD h7.1
      · linarith [G.isNest.norm_sub_le (h2 i).pos h7, (h2 i).le_outer, hfar i,
          norm_nonneg (z - D.point (p i))]
    have h7 := h5 z ⟨hz, hzG⟩
    have h8 : (starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).motion.map (q m) z =
        D.closedPiece.motion.map (fun j => q m (.inl j)) z :=
      G.isNest.map_glue_of_le (fun i => (h2 i).pos) (fun i z => (h4 i z).trans hle') fun i => by
        linarith [(h2 i).le_outer, hfar i, norm_nonneg (z - D.point (p i))]
    rw [h8] at h7
    refine ⟨z, ⟨hz, hzD⟩, rfl, (Compactness.relDist_le_add h7.1 (hF.isBoundedMap.fibre_ne_zero z
      ⟨hz, hzD⟩) h7.2 ((relDist_le_jetDist ?_).trans (h6.outer z ⟨hz, hzD⟩ hfar))
        (hle'.trans (by norm_num))).trans ?_⟩
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · linarith [min_le_right (min ε₁ (1 / 4)) (ε / 3)]

/-- **The lower discs are the limits** inside the half circles, at their scales. -/
theorem tendstoDisc_lower (hq : ∀ m i, |q m (.inl (.inl (p i, 1)))| < 1) (i : ι) : TendstoDisc
    (fun m => {z | z ∈ upperHalf ∧ starUnit p (G.scale (s m)) (q m) (p i) * ‖z‖ ≤
      Function.extend p (fun i => √(G.scale (s m) i)) 0 (p i) ∧ ∀ j, source p k' j = p i →
        starPlace D (q m) (p i) + starUnit p (G.scale (s m)) (q m) (p i) * z ≠
          starPuncture D E p δ (G.scale (s m)) (q m) j})
    (fun m (j : {j // source p k' j = p i}) => (starPuncture D E p δ (G.scale (s m)) (q m) j -
      starPlace D (q m) (p i)) / starUnit p (G.scale (s m)) (q m) (p i))
    (fun m z => scaleFibre (Real.exp (s m)) (g m (starPlace D (q m) (p i) +
      starUnit p (G.scale (s m)) (q m) (p i) * z))) (fun j => starPoint p E j) (E i).map := by
  obtain ⟨_, C, _, hF⟩ := h.isFramed_lower i
  have hD := h.isSpread.1
  have hE := (h.isSpread_lower i).1
  have hsrc : ∀ j, source p k' j = p i → ∃ x, j = .inr ⟨i, x⟩ := by
    rintro (j | ⟨i', x⟩) hj
    · exact (j.2 ⟨i, hj.symm⟩).elim
    · obtain rfl := h.injective hj
      exact ⟨x, rfl⟩
  have hunit m : 0 < starUnit p (G.scale (s m)) (q m) (p i) := by
    rw [starUnit_apply h.injective]
    exact mul_pos (by linarith [(abs_lt.1 (hq m i)).1]) (G.scale_pos _ _)
  have hφ m (x : Fin (k' i)) : (E i).openPiece.motion.map
      (fun j => G.scale (s m) i ^ δ * q m (.inr ⟨i, j⟩)) ((E i).point x) =
        ((starPuncture D E p δ (G.scale (s m)) (q m) (.inr ⟨i, x⟩) - starPlace D (q m) (p i)) /
          starUnit p (G.scale (s m)) (q m) (p i) : ℝ) := by
    rw [MarkedDisc.openPiece_map_eq (j := x) hE _ (by simpa using hE.radius_pos.le), starPuncture,
      Sum.elim_inr, add_sub_cancel_left, mul_div_cancel_left₀ _ (hunit m).ne']
    push_cast
    ring
  refine tendstoDisc_of_motion ?_ (fun m z hz => hz.1) (E i).nonempty_marks
    (fun x hx => ?_) hF.isBoundedMap (φ := fun m => (E i).openPiece.motion.map
      fun j => G.scale (s m) i ^ δ * q m (.inr ⟨i, j⟩)) (fun η hη => ?_) fun ε hε => ?_
  · rintro ⟨j, hj⟩ ⟨j', hj'⟩ hjj
    obtain ⟨x, rfl⟩ := hsrc j hj
    obtain ⟨x', rfl⟩ := hsrc j' hj'
    obtain rfl : x = x' := (h.isSpread_lower i).2.injective hjj
    rfl
  · exact (MarkedDisc.im_neg_or_eq_of_mem_marks hx).imp_right
      fun ⟨x, hx⟩ => ⟨⟨.inr ⟨i, x⟩, rfl⟩, hx⟩
  · obtain ⟨ε, hε, hε'⟩ := hE.exists_openPiece_map hη
    filter_upwards [G.eventually_near hV hN hs hg hε] with m hm
    have h1 := hε' _ (norm_le_of_endMotion hE.radius_pos hE.apart hε.le (hm.2.2.2.1 i))
    refine ⟨h1.1, h1.2, fun ⟨j, hj⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := hsrc j hj
    exact hφ m x
  · obtain ⟨ε₁, hε₁, h1⟩ := hE.exists_openPiece_map (by norm_num : (0 : ℝ) < 1 / 8)
    have hε₂ : 0 < min (min ε₁ (1 / 8)) (ε / 3) := by positivity
    filter_upwards [G.eventually_near hV hN hs hg hε₂] with m ⟨h2, h3, h4, h5, h6, h7⟩ y hy
    have hle : min (min ε₁ (1 / 8)) (ε / 3) ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hle' : min (min ε₁ (1 / 8)) (ε / 3) ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have hle₄ : min (min ε₁ (1 / 8)) (ε / 3) ≤ 1 / 4 := hle'.trans (by norm_num)
    have hΛ := zero_lt_one.trans G.one_lt_margin
    obtain ⟨z, hz, rfl⟩ := (hE.isMotion_openPiece.bijOn _ fun z => (h5 i z).trans hle₄).surjOn hy.1
    have hzE : z ∉ (E i).marks := fun hzE => by
      obtain h7 | ⟨x, rfl⟩ := MarkedDisc.im_neg_or_eq_of_mem_marks hzE
      · exact absurd hz (not_le.2 h7)
      · refine hy.2.2 (.inr ⟨i, x⟩) rfl ?_
        rw [hφ, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hunit m).ne', ← Complex.ofReal_add,
          add_sub_cancel]
    have hnear : √(G.scale (s m) i) * ‖z‖ < Real.exp G.margin := by
      obtain ⟨h8, h9⟩ := h1 _ (norm_le_of_endMotion hE.radius_pos hE.apart hε₁.le fun z =>
        (h5 i z).trans hle)
      have h10 := (norm_le_pi_norm _ (.inl (p i, 1))).trans (norm_le_of_discMotion hD.radius_pos
        hD.apart (inv_pos.2 hD.radius_pos) hD.abs_lt (by norm_num) fun z => (h4 z).trans hle')
      have h11 := hy.2.1
      rw [h.injective.extend_apply, starUnit_apply h.injective] at h11
      have h12 := Real.sqrt_pos.2 (h2 i).pos
      have h13 := Real.mul_self_sqrt (h2 i).pos.le
      set φ := (E i).openPiece.motion.map fun j => G.scale (s m) i ^ δ * q m (.inr ⟨i, j⟩)
      have h14 : √(G.scale (s m) i) * ‖φ z‖ ≤ 8 / 7 := by
        refine le_of_mul_le_mul_left ?_ h12
        rw [← mul_assoc, h13]
        nlinarith [(abs_le.1 h10).1, mul_nonneg (h2 i).pos.le (norm_nonneg (φ z))]
      have h15 := h8 z 0
      have h16 := norm_sub_le (φ z - φ 0) (φ z - φ 0 - (z - 0))
      have h17 := norm_sub_le (φ z) (φ 0)
      rw [sub_sub_cancel, sub_zero] at h16
      rw [sub_zero] at h15
      refine lt_trans ?_ (Real.exp_one_gt_two.trans (Real.exp_lt_exp.2 G.one_lt_margin))
      nlinarith [Real.sqrt_le_one.2 (h2 i).le_one]
    have hmul := (h2 i).norm_mul_le hnear
    have hr := G.radius_pos.1
    have h8 := starPiece_map_of_mul_le G.isNest h.injective hr (by linarith [G.radius_pos.2])
      hD (fun i => (h.isSpread_lower i).1) (fun i => ⟨(h2 i).pos, (h2 i).two_mul_le hΛ.le hr.le⟩)
      (fun z => (h3 z).trans hle₄) hz (by linarith)
    have hzG : (D.point (p i) + G.scale (s m) i * z : ℂ) ∈ upperHalf \
        (starPiece D E p δ (G.scale (s m)) (T (s m)) (G.map (s m))).marks := by
      refine ⟨?_, fun h9 => ?_⟩
      · have h9 := mul_nonneg (h2 i).pos.le hz
        simpa [upperHalf] using h9
      · by_cases h10 : (D.point (p i) + G.scale (s m) i * z : ℂ) ∈
          (E i).openPiece.marks.image fun a : ℂ => G.scale (s m) i * a + D.point (p i)
        · obtain ⟨a, ha, h11⟩ := Finset.mem_image.1 h10
          rw [add_comm, add_right_inj] at h11
          obtain rfl := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h2 i).pos.ne') h11
          exact hzE ha
        · have h11 := G.isNest.le_norm_sub hr.le (fun i => ⟨(h2 i).pos,
            (h2 i).two_mul_le hΛ.le hr.le⟩) h9 h10
          rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (h2 i).pos.le] at h11
          linarith
    have h9 := h6 _ hzG
    rw [h8] at h9
    have h10 := (relDist_le_jetDist (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
      (h7.inner i z ⟨hz, hzE⟩ hnear)
    rw [Real.exp_neg, inv_inv] at h10
    refine ⟨z, ⟨hz, hzE⟩, rfl, (Compactness.relDist_le_add (smul_ne_zero (Real.exp_pos _).ne' h9.1)
      (hF.isBoundedMap.fibre_ne_zero z ⟨hz, hzE⟩)
        ((relDist_scaleFibre (Real.exp_pos _) _ _).trans_le h9.2) h10
          (hle'.trans (by norm_num))).trans ?_⟩
    linarith [min_le_right (min ε₁ (1 / 8)) (ε / 3)]

end Near

/-- **Curves near the glued maps converge to the building**, if they come nearer and nearer. -/
theorem tendstoStar (G : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {v : ℕ → ℂ → Vec} {q : ℕ → StarParameter k k' → ℝ}
    {g : ℕ → ℂ → Phase} (hq : ∀ m i, |q m (.inl (.inl (p i, 1)))| < 1)
    (hg : ∀ ε > 0, ∀ᶠ m in atTop, (starPiece D E p δ (G.scale (s m)) (T (s m))
      (G.map (s m))).IsNearCurve L N ε (v m) (q m) (g m)) :
    TendstoStar (source p k') (range p)
      (fun m => starPuncture D E p δ (G.scale (s m)) (q m)) g D.point D.map (starPoint p E)
      (lowerMap p E) (fun m => starPlace D (q m)) (fun m => starUnit p (G.scale (s m)) (q m))
      (fun m _ => Real.exp (s m)) fun m => Function.extend p (fun i => √(G.scale (s m) i)) 0 := by
  have hunit m i : 0 < starUnit p (G.scale (s m)) (q m) (p i) ∧
      starUnit p (G.scale (s m)) (q m) (p i) ≤ 2 * G.scale (s m) i := by
    rw [starUnit_apply h.injective]
    have h1 := abs_lt.1 (hq m i)
    have h2 := G.scale_pos (s m) i
    exact ⟨mul_pos (by linarith) h2, mul_le_mul_of_nonneg_right (by linarith) h2.le⟩
  have hsqrt i : Tendsto (fun m => √(G.scale (s m) i)) atTop (𝓝 0) := by
    simpa using ((G.tendsto_scale i).comp hs).sqrt
  refine ⟨?_, ?_, fun i hi => ⟨.inl ⟨i, hi⟩, rfl, ?_⟩, ?_,
    G.tendstoDisc_top hV hN hs hg h, ?_⟩
  · rintro m _ ⟨i, rfl⟩
    rw [h.injective.extend_apply]
    exact ⟨(hunit m i).1, Real.exp_pos _, Real.sqrt_pos.2 (G.scale_pos _ i)⟩
  · rintro _ ⟨i, rfl⟩
    simp only [h.injective.extend_apply]
    refine ⟨hsqrt i, tendsto_atTop_mono (fun m => ?_) ((tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hsqrt i, .of_forall fun m => Real.sqrt_pos.2
        (G.scale_pos _ i)⟩)).const_mul_atTop one_half_pos)⟩
    rw [Function.comp_apply, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.2 (G.scale_pos _ i))
      (hunit m i).1, Real.mul_self_sqrt (G.scale_pos _ i).le]
    linarith [(hunit m i).2]
  · rintro (j | x) hj
    · exact congrArg Sum.inl (Subtype.ext hj)
    · exact (hi ⟨x.1, hj⟩).elim
  · rintro (j | x) hj m
    · exact ⟨rfl, Function.extend_apply' _ _ _ hj⟩
    · exact (hj ⟨x.1, rfl⟩).elim
  · rintro _ ⟨i, rfl⟩
    rw [lowerMap, h.injective.extend_apply]
    exact G.tendstoDisc_lower hV hN hs hg h hq i

end StarMap

end KnotContact.Gluing

end
