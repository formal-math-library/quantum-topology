/-
The side of the bent piece map on the boundary of the model.
-/
import Canon.Lemmas.HandleCalculus.Corner.LineStraighten
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.BentPieceMap

/-!
# The bent side

After a change of the model supported in the chart the side of the first piece, read through the
bent piece map, is the negative side of `G (y₀, y₁, -y₂)`; it is unchanged outside a ball.

## Main results

* `HandleCalculus.IsPieceMap.comp_diffeomorph`: a piece map changed by a symmetry of the model.
* `HandleCalculus.exists_diffeomorph_chartExtend`: a compact change carried along a chart.
* `HandleCalculus.IsPieceMap.exists_bentSide`: the piece map with the prescribed side.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A diffeomorphism of four-space resting off a compact set is carried along a chart. -/
theorem exists_diffeomorph_chartExtend {a : E4 → E4} (ha : IsOpenEmbedding a)
    (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a) (Γ : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) {C : Set E4}
    (hC : IsCompact C) (hΓ : ∀ y ∉ C, Γ y = y) :
    ∃ h : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, (∀ y, h (a y) = a (Γ y)) ∧ ∀ x ∉ a '' C, h x = x := by
  set h : E4 → E4 := extend a (a ∘ Γ) id
  have hin : ∀ y, h (a y) = a (Γ y) := fun y => ha.injective.extend_apply _ _ y
  have hout : ∀ x ∉ a '' C, h x = x := fun x hx => by
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      rw [hin, hΓ y fun hy => hx (mem_image_of_mem a hy)]
    · exact extend_apply' _ _ _ fun ⟨y, hy⟩ => hr ⟨y, hy⟩
  have hloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ h := fun x => by
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hal y)
        (IsLocalDiffeomorphAt.comp (𝓡 4) E4 (Γ.isLocalDiffeomorph y) (hal _))
        (Eventually.of_forall hin)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 4) E4 ∞).isLocalDiffeomorph x) ?_
      filter_upwards [((hC.image ha.continuous).isClosed.isOpen_compl).mem_nhds
        fun hx => hr (image_subset_range _ _ hx)] with z hz
      exact (hout z hz).symm
  have hbij : Bijective h := by
    refine ⟨fun x z e => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ range a <;> by_cases hz : z ∈ range a
      · obtain ⟨y, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hz
        rw [hin, hin] at e
        rw [Γ.injective (ha.injective e)]
      · obtain ⟨y, rfl⟩ := hx
        rw [hin, hout z fun hh => hz (image_subset_range _ _ hh)] at e
        exact absurd ⟨Γ y, e⟩ hz
      · obtain ⟨w, rfl⟩ := hz
        rw [hin, hout x fun hh => hx (image_subset_range _ _ hh)] at e
        exact absurd ⟨Γ w, e.symm⟩ hx
      · rwa [hout x fun hh => hx (image_subset_range _ _ hh),
          hout z fun hh => hz (image_subset_range _ _ hh)] at e
    · by_cases hx : x ∈ range a
      · obtain ⟨y, rfl⟩ := hx
        exact ⟨a (Γ.symm y), by rw [hin, Γ.apply_symm_apply]⟩
      · exact ⟨x, hout x fun hh => hx (image_subset_range _ _ hh)⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, hin, hout⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] {T : Fin 3 → Set M} {k : ℕ}
  {f : E4 → M}

/-- A piece map composed with a symmetry of the model is a piece map. -/
theorem IsPieceMap.comp_diffeomorph {c : Fin 3} (hf : IsPieceMap T c k f)
    (h : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) (hh : ∀ x, h x ∈ Trisection.model k ↔ x ∈ Trisection.model k) :
    IsPieceMap T c k (f ∘ h) where
  continuousOn := hf.continuousOn.comp h.continuous.continuousOn fun x hx => (hh x).2 hx
  injOn := hf.injOn.comp h.injective.injOn fun x hx => (hh x).2 hx
  image_eq := by
    rw [image_comp, show h '' Trisection.model k = Trisection.model k from ?_, hf.image_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hh z).2 hz
    · exact fun hx => ⟨h.symm x, (hh _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply x⟩
  isLocalDiffeomorphOn := fun ⟨x, hx, hxs⟩ => IsLocalDiffeomorphAt.comp (𝓡 4) M
    (h.isLocalDiffeomorph x) (hf.isLocalDiffeomorphOn ⟨h x, (hh x).2 hx, hxs⟩)
  corner q hq hfq := by
    obtain ⟨a, φ, ha, hal, ha0, haH, hφ, he⟩ := hf.corner (h q) ((hh q).2 hq) hfq
    refine ⟨h.symm ∘ a, φ, h.symm.toHomeomorph.isOpenEmbedding.comp ha, fun x =>
      IsLocalDiffeomorphAt.comp (𝓡 4) E4 (hal x) (h.symm.isLocalDiffeomorph _), by simp [ha0], ?_,
      hφ, fun x hx => by simpa using he x hx⟩
    rw [← haH]
    ext x
    rw [mem_preimage, mem_preimage, comp_apply, ← hh, h.apply_symm_apply]

variable [T2Space M]

/-- **The bent side.** -/
theorem IsPieceMap.exists_bentSide (hf : IsPieceMap T 1 k f) {a : E4 → E4}
    (ha : IsOpenEmbedding a) (hal : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a)
    (hapre : a ⁻¹' Trisection.model k = {x : E4 | 0 ≤ x 3}) {φ : E4 → M}
    (hφ : IsTrisectionChart T φ) (hfa : ∀ x : E4, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x))
    {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ} (hR : 0 < R)
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) :
    ∃ (f' : E4 → M) (E : ℝ), R < E ∧
      IsPieceMap (localReplace T (φ ∘ thirdTurn.symm) (bentBlock G)) 1 k f' ∧
      (∀ y : E4, ‖y‖ < E → y 3 = 0 → (f (a y) ∈ T 0 ↔ 0 ≤ y 2) ∧
        (f' (a y) ∈ localReplace T (φ ∘ thirdTurn.symm) (bentBlock G) 0 ↔
          G !₂[y 0, y 1, -y 2] ≤ 0)) ∧
      ∀ x ∈ Trisection.model k, x ∉ a '' ball 0 E →
        (f' x ∈ localReplace T (φ ∘ thirdTurn.symm) (bentBlock G) 0 ↔ f x ∈ T 0) := by
  obtain ⟨f', E, lam, hR₀, -, hf', hlam, hlamd, hlams, hside, hfar⟩ :=
    hf.exists_bentPieceMap ha hal hapre hφ hfa hG hout hreg (8 * R)
  set T' := localReplace T (φ ∘ thirdTurn.symm) (bentBlock G)
  obtain ⟨Γ, hΓfix, hΓ, hΓ2, hΓlam⟩ :=
    exists_lineStraighten hlam hR hR₀ hlamd (fun u hu => (hlams u hu).1) fun u hu => (hlams u hu).2
  obtain ⟨h, hha, hhout⟩ := exists_diffeomorph_chartExtend ha hal Γ.symm
    (isCompact_closedBall (0 : E4) (8 * R)) fun y hy => by
      rw [mem_closedBall_zero_iff, not_le] at hy
      conv_lhs => rw [← hΓfix y hy, Γ.symm_apply_apply]
  have hmodel : ∀ y : E4, a y ∈ Trisection.model k ↔ 0 ≤ y 3 := fun y => Set.ext_iff.1 hapre y
  have hback : ∀ z : E4, ‖z‖ < E → ‖Γ.symm z‖ < E := fun z hz => by
    rcases le_or_gt ‖Γ.symm z‖ (8 * R) with hle | hgt
    · linarith
    · have e := hΓfix _ hgt
      rw [Γ.apply_symm_apply] at e
      rwa [← e]
  have hh : ∀ x, h x ∈ Trisection.model k ↔ x ∈ Trisection.model k := fun x => by
    by_cases hr : x ∈ range a
    · obtain ⟨y, rfl⟩ := hr
      rw [hha, hmodel, hmodel, ← (hΓ (Γ.symm y)).2.2, Γ.apply_symm_apply]
    · rw [hhout x fun hh => hr (image_subset_range _ _ hh)]
  refine ⟨f' ∘ h, E, by linarith, hf'.comp_diffeomorph h hh, fun z hz h3 => ?_, fun x hx hxE => ?_⟩
  swap
  · rw [comp_apply, hhout x fun hh => hxE (image_mono (closedBall_subset_ball hR₀) hh)]
    exact hfar x hx hxE
  have hz2 : |z 2| < E := ((Real.norm_eq_abs (z 2)).ge.trans (PiLp.norm_apply_le z 2)).trans_lt hz
  refine ⟨(hside z hz h3).1.trans (hlams _ hz2).1, ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, Γ y = z := ⟨Γ.symm z, Γ.apply_symm_apply z⟩
  have hy := hback _ hz
  rw [Γ.symm_apply_apply] at hy
  obtain ⟨e0, e1, e3⟩ := hΓ y
  rw [comp_apply, hha, Γ.symm_apply_apply, (hside y hy (e3 ▸ h3)).2, e0, e1]
  have hy2 : |y 2| < E := ((Real.norm_eq_abs (y 2)).ge.trans (PiLp.norm_apply_le y 2)).trans_lt hy
  rw [e3] at h3
  by_cases hplat : y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2 ≤ 9 * R ^ 2 ∧ |y 2| ≤ 3 * R
  · rw [hΓlam y hplat.1 hplat.2, neg_neg]
  -- away from the plateau both arguments are outside the ball
  have hlarge : 9 * R ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∨ 3 * R < |y 2| := by
    by_contra! hh
    exact hplat ⟨by rw [h3]; nlinarith [hh.1], hh.2⟩
  have hfarR : ∀ t : ℝ, |y 2| / 2 ≤ |t| → G !₂[y 0, y 1, t] = t := fun t ht => by
    rw [hout _ ?_]
    · rfl
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    rcases hlarge with hl | hl
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_abs t, sq_nonneg (y 0), sq_nonneg (y 1), abs_nonneg t]
  obtain ⟨hs, hs'⟩ := hlams _ hy2
  rw [hfarR _ hs'.1, hfarR _ ((hΓ2 y).2.trans_eq (abs_neg _).symm), hs, neg_nonpos]
  exact (hΓ2 y).1.symm

end HandleCalculus

end
