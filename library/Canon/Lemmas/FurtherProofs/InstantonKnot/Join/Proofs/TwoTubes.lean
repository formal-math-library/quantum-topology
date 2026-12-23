/-
The cylinder cut along the boundaries of two tubes.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ellipse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeNeck

/-!
# Tubes about the slits

The slits in the cylinder over a three-manifold lie in two disjoint tubes, products of a surface and
the inside of an ellipse.  The cylinder is cut along the boundaries of these tubes.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCrossing.exists_isCut`: the cut.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function Real Manifold
open Manifold3 (realLine IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' K : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K]

variable {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oK : Manifold.Orientation (𝓡 3) K}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {q : S × ℝ → K} {e : K ≃ₜ S × Circle}

private theorem norm_exp_mul (z : ℂ) : ‖((exp (4 * π) : ℝ) * z : ℂ)‖ = exp (4 * π) * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]

private theorem one_lt_norm_exp_mul {z : ℂ} (h : exp (-(2 * π)) < ‖z‖) :
    1 < ‖((exp (4 * π) : ℝ) * z : ℂ)‖ := by
  rw [norm_exp_mul]
  refine lt_trans ?_ (mul_lt_mul_of_pos_left h (exp_pos _))
  rw [← exp_add, one_lt_exp_iff]
  linarith [pi_pos]

/-- The points of the open unit disc go to the slit and the points between it and an ellipse. -/
private theorem norm_symm_lt_one_iff {ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hψ : ∀ z : ℂ, exp (-(2 * π)) ≤ ‖z‖ → ψ z = fold ((exp (4 * π) : ℝ) * z)) (ζ : ℂ) :
    ‖ψ.symm ζ‖ < 1 ↔ ζ ∈ slit ∨ ∃ w, 1 < ‖w‖ ∧ ‖w‖ < exp (4 * π) ∧ fold w = ζ := by
  have h0 : 1 < exp (4 * π) := one_lt_exp_iff.2 (by positivity)
  have h1 : exp (-(2 * π)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 two_pi_pos.le)
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := exists_fold_eq ζ
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hw)
    rcases hw.eq_or_lt with hw1 | hw1
    · exact Or.inl ((fold_mem_slit_iff hw0).2 hw1.symm)
    refine Or.inr ⟨w, hw1, lt_of_not_ge fun h2 => ?_, rfl⟩
    let z : ℂ := ((exp (4 * π) : ℝ) : ℂ)⁻¹ * w
    have hz : ((exp (4 * π) : ℝ) : ℂ) * z = w :=
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (exp_pos _).ne') w
    have h3 : 1 ≤ ‖z‖ := by
      rw [← hz, norm_exp_mul] at h2
      exact (le_mul_iff_one_le_right (exp_pos _)).1 h2
    rw [← hz, ← hψ z (h1.trans h3), ψ.symm_apply_apply] at h
    exact h.not_ge h3
  · intro h
    by_contra! h2
    have h3 := hψ _ (h1.trans h2)
    rw [ψ.apply_symm_apply] at h3
    have h4 : exp (4 * π) ≤ ‖((exp (4 * π) : ℝ) * ψ.symm ζ : ℂ)‖ := by
      rw [norm_exp_mul]
      exact (le_mul_iff_one_le_right (exp_pos _)).2 h2
    have h5 : ((exp (4 * π) : ℝ) * ψ.symm ζ : ℂ) ≠ 0 := norm_pos_iff.1 ((exp_pos _).trans_le h4)
    rcases h with h | ⟨w, hw, hw', h⟩
    · rw [h3, fold_mem_slit_iff h5] at h
      linarith
    · rcases (fold_eq_fold_iff (norm_pos_iff.1 (one_pos.trans hw)) h5).1 (h.trans h3) with rfl | rfl
      · exact hw'.not_ge h4
      · rw [norm_neg, norm_inv] at hw
        exact hw.not_ge (inv_le_one_of_one_le₀ (h0.le.trans h4))

/-- The inverse of a partial homeomorphism is smooth where it is a local diffeomorphism. -/
private theorem contMDiffOn_symm {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) N] {c : OpenPartialHomeomorph M N}
    (h : ∀ p ∈ c.source, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c p) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm c.target := fun y hy => by
  have h1 := h _ (c.map_target hy)
  have h2 := h1.localInverse_contMDiffAt
  have h3 := h1.localInverse_eventuallyEq_right
  have h4 : h1.localInverse (c (c.symm y)) = c.symm y :=
    h1.localInverse_eventuallyEq_left.self_of_nhds
  have h5 := h2.continuousAt.eventually_mem (c.open_source.mem_nhds (by
    rw [h4]
    exact c.map_target hy))
  rw [c.right_inv hy] at h2 h3 h5
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h3, h5] with y' h3 h5
  exact (congrArg c.symm h3.symm).trans (c.left_inv h5)

/-- The cylinder is cut along the boundaries of two tubes: the part `U` about the slits, and the
rest. -/
theorem IsCrossing.exists_isCut [CompactSpace S] [Nonempty S] [T2Space Y] {Z' : Empty → Type}
    [∀ k, TopologicalSpace (Z' k)] (hΨ : IsCrossing oS o o' u v Ψ)
    (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x))))
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × Z' k) (ℝ × Y)) :
    ∃ (n : Bool → OpenPartialHomeomorph (ℝ × K) (ℝ × Y)) (U V : Set (ℝ × Y)),
      IsCut n c' U V ∧ Pairwise (onFun Disjoint fun b => (n b).target) ∧
      (∀ x, x ∈ U ↔ x ∈ slits (collarTube u) ∨ ∃ b s w, 1 < ‖w‖ ∧ ‖w‖ < exp (4 * π) ∧
        collarTube u (copy b s, fold w) = x) ∧
      ∀ b, (∀ p ∈ (n b).target, |p.1| < far) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (n b) (n b).source ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (n b).symm (n b).target ∧
        ∀ p ∈ (n b).source, (realLine.prod oK).PreservesAt (realLine.prod o) (n b) p ∧ n b p =
          collarTube u (copy b (e p.2).1, fold ((exp (2 * π * (p.1 + 2)) : ℝ) * (e p.2).2)) := by
  obtain ⟨ψ, hψ⟩ := exists_ellipse
  obtain ⟨oP, hoP⟩ := exists_orientation_prod_plane oS
  have hT := isTubePair_collarTube hΨ.isReglued.isOpenEmbedding_source hΨ.source_inl hΨ.source_inr
  let T (b : Bool) (p : S × ℂ) : ℝ × Y := collarTube u (copy b p.1, p.2)
  have hTe (b : Bool) : IsOpenEmbedding (T b) := by
    cases b
    · exact hT.isOpenEmbedding.comp (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id)
    · exact hT.isOpenEmbedding.comp (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id)
  have hTl (b : Bool) : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (T b) := by
    cases b
    exacts [hT.isLocalDiffeomorph_inr, hT.isLocalDiffeomorph_inl]
  have hTo (b : Bool) : oP.Preserves (realLine.prod o) (T b) := by
    cases b
    exacts [preserves_collar hoP hΨ.source_inr hΨ.preserves_inr,
      preserves_collar hoP hΨ.source_inl hΨ.preserves_inl]
  let Φ (b : Bool) (p : S × ℂ) : ℝ × Y := T b (p.1, ψ p.2)
  have hΦe (b : Bool) : IsOpenEmbedding (Φ b) :=
    (hTe b).comp (IsOpenEmbedding.id.prodMap ψ.toHomeomorph.isOpenEmbedding)
  have hd : Pairwise (onFun Disjoint fun b => range (Φ b)) := fun b b' hb => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
    have h1 := (Prod.ext_iff.1 (hT.isOpenEmbedding.injective hp)).1
    cases b <;> cases b'
    exacts [hb rfl, Sum.inl_ne_inr h1, Sum.inr_ne_inl h1, hb rfl]
  have hn (b : Bool) {p : ℝ × K} (hp : p ∈ (tubeNeck (hΦe b) e).source) :
      exp (-(2 * π)) < ‖((exp (2 * π * p.1) : ℝ) * (e p.2).2 : ℂ)‖ := by
    rw [source_tubeNeck] at hp
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le,
      exp_lt_exp]
    nlinarith [hp.1.1, two_pi_pos]
  have hloc (b : Bool) {p : ℝ × K} (hp : p ∈ (tubeNeck (hΦe b) e).source) :=
    isLocalDiffeomorphAt_polar (p := p) (Φ := Φ b) (oM := realLine.prod o) hoP hq he
      (tubeNeck_apply (hΦe b) e) (IsLocalDiffeomorphAt.comp _ _
        (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph _).prodMap (ψ.isLocalDiffeomorph _))
          (hTl b _)) (by
      have h1 := hn b hp
      set z : ℂ := (exp (2 * π * p.1) : ℝ) * (e p.2).2
      let a : ℂ := (exp (4 * π) : ℝ)
      have ha : a * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos _).ne')
        (norm_pos_iff.1 ((exp_pos _).trans h1))
      have ha1 : ‖a * z‖ ≠ 1 := (one_lt_norm_exp_mul h1).ne'
      have h2 : HasDerivAt (fun z => fold (a * z)) (deriv fold (a * z) * (a * 1)) z :=
        (analyticAt_fold ha).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).const_mul a)
      have h3 : AnalyticAt ℂ (fun z => fold (a * z)) z := (analyticAt_fold ha).comp (by fun_prop)
      have h4 : deriv (fun z => fold (a * z)) z ≠ 0 := by
        rw [h2.deriv, mul_one]
        exact mul_ne_zero (deriv_fold_ne_zero ha ha1) (left_ne_zero_of_mul ha)
      refine ((hTo b _).comp (preservesAt_prodMap_of_analyticAt oP (p := ((e p.2).1, z)) h3 h4)
        ((hTl b _).mdifferentiableAt (by simp))
        ((((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph _).prodMap
          (Manifold.isLocalDiffeomorphAt_of_analyticAt h3 h4)).mdifferentiableAt
            (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.norm.continuousAt.eventually_const_lt h1] with y hy
      exact congrArg (fun z => T b (y.1, z)) (hψ _ hy.le).symm)
  refine ⟨fun b => tubeNeck (hΦe b) e, _, _, isCut_tubeNeck hΦe (fun _ => e) hd c', ?_, ?_,
    fun b => ⟨?_, ?_, contMDiffOn_symm fun p hp => (hloc b hp).1, fun p hp => ⟨(hloc b hp).2, ?_⟩⟩⟩
  · have h (b : Bool) : (tubeNeck (hΦe b) e).target ⊆ range (Φ b) :=
      (target_tubeNeck_subset _ _).trans (image_subset_range _ _)
    exact hd.mono fun b b' hb => hb.mono (h b) (h b')
  · refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hx
      rcases (norm_symm_lt_one_iff hψ (ψ p.2)).1 (by rwa [ψ.symm_apply_apply]) with
        h | ⟨w, h, h', hw⟩
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨b, p.1, w, h, h', congrArg (fun z => T b (p.1, z)) hw⟩
    · have key (b : Bool) (s : S) (z : ℂ) (hz : ‖ψ.symm z‖ < 1) :
          T b (s, z) ∈ ⋃ b, Φ b '' {q | ‖q.2‖ ∈ Iio 1} :=
        mem_iUnion.2 ⟨b, (s, ψ.symm z), hz, congrArg (fun z => T b (s, z)) (ψ.apply_symm_apply z)⟩
      rcases hx with ⟨⟨s | s, z⟩, hz, rfl⟩ | ⟨b, s, w, h, h', rfl⟩
      · exact key true s z ((norm_symm_lt_one_iff hψ z).2 (Or.inl hz))
      · exact key false s z ((norm_symm_lt_one_iff hψ z).2 (Or.inl hz))
      · exact key b s _ ((norm_symm_lt_one_iff hψ _).2 (Or.inr ⟨w, h, h', rfl⟩))
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := target_tubeNeck_subset _ _ hp
    have h1 := one_lt_norm_exp_mul hx.1
    have h2 := norm_exp_mul x.2
    change |(ψ x.2).im| < far
    rw [hψ _ hx.1.le]
    set w : ℂ := (exp (4 * π) : ℝ) * x.2
    have h3 : exp (4 * π) * ‖x.2‖ < far := by
      refine (mul_lt_mul_of_pos_left hx.2 (exp_pos _)).trans_eq ?_
      rw [← exp_add, far]
      ring_nf
    have h4 : ‖fold w‖ = ‖w - w⁻¹‖ / 2 := by rw [fold, norm_div, Complex.norm_ofNat]
    have h5 := norm_sub_le w w⁻¹
    rw [norm_inv] at h5
    linarith [Complex.abs_im_le_norm (fold w), inv_le_one_of_one_le₀ h1.le]
  · exact fun p hp => (hloc b hp).1.contMDiffAt.contMDiffWithinAt
  · refine (tubeNeck_apply _ _ _).trans (congrArg (fun z => collarTube u (copy b (e p.2).1, z)) ?_)
    rw [hψ _ (hn b hp).le, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
    ring_nf

end FurtherProofs.InstantonKnot.Join
