/-
Maps from the complement of the slits to the circle, dual to a ray.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Crosswise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.PlaneRay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice

/-!
# Rays that begin at a slit

In the cylinder over a three-manifold there is a map to the circle, defined off the slits, that is
dual to a half-infinite strip over one copy of the surface which begins at the slit.  Far down it is
a map dual to this copy.

## Main results

* `InstantonKnot.Join.sameClassOn_extend_collar`: maps that go round the circle along a collar.
* `InstantonKnot.Join.IsCrossing.exists_ray`: the map.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function Real Manifold Filter
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- A function of the height in a collar, constant far from the middle, extends. -/
theorem continuous_extend_collar {S Y E : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace E] {U : S × ℝ → Y} (hU : IsOpenEmbedding U)
    {φ : ℝ → E} (hφ : Continuous φ) {c : E} {T : ℝ} (hc : ∀ t, T ≤ |t| → φ t = c) :
    Continuous (extend U (fun x => φ x.2) fun _ => c) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range U
  · obtain ⟨x, rfl⟩ := hy
    rw [← hU.continuousAt_iff, extend_comp hU.injective]
    exact (hφ.comp continuous_snd).continuousAt
  · refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [((isCompact_univ.prod (isCompact_Icc (a := -T) (b := T))).image
      hU.continuous).isClosed.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)]
      with y' hy'
    by_cases h : ∃ x, U x = y'
    · obtain ⟨x, rfl⟩ := h
      rw [hU.injective.extend_apply, hc]
      exact le_of_not_gt fun h => hy' ⟨x, ⟨mem_univ _, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, rfl⟩
    · exact (extend_apply' (fun x => φ x.2) (fun _ => c) _ h).symm

/-- A map that goes round the circle once along a collar has the class of the dual maps. -/
theorem sameClassOn_extend_collar {S Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [T2Space Y] {U : S × ℝ → Y} (hU : IsOpenEmbedding U) {D : Y → ℂ}
    (hD : IsDual D U) {h : ℝ → ℝ} (hh : Continuous h) {T : ℝ} (hT : 1 ≤ T)
    (h0 : ∀ x ≤ -T, h x = 0) (h1 : ∀ x ≥ T, h x = 2 * π) :
    SameClassOn univ D (extend U (fun x => Complex.exp (h x.2 * Complex.I)) fun _ => 1) := by
  let κ (t : ℝ) : ℝ := π * max (-1) (min 1 t)
  have hκ : Continuous κ := by fun_prop
  have hκ1 (t : ℝ) (ht : 1 ≤ |t|) : κ t = if 0 < t then π else -π := by
    rcases le_abs'.1 ht with h | h
    · rw [if_neg (by linarith)]
      simp [κ, min_eq_right (show t ≤ 1 by linarith), max_eq_left h]
    · rw [if_pos (by linarith)]
      simp [κ, min_eq_left h]
  let η : Y → ℂ := extend U (fun x => Complex.exp (κ x.2 * Complex.I)) fun _ => -1
  have hη (x) : η (U x) = Complex.exp (κ x.2 * Complex.I) := hU.injective.extend_apply _ _ x
  have hη' (y) (hy : y ∉ range U) : η y = -1 := extend_apply' _ _ _ hy
  have hsmall (t : ℝ) (ht : |t| ≤ 1) : κ t = π * t := by
    simp [κ, min_eq_right (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  have hηd : IsDual η U := by
    refine ⟨continuous_extend_collar hU (φ := fun t => Complex.exp (κ t * Complex.I))
      (by fun_prop) (T := 1) fun t ht => ?_, fun y => ?_, fun y => ?_, fun p => ?_, fun p => ?_⟩
    · rw [hκ1 t ht]
      split_ifs
      · exact Complex.exp_pi_mul_I
      · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    · by_cases hy : y ∈ range U
      · obtain ⟨x, rfl⟩ := hy
        rw [hη, Complex.norm_exp_ofReal_mul_I]
      · rw [hη' y hy, norm_neg, norm_one]
    · by_cases hy : y ∈ range U
      · obtain ⟨x, rfl⟩ := hy
        rw [hη]
        refine ⟨fun e => ⟨x.1, congrArg U (Prod.ext rfl ?_)⟩, ?_⟩
        · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
          have h2 : κ x.2 = n * (2 * π) := by simpa using congrArg Complex.im hn
          have h3 : max (-1) (min 1 x.2) = 2 * n := by
            refine mul_left_cancel₀ pi_pos.ne' (h2.trans ?_)
            ring
          have h4 : (-1 : ℝ) ≤ 2 * n ∧ (2 * n : ℝ) ≤ 1 :=
            ⟨h3 ▸ le_max_left _ _, h3 ▸ max_le (by norm_num) (min_le_left _ _)⟩
          obtain rfl : n = 0 := by
            have h5 : -1 ≤ 2 * n := by exact_mod_cast h4.1
            have h6 : 2 * n ≤ 1 := by exact_mod_cast h4.2
            omega
          rcases max_choice (-1) (min 1 x.2) with h5 | h5 <;>
            rcases min_choice 1 x.2 with h6 | h6 <;> rw [h5] at h3 <;> try rw [h6] at h3
          all_goals norm_num at h3
          exact h3.symm
        · rintro ⟨p, hp⟩
          obtain rfl : (p, 0) = x := hU.injective hp
          simp [κ]
      · rw [hη' y hy]
        refine iff_of_false (by norm_num) ?_
        rintro ⟨p, rfl⟩
        exact hy ⟨_, rfl⟩
    · filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
      rw [hη, Complex.exp_ofReal_mul_I_im, hsmall t (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)]
      exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (mul_lt_of_lt_one_right pi_pos ht.2)
    · filter_upwards [Ioo_mem_nhdsLT (neg_one_lt_zero (R := ℝ))] with t ht
      rw [hη, Complex.exp_ofReal_mul_I_im, hsmall t (abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩)]
      exact sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos ht.2)
        (by nlinarith [ht.1, pi_pos])
  refine (hD.sameClassOn hU hηd).trans ⟨extend U (fun x => h x.2 - κ x.2) fun _ => π,
    (continuous_extend_collar hU (φ := fun t => h t - κ t) (hh.sub hκ) (T := T)
      fun t ht => ?_).continuousOn, fun y _ => ?_⟩
  · rw [hκ1 t (hT.trans ht)]
    rcases le_abs'.1 ht with h | h
    · rw [h0 t h, if_neg (by linarith)]
      ring
    · rw [h1 t h, if_pos (by linarith)]
      ring
  · by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      rw [hη, hU.injective.extend_apply, hU.injective.extend_apply, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, add_sub_cancel]
    · rw [hη' y hy, extend_apply' _ _ _ hy, extend_apply' _ _ _ hy, Complex.exp_pi_mul_I]
      norm_num

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

/-- A map from the complement of the slits to the circle which is dual to a ray. -/
theorem IsCrossing.exists_ray [CompactSpace S] [T2Space Y] (hΨ : IsCrossing oS o o' u v Ψ)
    (b : Bool) : ∃ (θ : ℝ × Y → ℂ) (g : Y → ℂ) (k : Circle → ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ (slits (collarTube u))ᶜ ∧
      (∀ p ∉ slits (collarTube u), ‖θ p‖ = 1) ∧ (∀ p, far ≤ p.1 → θ p = 1) ∧
      (∀ p, p.1 ≤ -far → θ p = g p.2) ∧ IsCircleMap g ∧
      (∀ D, IsDual D (fun p : S × ℝ => u (copy b p.1, p.2)) → SameClassOn univ D g) ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ (s : S) (w : ℂ), 1 < ‖w‖ → ‖w‖ < exp (6 * π) → θ (collarTube u (copy b s, fold w)) =
        direction w * Complex.exp (k (direction w) * Complex.I)) ∧
      ∀ (s : S) (z : ℂ), θ (collarTube u (copy (!b) s, z)) = 1 := by
  obtain ⟨Θ, h, k, hΘ, hΘ1, hΘr, hΘh, hh, hh0, hh1, hk, hΘk⟩ := Join.exists_ray
  set U : S × ℝ → Y := fun p => u (copy b p.1, p.2) with hU
  have hUo : IsOpenEmbedding U := by
    have h1 : IsOpenEmbedding (copy b : S → S ⊕ S) := by
      cases b
      · exact .inr
      · exact .inl
    exact hΨ.isReglued.isOpenEmbedding_source.comp (h1.prodMap .id)
  have hUs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ U := by
    cases b
    · exact hΨ.source_inr
    · exact hΨ.source_inl
  let θ (p : ℝ × Y) : ℂ := extend U (fun x => Θ ⟨x.2, p.1⟩) (fun _ => 1) p.2
  have hθ (a : ℝ) (x : S × ℝ) : θ (a, U x) = Θ ⟨x.2, a⟩ := hUo.injective.extend_apply _ _ x
  have hθ' (a : ℝ) (y : Y) (hy : y ∉ range U) : θ (a, y) = 1 := extend_apply' _ _ _ hy
  have hne : far ≤ |far| := le_abs_self _
  have hfar1 : 1 < far := by
    rw [far]
    exact one_lt_exp_iff.2 (by positivity)
  have hmem {a : ℝ} {x : S × ℝ} (hx : (a, U x) ∉ slits (collarTube u)) :
      (⟨x.2, a⟩ : ℂ) ∉ slit := fun h' => hx ⟨(copy b x.1, ⟨x.2, a⟩), h', rfl⟩
  have hslit : IsOpen slitᶜ := ((isClosed_eq Complex.continuous_re continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)).isOpen_compl
  have hθs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ θ (slits (collarTube u))ᶜ := by
    rintro ⟨a, y⟩ hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨Φ, hΦ, huΦ⟩ := hUs x
      have hx : U x ∈ Φ.target := huΦ hΦ ▸ Φ.map_source hΦ
      have hxx : Φ.symm (U x) = x := (congrArg Φ.symm (huΦ hΦ)).trans (Φ.left_inv hΦ)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun p : ℝ × Y => ((Φ.symm p.2).2, p.1)) (a, U x) :=
        (contMDiffAt_snd.comp (a, U x) ((Φ.symm.contMDiffOn.contMDiffAt
          (Φ.open_target.mem_nhds hx)).comp (a, U x) contMDiffAt_snd)).prodMk_space contMDiffAt_fst
      have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Θ ⟨q.1, q.2⟩) ((Φ.symm (U x)).2, a) := by
        rw [hxx]
        exact ContDiffAt.comp (g := Θ) (x.2, a) (hΘ.contDiffAt (hslit.mem_nhds (hmem hp)))
          Complex.equivRealProdCLM.symm.contDiff.contDiffAt
      refine (ContMDiffAt.comp (a, U x) (g := fun q : ℝ × ℝ => Θ ⟨q.1, q.2⟩) h2.contMDiffAt
        h1).congr_of_eventuallyEq ?_
      filter_upwards [(Φ.open_target.preimage continuous_snd).mem_nhds
        (show (a, U x).2 ∈ Φ.target from hx)] with p hp'
      have h3 : U (Φ.symm p.2) = p.2 := (huΦ (Φ.map_target hp')).trans (Φ.right_inv hp')
      exact (congrArg (fun y => θ (p.1, y)) h3.symm).trans (hθ _ _)
    · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      have hK := ((isCompact_univ (X := S)).prod (isCompact_Icc (a := -far) (b := far))).image
        hUo.continuous
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (a, y)) fun h => hy (image_subset_range _ _ h)] with p hp'
      by_cases h1 : p.2 ∈ range U
      · obtain ⟨x, hx⟩ := h1
        have h2 := hθ p.1 x
        rw [hx] at h2
        refine h2.trans (hΘr _ (Or.inl (le_of_not_gt fun h3 => hp' ?_)))
        exact ⟨x, ⟨mem_univ _, (abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩, hx⟩
      · exact hθ' _ _ h1
  have hθ1 (p) (hp : p ∉ slits (collarTube u)) : ‖θ p‖ = 1 := by
    obtain ⟨a, y⟩ := p
    by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      rw [hθ]
      exact hΘ1 _ (hmem hp)
    · rw [hθ' _ _ hy, norm_one]
  have hfar {a : ℝ} (ha : 1 < |a|) (y : Y) : (a, y) ∉ slits (collarTube u) := by
    rintro ⟨q, hq, e⟩
    obtain rfl : q.2.im = a := congrArg Prod.fst e
    exact (ha.trans_le hq.2).false
  have hslits : IsOpen (slits (collarTube u))ᶜ :=
    (isTubePair_collarTube hΨ.isReglued.isOpenEmbedding_source hΨ.source_inl
      hΨ.source_inr).isCompact_slits.isClosed.isOpen_compl
  have hg (y : Y) : (-far, y) ∉ slits (collarTube u) :=
    hfar (by rw [abs_neg]; exact hfar1.trans_le hne) y
  refine ⟨θ, fun y => θ (-far, y), k, hθs, hθ1, fun p hp => ?_, fun p hp => ?_, ⟨?_, fun y => ?_⟩,
    fun D hD => ?_, hk, fun s w hw hw' => ?_, fun s z => ?_⟩
  · obtain ⟨a, y⟩ := p
    by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      rw [hθ]
      exact hΘr _ (Or.inr hp)
    · exact hθ' _ _ hy
  · obtain ⟨a, y⟩ := p
    by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      beta_reduce
      rw [hθ, hθ, hΘh _ hp, hΘh _ le_rfl]
    · beta_reduce
      rw [hθ' _ _ hy, hθ' _ _ hy]
  · exact fun y => (hθs.contMDiffAt (hslits.mem_nhds (hg y))).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · exact hθ1 _ (hg y)
  · refine (sameClassOn_extend_collar hUo hD hh.continuous hfar1.le hh0 hh1).congr
      (fun _ _ => rfl) fun y _ => ?_
    by_cases hy : y ∈ range U
    · obtain ⟨x, rfl⟩ := hy
      rw [hUo.injective.extend_apply, hθ, hΘh _ le_rfl]
    · rw [extend_apply' _ _ _ hy, hθ' _ _ hy]
  · exact (hθ _ (s, (fold w).re)).trans (hΘk w hw hw')
  · refine hθ' _ _ ?_
    rintro ⟨x, hx⟩
    have h1 := congrArg Prod.fst (hΨ.isReglued.isOpenEmbedding_source.injective hx)
    cases b <;> simp [copy] at h1

end FurtherProofs.InstantonKnot.Join
