/-
Smooth extension of a map to a completion, when its derivatives take Cauchy sequences to Cauchy
sequences.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.MultilinearExtension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth extension to a completion

Let `ι` be a linear map with dense range from a vector space to a normed space, and let a map on the
vector space have derivatives of all orders along lines, which are multilinear and bounded at each
point for the norms of the images under `ι`, and which take Cauchy sequences to Cauchy sequences in
the operator norm.  Then the map factors through a smooth map on the whole space.

## Main results

* `FurtherProofs.MonopoleKnot.exists_contDiff_extension_of_cauchy`: the smooth map.
-/

open Set Filter Topology
open FarTopology.InstantonClosed
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {V X Z : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A derivative along a line at all its points. -/
theorem hasDerivAt_add_smul {φ φ' : V → Z} {a b : V}
    (h : ∀ a', HasDerivAt (fun s : ℝ => φ (a' + s • b)) (φ' a') 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (a + s • b)) (φ' (a + t • b)) t := by
  have h' := (h (a + t • b)).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [one_smul] at h'
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply, id_eq]
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- A family of multilinear maps which takes Cauchy sequences to Cauchy sequences in the operator
norm is uniformly continuous near each point of the completion. -/
theorem exists_forall_norm_sub_le (ι : V →ₗ[ℝ] X) {n : ℕ}
    {d : V → MultilinearMap ℝ (fun _ : Fin n => V) Z}
    (hc : ∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℕ × ℕ in atTop, ∀ m, ‖d (a p.1) m - d (a p.2) m‖ ≤ ε * ∏ i, ‖ι (m i)‖)
    (x : X) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a b : V, ‖ι a - x‖ < δ → ‖ι b - x‖ < δ →
      ∀ m, ‖d a m - d b m‖ ≤ ε * ∏ i, ‖ι (m i)‖ := by
  by_contra! h
  choose a b ha hb m hm using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  set w : ℕ → V := fun k => if Even k then a (k / 2) else b (k / 2)
  have hw : ∀ k, ‖ι (w k) - x‖ ≤ 1 / (((k / 2 : ℕ) : ℝ) + 1) := fun k => by
    by_cases hk : Even k
    · simpa only [w, if_pos hk] using (ha _).le
    · simpa only [w, if_neg hk] using (hb _).le
  have hlim : Tendsto (fun k => ι (w k)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hw
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Nat.tendsto_div_const_atTop two_ne_zero))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc w hlim.cauchySeq ε hε)
  set k := max N.1 N.2
  have h1 : w (2 * k) = a k := by simp [w]
  have h2 : w (2 * k + 1) = b k := by
    have : (2 * k + 1) / 2 = k := by omega
    simp [w, this, Nat.not_even_bit1]
  have h3 := hN (2 * k, 2 * k + 1) ⟨by dsimp only; omega, by dsimp only; omega⟩ (m k)
  simp only [h1, h2] at h3
  exact absurd h3 (hm k).not_ge

/-- The extension from a dense subspace. -/
private theorem exists_contDiff_extension_subspace [CompleteSpace Z] {V : Submodule ℝ X}
    (hV : Dense (V : Set X)) (f : V → Z) (d : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) Z)
    (h0 : ∀ a m, d 0 a m = f a)
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0)
    (hb : ∀ n (a : V), ∃ C : ℝ, ∀ m, ‖d n a m‖ ≤ C * ∏ i, ‖m i‖)
    (hc : ∀ n (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ a b : V, ‖(a : X) - x‖ < δ → ‖(b : X) - x‖ < δ →
      ∀ m, ‖d n a m - d n b m‖ ≤ ε * ∏ i, ‖m i‖) :
    ∃ g : X → Z, ContDiff ℝ ∞ g ∧ (∀ a : V, g a = f a) ∧
      ∀ n (a : V) (m : Fin n → V), iteratedFDeriv ℝ n g a (fun i => (m i : X)) = d n a m := by
  choose C hC using hb
  choose P hP using fun n (a : V) => exists_multilinear_extension hV (le_max_right (C n a) 0)
    (d n a) fun m => (hC n a m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hPc : ∀ n (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ a b : V, ‖(a : X) - x‖ < δ →
      ‖(b : X) - x‖ < δ → ‖P n a - P n b‖ ≤ ε := fun n x ε hε => by
    obtain ⟨δ, hδ, h⟩ := hc n x ε hε
    refine ⟨δ, hδ, fun a b ha hb => norm_multilinear_le_of_dense hV _ hε.le fun m => ?_⟩
    rw [sub_apply, hP, hP]
    exact h a b ha hb m
  have hprod : ∀ n (b : V) (m : Fin n → V),
      ∏ i, ‖Fin.cons (α := fun _ => V) b m i‖ = ‖b‖ * ∏ i, ‖m i‖ := fun n b m => by
    simp [Fin.prod_univ_succ]
  have hrem : ∀ n (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ a b : V, ‖(a : X) - x‖ < δ →
      ‖((a + b : V) : X) - x‖ < δ →
        ‖P n (a + b) - P n a - (P (n + 1) a).curryLeft (b : X)‖ ≤ ε * ‖(b : X)‖ := by
    intro n x ε hε
    obtain ⟨δ, hδ, h⟩ := hc (n + 1) x ε hε
    refine ⟨δ, hδ, fun a b ha hab => norm_multilinear_le_of_dense hV _ (by positivity) fun m => ?_⟩
    have hcur : (P (n + 1) a).curryLeft (b : X) (fun i => (m i : X)) =
        d (n + 1) a (Fin.cons b m) := by
      rw [ContinuousMultilinearMap.curryLeft_apply, ← hP (n + 1) a (Fin.cons b m)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [sub_apply, sub_apply, hP, hP, hcur]
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => d n (a + s • b) m - s • d (n + 1) a (Fin.cons b m))
      (C := ε * ‖b‖ * ∏ i, ‖m i‖)
      (fun s _ => ((hasDerivAt_add_smul (φ := fun a => d n a m)
        (φ' := fun a => d (n + 1) a (Fin.cons b m)) (fun a' => hd n a' b m) s).sub
        ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
      fun s hs => by
        rw [one_smul, mul_assoc, ← hprod]
        refine h _ _ ?_ ha _
        have hcv := (convex_ball x δ).add_smul_mem (mem_ball_iff_norm.2 ha)
          (y := (b : X)) (mem_ball_iff_norm.2 hab) (Ico_subset_Icc_self hs)
        exact mem_ball_iff_norm.1 hcv
    simpa [sub_right_comm] using h
  -- the extensions
  have di : IsDenseInducing (Subtype.val : V → X) := hV.isDenseInducing_val
  have hlim : ∀ n (x : X), ∃ c, Tendsto (P n) (comap Subtype.val (𝓝 x)) (𝓝 c) := by
    intro n x
    have : (comap (Subtype.val : V → X) (𝓝 x)).NeBot := di.comap_nhds_neBot x
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨δ, hδ, h⟩ := hPc n x (ε / 2) (half_pos hε)
    refine ⟨_, image_mem_map (preimage_mem_comap (Metric.ball_mem_nhds x hδ)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    exact (h a b (mem_ball_iff_norm.1 ha) (mem_ball_iff_norm.1 hb)).trans_lt (half_lt_self hε)
  set G : ∀ n, X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) Z := fun n => di.extend (P n)
  have hGc : ∀ n, Continuous (G n) := fun n => di.continuous_extend (hlim n)
  have hG : ∀ n (a : V), G n a = P n a := fun n a => by
    refine di.extend_eq_at ?_
    obtain ⟨c, hc⟩ := hlim n a
    rw [← di.nhds_eq_comap] at hc
    exact continuousAt_of_tendsto_nhds hc
  have hderiv : ∀ n x, HasFDerivAt (G n) (G (n + 1) x).curryLeft x := by
    intro n x
    refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hr⟩ := hrem n x ε hε
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, (add_sub_cancel _ _).symm⟩
    rw [add_sub_cancel_left]
    have hne : (comap (Prod.map ((↑) : V → X) ((↑) : V → X)) (𝓝 (x, h))).NeBot :=
      (di.prodMap di).comap_nhds_neBot (x, h)
    have hcl : Continuous fun z : X × X =>
        ‖G n (z.1 + z.2) - G n z.1 - (G (n + 1) z.1).curryLeft z.2‖ - ε * ‖z.2‖ :=
      ((((hGc n).comp (continuous_fst.add continuous_snd)).sub
        ((hGc n).comp continuous_fst)).sub
        ((((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Z).continuous.comp
          (hGc (n + 1))).comp continuous_fst).clm_apply continuous_snd)).norm.sub
        (continuous_const.mul continuous_snd.norm)
    rw [← sub_nonpos]
    refine le_of_tendsto (x := comap (Prod.map ((↑) : V → X) ((↑) : V → X)) (𝓝 (x, h)))
      ((hcl.tendsto (x, h)).comp tendsto_comap) ?_
    have h1 : ∀ᶠ z : X × X in 𝓝 (x, h), z.1 ∈ Metric.ball x δ :=
      continuous_fst.continuousAt (Metric.ball_mem_nhds x hδ)
    have h2 : ∀ᶠ z : X × X in 𝓝 (x, h), z.1 + z.2 ∈ Metric.ball x δ :=
      (continuous_fst.add continuous_snd).continuousAt (Metric.isOpen_ball.mem_nhds hy)
    filter_upwards [preimage_mem_comap (h1.and h2)] with z hz
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sub_nonpos]
    rw [show (z.1 : X) + (z.2 : X) = ((z.1 + z.2 : V) : X) from rfl, hG, hG, hG]
    exact hr z.1 z.2 (mem_ball_iff_norm.1 hz.1) (mem_ball_iff_norm.1 hz.2)
  -- the map
  let g : X → Z := fun x => (G 0 x).curry0
  have hT : HasFTaylorSeriesUpTo ∞ g fun x n => G n x :=
    ⟨fun x => rfl, fun n _ x => hderiv n x, fun n _ => hGc n⟩
  have hit : ∀ n x, iteratedFDeriv ℝ n g x = G n x := fun n x =>
    (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  refine ⟨g, hT.contDiff, fun a => ?_, fun n a m => by rw [hit, hG, hP]⟩
  show (G 0 a).curry0 = f a
  rw [hG, ← h0 a Fin.elim0, ← hP 0 a Fin.elim0]
  exact congrArg (P 0 a) (funext fun i => i.elim0)

/-- The values of a map whose derivatives take Cauchy sequences to Cauchy sequences are uniformly
continuous near each point of the completion, too. -/
private theorem exists_forall_norm_sub_le_of_succ (ι : V →ₗ[ℝ] X) (hι : DenseRange ι)
    (d : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) Z)
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0)
    (hb : ∀ n (a : V), ∃ C : ℝ, ∀ m, ‖d (n + 1) a m‖ ≤ C * ∏ i, ‖ι (m i)‖)
    (hc : ∀ n (a : ℕ → V), CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
      ∀ m, ‖d (n + 1) (a p.1) m - d (n + 1) (a p.2) m‖ ≤ ε * ∏ i, ‖ι (m i)‖) (n : ℕ) (x : X)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a b : V, ‖ι a - x‖ < δ → ‖ι b - x‖ < δ →
      ∀ m, ‖d n a m - d n b m‖ ≤ ε * ∏ i, ‖ι (m i)‖ := by
  cases n with
  | succ n => exact exists_forall_norm_sub_le ι (hc n) x hε
  | zero =>
    obtain ⟨δ, hδ, h⟩ := exists_forall_norm_sub_le ι (hc 0) x one_pos
    obtain ⟨a₀, ha₀⟩ := hι.exists_dist_lt x hδ
    rw [dist_comm, dist_eq_norm] at ha₀
    obtain ⟨C, hC⟩ := hb 0 a₀
    set K := max C 0 + 1
    have hK : 0 < K := by positivity
    have hbd : ∀ a : V, ‖ι a - x‖ < δ → ∀ b, ‖d 1 a b‖ ≤ K * ‖ι (b 0)‖ := fun a ha b => by
      have h1 := h a a₀ ha ha₀ b
      have h2 := hC b
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at h1 h2
      have h3 := norm_le_norm_sub_add (d 1 a b) (d 1 a₀ b)
      have h4 := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (ι (b 0)))
      exact h3.trans ((add_le_add h1 (h2.trans h4)).trans_eq (by ring))
    refine ⟨min δ (ε / (2 * K)), by positivity, fun a b ha hb' m => ?_⟩
    rw [lt_min_iff] at ha hb'
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => d 0 (b + s • (a - b)) m) (C := K * ‖ι (a - b)‖)
      (fun s _ => (hasDerivAt_add_smul (φ := fun a => d 0 a m)
        (φ' := fun a' => d 1 a' (Fin.cons (a - b) m)) (fun a' => hd 0 a' (a - b) m)
          s).hasDerivWithinAt) fun s hs => by
        refine hbd _ ?_ _
        have hcv := (convex_ball x δ).add_smul_sub_mem (mem_ball_iff_norm.2 hb'.1)
          (mem_ball_iff_norm.2 ha.1) (Ico_subset_Icc_self hs)
        rw [map_add, map_smul, map_sub]
        exact mem_ball_iff_norm.1 hcv
    have h2 : ‖ι (a - b)‖ ≤ ε / K := by
      rw [map_sub]
      refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
      rw [norm_sub_rev x]
      refine (add_le_add ha.2.le hb'.2.le).trans_eq ?_
      field_simp
      norm_num
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h1
    simpa using h1.trans ((mul_le_mul_of_nonneg_left h2 hK.le).trans_eq (mul_div_cancel₀ ε hK.ne'))

/-- **Smooth extension to a completion.**  Derivatives along lines of all orders which are bounded
multilinear maps and take Cauchy sequences to Cauchy sequences give a smooth map on the
completion. -/
theorem exists_contDiff_extension_of_cauchy [CompleteSpace Z] (ι : V →ₗ[ℝ] X) (hι : DenseRange ι)
    (f : V → Z) (d : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) Z)
    (h0 : ∀ a m, d 0 a m = f a)
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0)
    (hb : ∀ n (a : V), ∃ C : ℝ, ∀ m, ‖d (n + 1) a m‖ ≤ C * ∏ i, ‖ι (m i)‖)
    (hc : ∀ n (a : ℕ → V), CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
      ∀ m, ‖d (n + 1) (a p.1) m - d (n + 1) (a p.2) m‖ ≤ ε * ∏ i, ‖ι (m i)‖) :
    ∃ g : X → Z, ContDiff ℝ ∞ g ∧ (∀ a, g (ι a) = f a) ∧
      ∀ n (a : V) (m : Fin n → V), iteratedFDeriv ℝ n g (ι a) (fun i => ι (m i)) = d n a m := by
  have hc' := exists_forall_norm_sub_le_of_succ ι hι d hd hb hc
  have hb' : ∀ n (a : V), ∃ C : ℝ, ∀ m, ‖d n a m‖ ≤ C * ∏ i, ‖ι (m i)‖ := fun n a => by
    cases n with
    | zero => exact ⟨‖f a‖, fun m => by rw [h0]; simp⟩
    | succ n => exact hb n a
  have heq : ∀ n (a b : V), ι a = ι b → d n a = d n b := fun n a b hab => by
    ext m
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hP : 0 < ∏ i, ‖ι (m i)‖ + 1 := by positivity
    obtain ⟨δ, hδ, h⟩ := hc' n (ι a) (div_pos hε hP)
    rw [dist_eq_norm]
    refine (h a b (by simpa using hδ) (by simpa [hab] using hδ) m).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  have heq' : ∀ n (a : V) (m m' : Fin n → V), (∀ i, ι (m i) = ι (m' i)) → d n a m = d n a m' :=
      fun n a m m' h => by
    let _ := SeminormedAddCommGroup.induced V X ι
    let _ := NormedSpace.induced ℝ V X ι
    obtain ⟨C, hC⟩ := hb' n a
    have h1 := (d n a).norm_image_sub_le_of_bound (le_max_right C 0) (fun m => (hC m).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
        m m'
    have h2 : ‖m - m'‖ = 0 := le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).2 fun i =>
      show ‖ι (m i - m' i)‖ ≤ 0 by rw [map_sub, h i, sub_self, norm_zero]) (norm_nonneg _)
    rw [h2, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  obtain ⟨s, hs⟩ := ι.rangeRestrict.exists_rightInverse_of_surjective ι.range_rangeRestrict
  have hs' : ∀ x : LinearMap.range ι, ι (s x) = x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  obtain ⟨g, hg, hgf, hgd⟩ := exists_contDiff_extension_subspace (V := LinearMap.range ι) hι
    (fun x => f (s x)) (fun n x => (d n (s x)).compLinearMap fun _ => s)
    (fun x m => h0 _ _) (fun n x y m => by
      have h := hd n (s x) (s y) fun i => s (m i)
      simp only [← map_smul, ← map_add] at h
      refine h.congr_deriv (congrArg (d (n + 1) (s x)) (funext fun i => ?_))
      refine Fin.cases ?_ (fun j => ?_) i <;> simp)
    (fun n x => by
      obtain ⟨C, hC⟩ := hb' n (s x)
      exact ⟨C, fun m => (hC _).trans_eq (by simp only [hs']; rfl)⟩)
    (fun n x ε hε => by
      obtain ⟨δ, hδ, h⟩ := hc' n x hε
      exact ⟨δ, hδ, fun a b ha hb m => (h (s a) (s b) (by rwa [hs']) (by rwa [hs']) _).trans_eq
        (by simp only [hs']; rfl)⟩)
  have hss : ∀ a : V, ι (s (ι.rangeRestrict a)) = ι a := fun a => hs' _
  refine ⟨g, hg, fun a => ?_, fun n a m => ?_⟩
  · rw [← h0 a Fin.elim0, ← heq 0 _ _ (hss a), h0]
    exact hgf (ι.rangeRestrict a)
  · rw [← heq n _ _ (hss a), ← heq' n _ _ _ fun i => hss (m i)]
    exact hgd n (ι.rangeRestrict a) fun i => ι.rangeRestrict (m i)

end FurtherProofs.MonopoleKnot
