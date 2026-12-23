/-
The closing flow crosses the frontier of a presentation inwards.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Data
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowModel
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate

/-!
# The closing flow at the frontier of a presentation

At a point of the closing set on the boundary of the hollow ball every defining function that
vanishes there has non-negative rate along the closing flow, and so has the square of the second
radius of a handle; on the boundary of the second hollow ball the rates are not positive.

## Main definitions

* `HandleCalculus.Presentation.Data.ballFun`, `sideFun`, `topFun`: the functions read in the
  manifold.

## Main results

* `HandleCalculus.Presentation.Data.ball_rate_nonneg`, `side_rate_nonneg`, `top_rate_nonpos`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun contDiff_hollowFun mem_hollowBall_iff)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  (D : Data M o t c ε)

namespace Data

/-- A defining function of the hollow ball, read in the manifold. -/
def ballFun (a : Option (Fin k)) (x : M) : ℝ := hollowFun c ε a (D.ginv x)

/-- The squared second radius of a handle less one, read in the manifold. -/
def sideFun (j : Fin m) (x : M) : ℝ := ‖(D.ηinv j x).2‖ ^ 2 - 1

/-- A defining function of the second hollow ball, read in the manifold. -/
def topFun (a : Option (Fin D.count')) (x : M) : ℝ := hollowFun D.c' D.ε' a (D.kinv x)

theorem contMDiffOn_ballFun (a : Option (Fin k)) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (D.ballFun a) (D.g '' D.ballNhds) :=
  ((contDiff_hollowFun a).of_le (by simp)).contMDiff.comp_contMDiffOn D.ginv_spec.contMDiffOn_inv

theorem contMDiffOn_sideFun (j : Fin m) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (D.sideFun j) (D.η j '' D.handleNhds j) :=
  (((contDiff_snd (E := ℂ) (F := ℂ)).norm_sq ℝ).sub contDiff_const).contMDiff.comp_contMDiffOn
    (D.ηinv_spec j).contMDiffOn_inv

theorem contMDiffOn_topFun (a : Option (Fin D.count')) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (D.topFun a) (D.k '' D.topNhds) :=
  ((contDiff_hollowFun a).of_le (by simp)).contMDiff.comp_contMDiffOn D.kinv_spec.contMDiffOn_inv

/-- Near the image of a point of the neighbourhood every point is an image of a nearby point. -/
theorem eventually_ginv {p : E4} (hp : p ∈ D.ballNhds) {P : E4 → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ y in 𝓝 (D.g p), P (D.ginv y) ∧ D.g (D.ginv y) = y := by
  have hmem := mem_image_of_mem D.g hp
  have hc : ContinuousAt D.ginv (D.g p) :=
    (D.ginv_spec.contMDiffOn_inv.continuousOn _ hmem).continuousAt
      (D.ginv_spec.isOpen_image.mem_nhds hmem)
  have h0 : D.ginv (D.g p) = p := D.ginv_spec.leftInvOn hp
  filter_upwards [hc.eventually (h0.symm ▸ hP), D.ginv_spec.isOpen_image.mem_nhds hmem]
    with y hy ⟨q, hq, he⟩
  exact ⟨hy, by rw [← he, D.ginv_spec.leftInvOn hq]⟩

/-- The image of the interior of the hollow ball misses the closing set. -/
theorem notMem_C {p : E4} (hp : ∀ a, hollowFun c ε a p < 0) : D.g p ∉ D.C := fun h => by
  have hint : p ∈ interior (hollowBall (range c) ε) :=
    interior_maximal (fun q hq => (mem_hollowBall_iff D.config.2.1).2 fun a => (hq a).le)
      HollowModel.isOpen_openHollow hp
  exact D.copy.notMem_of_mem (z₀ := 0) (r := 1) D.config.1 D.config.2.1
    (fun j q a ha => by obtain ⟨i, rfl⟩ := ha; exact D.offDiscs j q i) D.inter (by simp) h
    (Or.inl (mem_image_of_mem _ hint))

/-- A point of a handle is in the closing set exactly over the circle of the second disc. -/
theorem handle_mem_C_iff {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) :
    D.η j q ∈ D.C ↔ ‖q.2‖ = 1 :=
  ⟨D.copy.norm_snd_eq_one_of_mem (fun i p a ha => by obtain ⟨l, rfl⟩ := ha; exact D.offDiscs i p l)
    D.inter hq, D.copy.handle_mem_of_norm_snd D.inter hq⟩

/-- The boundary of a disc is in the closing set. -/
theorem disc_mem_C {p : E4} (hp : p ∈ hollowBall (range c) ε) {i : Fin k}
    (hi : ‖secondCoord p - c i‖ = ε) : D.g p ∈ D.C := by
  rw [D.copy.map_ball ⟨p, hp⟩]
  have hmem : (⟨_, Kirby.IsHollowCopy.ball_mem_hollow ⟨p, hp⟩⟩ : Kirby.Trace.hollow t (range c) ε)
      ∈ {x : Kirby.Trace.hollow t (range c) ε |
        (x : Kirby.Trace t) ∈ Kirby.Trace.hollowBoundary t (range c) ε} :=
    ⟨Kirby.IsHollowCopy.ball_mem_hollow ⟨p, hp⟩, Or.inr ⟨_, ⟨c i, mem_range_self i, hi⟩, rfl⟩⟩
  exact (D.inter.ge (mem_image_of_mem D.φ hmem)).2

/-- The sphere off the open attaching tori is in the closing set. -/
theorem sphere_mem_C {p : E4} (hp : p ∈ hollowBall (range c) ε) (h1 : ‖p‖ = 1)
    (hoff : ∀ j u (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 → (t j (u, b) : E4) ≠ p) :
    D.g p ∈ D.C := by
  rw [D.copy.map_ball ⟨p, hp⟩]
  have hmem : (⟨_, Kirby.IsHollowCopy.ball_mem_hollow ⟨p, hp⟩⟩ : Kirby.Trace.hollow t (range c) ε)
      ∈ {x : Kirby.Trace.hollow t (range c) ε |
        (x : Kirby.Trace t) ∈ Kirby.Trace.hollowBoundary t (range c) ε} :=
    ⟨Kirby.IsHollowCopy.ball_mem_hollow ⟨p, hp⟩, Or.inl (Or.inl
      ⟨⟨p, mem_sphere_zero_iff_norm.2 h1⟩, fun j u b hb e => hoff j u b hb (congrArg Subtype.val e),
        rfl⟩)⟩
  exact (D.inter.ge (mem_image_of_mem D.φ hmem)).2

theorem mapsTo_C_self (s : ℝ) (hs : 0 < s) : MapsTo (D.θ s) D.C D.C :=
  fun _ hx => interior_subset (D.mapsTo_C s hs hx)

/-- Where one defining function vanishes alone, on the closing set, its rate is not negative. -/
private theorem ball_rate_nonneg_of_single {p : E4} (hp : p ∈ hollowBall (range c) ε)
    {a : Option (Fin k)} (ha : hollowFun c ε a p = 0) (hC : D.g p ∈ D.C)
    (hb : ∀ b, b ≠ a → hollowFun c ε b p < 0) :
    0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (D.Θ (D.g p)) := by
  have hpU := D.ginv_spec.subset hp
  have hnear : ∀ᶠ q in 𝓝 p, ∀ b, b ≠ a → hollowFun c ε b q < 0 := eventually_all.2 fun b => by
    by_cases h : b = a
    · exact Eventually.of_forall fun q h' => absurd h h'
    · exact ((contDiff_hollowFun b).continuous.continuousAt.eventually_lt continuousAt_const
        (hb b h)).mono fun q hq _ => hq
  have hmax : ∀ᶠ y in 𝓝 (D.g p), y ∈ D.C → -D.ballFun a y ≤ -D.ballFun a (D.g p) := by
    filter_upwards [D.eventually_ginv hpU hnear] with y ⟨hy, hgy⟩ hyC
    rw [show D.ballFun a (D.g p) = 0 by rw [ballFun, D.ginv_spec.leftInvOn hpU]; exact ha,
      neg_zero, neg_nonpos]
    by_contra hlt
    refine D.notMem_C (p := D.ginv y) (fun b => ?_) (hgy.symm ▸ hyC)
    by_cases h : b = a
    · rw [h]; exact not_le.1 hlt
    · exact hy b h
  have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) :=
    ((D.contMDiffOn_ballFun a _ (mem_image_of_mem _ hpU)).contMDiffAt
      (D.ginv_spec.isOpen_image.mem_nhds (mem_image_of_mem _ hpU))).mdifferentiableAt one_ne_zero
  have h := rate_nonpos_of_mapsTo D.isFlow D.mapsTo_C_self hC hmd.neg hmax
  have e : differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.ballFun a) (D.g p) =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) := mfderiv_neg
  rw [e, neg_apply, neg_nonpos] at h
  exact h

/-- On the closing set every vanishing defining function of the hollow ball has non-negative
rate along the closing flow. -/
theorem ball_rate_nonneg {p : E4} (hp : p ∈ hollowBall (range c) ε) {a : Option (Fin k)}
    (ha : hollowFun c ε a p = 0) (hC : D.g p ∈ D.C) :
    0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (D.Θ (D.g p)) := by
  by_cases hsingle : ∀ b, b ≠ a → hollowFun c ε b p < 0
  · exact D.ball_rate_nonneg_of_single hp ha hC hsingle
  simp only [not_forall, not_lt, exists_prop] at hsingle
  obtain ⟨b, hba, hb⟩ := hsingle
  have hb0 : hollowFun c ε b p = 0 := le_antisymm ((mem_hollowBall_iff D.config.2.1).1 hp b) hb
  have hdisc : ∀ i, hollowFun c ε (some i) p = 0 → ‖secondCoord p - c i‖ = ε := fun i hi =>
    ((sq_eq_sq₀ (norm_nonneg _) D.config.2.1.le).1 (by simp only [hollowFun] at hi; linarith))
  -- one of the two is the sphere, the other a disc
  obtain ⟨i, hi, h1, hai⟩ : ∃ i, hollowFun c ε (some i) p = 0 ∧ ‖p‖ = 1 ∧
      (a = some i ∨ a = none) := by
    have key : ∀ i i', hollowFun c ε (some i) p = 0 → hollowFun c ε (some i') p = 0 → i = i' := by
      intro i i' hi hi'
      by_contra hne
      have := D.config.2.2.2 _ (mem_range_self i) _ (mem_range_self i') (D.injective.ne hne)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (c i) (secondCoord p) (c i')
      rw [norm_sub_rev (c i) (secondCoord p), hdisc i hi, hdisc i' hi'] at h2
      linarith
    have hn : hollowFun c ε none p = 0 → ‖p‖ = 1 := fun h => by
      simp only [hollowFun] at h
      exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith))
    rcases a with _ | i
    · rcases b with _ | i'
      · exact absurd rfl hba
      · exact ⟨i', hb0, hn ha, Or.inr rfl⟩
    · rcases b with _ | i'
      · exact ⟨i, ha, hn hb0, Or.inl rfl⟩
      · exact absurd (congrArg some (key i' i hb0 ha)) hba
  have hw1 : ‖secondCoord p‖ < 1 := by
    linarith [norm_le_norm_add_norm_sub' (secondCoord p) (c i), hdisc i hi,
      D.config.2.2.1 _ (mem_range_self i)]
  have hz : 0 < ‖Kirby.firstCoord p‖ := by
    have := Kirby.Straightening.norm_sq_eq p
    rw [h1] at this
    nlinarith [norm_nonneg (Kirby.firstCoord p), norm_nonneg (secondCoord p)]
  have hcont : ∀ γ : ℝ → E4, ContinuousAt γ 0 → γ 0 = p →
      (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g (γ s))
        (D.Θ (D.g (γ s)))) →
      0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) (D.Θ (D.g p)) := by
    intro γ hγ hγ0 hev
    have hrate := (continuousOn_rate D.contMDiff_Θ D.ginv_spec.isOpen_image
      (D.contMDiffOn_ballFun a)).continuousAt
      (D.ginv_spec.isOpen_image.mem_nhds (mem_image_of_mem _ (D.ginv_spec.subset hp)))
    have hg : ContinuousAt D.g p := ((D.ginv_spec.contMDiffAt p hp).continuousAt)
    have hlim := hrate.tendsto.comp (hg.tendsto.comp
      (hγ0 ▸ hγ.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))))
    exact ge_of_tendsto hlim hev
  have hothers : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ i → hollowFun c ε (some j) q < 0 :=
    eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun q h => absurd hj h
      · have h3 := D.config.2.2.2 _ (mem_range_self j) _ (mem_range_self i) (D.injective.ne hj)
        have h4 := norm_sub_le_norm_sub_add_norm_sub (c j) (secondCoord p) (c i)
        rw [norm_sub_rev (c j) (secondCoord p), hdisc i hi] at h4
        refine ((contDiff_hollowFun
          (c := c) (ε := ε) (some j)).continuous.continuousAt.eventually_lt
          continuousAt_const ?_).mono fun q hq _ => hq
        simp only [hollowFun, sub_neg]
        exact pow_lt_pow_left₀ (by linarith) D.config.2.1.le two_ne_zero
  rcases hai with rfl | rfl
  · -- the disc, approached from inside the sphere
    set γ : ℝ → E4 := fun s =>
      Kirby.Straightening.join ((1 - s) • Kirby.firstCoord p) (secondCoord p) with hγ
    have hγc : Continuous γ := Kirby.Straightening.continuous_join.comp
      (((continuous_const.sub continuous_id).smul continuous_const).prodMk continuous_const)
    have hγ0 : γ 0 = p := by simp [hγ]
    refine hcont γ hγc.continuousAt hγ0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      ((hγ0 ▸ hγc.continuousAt.tendsto).eventually hothers).filter_mono nhdsWithin_le_nhds]
      with s hs hsj
    have hlt : ‖γ s‖ < 1 := by
      have h5 := Kirby.Straightening.norm_sq_join ((1 - s) • Kirby.firstCoord p) (secondCoord p)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.2]), mul_pow] at h5
      have h6 := Kirby.Straightening.norm_sq_eq p
      rw [h1] at h6
      have h7 : (1 - s) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      rw [← sq_lt_one_iff₀ (norm_nonneg _)]
      nlinarith [mul_pos (sub_pos.2 h7) (pow_pos hz 2)]
    have hmem : γ s ∈ hollowBall (range c) ε := ⟨hlt.le, by
      simpa [hγ] using hp.2⟩
    refine D.ball_rate_nonneg_of_single hmem (by simpa [hγ, hollowFun] using hi)
      (D.disc_mem_C hmem (by simpa [hγ] using hdisc i hi)) fun b hb => ?_
    rcases b with _ | j
    · simp only [hollowFun, sub_neg]
      exact (sq_lt_one_iff₀ (norm_nonneg _)).2 hlt
    · exact hsj j fun e => hb (congrArg some e)
  · -- the sphere, approached from outside the disc
    set w : ℝ → ℂ := fun s => c i + (1 + s) • (secondCoord p - c i) with hw
    set γ : ℝ → E4 := fun s => Kirby.Straightening.join
      ((√(1 - ‖w s‖ ^ 2) / ‖Kirby.firstCoord p‖) • Kirby.firstCoord p) (w s) with hγ
    have hwc : Continuous w := by rw [hw]; fun_prop
    have hγc : Continuous γ := Kirby.Straightening.continuous_join.comp
      ((((continuous_const.sub (hwc.norm.pow 2)).sqrt.div_const _).smul
        continuous_const).prodMk hwc)
    have hw0 : w 0 = secondCoord p := by simp [hw]
    have hγ0 : γ 0 = p := by
      have h6 := Kirby.Straightening.norm_sq_eq p
      rw [h1] at h6
      rw [hγ]
      simp only [hw0]
      rw [show (1 : ℝ) - ‖secondCoord p‖ ^ 2 = ‖Kirby.firstCoord p‖ ^ 2 by linarith,
        Real.sqrt_sq hz.le, div_self hz.ne', one_smul, Kirby.Straightening.join_coords]
    refine hcont γ hγc.continuousAt hγ0 ?_
    have hoff : ∀ᶠ q in 𝓝 p, q ∉ ⋃ j, range fun u => (t j u : E4) := by
      refine (IsCompact.isClosed (isCompact_iUnion fun j => isCompact_range
        (continuous_subtype_val.comp (D.copy.continuous_attach j)))).isOpen_compl.mem_nhds ?_
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨j, u, rfl⟩
      exact (D.offDiscs j u i).ne' (hdisc i hi)
    have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖w s‖ < 1 ∧
        (∀ j, j ≠ i → hollowFun c ε (some j) (γ s) < 0) ∧
        γ s ∉ ⋃ j, range fun u => (t j u : E4) := by
      refine (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      refine ((hwc.norm.continuousAt.eventually_lt continuousAt_const (hw0 ▸ hw1)).and
        (((hγ0 ▸ hγc.continuousAt.tendsto).eventually hothers).and ?_))
      exact (hγ0 ▸ hγc.continuousAt.tendsto).eventually hoff
    filter_upwards [e1, self_mem_nhdsWithin] with s ⟨hs1, hs2, hs3⟩ (hs : 0 < s)
    have hn : ‖γ s‖ = 1 := by
      have h5 := Kirby.Straightening.norm_sq_join
        ((√(1 - ‖w s‖ ^ 2) / ‖Kirby.firstCoord p‖) • Kirby.firstCoord p) (w s)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hz.ne',
        Real.sq_sqrt (by nlinarith [norm_nonneg (w s)])] at h5
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hγ]; linarith)
    have hd : ε < ‖w s - c i‖ := by
      simp only [hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hdisc i hi]
      rw [abs_of_pos (by linarith)]
      nlinarith [D.config.2.1]
    have hlow : ∀ j, hollowFun c ε (some j) (γ s) < 0 := fun j => by
      by_cases hj : j = i
      · subst hj
        simp only [hollowFun, sub_neg, hγ, Kirby.Straightening.secondCoord_join]
        exact pow_lt_pow_left₀ hd D.config.2.1.le two_ne_zero
      · exact hs2 j hj
    have hnone : hollowFun c ε none (γ s) = 0 := by simp [hollowFun, hn]
    have hmem : γ s ∈ hollowBall (range c) ε := (mem_hollowBall_iff D.config.2.1).2 fun b =>
      b.rec hnone.le fun j => (hlow j).le
    refine D.ball_rate_nonneg_of_single hmem hnone (D.sphere_mem_C hmem hn fun j u b _ e =>
      hs3 (mem_iUnion.2 ⟨j, (u, b), e⟩)) fun b hb => ?_
    rcases b with _ | j
    · exact absurd rfl hb
    · exact hlow j

/-- Over the circle of the second disc of a handle the squared second radius has non-negative
rate along the closing flow. -/
theorem side_rate_nonneg {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (hb : ‖q.2‖ = 1) :
    0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) (D.Θ (D.η j q)) := by
  have hopen := (D.ηinv_spec j).isOpen_image
  have key : ∀ q ∈ bidisc, ‖q.1‖ < 1 → ‖q.2‖ = 1 →
      0 ≤ differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) (D.Θ (D.η j q)) := by
    intro q hq ha hb
    have hqU := (D.ηinv_spec j).subset hq
    have hmem := mem_image_of_mem (D.η j) hqU
    have hc : ContinuousAt (D.ηinv j) (D.η j q) :=
      ((D.ηinv_spec j).contMDiffOn_inv.continuousOn _ hmem).continuousAt (hopen.mem_nhds hmem)
    have h0 : D.ηinv j (D.η j q) = q := (D.ηinv_spec j).leftInvOn hqU
    have hmax : ∀ᶠ y in 𝓝 (D.η j q), y ∈ D.C → -D.sideFun j y ≤ -D.sideFun j (D.η j q) := by
      filter_upwards [hopen.mem_nhds hmem,
        hc.fst.norm.eventually_lt continuousAt_const (show ‖(D.ηinv j (D.η j q)).1‖ < 1 by
          rwa [h0])] with y ⟨q', hq', he⟩ hy1 hyC
      subst he
      rw [(D.ηinv_spec j).leftInvOn hq'] at hy1
      simp only [sideFun, (D.ηinv_spec j).leftInvOn hq', h0, hb, one_pow, sub_self, neg_zero,
        neg_nonpos, sub_nonneg]
      by_contra hlt
      have hb' : ‖q'.2‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).1 (not_le.1 hlt)
      exact hb'.ne ((D.handle_mem_C_iff
        ⟨mem_closedBall_zero_iff.2 hy1.le, mem_closedBall_zero_iff.2 hb'.le⟩).1 hyC)
    have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) :=
      ((D.contMDiffOn_sideFun j _ hmem).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
        one_ne_zero
    have h := rate_nonpos_of_mapsTo D.isFlow D.mapsTo_C_self ((D.handle_mem_C_iff hq).2 hb)
      hmd.neg hmax
    have e : differential (𝓡 4) 𝓘(ℝ, ℝ) (-D.sideFun j) (D.η j q) =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) := mfderiv_neg
    rw [e, neg_apply, neg_nonpos] at h
    exact h
  -- at the corner by continuity
  have hq1 : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.1
  have hcurve : ∀ s ∈ Ioo (0 : ℝ) 1, ((1 - s) • q.1, q.2) ∈ bidisc ∧ ‖(1 - s) • q.1‖ < 1 := by
    intro s hs
    have : ‖(1 - s) • q.1‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.2])]
      calc (1 - s) * ‖q.1‖ ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hq1 (by linarith [hs.2])
        _ < 1 := by linarith [hs.1]
    exact ⟨⟨mem_closedBall_zero_iff.2 this.le, hq.2⟩, this⟩
  have hrate := (continuousOn_rate D.contMDiff_Θ hopen (D.contMDiffOn_sideFun j)).continuousAt
    (hopen.mem_nhds (mem_image_of_mem _ ((D.ηinv_spec j).subset hq)))
  have hγ : Tendsto (fun s : ℝ => ((1 - s) • q.1, q.2)) (𝓝[>] 0) (𝓝 q) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using ((((continuous_const.sub continuous_id).smul continuous_const).prodMk
        continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ => ((1 - s) • q.1, q.2)))
  refine ge_of_tendsto (hrate.tendsto.comp
    ((((D.ηinv_spec j).contMDiffAt q hq).continuousAt).tendsto.comp hγ)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact key _ (hcurve s hs).1 (hcurve s hs).2 hb

/-- On the boundary of the second hollow ball every vanishing defining function has non-positive
rate along the closing flow. -/
theorem top_rate_nonpos {p : E4} (hp : p ∈ hollowBall (range D.c') D.ε')
    {a : Option (Fin D.count')} (ha : hollowFun D.c' D.ε' a p = 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.topFun a) (D.k p) (D.Θ (D.k p)) ≤ 0 := by
  have hpU := D.kinv_spec.subset hp
  have hmem := mem_image_of_mem D.k hpU
  refine rate_nonpos_of_mapsTo D.isFlow (fun s hs => fun x hx => interior_subset
    (D.mapsTo_top s hs hx)) (mem_image_of_mem D.k hp)
    (((D.contMDiffOn_topFun a _ hmem).contMDiffAt
      (D.kinv_spec.isOpen_image.mem_nhds hmem)).mdifferentiableAt one_ne_zero)
    (Eventually.of_forall ?_)
  rintro _ ⟨q, hq, rfl⟩
  simp only [topFun, D.kinv_spec.leftInvOn hpU, D.kinv_spec.leftInvOn (D.kinv_spec.subset hq), ha]
  exact (mem_hollowBall_iff D.config'.2.1).1 hq a

end Data

end HandleCalculus.Presentation

end
