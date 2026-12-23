/-
Maps to a symmetric product read from disc models converge with the models.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Ends
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Zeros
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.MapLimit
import Mathlib.Analysis.Convex.Contractible

/-!
# The tautological limit

A map `w` of the disc to a symmetric product is read by a map `f` of the disc to the strip and a
parametrisation `Φ` when over a point of the open strip its points are some fixed ones and the
images of the points at which `f` takes that value.  If disc models converge to a holomorphic one,
the maps they read converge: the points accumulate only in those of the limit, by the behaviour at
the corners, and where the limit has distinct points there is a point near each, as the models take
the values nearby.

## Main definitions

* `FloerTheory.BorderedNice.IsReadBy`: the map read by `f` and `Φ`.

## Main results

* `FloerTheory.BorderedNice.eventually_points_mem`: where the points accumulate.
* `FloerTheory.BorderedNice.tendsto_of_isReadBy`: the convergence.
-/

open Set Filter Topology Metric Complex SymmetricProductSpace
open HeegaardFloer (stripMap stripInv)

noncomputable section

namespace FloerTheory.BorderedNice

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Over the open disc the points of `w` are those of `com` and the images under `Φ` of the points
that `f` takes to the strip coordinate of the point. -/
def IsReadBy (com : Set S) (Φ : ℂ → S) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (f : ℂ → ℂ) : Prop :=
  ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ball (0 : ℂ) 1 → ∀ a, a ∈ points (w z) ↔
    a ∈ com ∨ ∃ ζ ∈ ball (0 : ℂ) 1, stripMap (f ζ) = z ∧ Φ ζ = a

variable {com : Set S} {Φ : ℂ → S} {F : Set ℂ} {g : ℂ → ℝ}

/-- The fixed points are points of a read map at every point of the closed disc. -/
theorem IsReadBy.com_mem [T1Space S]
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {f : ℂ → ℂ}
    (hw : IsReadBy com Φ w f) {a : S} (ha : a ∈ com) (z : closedBall (0 : ℂ) 1) :
    a ∈ points (w z) := by
  by_contra h
  have hev : ∀ᶠ y in 𝓝 z, ∀ b ∈ points (w y), b ∈ ({a}ᶜ : Set S) :=
    w.continuous.continuousAt.eventually ((isOpen_setOf_forall_mem isOpen_compl_singleton).mem_nhds
      fun b hb => fun e => h (by rwa [mem_singleton_iff.1 e] at hb))
  have hne : (𝓝[{y : closedBall (0 : ℂ) 1 | (y : ℂ) ∈ ball (0 : ℂ) 1}] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_subtype, show Subtype.val '' {y : closedBall (0 : ℂ) 1 | (y : ℂ) ∈ ball 0 1} =
        ball 0 1 from (Subtype.image_preimage_coe _ _).trans
          (inter_eq_right.2 ball_subset_closedBall), closure_ball (0 : ℂ) one_ne_zero]
      exact z.2)
  obtain ⟨y, hy, hy'⟩ := ((eventually_mem_nhdsWithin
    (s := {y : closedBall (0 : ℂ) 1 | (y : ℂ) ∈ ball (0 : ℂ) 1})).and
      (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact hy' a ((hw y hy a).2 (.inl ha)) rfl

/-- The strip coordinate of a point of a strip is continuous there. -/
theorem continuousAt_stripMap {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1) : ContinuousAt stripMap c :=
  (FloerAnalysis.StripDisc.contDiffAt_stripMap
    (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hc.1 hc.2) (n := 1)).continuousAt

variable [T2Space S]

/-- **Where the points accumulate.**  Near every point of the closed disc the points of the maps
read by converging models lie near those of the map read by the limit. -/
theorem eventually_points_mem [RegularSpace S] (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hF : F.Finite) (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1) (hF1 : F ⊆ sphere 0 1)
    {ι : Type*} {l : Filter ι} {k : ι → ℝ} (hk : ∀ i, k i ≤ 1 / 4) {f : ι → ℂ → ℂ} {f₀ : ℂ → ℂ}
    (hf : ∀ i, IsDiscModel F g (k i) (f i)) (hc₀ : ContinuousOn f₀ (closedBall 0 1 \ F))
    (hre₀ : ∀ ζ ∈ ball (0 : ℂ) 1, (f₀ ζ).re ∈ Ioo (0 : ℝ) 1)
    (hlim : TendstoLocallyUniformlyOn f f₀ l (closedBall 0 1 \ F))
    {σ : ℂ → ℝ} (hσ : ∀ p ∈ F, σ p = 1 ∨ σ p = -1)
    (hend : ∀ i, ∀ p ∈ F, IsEndAt (f i) (σ p) p)
    (hend₀ : ∀ p ∈ F, ∀ M, ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p, σ p * (f₀ z).im < M)
    {w : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {w₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hw : ∀ i, IsReadBy com Φ (w i) (f i)) (hw₀ : IsReadBy com Φ w₀ f₀)
    (hcorner : ∀ p ∈ F, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -(σ p) * I →
      Φ p ∈ points (w₀ z))
    (z₀ : closedBall (0 : ℂ) 1) {O : Set S} (hO : IsOpen O) (hzO : ∀ a ∈ points (w₀ z₀), a ∈ O) :
    ∀ᶠ b in l ×ˢ 𝓝 z₀, ∀ a ∈ points (w b.1 b.2), a ∈ O := by
  classical
  -- a closed neighbourhood of the points inside `O`
  obtain ⟨O', hO', hzO', hcl⟩ : ∃ O' : Set S, IsOpen O' ∧ (∀ a ∈ points (w₀ z₀), a ∈ O') ∧
      closure O' ⊆ O := by
    choose! N hN hNc hNO using fun a (ha : a ∈ {a | a ∈ points (w₀ z₀)}) =>
      exists_mem_nhds_isClosed_subset (hO.mem_nhds (hzO a ha))
    refine ⟨⋃ a ∈ (points (w₀ z₀)).toFinset, interior (N a),
      isOpen_biUnion fun _ _ => isOpen_interior, fun a ha => mem_biUnion
        (Multiset.mem_toFinset.2 ha) (mem_interior_iff_mem_nhds.2 (hN a ha)), ?_⟩
    exact (closure_minimal (iUnion₂_mono fun a _ => interior_subset)
      ((Finset.finite_toSet _).isClosed_biUnion fun a ha =>
        hNc a (Multiset.mem_toFinset.1 ha))).trans
      (iUnion₂_subset fun a ha => hNO a (Multiset.mem_toFinset.1 ha))
  -- it suffices to look at the open disc
  suffices h : ∀ᶠ b in l ×ˢ 𝓝 z₀, (b.2 : ℂ) ∈ ball (0 : ℂ) 1 →
      ∀ a ∈ points (w b.1 b.2), a ∈ O' by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
    refine eventually_prod_iff.2 ⟨P, hP, _, hQ.eventually_nhds, fun {i} hi {y} hy a ha => ?_⟩
    refine hcl ?_
    have hclosed := (isClosed_setOf_forall_mem (d := d) (isClosed_closure (s := O'))).preimage
      (w i).continuous
    have hmem : y ∈ closure {x : closedBall (0 : ℂ) 1 | Q x ∧ (x : ℂ) ∈ ball (0 : ℂ) 1} := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      have hy' : y ∈ closure {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ ball (0 : ℂ) 1} := by
        rw [closure_subtype, show Subtype.val '' {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ ball 0 1} =
          ball 0 1 from (Subtype.image_preimage_coe _ _).trans
            (inter_eq_right.2 ball_subset_closedBall), closure_ball (0 : ℂ) one_ne_zero]
        exact y.2
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 hy' _ (inter_mem hU hy)
      exact ⟨x, hx.1, hx.2, hx'⟩
    have hsub : {x : closedBall (0 : ℂ) 1 | Q x ∧ (x : ℂ) ∈ ball (0 : ℂ) 1} ⊆
        w i ⁻¹' {M | ∀ b ∈ points M, b ∈ closure O'} := fun x hx b hb =>
      subset_closure (hPQ hi hx.1 hx.2 b hb)
    exact closure_minimal hsub hclosed hmem a ha
  by_contra hbad
  rw [not_eventually] at hbad
  set B := {b : ι × closedBall (0 : ℂ) 1 | (b.2 : ℂ) ∈ ball (0 : ℂ) 1 ∧
    ∃ a ∈ points (w b.1 b.2), a ∉ O'}
  have hfreq : ∃ᶠ b in l ×ˢ 𝓝 z₀, b ∈ B := hbad.mono fun b hb => by
    simpa [B, and_comm] using hb
  have : NeBot ((l ×ˢ 𝓝 z₀) ⊓ 𝓟 B) := frequently_mem_iff_neBot.1 hfreq
  set 𝒰 := Ultrafilter.of ((l ×ˢ 𝓝 z₀) ⊓ 𝓟 B)
  have h𝒰 : (𝒰 : Filter (ι × closedBall (0 : ℂ) 1)) ≤ (l ×ˢ 𝓝 z₀) ⊓ 𝓟 B := Ultrafilter.of_le _
  have hB : ∀ᶠ b in (𝒰 : Filter (ι × closedBall (0 : ℂ) 1)), b ∈ B :=
    h𝒰.trans inf_le_right (mem_principal_self B)
  have hz : Tendsto (fun b : ι × closedBall (0 : ℂ) 1 => b.2) 𝒰 (𝓝 z₀) :=
    tendsto_snd.mono_left (h𝒰.trans inf_le_left)
  have hfst : Tendsto (fun b : ι × closedBall (0 : ℂ) 1 => b.1) 𝒰 l :=
    tendsto_fst.mono_left (h𝒰.trans inf_le_left)
  -- the preimages in the disc
  have hex : ∀ b : ι × closedBall (0 : ℂ) 1, ∃ ζ : ℂ, b ∈ B → ζ ∈ ball (0 : ℂ) 1 ∧
      stripMap (f b.1 ζ) = b.2 ∧ Φ ζ ∉ O' := fun b => by
    by_cases hb : b ∈ B
    · obtain ⟨hbb, a, ha, haO⟩ := hb
      rcases (hw b.1 b.2 hbb a).1 ha with hcom | ⟨ζ, hζ, h1, rfl⟩
      · exact absurd (hzO' a (hw₀.com_mem hcom z₀)) haO
      · exact ⟨ζ, fun _ => ⟨hζ, h1, haO⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose ζ hζ using hex
  obtain ⟨ζ₀, hζ₀, hlimζ⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map ζ)
    (le_principal_iff.2 (hB.mono fun b hb => ball_subset_closedBall (hζ b hb).1))
  have hζt : Tendsto ζ 𝒰 (𝓝[ball 0 1] ζ₀) := tendsto_nhdsWithin_iff.2
    ⟨hlimζ, hB.mono fun b hb => (hζ b hb).1⟩
  have hout : Φ ζ₀ ∉ O' := by
    refine hO'.isClosed_compl.mem_of_tendsto
      (((hΦ ζ₀ hζ₀).tendsto).comp (hζt.mono_right (nhdsWithin_mono _ ball_subset_closedBall)))
      (hB.mono fun b hb => (hζ b hb).2.2)
  have hzt : Tendsto (fun b : ι × closedBall (0 : ℂ) 1 => stripMap (f b.1 (ζ b))) 𝒰
      (𝓝 (z₀ : ℂ)) :=
    ((continuous_subtype_val.tendsto z₀).comp hz).congr' (hB.mono fun b hb => (hζ b hb).2.1.symm)
  refine hout (hzO' _ ?_)
  by_cases hζF : ζ₀ ∈ F
  · -- at a corner the value is the end
    refine hcorner ζ₀ hζF z₀ ?_
    refine tendsto_nhds_unique hzt (tendsto_def.2 fun N hN => ?_)
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → σ ζ₀ * c.im < -R →
        stripMap c ∈ N := by
      rcases hσ ζ₀ hζF with h | h <;> rw [h] at hN ⊢
      · obtain ⟨R, hR⟩ := FloerAnalysis.StripDisc.exists_forall_stripMap_mem_bot
          (W := N) (by simpa using hN)
        exact ⟨R, fun c hc hlt => hR c hc (by linarith)⟩
      · obtain ⟨R, hR⟩ := FloerAnalysis.StripDisc.exists_forall_stripMap_mem_top
          (W := N) (by simpa using hN)
        exact ⟨R, fun c hc hlt => hR c hc (by linarith)⟩
    have hev := (hfst.prodMk hζt).eventually (eventually_im_lt_of_tendsto hF hg01 hk hf hlim
      (mem_sphere_zero_iff_norm.1 (hF1 hζF)) (hσ ζ₀ hζF) (fun i => hend i ζ₀ hζF) (M := -R)
      (hend₀ ζ₀ hζF _))
    filter_upwards [hev, hB] with b hb hbB
    exact hR _ ((hf b.1).re_mem _ (hζ b hbB).1) hb
  · -- elsewhere it is the value of the limit
    have hS : ζ₀ ∈ closedBall (0 : ℂ) 1 \ F := ⟨hζ₀, hζF⟩
    have hfin : ∀ᶠ b in (𝒰 : Filter (ι × closedBall (0 : ℂ) 1)),
        ζ b ∈ closedBall (0 : ℂ) 1 \ F := hB.mono fun b hb => ⟨ball_subset_closedBall (hζ b hb).1,
      fun h => (mem_ball_zero_iff.1 (hζ b hb).1).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩
    have hζS : Tendsto ζ 𝒰 (𝓝[closedBall 0 1 \ F] ζ₀) := tendsto_nhdsWithin_iff.2 ⟨hlimζ, hfin⟩
    have hval : Tendsto (fun b : ι × closedBall (0 : ℂ) 1 => f b.1 (ζ b)) 𝒰 (𝓝 (f₀ ζ₀)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨N, hN, hNu⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim (ε / 2) (half_pos hε) ζ₀ hS
      filter_upwards [hfst.eventually hNu, hζS.eventually hN,
        ((hc₀ ζ₀ hS).tendsto.comp hζS).eventually (ball_mem_nhds _ (half_pos hε))] with b h1 h2 h3
      have h4 := dist_triangle (f b.1 (ζ b)) (f₀ (ζ b)) (f₀ ζ₀)
      rw [dist_comm (f b.1 (ζ b)) (f₀ (ζ b))] at h4
      simp only [Function.comp_apply] at h3
      linarith [h1 _ h2]
    have hc : (f₀ ζ₀).re ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto
      ((continuous_re.tendsto _).comp hval) (hB.mono fun b hb => (hf b.1).re_mem _ (hζ b hb).1)
    have hz₀ : (z₀ : ℂ) = stripMap (f₀ ζ₀) :=
      tendsto_nhds_unique hzt ((continuousAt_stripMap hc).tendsto.comp hval)
    -- approach by points of the open disc
    by_contra hnot
    obtain ⟨U, U', hU, hU', hsU, hxU', hdisj⟩ :=
      (Multiset.finite_toSet (points (w₀ z₀))).isCompact.separation_of_notMem hnot
    have hev : ∀ᶠ y in 𝓝 z₀, ∀ a ∈ points (w₀ y), a ∈ U :=
      w₀.continuous.continuousAt.eventually ((isOpen_setOf_forall_mem hU).mem_nhds hsU)
    have : NeBot (𝓝[ball (0 : ℂ) 1] ζ₀) := mem_closure_iff_nhdsWithin_neBot.1
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hζ₀)
    have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ F := fun y hy => ⟨ball_subset_closedBall hy,
      fun h => (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩
    let π' : ℂ → closedBall (0 : ℂ) 1 := fun y =>
      if h : y ∈ closedBall (0 : ℂ) 1 then ⟨y, h⟩ else z₀
    have hy : ∀ y ∈ ball (0 : ℂ) 1, (π' (stripMap (f₀ y)) : ℂ) = stripMap (f₀ y) ∧
        stripMap (f₀ y) ∈ ball (0 : ℂ) 1 := fun y hy => by
      have := FloerAnalysis.StripDisc.stripMap_mem_ball (hre₀ y hy)
      exact ⟨by simp only [π']; rw [dif_pos (ball_subset_closedBall this)], this⟩
    have htend : Tendsto (fun y => π' (stripMap (f₀ y))) (𝓝[ball 0 1] ζ₀) (𝓝 z₀) := by
      refine tendsto_subtype_rng.2 (Tendsto.congr'
        (eventually_mem_nhdsWithin.mono fun y hy' => (hy y hy').1.symm) ?_)
      rw [hz₀]
      exact (continuousAt_stripMap hc).tendsto.comp ((hc₀ ζ₀ hS).tendsto.mono_left
        (nhdsWithin_mono _ hball))
    obtain ⟨y, hy1, hy2, hy3⟩ := ((eventually_mem_nhdsWithin (s := ball (0 : ℂ) 1)).and
      ((htend.eventually hev).and (((hΦ ζ₀ hζ₀).tendsto.mono_left
        (nhdsWithin_mono _ ball_subset_closedBall)).eventually
        (hU'.mem_nhds hxU')))).exists
    exact disjoint_right.1 hdisj hy3 (hy2 _ ((hw₀ _ (by rw [(hy y hy1).1]; exact (hy y hy1).2) _).2
      (.inr ⟨y, hy1, (hy y hy1).1.symm, rfl⟩)))

/-- A holomorphic model takes no value on the small circles about a point at which it takes it. -/
theorem exists_radius_ne {f₀ : ℂ → ℂ} (hd : DifferentiableOn ℂ f₀ (ball 0 1)) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) (hne : f₀ w₁ ≠ f₀ w₂) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) {N : Set ℂ} (hN : N ∈ 𝓝 ζ) :
    ∃ r > 0, closedBall ζ r ⊆ N ∩ ball 0 1 ∧ ∀ z ∈ sphere ζ r, f₀ z ≠ f₀ ζ := by
  have han := (hd.analyticOnNhd isOpen_ball).sub (analyticOnNhd_const (v := f₀ ζ))
  have hiso : ∀ᶠ z in 𝓝[≠] ζ, f₀ z ≠ f₀ ζ := by
    rcases (han ζ hζ).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hζ h
      exact absurd ((sub_eq_zero.1 (heq hw₁)).trans (sub_eq_zero.1 (heq hw₂)).symm) hne
    · exact h.mono fun z hz e => hz (sub_eq_zero.2 e)
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_mem_set.2 (inter_mem hN (isOpen_ball.mem_nhds hζ))).and
      (eventually_nhdsWithin_iff.1 hiso))
  exact ⟨R, hR, fun z hz => (hsub hz).1, fun z hz =>
    (hsub (sphere_subset_closedBall hz)).2 fun e => hR.ne' (by
      rw [mem_singleton_iff.1 e, mem_sphere, dist_self] at hz; exact hz.symm)⟩

/-- **The convergence.** -/
theorem tendsto_of_isReadBy [RegularSpace S] (hΦ : ContinuousOn Φ (closedBall 0 1))
    (hF : F.Finite) (hg01 : ∀ z ∈ sphere (0 : ℂ) 1 \ F, g z = 0 ∨ g z = 1) (hF1 : F ⊆ sphere 0 1)
    {ι : Type*} {l : Filter ι} {k : ι → ℝ} (hk : ∀ i, k i ≤ 1 / 4) {f : ι → ℂ → ℂ} {f₀ : ℂ → ℂ}
    (hf : ∀ i, IsDiscModel F g (k i) (f i)) (hd₀ : DifferentiableOn ℂ f₀ (ball 0 1))
    (hc₀ : ContinuousOn f₀ (closedBall 0 1 \ F)) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) 1)
    (hw₂ : w₂ ∈ ball (0 : ℂ) 1) (hne : f₀ w₁ ≠ f₀ w₂)
    (hre₀ : ∀ ζ ∈ ball (0 : ℂ) 1, (f₀ ζ).re ∈ Ioo (0 : ℝ) 1)
    (hlim : TendstoLocallyUniformlyOn f f₀ l (closedBall 0 1 \ F))
    {σ : ℂ → ℝ} (hσ : ∀ p ∈ F, σ p = 1 ∨ σ p = -1)
    (hend : ∀ i, ∀ p ∈ F, IsEndAt (f i) (σ p) p)
    (hend₀ : ∀ p ∈ F, ∀ M, ∀ᶠ z in 𝓝[closedBall 0 1 \ F] p, σ p * (f₀ z).im < M)
    {w : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {w₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hw : ∀ i, IsReadBy com Φ (w i) (f i)) (hw₀ : IsReadBy com Φ w₀ f₀)
    (hcorner : ∀ p ∈ F, ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -(σ p) * I →
      Φ p ∈ points (w₀ z))
    (hdense : Dense {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1 ∧ (points (w₀ z)).Nodup}) :
    Tendsto w l (𝓝 w₀) := by
  classical
  have hsub := eventually_points_mem hΦ hF hg01 hF1 hk hf hc₀ hre₀ hlim hσ hend hend₀ hw hw₀
    hcorner
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  refine tendsto_of_points_mem hdense (fun z ⟨hz, hnd⟩ => ?_) fun p O hO hpO => hsub p hO hpO
  refine tendsto_def.2 fun U hU => ?_
  obtain ⟨W, hW, hWd, hWU⟩ := mem_of_countP_eq hU
  have h1 : ∀ᶠ i in l, ∀ x ∈ points (w i z),
      x ∈ ⋃ a ∈ {a | a ∈ points (w₀ z)}, W a := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hsub z
      (isOpen_biUnion fun a ha => (hW a ha).1) fun a ha =>
        mem_biUnion (show a ∈ {a | a ∈ points (w₀ z)} from ha) (hW a ha).2)
    exact hP.mono fun i hi => hPQ hi hQ.self_of_nhds
  have h2 : ∀ᶠ i in l, ∀ a ∈ (points (w₀ z)).toFinset, ∃ x ∈ points (w i z), x ∈ W a := by
    refine (Finset.eventually_all _).2 fun a ha => ?_
    rw [Multiset.mem_toFinset] at ha
    rcases (hw₀ z hz a).1 ha with hcom | ⟨ζ, hζ, hval, rfl⟩
    · exact Eventually.of_forall fun i => ⟨a, (hw i).com_mem hcom z, (hW a ha).2⟩
    · have hN : Φ ⁻¹' W (Φ ζ) ∈ 𝓝 ζ :=
        (hΦ.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hζ)
          ball_subset_closedBall)).preimage_mem_nhds ((hW _ ha).1.mem_nhds (hW _ ha).2)
      obtain ⟨r, hr, hrsub, hrne⟩ := exists_radius_ne hd₀ hw₁ hw₂ hne hζ hN
      have hball : closedBall ζ r ⊆ closedBall 0 1 \ F := fun y hy =>
        ⟨ball_subset_closedBall (hrsub hy).2, fun h =>
          (mem_ball_zero_iff.1 (hrsub hy).2).ne (mem_sphere_zero_iff_norm.1 (hF1 h))⟩
      filter_upwards [eventually_exists_apply_eq (fun i => (hf i).contDiffOn)
        (fun i => ((hf i).mono (hk i)).almost) hr (fun y hy => (hrsub hy).2)
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
          (isCompact_closedBall ζ r)).1 (hlim.mono hball)) (hc₀.mono hball) rfl hrne]
        with i ⟨y, hy, hy'⟩
      exact ⟨Φ y, (hw i z hz _).2 (.inr ⟨y, (hrsub (ball_subset_closedBall hy)).2,
        by rw [hy', hval], rfl⟩), (hrsub (ball_subset_closedBall hy)).1⟩
  filter_upwards [h1, h2] with i hi hi'
  refine hWU _ (fun x hx => ?_) fun a ha _ => countP_eq_of_nodup hnd hWd
    (fun b hb => hi' b (Multiset.mem_toFinset.2 hb)) (fun b hb => (hW b hb).2) ha
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hi x hx)
  exact ⟨a, ha, hxa⟩

end FloerTheory.BorderedNice
