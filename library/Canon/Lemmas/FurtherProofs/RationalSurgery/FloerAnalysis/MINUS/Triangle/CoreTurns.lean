/-
Turns of maps to the circle between the vertices of maps of the disc that converge inside.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndTurns

/-!
# Turns between the vertices

Maps of the disc converge in the open disc off finitely many points to a map `U`, and near
vertices their angles for given maps to the circle increase as along chains of discs that join the
values of `U` there to theirs.  The difference of an angle of the maps and one of `U` is then, on a
path between two points far out near two vertices, close to one multiple of `2π`.  So at all
vertices it is one number, after the increases along the chains are taken off.

## Main results

* `FloerAnalysis.Bubble.tendstoLocallyUniformlyOn_ball_of_strip`: from the strip to the disc.
* `FloerAnalysis.Bubble.eventually_abs_angle_sub_lt`: the difference between two points.
* `FloerAnalysis.Bubble.HasEndTurns.exists_deep_point`: the difference far out near a vertex.
* `FloerAnalysis.Bubble.HasEndTurns.eventually_end_eq`: the difference at two vertices.
* `FloerAnalysis.Bubble.HasEndTurns.eventually_end_eq_moved`: the same at moving vertices.
-/

open Complex Filter Set Metric Topology HeegaardFloer
open scoped Real Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis _root_.FloerAnalysis.Bubble
open FurtherProofs.RationalSurgery

/-- Maps of the disc that converge in the chart of the strip off a set `B` converge in the open
disc off the image of `B`. -/
theorem tendstoLocallyUniformlyOn_ball_of_strip {X W : Type*} [TopologicalSpace X]
    [UniformSpace W] {e : X → W} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {U : C(closedBall (0 : ℂ) 1, X)} {B : Set (ℝ × ℝ)}
    (hlim : TendstoLocallyUniformlyOn (fun n p => e (cornerForm 1 (diskExtension (u n)) p))
      (fun p => e (cornerForm 1 (diskExtension U) p)) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B ∪ {0}))) :
    TendstoLocallyUniformlyOn (fun n z => e (diskExtension (u n) z))
      (fun z => e (diskExtension U z)) atTop
      (ball 0 1 \ (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ -I ∧ z ≠ I := fun z hz =>
    ⟨fun h => by simp [h] at hz, fun h => by simp [h] at hz⟩
  have hre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (stripInv z).re ∧ (stripInv z).re < 1 := fun z hz =>
    ⟨re_stripInv_pos (mem_ball_zero_iff.1 hz), re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩
  have hinv : ∀ z ∈ ball (0 : ℂ) 1,
      stripMap (((stripInv z).re : ℂ) + (stripInv z).im * I) = z := fun z hz => by
    rw [re_add_im, stripMap_stripInv_of_ne (mem_ball_zero_iff.1 hz).le (hne z hz).1 (hne z hz).2]
  have h := hlim.comp (t := ball 0 1 \ (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) '' B)
    (fun z => ((stripInv z).re, (stripInv z).im))
    (fun z ⟨hz, hzB⟩ => ⟨⟨⟨(hre z hz).1.le, (hre z hz).2.le⟩, mem_univ _⟩, fun hp =>
      hp.elim (fun hp => hzB ⟨_, hp, hinv z hz⟩)
        fun hp => (hre z hz).1.ne' (congrArg Prod.fst hp)⟩)
    ((continuous_re.prodMk continuous_im).comp_continuousOn (continuousOn_stripInv.mono
      fun z hz => ⟨ball_subset_closedBall hz.1, fun hv => hv.elim (hne z hz.1).1
        (hne z hz.1).2⟩))
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, X)), ∀ z ∈ ball (0 : ℂ) 1,
      cornerForm 1 (diskExtension f) ((stripInv z).re, (stripInv z).im) = diskExtension f z :=
    fun f z hz => by rw [cornerForm, discChart, one_mul, hinv z hz]
  exact (h.congr fun n z hz => by simp only [Function.comp_apply, hval _ z hz.1]).congr_right
    fun z hz => by simp only [Function.comp_apply, hval _ z hz.1]

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {U : C(closedBall (0 : ℂ) 1, X)}
  {r r' : ℂ} {σ σ' : ℝ} {m m' : ℕ} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}
  {v' : Fin m' → C(closedBall (0 : ℂ) 1, X)} {p : Fin (m + 1) → X} {p' : Fin (m' + 1) → X}
  {F : Set ℂ}

/-- **Far out.**  Far enough out in the middle of the chart turned by `r`, in the direction `σ`,
the points are in the open disc off `F` and an angle is less than a quarter turn from its value at
the vertex. -/
theorem eventually_exists_far_point (L : C(closedBall (0 : ℂ) 1, ℝ)) (hr : ‖r‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) (hF : F.Finite) :
    ∀ᶠ R in atTop, ∃ z : closedBall (0 : ℂ) 1,
      (z : ℂ) = discChart r (((1 / 2 : ℝ) : ℂ) + (σ * R : ℝ) * I) ∧ (z : ℂ) ∈ ball 0 1 \ F ∧
      ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → |L z - L V| < π / 2 := by
  let V₀ : closedBall (0 : ℂ) 1 := ⟨r * (σ * I), by
    rw [mem_closedBall_zero_iff, norm_mul, hr]
    rcases hσ with rfl | rfl <;> simp⟩
  let pt : ℝ → closedBall (0 : ℂ) 1 := fun R =>
    ⟨discChart r (((1 / 2 : ℝ) : ℂ) + (σ * R : ℝ) * I),
      mem_closedBall_zero_iff.2 (norm_discChart_le hr (by simp; norm_num))⟩
  have hlim : Tendsto pt atTop (𝓝 V₀) := by
    rw [tendsto_subtype_rng]
    show Tendsto (fun R : ℝ => discChart r (((1 / 2 : ℝ) : ℂ) + (σ * R : ℝ) * I)) atTop
      (𝓝 (r * (σ * I)))
    rcases hσ with rfl | rfl
    · rw [ofReal_one, one_mul]
      refine (tendsto_discChart_atTop r).comp (tendsto_comap_iff.2 ?_)
      exact tendsto_id.congr fun t => by simp
    · rw [ofReal_neg, ofReal_one, neg_one_mul]
      refine (tendsto_discChart_atBot r).comp (tendsto_comap_iff.2 ?_)
      exact tendsto_neg_atTop_atBot.congr fun t => by simp
  have hin : ∀ R, (pt R : ℂ) ∈ ball 0 1 := fun R =>
    mem_ball_zero_iff.2 (norm_discChart_lt hr (by simp; norm_num))
  filter_upwards [(((L.continuous.tendsto V₀).comp hlim).sub_const (L V₀)).abs.eventually_lt_const
      (u := π / 2) (by simpa using div_pos Real.pi_pos two_pos),
    (tendsto_subtype_rng.1 hlim).eventually ((hF.inter_of_left (ball 0 1)).isClosed
      |>.isOpen_compl.mem_nhds fun hmem => by
        have h1 : ‖(V₀ : ℂ)‖ < 1 := mem_ball_zero_iff.1 hmem.2
        simp only [V₀, norm_mul, hr] at h1
        rcases hσ with rfl | rfl <;> simp at h1)] with R hangle hoff
  exact ⟨pt R, rfl, ⟨hin R, fun hmem => hoff ⟨hmem, hin R⟩⟩, fun V hV =>
    (Subtype.ext hV : V = V₀) ▸ hangle⟩

/-- **Far out near a vertex.**  If the discs join the value of `U` at the vertex to those of
the maps, then at some point of the open disc off `F` near the vertex the difference of the angles
is eventually less than a half turn from the difference at the vertex less the increases, and this
is a multiple of `2π`. -/
theorem HasEndTurns.exists_deep_point (hv : HasEndTurns h r σ u v) (hr : ‖r‖ = 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hp : ∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ)
    (hV : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) →
      σ = 1 ∧ U V = p 0 ∧ (∀ n, u n V = p (Fin.last m)) ∨
        σ = -1 ∧ U V = p (Fin.last m) ∧ ∀ n, u n V = p 0)
    (hF : F.Finite) (i : κ) :
    ∃ a : closedBall (0 : ℂ) 1, (a : ℂ) ∈ ball 0 1 \ F ∧ ∀ᶠ n in atTop,
      ∀ Θ ΘU : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = h i (u n z)) → (∀ z, Circle.exp (ΘU z) = h i (U z)) →
      ∀ Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ' j z) = h i (v j z)) →
      ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → ∃ k : ℤ,
        Θ V - ΘU V - σ * ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) =
          k * (2 * π) ∧ |Θ a - ΘU a - k * (2 * π)| < π := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨R₀, hR₀⟩ := hv
  obtain ⟨L, hL⟩ := exists_angle_closedBall ((h i).comp U)
  let V₀ : closedBall (0 : ℂ) 1 := ⟨r * (σ * I), by
    rw [mem_closedBall_zero_iff, norm_mul, hr]
    rcases hσ with rfl | rfl <;> simp⟩
  obtain ⟨R, hR, z, hz, hzF, hangle⟩ :=
    ((eventually_ge_atTop R₀).and (eventually_exists_far_point L hr hσ hF)).exists
  refine ⟨z, hzF, ?_⟩
  filter_upwards [hR₀ i R hR] with n hn Θ ΘU hΘ hΘU Θ' hΘ' V hVV
  obtain rfl : V = V₀ := Subtype.ext hVV
  set S := ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) with hS
  -- the increases join the value of `U` to that of the map
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Θ V₀ - σ * S = ΘU V₀ + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    have hend : ∀ L, Circle.exp L = h i (p 0) →
        Circle.exp (L + S) = h i (p (Fin.last m)) := fun L hL => by
      obtain ⟨C, -, hC, -, hlast⟩ := exists_gap_lifts (z := fun j => h i (p j))
        (fun j => by rw [hΘ', (hp j).1]) (fun j => by rw [hΘ', (hp j).2]) hL
      rw [hS, ← hlast, hC]
    rcases hV V₀ rfl with ⟨rfl, hU₀, hu₀⟩ | ⟨rfl, hU₀, hu₀⟩
    · rw [one_mul, Circle.exp_sub, hΘ, hu₀ n, ← hend (ΘU V₀) (by rw [hΘU, hU₀]),
        ← Circle.exp_sub, add_sub_cancel_right]
    · rw [neg_one_mul, sub_neg_eq_add, hend (Θ V₀) (by rw [hΘ, hu₀ n]), hΘU, hU₀]
  refine ⟨k, by linarith, ?_⟩
  have h1 := hn Θ hΘ Θ' hΘ' V₀ z rfl (1 / 2) ⟨by norm_num, by norm_num⟩ hz
  have h2 := sub_eq_sub_of_exp_eq ΘU.continuous L.continuous
    (fun z => (hΘU z).trans (hL z).symm) z V₀
  have hangle := hangle V₀ rfl
  rw [← hS] at h1
  rw [abs_lt] at h1 hangle ⊢
  constructor <;> linarith [h1.1, h1.2, hangle.1, hangle.2]

/-- **Between two points.**  When the maps converge in the open disc off `F` to `U`, the
difference of their angles, if less than three quarters of a turn from a multiple of `2π` at one
moving point there, is eventually less than a quarter turn from the same multiple at another. -/
theorem eventually_abs_angle_sub_lt [CompactSpace X] {W : Type*} [MetricSpace W] {e : X → W}
    (he : IsEmbedding e) [Finite κ] {a b : ℕ → closedBall (0 : ℂ) 1}
    {a₀ b₀ : closedBall (0 : ℂ) 1} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hca : (a₀ : ℂ) ∈ ball 0 1 \ F) (hcb : (b₀ : ℂ) ∈ ball 0 1 \ F) (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (diskExtension (u n) z))
      (fun z => e (diskExtension U z)) atTop (ball 0 1 \ F)) (i : κ) :
    ∀ᶠ n in atTop, ∀ Θ ΘU : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = h i (u n z)) → (∀ z, Circle.exp (ΘU z) = h i (U z)) → ∀ k : ℤ,
      |Θ (a n) - ΘU (a n) - k * (2 * π)| < 3 * π / 2 →
      |Θ (b n) - ΘU (b n) - k * (2 * π)| < π / 2 := by
  obtain ⟨ρ, hρ, hclose⟩ := exists_radius_dist_lt he h
  -- a path between the two points, and balls at its ends
  have hopen : IsOpen (ball (0 : ℂ) 1 \ F) := isOpen_ball.sdiff hF.isClosed
  obtain ⟨εa, hεa, hBa⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hca)
  obtain ⟨εb, hεb, hBb⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hcb)
  have hconn : IsPreconnected (ball (0 : ℂ) 1 \ F) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; norm_num) isOpen_ball (convex_ball 0 1).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint' x) hF
  obtain ⟨γ, hγ⟩ :=
    (hopen.isConnected_iff_isPathConnected.1 ⟨⟨_, hca⟩, hconn⟩).joinedIn _ hca _ hcb
  set K := closedBall (a₀ : ℂ) εa ∪ range γ ∪ closedBall (b₀ : ℂ) εb with hKdef
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).union (isCompact_range γ.continuous)).union
      (isCompact_closedBall _ _)
  have hKF : K ⊆ ball 0 1 \ F := union_subset (union_subset hBa (range_subset_iff.2 hγ)) hBb
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hlim.mono hKF)) ρ hρ,
    (tendsto_subtype_rng.1 ha).eventually (closedBall_mem_nhds _ hεa),
    (tendsto_subtype_rng.1 hb).eventually (closedBall_mem_nhds _ hεb)]
    with n hn hina hinb Θ ΘU hΘ hΘU k hk
  let D : closedBall (0 : ℂ) 1 → ℝ := fun z => Θ z - ΘU z - k * (2 * π)
  have hcos : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ K → 0 < Real.cos (D z) := fun z hz => by
    rw [Real.cos_sub_int_mul_two_pi]
    refine cos_sub_pos_of_dist ?_
    rw [hΘ, hΘU]
    refine hclose i _ _ ?_
    have h' := hn z hz
    rw [diskExtension, dif_pos z.2, diskExtension, dif_pos z.2, dist_comm] at h'
    exact h'
  have hstep : ∀ (x y : closedBall (0 : ℂ) 1) (δ : Path (x : ℂ) y), range δ ⊆ K → |D x| < π →
      |D y| < π / 2 := fun x y δ hδ hx => by
    let pt : ℝ → closedBall (0 : ℂ) 1 := fun t => ⟨δ.extend t,
      ball_subset_closedBall (hKF (hδ (mem_range_self (projIcc 0 1 zero_le_one t)))).1⟩
    have hpt : Continuous pt := Continuous.subtype_mk δ.continuous_extend _
    have h0 : pt 0 = x := Subtype.ext δ.extend_zero
    have h1 : pt 1 = y := Subtype.ext δ.extend_one
    have hnear := abs_lt_of_cos_pos (D := fun t => D (pt t)) isPreconnected_Icc
      (((Θ.continuous.comp hpt).sub (ΘU.continuous.comp hpt)).sub continuous_const).continuousOn
      (fun t _ => hcos _ (hδ (mem_range_self (projIcc 0 1 zero_le_one t))))
      (left_mem_Icc.2 zero_le_one) (by simpa [h0] using hx) (right_mem_Icc.2 zero_le_one)
    simpa [h1] using hnear
  have hsegment : ∀ {c : ℂ} {ε : ℝ}, closedBall c ε ⊆ K → ∀ x y, x ∈ closedBall c ε →
      y ∈ closedBall c ε → range (Path.segment x y) ⊆ K := fun hs x y hx hy => by
    rw [Path.range_segment]
    exact ((convex_closedBall _ _).segment_subset hx hy).trans hs
  -- within three quarters of a turn a positive cosine keeps within a half
  have hstart : |D (a n)| < π := by
    by_contra hge
    refine (hcos _ (Or.inl (Or.inl hina))).not_ge ?_
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos, not_lt.1 hge])
      (hk.le.trans (by linarith))
  have h₁ := hstep (a n) a₀ (Path.segment _ _)
    (hsegment (fun z hz => Or.inl (Or.inl hz)) _ _ hina (mem_closedBall_self hεa.le)) hstart
  have h₂ := hstep a₀ b₀ γ (fun z hz => Or.inl (Or.inr hz))
    (h₁.trans (by linarith [Real.pi_pos]))
  exact hstep b₀ (b n) (Path.segment _ _)
    (hsegment (fun z hz => Or.inr hz) _ _ (mem_closedBall_self hεb.le) hinb)
    (h₂.trans (by linarith [Real.pi_pos]))

/-- **Two vertices, moved.**  When the maps converge in the open disc off `F` to `U` and the two
vertices are read through self-maps of the disc that converge to injective ones keeping the open
disc, the difference of the angles at the moved vertices, less the increases along the chains, is
eventually one number. -/
theorem HasEndTurns.eventually_end_eq_moved [CompactSpace X] {W : Type*} [MetricSpace W]
    {e : X → W} (he : IsEmbedding e) [Finite κ]
    {M M' : ℕ → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    {M₀ M₀' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hM : Tendsto M atTop (𝓝 M₀)) (hM' : Tendsto M' atTop (𝓝 M₀'))
    (hinj : Function.Injective M₀) (hinj' : Function.Injective M₀')
    (hball : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ‖(M₀ z : ℂ)‖ < 1)
    (hball' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ‖(M₀' z : ℂ)‖ < 1)
    (hv : HasEndTurns h r σ (fun n => (u n).comp (M n)) v)
    (hv' : HasEndTurns h r' σ' (fun n => (u n).comp (M' n)) v')
    (hr : ‖r‖ = 1) (hr' : ‖r'‖ = 1) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hp : ∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ)
    (hp' : ∀ j, v' j StripPath.bottomPoint = p' j.castSucc ∧ v' j StripPath.topPoint = p' j.succ)
    (hV : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) →
      σ = 1 ∧ U (M₀ V) = p 0 ∧ (∀ n, u n (M n V) = p (Fin.last m)) ∨
        σ = -1 ∧ U (M₀ V) = p (Fin.last m) ∧ ∀ n, u n (M n V) = p 0)
    (hV' : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r' * (σ' * I) →
      σ' = 1 ∧ U (M₀' V) = p' 0 ∧ (∀ n, u n (M' n V) = p' (Fin.last m')) ∨
        σ' = -1 ∧ U (M₀' V) = p' (Fin.last m') ∧ ∀ n, u n (M' n V) = p' 0)
    (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (diskExtension (u n) z))
      (fun z => e (diskExtension U z)) atTop (ball 0 1 \ F)) (i : κ) :
    ∀ᶠ n in atTop, ∀ Θ ΘU : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = h i (u n z)) → (∀ z, Circle.exp (ΘU z) = h i (U z)) →
      ∀ Θ₁ : Fin m → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₁ j z) = h i (v j z)) →
      ∀ Θ₂ : Fin m' → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₂ j z) = h i (v' j z)) →
      ∀ V V' : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → (V' : ℂ) = r' * (σ' * I) →
        Θ (M n V) - ΘU (M₀ V) - σ * ∑ j, (Θ₁ j StripPath.topPoint - Θ₁ j StripPath.bottomPoint) =
          Θ (M' n V') - ΘU (M₀' V') -
            σ' * ∑ j, (Θ₂ j StripPath.topPoint - Θ₂ j StripPath.bottomPoint) := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨L, hL⟩ := exists_angle_closedBall ((h i).comp U)
  have hpre : ∀ N : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1), Function.Injective N →
      (Subtype.val '' ((fun z => (N z : ℂ)) ⁻¹' F)).Finite :=
    fun N hN => (hF.preimage (Subtype.val_injective.comp hN).injOn).image _
  obtain ⟨a, ha, hna⟩ := hv.exists_deep_point (U := U.comp M₀) hr hσ hp hV (hpre M₀ hinj) i
  obtain ⟨b, hb, hnb⟩ := hv'.exists_deep_point (U := U.comp M₀') hr' hσ' hp' hV' (hpre M₀' hinj') i
  have hca : (M₀ a : ℂ) ∈ ball 0 1 \ F :=
    ⟨mem_ball_zero_iff.2 (hball a (mem_ball_zero_iff.1 ha.1)), fun h => ha.2 ⟨a, h, rfl⟩⟩
  have hcb : (M₀' b : ℂ) ∈ ball 0 1 \ F :=
    ⟨mem_ball_zero_iff.2 (hball' b (mem_ball_zero_iff.1 hb.1)), fun h => hb.2 ⟨b, h, rfl⟩⟩
  have hta := ((continuous_eval_const a).tendsto _).comp hM
  have htb := ((continuous_eval_const b).tendsto _).comp hM'
  simp only [Function.comp_def] at hta htb
  filter_upwards [hna, hnb, eventually_abs_angle_sub_lt he hta htb hca hcb hF hlim i,
    (((L.continuous.tendsto _).comp hta).sub_const (L (M₀ a))).abs.eventually_lt_const
      (u := π / 2) (by simpa using div_pos Real.pi_pos two_pos),
    (((L.continuous.tendsto _).comp htb).sub_const (L (M₀' b))).abs.eventually_lt_const
      (u := π / 2) (by simpa using div_pos Real.pi_pos two_pos)]
    with n ha' hb' hstep hLa hLb Θ ΘU hΘ hΘU Θ₁ hΘ₁ Θ₂ hΘ₂ V V' hVV hVV'
  obtain ⟨k, hk, hka⟩ := ha' (Θ.comp (M n)) (ΘU.comp M₀) (fun z => hΘ (M n z))
    (fun z => hΘU (M₀ z)) Θ₁ hΘ₁ V hVV
  obtain ⟨k', hk', hkb⟩ := hb' (Θ.comp (M' n)) (ΘU.comp M₀') (fun z => hΘ (M' n z))
    (fun z => hΘU (M₀' z)) Θ₂ hΘ₂ V' hVV'
  simp only [ContinuousMap.comp_apply] at hk hka hk' hkb
  have hΘL : ∀ x y, ΘU x - ΘU y = L x - L y := fun x y => by
    linarith [sub_eq_sub_of_exp_eq ΘU.continuous L.continuous
      (fun z => (hΘU z).trans (hL z).symm) x y]
  simp only [Function.comp_apply] at hLa hLb
  have ha₀ := hΘL (M n a) (M₀ a)
  have hb₀ := hΘL (M' n b) (M₀' b)
  have h₃ := hstep Θ ΘU hΘ hΘU k (by
    rw [abs_lt] at hka hLa ⊢
    constructor <;> linarith)
  rw [hk, hk']
  refine eq_of_exp_eq_of_abs_sub_lt ?_ ?_
  · rw [Circle.exp_int_mul_two_pi, Circle.exp_int_mul_two_pi]
  · rw [abs_lt] at h₃ hkb hLb ⊢
    constructor <;> linarith [h₃.1, h₃.2, hkb.1, hkb.2, hLb.1, hLb.2]

/-- **Two vertices.**  When the maps converge in the open disc off `F` to `U`, the difference of
the angles less the increases along the chains is eventually the same at the two vertices. -/
theorem HasEndTurns.eventually_end_eq [CompactSpace X] {W : Type*} [MetricSpace W] {e : X → W}
    (he : IsEmbedding e) [Finite κ] (hv : HasEndTurns h r σ u v) (hv' : HasEndTurns h r' σ' u v')
    (hr : ‖r‖ = 1) (hr' : ‖r'‖ = 1) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    (hp : ∀ j, v j StripPath.bottomPoint = p j.castSucc ∧ v j StripPath.topPoint = p j.succ)
    (hp' : ∀ j, v' j StripPath.bottomPoint = p' j.castSucc ∧ v' j StripPath.topPoint = p' j.succ)
    (hV : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) →
      σ = 1 ∧ U V = p 0 ∧ (∀ n, u n V = p (Fin.last m)) ∨
        σ = -1 ∧ U V = p (Fin.last m) ∧ ∀ n, u n V = p 0)
    (hV' : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r' * (σ' * I) →
      σ' = 1 ∧ U V = p' 0 ∧ (∀ n, u n V = p' (Fin.last m')) ∨
        σ' = -1 ∧ U V = p' (Fin.last m') ∧ ∀ n, u n V = p' 0)
    (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (diskExtension (u n) z))
      (fun z => e (diskExtension U z)) atTop (ball 0 1 \ F)) (i : κ) :
    ∀ᶠ n in atTop, ∀ Θ ΘU : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = h i (u n z)) → (∀ z, Circle.exp (ΘU z) = h i (U z)) →
      ∀ Θ₁ : Fin m → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₁ j z) = h i (v j z)) →
      ∀ Θ₂ : Fin m' → C(closedBall (0 : ℂ) 1, ℝ), (∀ j z, Circle.exp (Θ₂ j z) = h i (v' j z)) →
      ∀ V V' : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → (V' : ℂ) = r' * (σ' * I) →
        Θ V - ΘU V - σ * ∑ j, (Θ₁ j StripPath.topPoint - Θ₁ j StripPath.bottomPoint) =
          Θ V' - ΘU V' - σ' * ∑ j, (Θ₂ j StripPath.topPoint - Θ₂ j StripPath.bottomPoint) :=
  HasEndTurns.eventually_end_eq_moved he (M := fun _ => ContinuousMap.id _)
    (M' := fun _ => ContinuousMap.id _) tendsto_const_nhds tendsto_const_nhds
    Function.injective_id Function.injective_id (fun _ h => h) (fun _ h => h) hv hv' hr hr' hσ hσ'
    hp hp' hV hV' hF hlim i

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
