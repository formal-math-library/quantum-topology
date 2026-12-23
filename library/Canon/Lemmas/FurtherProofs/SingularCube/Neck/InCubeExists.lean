/-
Necks round two changes in a ball of a cube exist.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CollarSlice
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeChange
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ExistsMoving
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue
import Canon.Lemmas.FurtherProofs.SingularCube.Strata

/-!
# Necks in a cube exist

In a part of the place of a crossing there is a thin host of the ball, and a moving neck goes round
two of the changes there.  Near this neck the orbifold of all changes with its bundle is a cylinder.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isNeck`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample Orbifold OrbifoldSpace SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N n : ℕ} {X : SaddleCube N} {k : Fin N} {ε₀ m₀ : ℝ} {c₀ : ZMod 3} {Ψ₀ : Circle × ℂ → S3}
  {ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {O : Set (Circle × ℂ)}

omit k in
/-- At the end of the tongue the link is not steep. -/
private theorem sq_le_of_isTongueEnd {k : Fin N} {c : ZMod 3} {ε m : ℝ} {Ψ : Circle × ℂ → S3}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ ρ)
    {v : Fin N → Fin 3} {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ ‖p‖) (hp' : ‖p‖ ≤ m)
    (h : Ψ (tonguePoint ε p) ∈ (X.link v).link.carrier) : p 1 ^ 2 ≤ p 0 ^ 2 + p 2 ^ 2 := by
  have h0 := hρ.pos p
  have h1 := hρ.one_le hp
  rw [hρ.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp')] at h
  have h2 := (ballEquation_eq_zero_iff_ray (by
    simp only [LinearIsometryEquiv.norm_map]
    nlinarith)).1 ((X.isSaddleCube.mem_iff v k (by
      rw [LinearIsometryEquiv.norm_map]
      linarith [hρ.norm_lt p])).1 h)
  rw [← isRayPoint_saddleTurn (v k), LinearIsometryEquiv.apply_symm_apply,
    isRayPoint_saddleTurn] at h2
  have h3 := h2.1
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow] at h3
  nlinarith [sq_nonneg (p 2), mul_pos h0 h0]

/-- A connected set of times on which a continuous function takes values in one of two separated
sets. -/
private theorem forall_or_forall {I : Set ℝ} (hI : IsPreconnected I) {G : ℝ → ℝ}
    (hG : ContinuousOn G I) {E : ℝ} (hE : ∀ t ∈ I, G t ≠ E) :
    (∀ t ∈ I, G t < E) ∨ ∀ t ∈ I, E < G t := by
  rcases (hI.image G hG).subset_or_subset isOpen_Iio isOpen_Ioi
    (disjoint_left.2 fun x (h : x < E) h' => lt_asymm h h')
    (image_subset_iff.2 fun t ht => (hE t ht).lt_or_gt) with h | h
  · exact .inl fun t ht => h ⟨t, ht, rfl⟩
  · exact .inr fun t ht => h ⟨t, ht, rfl⟩

/-- The time of the neck on the collar. -/
private theorem inv_mul_mem_Ioo {κ δ t : ℝ} (hκ : 0 < κ) (hδ : κ⁻¹ * δ < 1) (ht : t ∈ Ioo (-δ) δ) :
    κ⁻¹ * t ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (inv_pos.2 hκ)]
  exact (mul_lt_mul_of_pos_left (abs_lt.2 ht) (inv_pos.2 hκ)).trans hδ

/-- **The two sheets of a neck.**  Where the step is not zero the place does not depend on the time
of the collar. -/
private theorem IsMovingNeck.exists_eq_or {φ : Fin N → EuclideanSpace ℝ (Fin 3) → S3} {a b : Fin n}
    {Ψ : Circle × ℂ → S3} {s : S3 → ℝ} {ε κ δ t₀ : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)}
    {f : ℝ × (Circle × ℂ) → ℝ} {c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)} {θ τ : ℝ × S3 → ℝ}
    (h : IsMovingNeck φ k a b Ψ s f c θ κ τ) (hc : IsNeckCollar ε j f c) (hΨ : Continuous Ψ)
    (hs : Continuous s) (hs0 : ∀ y, 0 ≤ s y) (hab : eventTime k a ≤ eventTime k b)
    (hδ : κ⁻¹ * δ < 1) (hδ' : δ ≤ 1 / 4) {u : Circle × S2} (ht₀ : t₀ ∈ Ioo (-δ) δ)
    (hst : s (Ψ (c (κ⁻¹ * t₀, u)).2) ≠ 0) :
    ∃ y, (∀ t ∈ Ioo (-δ) δ, Ψ (c (κ⁻¹ * t, u)).2 = y ∧
        θ ((c (κ⁻¹ * t, u)).1, y) = eventTime k a - 3 - t) ∨
      ∀ t ∈ Ioo (-δ) δ, Ψ (c (κ⁻¹ * t, u)).2 = y ∧ θ ((c (κ⁻¹ * t, u)).1, y) =
        eventTime k a + 9 / 2 + s y * (eventTime k b - eventTime k a) + t := by
  have hκ := h.pos
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩
  have hI {t : ℝ} (ht : t ∈ Ioo (-δ) δ) := inv_mul_mem_Ioo hκ hδ ht
  let z (t : ℝ) : ℝ × (Circle × ℂ) := c (κ⁻¹ * t, u)
  have hz : ContinuousOn z (Ioo (-δ) δ) := fun t ht => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := fun t => (κ⁻¹ * t, u))
      (hc.isLocalDiffeomorphAt (p := (κ⁻¹ * t, u)) (hI ht)).contMDiffAt.continuousAt ?_)
    fun_prop
  have h1 {t : ℝ} (ht : t ∈ Ioo (-δ) δ) (hst : s (Ψ (z t).2) ≠ 0) := h.eq_or (hI ht) hst
  have hz0 : z 0 = c (0, u) := congrArg c (Prod.ext (mul_zero _) rfl)
  replace hst : s (Ψ (z 0).2) ≠ 0 := by rwa [hz0, ← (h1 ht₀ hst).1]
  have h2 : ∀ t ∈ Ioo (-δ) δ, (z t).2 = (z 0).2 := by
    let I := {t ∈ Ioo (-δ) δ | (z t).2 = (z 0).2}
    suffices h : Ioo (-δ) δ ⊆ I from fun t ht => (h ht).2
    refine isPreconnected_Ioo.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 fun t ht => ?_)
      ⟨0, h0, h0, rfl⟩ fun t ht => ⟨ht.2, ?_⟩
    · have ht' := Ioo_mem_nhds ht.1.1 ht.1.2
      filter_upwards [ht', ((hs.comp hΨ).continuousAt.comp
        (hz.continuousAt ht').snd).eventually_ne (y := 0) (by simpa [ht.2] using hst)] with t ht hst
      exact ⟨ht, (h1 ht hst).1.trans (congrArg Prod.snd hz0).symm⟩
    · have := mem_closure_iff_nhdsWithin_neBot.1 ht.1
      exact tendsto_nhds_unique ((hz t ht.2).snd.mono_left (nhdsWithin_mono t (sep_subset _ _)))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := I) fun _ h => h.2.symm))
  have h3 {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : θ ((z t).1, Ψ (z 0).2) = eventTime k a - 3 - t ∨
      θ ((z t).1, Ψ (z 0).2) =
        eventTime k a + 9 / 2 + s (Ψ (z 0).2) * (eventTime k b - eventTime k a) + t := by
    have h3 := (h1 ht (by rwa [h2 t ht])).2
    rwa [mul_inv_cancel_left₀ hκ.ne', show (c (κ⁻¹ * t, u)).2 = _ from h2 t ht] at h3
  have h4 : 0 ≤ s (Ψ (z 0).2) * (eventTime k b - eventTime k a) :=
    mul_nonneg (hs0 _) (sub_nonneg.2 hab)
  have h5 : ContinuousOn (fun t => θ ((z t).1, Ψ (z 0).2)) (Ioo (-δ) δ) :=
    h.contMDiff.continuous.comp_continuousOn (hz.fst.prodMk continuousOn_const)
  refine ⟨Ψ (z 0).2, (forall_or_forall isPreconnected_Ioo h5 (E := eventTime k a)
    fun t ht => ?_).imp
      (fun h5 t ht => ⟨congrArg Ψ (h2 t ht), (h3 ht).resolve_right fun h6 => ?_⟩)
      fun h5 t ht => ⟨congrArg Ψ (h2 t ht), (h3 ht).resolve_left fun h6 => ?_⟩⟩
  · rcases h3 ht with h5 | h5
    · exact h5.trans_ne (by linarith [ht.1] : _ < eventTime k a).ne
    · exact h5.trans_ne (by linarith [ht.1] : eventTime k a < _).ne'
  · linarith [h5 t ht, ht.1]
  · linarith [h5 t ht, ht.1]

/-- **Necks in a cube exist.** -/
theorem SaddleCube.Realization.exists_isNeck (R : X.Realization 5) (hm₀ : 1 ≤ m₀)
    (hΨ₀ : ∀ v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε₀ m₀ Ψ₀)
    (hρ₀ : IsTongueEnd (X.ball k ∘ Knot.saddleTurn c₀) ε₀ m₀ Ψ₀ ρ₀)
    (hd : ∀ l ≠ k, Disjoint (range Ψ₀) (X.ball l '' closedBall 0 (3 / 2))) (hO : IsOpen O)
    (hO' : IsPreconnected O) (hO₀ : {x | x.2 = 0} ⊆ O) (hO₁ : tonguePoint ε₀ '' closedBall 0 1 ⊆ O)
    (b : Fin 4) :
    ∃ U : Set S3, IsOpen U ∧ X.ball k '' closedBall 0 1 ⊆ U ∧ ∀ s : C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯,
      (∀ y, s y ∈ Icc (0 : ℝ) 1) → (∀ y ∈ X.ball k '' closedBall 0 1, s y = 1) →
      (∀ y ∉ U, s y = 0) → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ D c n f,
        R.IsNeck k b.succ b.castSucc (Ψ₀ '' O) s δ D c n f := by
  -- the pictures before and after three changes which contain the two of the neck
  let u (i : Fin N) : Fin 6 := if i = k then ⟨min (b : ℕ) 2, by omega⟩ else 0
  let v (i : Fin N) : Fin 6 := if i = k then ⟨min (b : ℕ) 2 + 3, by omega⟩ else 0
  have hvu : (v k : ℕ) = u k + 3 := by simp [u, v]
  have hvu' (i) (hi : i ≠ k) : v i = u i := by simp [u, v, hi]
  obtain ⟨K, hK, m, hm, hK2, hKm, h1⟩ := R.equations.exists_isMovingNeck (k := k)
    (F := (R.slice (pictures v)).bundle) (S := sphereFrame) (q := R.homeo (pictures v))
    X.isSaddleCube (a := b.succ) (b := b.castSucc) (by simp)
  obtain ⟨ε₁, hε₁, hε₁', hε₁K, hε₁m, h1⟩ := h1 m le_rfl
  obtain ⟨ε₂, hε₂, h2⟩ := R.exists_isHost_subset hm₀ hΨ₀ hρ₀ hO hO' hO₀ hO₁ ((b : ℕ) : ZMod 3) hm
  obtain ⟨ε, hε, hεε₁, hεε₂⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ √3 * ε ≤ ε₂ := by
    refine ⟨min ε₁ (ε₂ / √3), lt_min hε₁ (by positivity), min_le_left _ _, ?_⟩
    calc √3 * min ε₁ (ε₂ / √3) ≤ √3 * (ε₂ / √3) := by gcongr; exact min_le_right _ _
      _ = ε₂ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨Ψ, ρ, hΨ, hρ, hΨO⟩ := h2 (√3 * ε) (by positivity) hεε₂
  have hd' (l) (hl : l ≠ k) : Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2)) :=
    (hd l hl).mono_left (hΨO.trans (image_subset_range _ _))
  obtain ⟨U, hU, hUB, h3⟩ := h1 ε hε hεε₁ (hΨ (pictures v)) hρ hd'
  refine ⟨U, hU, hUB, fun s hs hs1 hs0 => ?_⟩
  obtain ⟨j, f, A, r, r', g, c, θ, κ, τ, hj, hA, hg, hr', hg', hc, hθ, hD⟩ := h3 s hs hs1 hs0
  have hκ := hθ.pos
  -- the changes in the host
  have hn (i : Fin 3) : (u k : ℕ) + i < 5 := by simp [u]; omega
  let τ' (i : Fin 3) : ℝ := eventTime k (⟨u k + i, hn i⟩ : Fin 5)
  have hG := R.isHostChange hvu hvu' (by linarith) (hΨ (pictures v)) hρ hd' (τ := τ')
    (fun _ => rfl) le_rfl (by linarith) le_rfl (by linarith)
  have he {i l : Fin 5} (h : i ≤ l) : eventTime k l ≤ eventTime k i := by
    obtain rfl | h := h.eq_or_lt
    · exact le_rfl
    · linarith [eventTime_add_period_le (i := k) h, twenty_le_period 5 k]
  have h5 : τ' 2 ≤ eventTime k b.succ := he (Fin.le_def.2 (by simp [u]; omega))
  have h6 : eventTime k b.castSucc ≤ τ' 0 := he (Fin.le_def.2 (by simp [u]))
  have hab : eventTime k b.succ ≤ eventTime k b.castSucc := he b.castSucc_lt_succ.le
  have hεm : 2 * (√3 * ε) * m < 1 := by
    refine lt_of_le_of_lt ?_ hε₁m
    gcongr
  have hS := R.equations.isPlaceSurface X.isSaddleCube (by simp) hθ.toIsNeckTime
    (by positivity : 0 < √3 * ε) hm hεm (hΨ (pictures v)) hρ hd'
  obtain ⟨δ₁, hδ₁, h4⟩ := hG.exists_sliceDatum hε hm hεm (hΨ _) hj hA hg hr' hc hθ.contMDiff
    hθ.deriv_pos (fun p => ⟨by linarith [(hθ.mem_Ioo p).1], by linarith [(hθ.mem_Ioo p).2]⟩) hD
    hK hK2 hKm (by linarith) (by linarith) hg' hS.isConformalAt
    fun p hp hp' => sq_le_of_isTongueEnd hρ hp hp'
  refine ⟨min (κ * δ₁) (min (κ / 2) (1 / 4)), by positivity, fun δ hδ hδ' => ?_⟩
  obtain ⟨hδκ, hδ', hδ4⟩ : κ⁻¹ * δ ≤ δ₁ ∧ κ⁻¹ * δ < 1 ∧ δ ≤ 1 / 4 := by
    rw [inv_mul_le_iff₀ hκ, inv_mul_lt_iff₀ hκ]
    exact ⟨hδ'.trans (min_le_left _ _), (hδ'.trans ((min_le_right _ _).trans
      (min_le_left _ _))).trans_lt (by linarith), hδ'.trans ((min_le_right _ _).trans
        (min_le_right _ _))⟩
  obtain ⟨D, e, -, -, c', n, -, hD', hc's, hc'e, hpos, hmul, hcov⟩ :=
    h4 δ κ⁻¹ hδ (inv_pos.2 hκ) hδκ
  have hτ {p : ℝ × S3} (hp : |κ * τ p| < δ) : |τ p| < 1 := by
    rw [abs_mul, abs_of_pos hκ] at hp
    exact (lt_inv_mul_iff₀ hκ).2 hp |>.trans hδ'
  have hin {p : ℝ × S3} (hp : κ * τ p < δ) :
      ∃ x : ℝ × (Circle × ℂ), p = (θ (x.1, Ψ x.2), Ψ x.2) := by
    rcases le_or_gt (τ p) 0 with h | h
    · obtain ⟨x, -, hx⟩ := hθ.exists_nonpos h
      exact ⟨x, hx⟩
    · obtain ⟨u, hu⟩ := hθ.exists_eq (hτ (by rwa [abs_of_pos (mul_pos hκ h)]))
      exact ⟨_, hu⟩
  have hcont : Continuous fun p => κ * τ p := continuous_const.mul hθ.continuous
  have hcomp : IsCompact {p | κ * τ p ≤ 0} := by
    have h : {p | κ * τ p ≤ 0} = {p | τ p ≤ 0} := Set.ext fun p =>
      ⟨fun h => not_lt.1 fun h' => (mul_pos hκ h').not_ge h, mul_nonpos_of_nonneg_of_nonpos hκ.le⟩
    exact h ▸ hθ.isCompact
  refine ⟨D, c', n, fun p => κ * τ p, hD', hc's, hpos, hmul, hcov, hcont, fun {p} hp => ?_,
    fun {p} hp => ?_, hcomp, fun {p} hp => ?_, fun {p} hp => ?_, fun {p} hp hp' => ?_,
    fun {x t₀} ht₀ hx => ?_, fun hδ' _ V hV ⟨p, hp, hpf⟩ =>
      R.exists_mem_of_isCompact hcont hcomp hδ' hV hp hpf⟩
  · have h := hθ.apply (p := (κ⁻¹ * p.1, e p.2))
      (inv_mul_mem_Ioo hκ hδ' (hc's ▸ hp : p ∈ Ioo (-δ) δ ×ˢ univ).1)
    rw [hc'e p hp, h, mul_inv_cancel_left₀ hκ.ne']
  · obtain ⟨x, hx⟩ := hθ.exists_eq (hτ hp)
    have h : (κ * τ p, e.symm x) ∈ c'.source := hc's ▸ ⟨abs_lt.1 hp, trivial⟩
    have h' := c'.map_source h
    rw [hc'e _ h] at h'
    dsimp only at h'
    rwa [e.apply_symm_apply, inv_mul_cancel_left₀ hκ.ne', ← hx] at h'
  · obtain ⟨x, hx⟩ := hin hp
    refine ⟨hx ▸ (hθ.mem_Ioo _).1, hθ.lt ?_⟩
    rcases le_or_gt (τ p) 0 with h | h
    · exact h.trans_lt one_pos
    · exact (abs_lt.1 (hτ (by rwa [abs_of_pos (mul_pos hκ h)]))).2
  · obtain ⟨x, hx⟩ := hin hp
    exact hΨO ⟨x.2, (congrArg Prod.snd hx).symm⟩
  · linarith [mul_le_mul_of_nonneg_left (hθ.le_neg_one hp hp') hκ.le, (inv_mul_lt_iff₀ hκ).1 hδ']
  -- the two sheets
  have hz {t : ℝ} (ht : t ∈ Ioo (-δ) δ) := hc'e (t, x) (hc's ▸ ⟨ht, trivial⟩)
  rw [hz ht₀] at hx
  refine (hθ.exists_eq_or hc (hΨ (pictures v)).isLocalDiffeomorph.contMDiff.continuous
    s.contMDiff.continuous (fun y => (hs y).1) hab hδ' hδ4 ht₀ hx).imp fun y h =>
      h.imp (fun h t ht => ?_) fun h t ht => ?_
  all_goals
    rw [hz ht, (h t ht).1, (h t ht).2]

end FurtherProofs.SingularCube
