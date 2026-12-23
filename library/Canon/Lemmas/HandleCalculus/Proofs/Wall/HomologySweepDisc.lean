/-
Sweeps of a circle which realise a given spherical class.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SphereSum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.LoopIsotopy

/-!
# Sweeps with a given class

A disc bounded by an embedded circle gives a cylinder of curves: shrink the circle along it to
the centre and let it grow along any second disc with the same centre.  The isotopy which follows
the cylinder carries the first disc to a disc homotopic to the second one rel the circle.  As the
second disc may be wrapped round any sphere, every spherical class is that of a sweep.

## Main results

* `HandleCalculus.Wall.push₂_glueCaps_homotopic`: homotopic discs give the same class.
* `HandleCalculus.Wall.exists_sweep_of_disc`: the sweep along a second disc.
* `HandleCalculus.Wall.exists_sweep_of_sphere`: the sweep round a sphere.
* `HandleCalculus.Wall.exists_glueCaps_const`: a sphere wrapped round a disc.
-/

open Set Function Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]

/-- The sphere projects into the unit disc. -/
theorem norm_capProj_le (p : S2) : ‖capProj p‖ ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [capProj] at h ⊢
  nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 2)]

/-- Two pairs of discs which are homotopic over the unit disc through pairs of discs with common
boundary give the same class. -/
theorem push₂_glueCaps_homotopic {a b a' b' : C(R2, X)} (A B : C(I × R2, X))
    (hAB : ∀ s v, ‖v‖ = 1 → A (s, v) = B (s, v))
    (ha : ∀ v, ‖v‖ ≤ 1 → A (0, v) = a v) (hb : ∀ v, ‖v‖ ≤ 1 → B (0, v) = b v)
    (ha' : ∀ v, ‖v‖ ≤ 1 → A (1, v) = a' v) (hb' : ∀ v, ‖v‖ ≤ 1 → B (1, v) = b' v)
    (h : ∀ v, ‖v‖ = 1 → a v = b v) (h' : ∀ v, ‖v‖ = 1 → a' v = b' v) :
    push₂ (glueCaps a b h) = push₂ (glueCaps a' b' h') := by
  refine push₂_congr ⟨⟨⟨fun x : I × S2 => if 0 ≤ (x.2 : EuclideanSpace ℝ (Fin 3)) 2 then
      A (x.1, capProj x.2) else B (x.1, capProj x.2),
    continuous_if_le continuous_const (by fun_prop) (by fun_prop) (by fun_prop)
      fun x hx => hAB _ _ (norm_capProj hx.symm)⟩, fun p => ?_, fun p => ?_⟩⟩
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs
    exacts [ha _ (norm_capProj_le p), hb _ (norm_capProj_le p)]
  · show (if _ then _ else _) = if _ then _ else _
    split_ifs
    exacts [ha' _ (norm_capProj_le p), hb' _ (norm_capProj_le p)]

/-- A disc may be replaced by one homotopic to it rel the circle. -/
private theorem push₂_glueCaps_homotopic_right {a b b' : C(R2, X)} (B : C(I × R2, X))
    (hB : ∀ s v, ‖v‖ = 1 → B (s, v) = a v) (hb : ∀ v, ‖v‖ ≤ 1 → B (0, v) = b v)
    (hb' : ∀ v, ‖v‖ ≤ 1 → B (1, v) = b' v) (h : ∀ v, ‖v‖ = 1 → a v = b v)
    (h' : ∀ v, ‖v‖ = 1 → a v = b' v) : push₂ (glueCaps a b h) = push₂ (glueCaps a b' h') :=
  push₂_glueCaps_homotopic ⟨fun x => a x.2, by fun_prop⟩ B (fun s v hv => (hB s v hv).symm)
    (fun _ _ => rfl) hb (fun _ _ => rfl) hb' h h'

/-- A disc glued to itself gives no class. -/
theorem push₂_glueCaps_self (a : C(R2, X)) (γ : H₂ S2) :
    push₂ (glueCaps a a fun _ _ => rfl) γ = 0 :=
  add_eq_left.1 (push₂_glueCaps_add (a := a) (b := a) (c := a) (fun _ _ => rfl) (fun _ _ => rfl) γ)

/-- The clamp to the unit interval. -/
private def clamp : C(ℝ, ℝ) := ⟨fun x => max 0 (min 1 x), by fun_prop⟩

/-- Below the interval the clamp is zero. -/
private theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

/-- Above the interval the clamp is one. -/
private theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 := by
  show max 0 (min 1 x) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- The time at a point of the outer ring of the disc. -/
private def ringTime : C(R2, ℝ) := ⟨fun v => 2 - 9 / 2 * (1 - ‖v‖), by fun_prop⟩

/-- The disc stretched from the inner disc of radius one third, clamped on the ring. -/
private def stretch : C(R2, R2) :=
  ⟨fun v => (max (1 / 3) ‖v‖)⁻¹ • v, ((continuous_const.max continuous_norm).inv₀
    fun v => (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 3)).ne').smul continuous_id⟩

/-- At the circle the ring is at its last time. -/
private theorem ringTime_of_norm_eq_one {v : R2} (hv : ‖v‖ = 1) : ringTime v = 2 := by
  simp [ringTime, hv]

/-- The stretch fixes the circle. -/
private theorem stretch_of_norm_eq_one {v : R2} (hv : ‖v‖ = 1) : stretch v = v := by
  show (max (1 / 3) ‖v‖)⁻¹ • v = v
  rw [hv, max_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1), inv_one, one_smul]

/-- The angle of a point other than the origin. -/
theorem exists_angle : ∃ g : R2 → Circle, ContinuousOn g {0}ᶜ ∧
    ∀ v, v ≠ 0 → circleVector (g v) = ‖v‖⁻¹ • v := by
  classical
  have hc : Continuous (circleVector : Circle → R2) := by unfold circleVector; fun_prop
  have hinj : Injective (circleVector : Circle → R2) := fun x y h => by
    have h0 := congrArg (fun w : R2 => w 0) h
    have h1 := congrArg (fun w : R2 => w 1) h
    simp [circleVector] at h0 h1
    exact Subtype.ext (Complex.ext h0 h1)
  have hex : ∀ v : R2, ∃ θ : Circle, v ≠ 0 → circleVector θ = ‖v‖⁻¹ • v := fun v => by
    by_cases hv : v = 0
    · exact ⟨1, fun h => absurd hv h⟩
    · obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v) (norm_smul_inv_norm hv)
      exact ⟨θ, fun _ => hθ⟩
  choose g hg using hex
  refine ⟨g, ?_, hg⟩
  rw [(hc.isClosedEmbedding hinj).isInducing.continuousOn_iff]
  exact ((continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 hv).smul
    continuousOn_id).congr fun v hv => hg v hv

variable {Z : ClosedFour}

/-- **The sweep along a disc.**  For an embedded circle bounding the discs `D₀` and `E` with one
centre there is an isotopy which brings the circle back point by point and after which the sphere
of `D₀` and its image has the class of the sphere of `D₀` and `E`. -/
theorem exists_sweep_of_disc {c : Circle → Z.carrier} (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c)
    (hce : IsEmbeddedLoop (𝓡∂ 4) c) {D₀ E : C(R2, Z.carrier)}
    (hD : ∀ θ, D₀ (circleVector θ) = c θ) (hE : ∀ v, ‖v‖ = 1 → D₀ v = E v) (h0 : E 0 = D₀ 0) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z univ Φ ∧
      (∀ θ, Φ 1 (c θ) = c θ) ∧
      ∃ h : ∀ v, ‖v‖ = 1 → D₀ v = (⟨Φ 1, (Φ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D₀ v,
        push₂ (glueCaps D₀ ((⟨Φ 1, (Φ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D₀) h) =
          push₂ (glueCaps D₀ E hE) := by
  have hEc : ∀ θ, E (circleVector θ) = c θ := fun θ => (hE _ (norm_circleVector θ)).symm.trans
    (hD θ)
  have hcv : Continuous (circleVector : Circle → R2) := by unfold circleVector; fun_prop
  -- the cylinder
  let F : ℝ × Circle → Z.carrier := fun p =>
    if p.1 ≤ 1 / 2 then D₀ (clamp (1 - 2 * p.1) • circleVector p.2)
    else E (clamp (2 * p.1 - 1) • circleVector p.2)
  have hF : Continuous F := continuous_if_le continuous_fst continuous_const
    (by fun_prop) (by fun_prop) fun p hp => by
      rw [clamp_of_nonpos (by linarith), clamp_of_nonpos (by linarith), zero_smul, h0]
  have hout : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ θ, F (t, θ) = c θ := by
    intro t ht θ
    simp only [mem_Ioo, not_and, not_lt] at ht
    by_cases h : t ≤ 0
    · show (if t ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by linarith), clamp_of_one_le (by linarith), one_smul, hD]
    · have := ht (not_le.1 h)
      show (if t ≤ 1 / 2 then _ else _) = _
      rw [if_neg (by linarith), clamp_of_one_le (by linarith), one_smul, hEc]
  obtain ⟨Φ, τ, hΦ, hτ, hτ0, hτ1, hfix, _, _, ⟨K⟩⟩ :=
    exists_ambientIsotopy_of_cylinder hF isOpen_univ (fun _ => trivial) hc hce hout
  obtain ⟨g, hgc, hg⟩ := exists_angle
  have hring : ∀ v : R2, 1 / 3 ≤ ‖v‖ → stretch v = circleVector (g v) := fun v hv => by
    rw [hg v fun h => by rw [h, norm_zero] at hv; linarith]
    show (max (1 / 3) ‖v‖)⁻¹ • v = _
    rw [max_eq_right hv]
  have hK : ∀ (s : I) (t : ℝ), t ∉ Ioo (-1 : ℝ) 2 → ∀ θ, K (s, (t, θ)) = F (t, θ) :=
    fun s t ht θ => K.eq_fst s ⟨ht, trivial⟩
  let Φ₁ : C(Z.carrier, Z.carrier) := ⟨Φ 1, (Φ 1).continuous⟩
  have hbd : ∀ v, ‖v‖ = 1 → D₀ v = Φ₁.comp D₀ v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    show _ = Φ 1 (D₀ (circleVector θ))
    rw [hD, hfix]
  -- the image of the disc spread over the track
  let b₁ : C(R2, Z.carrier) :=
    ⟨fun v => Φ (τ (ringTime v)) (D₀ (stretch v)), hΦ.contMDiff.continuous.comp
      (f := fun v => (τ (ringTime v), D₀ (stretch v))) (by fun_prop)⟩
  let H₁ : C(I × R2, Z.carrier) :=
    ⟨fun x => Φ (τ (2 - 9 / 2 * (x.1 : ℝ) * (1 - ‖x.2‖)))
      (D₀ ((max (1 - 2 / 3 * (x.1 : ℝ)) ‖x.2‖)⁻¹ • x.2)), hΦ.contMDiff.continuous.comp
      (f := fun x : I × R2 => (τ (2 - 9 / 2 * (x.1 : ℝ) * (1 - ‖x.2‖)),
        D₀ ((max (1 - 2 / 3 * (x.1 : ℝ)) ‖x.2‖)⁻¹ • x.2)))
      ((hτ.comp (by fun_prop)).prodMk (D₀.continuous.comp
        ((Continuous.inv₀ (show Continuous fun x : I × R2 =>
          max (1 - 2 / 3 * (x.1 : ℝ)) ‖x.2‖ by fun_prop) fun x => (lt_max_of_lt_left (show
            (0 : ℝ) < 1 - 2 / 3 * (x.1 : ℝ) by linarith [x.1.2.2])).ne').smul continuous_snd)))⟩
  have hb₁ : ∀ v, ‖v‖ = 1 → D₀ v = b₁ v := fun v hv => by
    show _ = Φ (τ (2 - 9 / 2 * (1 - ‖v‖))) (D₀ ((max (1 / 3) ‖v‖)⁻¹ • v))
    rw [hv, sub_self, mul_zero, sub_zero, hτ1 2 le_rfl,
      max_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1),
      inv_one, one_smul]
    exact hbd v hv
  have step₁ : push₂ (glueCaps D₀ (Φ₁.comp D₀) hbd) = push₂ (glueCaps D₀ b₁ hb₁) := by
    refine push₂_glueCaps_homotopic_right H₁ (fun s v hv => ?_) (fun v hv => ?_) (fun v _ => ?_)
      hbd hb₁
    · show Φ (τ _) (D₀ _) = _
      rw [hv, sub_self, mul_zero, sub_zero, hτ1 2 le_rfl,
        max_eq_right (by linarith [s.2.1] : 1 - 2 / 3 * (s : ℝ) ≤ 1), inv_one, one_smul]
      exact (hbd v hv).symm
    · show Φ (τ _) (D₀ _) = Φ 1 (D₀ v)
      simp [hτ1 2 le_rfl, max_eq_left hv]
    · show Φ (τ _) (D₀ _) = Φ (τ _) (D₀ _)
      norm_num [ringTime, stretch]
  -- the track moved back to the cylinder
  let b₂ : C(R2, Z.carrier) :=
    ⟨fun v => if ‖v‖ ≤ 2 / 3 then D₀ (clamp (1 - 2 * ringTime v) • stretch v)
      else E (clamp (2 * ringTime v - 1) • stretch v),
      continuous_if_le continuous_norm continuous_const (by fun_prop) (by fun_prop) fun v hv => by
        have : ringTime v = 1 / 2 := by
          show 2 - 9 / 2 * (1 - ‖v‖) = _
          rw [hv]; norm_num
        rw [this, clamp_of_nonpos (by norm_num), clamp_of_nonpos (by norm_num), zero_smul, h0]⟩
  have hb₂ : ∀ v, ‖v‖ = 1 → D₀ v = b₂ v := fun v hv => by
    show _ = if _ then _ else _
    rw [if_neg (by rw [hv]; norm_num)]
    rw [ringTime_of_norm_eq_one hv, stretch_of_norm_eq_one hv, clamp_of_one_le (by norm_num),
      one_smul]
    exact hE v hv
  have hinner : ∀ v : R2, ‖v‖ ≤ 1 / 3 → ringTime v ≤ -1 := fun v hv => by
    show 2 - 9 / 2 * (1 - ‖v‖) ≤ -1
    linarith
  let H₂ : C(I × R2, Z.carrier) :=
    ⟨fun x => if ‖x.2‖ ≤ 1 / 3 then D₀ (stretch x.2) else K (x.1, (ringTime x.2, g x.2)),
      continuous_if_le (by fun_prop) continuous_const (by fun_prop)
        (K.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
          ((ringTime.continuous.comp continuous_snd).continuousOn.prodMk
            (hgc.comp continuous_snd.continuousOn fun x (hx : (1 / 3 : ℝ) ≤ ‖x.2‖) h => by
              rw [show x.2 = 0 from h, norm_zero] at hx
              linarith))))
        fun x hx => by
          rw [hK _ _ (fun h => by linarith [h.1, hinner x.2 hx.le]), hout _
            (fun h => by linarith [h.1, hinner x.2 hx.le]), ← hD, ← hring _ hx.ge]⟩
  have step₂ : push₂ (glueCaps D₀ b₁ hb₁) = push₂ (glueCaps D₀ b₂ hb₂) := by
    refine (push₂_glueCaps_homotopic_right H₂ (fun s v hv => ?_) (fun v _ => ?_) (fun v _ => ?_)
      hb₂ hb₁).symm
    · show (if _ then _ else _) = _
      have hn : ¬‖v‖ ≤ 1 / 3 := by rw [hv]; norm_num
      have ht : ringTime v = 2 := ringTime_of_norm_eq_one hv
      rw [if_neg hn, hK _ _ (by simp [ht]), hout _ (by simp [ht]), ← hD, ← hring v (not_le.1 hn).le,
        stretch_of_norm_eq_one hv]
    · show (if _ then _ else _) = if _ then _ else _
      split_ifs with h₁ h₂ h₂
      · rw [clamp_of_one_le (by linarith [hinner v h₁]), one_smul]
      · linarith
      all_goals
        rw [K.apply_zero, hring v (not_le.1 h₁).le]
        show (if _ then _ else _) = _
      · exact if_pos (show ringTime v ≤ 1 / 2 by
          show 2 - 9 / 2 * (1 - ‖v‖) ≤ 1 / 2
          linarith)
      · exact if_neg (show ¬ringTime v ≤ 1 / 2 from fun h => by
          change 2 - 9 / 2 * (1 - ‖v‖) ≤ 1 / 2 at h
          linarith)
    · show (if _ then _ else _) = Φ (τ (ringTime v)) (D₀ (stretch v))
      split_ifs with h₁
      · rw [hτ0 _ (hinner v h₁), hΦ.zero]
      · rw [K.apply_one, hring v (not_le.1 h₁).le, hD]
        rfl
  -- the cylinder contracted
  let b₃ : C(R2, Z.carrier) := ⟨fun v => E (clamp (2 * ringTime v - 1) • stretch v), by fun_prop⟩
  have hb₃ : ∀ v, ‖v‖ = 1 → D₀ v = b₃ v := fun v hv => by
    show _ = E _
    rw [ringTime_of_norm_eq_one hv, stretch_of_norm_eq_one hv, clamp_of_one_le (by norm_num),
      one_smul]
    exact hE v hv
  let H₃ : C(I × R2, Z.carrier) :=
    ⟨fun x => if ‖x.2‖ ≤ 2 / 3 then
        D₀ (((1 - (x.1 : ℝ)) * clamp (1 - 2 * ringTime x.2)) • stretch x.2)
      else b₃ x.2,
      continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) fun x hx => by
        have : ringTime x.2 = 1 / 2 := by
          show 2 - 9 / 2 * (1 - ‖x.2‖) = _
          rw [hx]; norm_num
        show _ = E _
        rw [this, clamp_of_nonpos (by norm_num), clamp_of_nonpos (by norm_num), mul_zero,
          zero_smul, h0]⟩
  have step₃ : push₂ (glueCaps D₀ b₂ hb₂) = push₂ (glueCaps D₀ b₃ hb₃) := by
    refine push₂_glueCaps_homotopic_right H₃ (fun s v hv => ?_) (fun v _ => ?_) (fun v _ => ?_)
      hb₂ hb₃
    · show (if _ then _ else _) = _
      rw [if_neg (by rw [hv]; norm_num)]
      exact (hb₃ v hv).symm
    · show (if _ then _ else _) = if _ then _ else _
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
      rfl
    · show (if _ then _ else _) = _
      split_ifs with h₁
      · show _ = E _
        rw [Set.Icc.coe_one, sub_self, zero_mul, zero_smul, clamp_of_nonpos (by
          show 2 * (2 - 9 / 2 * (1 - ‖v‖)) - 1 ≤ 0
          linarith), zero_smul, h0]
      · rfl
  let H₄ : C(I × R2, Z.carrier) :=
    ⟨fun x => E ((1 - (x.1 : ℝ)) • (clamp (2 * ringTime x.2 - 1) • stretch x.2) +
      (x.1 : ℝ) • x.2), by fun_prop⟩
  have step₄ : push₂ (glueCaps D₀ b₃ hb₃) = push₂ (glueCaps D₀ E hE) := by
    refine push₂_glueCaps_homotopic_right H₄ (fun s v hv => ?_) (fun v _ => ?_) (fun v _ => ?_)
      hb₃ hE
    · show E _ = _
      rw [ringTime_of_norm_eq_one hv, stretch_of_norm_eq_one hv, clamp_of_one_le (by norm_num),
        one_smul, ← add_smul, sub_add_cancel, one_smul]
      exact (hE v hv).symm
    · simp [H₄, b₃]
    · simp [H₄]
  exact ⟨Φ, hΦ, hfix, hbd, step₁.trans (step₂.trans (step₃.trans step₄))⟩

/-- The squeeze of the upper hemisphere to the north pole, on the lower one read from the disc. -/
private theorem exists_squeeze : ∃ (N : S2) (q : C(R2, S2)),
    ∃ hq : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 N v = q v, (∀ v, 1 ≤ ‖v‖ → q v = N) ∧
      (glueCaps (ContinuousMap.const R2 N) q hq).Homotopic (ContinuousMap.id S2) := by
  let m : R2 → ℝ := fun v => Real.sqrt (1 - ‖v‖ ^ 2)
  let k : R2 → ℝ := fun v => 2 * Real.sqrt (m v / (1 + m v))
  let w : R2 → EuclideanSpace ℝ (Fin 3) := fun v => !₂[k v * v 0, k v * v 1, 1 - 2 * m v]
  have hm : Continuous m := by unfold m; fun_prop
  have hk : Continuous k := continuous_const.mul (Real.continuous_sqrt.comp
    (hm.div (continuous_const.add hm) fun v => (add_pos_of_pos_of_nonneg one_pos
      (Real.sqrt_nonneg _)).ne'))
  have hw : Continuous w := by unfold w; fun_prop
  have hm0 : ∀ v : R2, 1 ≤ ‖v‖ → m v = 0 := fun v hv =>
    Real.sqrt_eq_zero'.2 (by nlinarith)
  have hmem : ∀ v, w v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    simp [w, mul_pow] at h ⊢
    by_cases hv : 1 ≤ ‖v‖
    · simp [k, hm0 v hv]
    · have hm' : 0 ≤ m v := Real.sqrt_nonneg _
      have hk2 : k v ^ 2 * (1 + m v) = 4 * m v := by
        show (2 * Real.sqrt (m v / (1 + m v))) ^ 2 * (1 + m v) = _
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      have hm2 : m v ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
      linear_combination (1 - m v) * hk2 + k v ^ 2 * hm2 - k v ^ 2 * h
  let N : S2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  let q : C(R2, S2) := ⟨fun v => ⟨w v, hmem v⟩, hw.subtype_mk hmem⟩
  have hqN : ∀ v : R2, 1 ≤ ‖v‖ → q v = N := fun v hv => Subtype.ext (by
    show w v = EuclideanSpace.single 2 1
    ext i
    fin_cases i <;> simp [w, k, hm0 v hv])
  have hq : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 N v = q v := fun v hv => (hqN v hv.ge).symm
  refine ⟨N, q, hq, hqN, ?_⟩
  set r := glueCaps (ContinuousMap.const R2 N) q hq
  -- the squeeze is nowhere antipodal
  have hne : ∀ p : S2, (r p : EuclideanSpace ℝ (Fin 3)) ≠ -(p : EuclideanSpace ℝ (Fin 3)) := by
    intro p hp
    by_cases hz : 0 ≤ (p : EuclideanSpace ℝ (Fin 3)) 2
    · rw [glueCaps_of_nonneg _ hz] at hp
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hp
      simp [N] at this
      linarith
    · rw [glueCaps_of_nonpos _ (not_le.1 hz).le] at hp
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hp
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) hp
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hp
      have hn := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hn
      have hc := EuclideanSpace.norm_sq_eq (capProj p)
      rw [Fin.sum_univ_two] at hc
      have hk0 : 0 ≤ k (capProj p) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
      simp [q, w, capProj] at h0 h1 h2 hc hn
      have hk1 : k (capProj p) + 1 ≠ 0 := by linarith
      change k (capProj p) * _ = _ at h0 h1
      change 1 - 2 * m (capProj p) = _ at h2
      have hp0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 :=
        (mul_eq_zero.1 (show (k (capProj p) + 1) * _ = 0 by linear_combination h0)).resolve_left hk1
      have hp1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 :=
        (mul_eq_zero.1 (show (k (capProj p) + 1) * _ = 0 by linear_combination h1)).resolve_left hk1
      have hm1 : m (capProj p) = 1 := by
        show Real.sqrt (1 - ‖!₂[(p : EuclideanSpace ℝ (Fin 3)) 0,
          (p : EuclideanSpace ℝ (Fin 3)) 1]‖ ^ 2) = 1
        rw [hc, hp0, hp1]
        simp
      rw [hp0, hp1] at hn
      rw [hm1] at h2
      nlinarith
  let W : I × S2 → EuclideanSpace ℝ (Fin 3) := fun x =>
    (1 - (x.1 : ℝ)) • (r x.2 : EuclideanSpace ℝ (Fin 3)) +
      (x.1 : ℝ) • (x.2 : EuclideanSpace ℝ (Fin 3))
  have hW : Continuous W := by unfold W; fun_prop
  have hW0 : ∀ x, W x ≠ 0 := by
    rintro ⟨s, p⟩ h
    rw [add_eq_zero_iff_eq_neg] at h
    have hn := congrArg norm h
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      mul_one, Real.norm_of_nonneg (by linarith [s.2.2]), Real.norm_of_nonneg s.2.1] at hn
    have hs : (s : ℝ) = 1 / 2 := by simp only at hn; linarith
    simp only [hs] at h
    norm_num [← smul_neg] at h
    exact hne p h
  have hWmem : ∀ x, ‖W x‖⁻¹ • W x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => by
    simpa using norm_smul_inv_norm (𝕜 := ℝ) (hW0 x)
  exact ⟨⟨⟨fun x => ⟨‖W x‖⁻¹ • W x, hWmem x⟩,
    ((hW.norm.inv₀ fun x => norm_ne_zero_iff.2 (hW0 x)).smul hW).subtype_mk hWmem⟩,
    fun p => Subtype.ext (by simp [W, norm_eq_of_mem_sphere]),
    fun p => Subtype.ext (by simp [W, norm_eq_of_mem_sphere])⟩⟩

/-- A sphere is homotopic to one with a given value at a given point, wrapped round a disc. -/
private theorem exists_wrapped (g : C(S2, Z.carrier)) {N : S2} {q : C(R2, S2)}
    (hq : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 N v = q v)
    (hr : (glueCaps (ContinuousMap.const R2 N) q hq).Homotopic (ContinuousMap.id S2))
    [PathConnectedSpace Z.carrier] (x : Z.carrier) (hN : ∀ v, 1 ≤ ‖v‖ → q v = N) :
    ∃ e : C(R2, Z.carrier), ∃ he : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 x v = e v,
      (∀ v, 1 ≤ ‖v‖ → e v = x) ∧
        push₂ (glueCaps (ContinuousMap.const R2 x) e he) = push₂ g := by
  obtain ⟨P⟩ := PathConnectedSpace.joined (g N) x
  -- a collar of the wrapped disc carries the path
  let G : C(I × R2, Z.carrier) := ⟨fun y => if ‖y.2‖ ≤ 1 / 2 then g (q ((2 : ℝ) • y.2))
      else P.extend ((y.1 : ℝ) * (2 * ‖y.2‖ - 1)),
    continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) fun y hy => by
      rw [hN _ (by rw [norm_smul, hy]; norm_num), hy]
      simp⟩
  let e : C(R2, Z.carrier) := G.comp ⟨fun v => (1, v), by fun_prop⟩
  have he : ∀ v, 1 ≤ ‖v‖ → e v = x := fun v hv => by
    show (if ‖v‖ ≤ 1 / 2 then _ else _) = x
    rw [if_neg (by linarith)]
    exact P.extend_of_one_le (by simp; linarith)
  refine ⟨e, fun v hv => (he v hv.ge).symm, he, ?_⟩
  let h₀ : C(R2, Z.carrier) := G.comp ⟨fun v => (0, v), by fun_prop⟩
  have hh₀ : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 (g N) v = h₀ v := fun v hv => by
    show _ = if ‖v‖ ≤ 1 / 2 then _ else _
    rw [if_neg (by rw [hv]; norm_num)]
    simp
  have step : push₂ (glueCaps (ContinuousMap.const R2 (g N)) h₀ hh₀) =
      push₂ (glueCaps (ContinuousMap.const R2 x) e fun v hv => (he v hv.ge).symm) := by
    refine push₂_glueCaps_homotopic ⟨fun y => P.extend (y.1 : ℝ), by fun_prop⟩ G
      (fun s v hv => ?_) (fun v _ => by simp) (fun v _ => rfl) (fun v _ => by simp)
      (fun v _ => rfl) hh₀ _
    show _ = if _ then _ else _
    rw [if_neg (by rw [hv]; norm_num), hv]
    norm_num
  rw [← step]
  let H : C(I × R2, Z.carrier) :=
    ⟨fun y => g (q ((2 - (y.1 : ℝ)) • y.2)), by fun_prop⟩
  have hg : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 (g N) v = g.comp q v := fun v hv => by
    show g N = g (q v)
    rw [hN v hv.ge]
  rw [push₂_glueCaps_homotopic_right H (b := h₀) (b' := g.comp q) (fun s v hv => ?_) (fun v _ => ?_)
    (fun v _ => ?_) hh₀ hg]
  · rw [show glueCaps (ContinuousMap.const R2 (g N)) (g.comp q) hg =
      g.comp (glueCaps (ContinuousMap.const R2 N) q hq) from ContinuousMap.ext fun p => by
        show (if _ then _ else _) = g (if _ then _ else _)
        split_ifs <;> rfl]
    exact push₂_congr (by simpa using ContinuousMap.Homotopic.comp (.refl g) hr)
  · show g (q _) = g N
    rw [hN]
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith [s.2.2])]
    linarith [s.2.2]
  · show _ = if ‖v‖ ≤ 1 / 2 then _ else P.extend (((0 : I) : ℝ) * _)
    split_ifs with h
    · simp [H]
    · rw [Set.Icc.coe_zero, zero_mul, P.extend_zero]
      show g (q _) = _
      rw [hN _ (by rw [norm_smul]; norm_num; linarith)]
  · simp [H]
    norm_num

/-- Every sphere has the class of a constant disc glued to a disc. -/
theorem exists_glueCaps_const [PathConnectedSpace Z.carrier] (g : C(S2, Z.carrier))
    (x : Z.carrier) :
    ∃ e : C(R2, Z.carrier), ∃ he : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 x v = e v,
      push₂ (glueCaps (ContinuousMap.const R2 x) e he) = push₂ g := by
  obtain ⟨N, q, hq, hN, hr⟩ := exists_squeeze
  obtain ⟨e, he, -, hclass⟩ := exists_wrapped g hq hr x hN
  exact ⟨e, he, hclass⟩

/-- **Every spherical class is that of a sweep.**  For an embedded circle bounding the disc `D₀`
and any sphere there is an isotopy which brings the circle back point by point and after which
the sphere of the disc and its image has the class of the given sphere. -/
theorem exists_sweep_of_sphere [PathConnectedSpace Z.carrier] {c : Circle → Z.carrier}
    (hc : ContMDiff (𝓡 1) (𝓡∂ 4) ∞ c) (hce : IsEmbeddedLoop (𝓡∂ 4) c) {D₀ : C(R2, Z.carrier)}
    (hD : ∀ θ, D₀ (circleVector θ) = c θ) (g : C(S2, Z.carrier)) :
    ∃ Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier, IsAmbientIsotopy Z univ Φ ∧
      (∀ θ, Φ 1 (c θ) = c θ) ∧
      ∃ h : ∀ v, ‖v‖ = 1 → D₀ v = (⟨Φ 1, (Φ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D₀ v,
        ∀ γ, push₂ (glueCaps D₀ ((⟨Φ 1, (Φ 1).continuous⟩ : C(Z.carrier, Z.carrier)).comp D₀) h)
          γ = push₂ g γ := by
  obtain ⟨N, q, hq, hN, hr⟩ := exists_squeeze
  obtain ⟨e, he, he1, hclass⟩ := exists_wrapped g hq hr (D₀ 0) hN
  -- the sphere wrapped off the centre, inside a collar of the disc
  let a : R2 := EuclideanSpace.single 0 (1 / 4)
  have ha : ‖a‖ = 1 / 4 := by simp [a]
  have hfar : ∀ v : R2, 1 / 2 ≤ ‖v‖ → 1 ≤ ‖(8 : ℝ) • (v - a)‖ := fun v hv => by
    have := norm_sub_norm_le v a
    rw [norm_smul]
    norm_num
    linarith
  let k : R2 → R2 := fun v => (max 0 (2 - (max ‖v‖ (1 / 2))⁻¹)) • v
  have hk : Continuous k :=
    (continuous_const.max (continuous_const.sub ((continuous_norm.max continuous_const).inv₀
      fun v => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne'))).smul continuous_id
  have hk0 : ∀ v : R2, ‖v‖ ≤ 1 / 2 → k v = 0 := fun v hv => by
    show (max 0 (2 - (max ‖v‖ (1 / 2))⁻¹)) • v = 0
    rw [max_eq_right hv]
    norm_num
  have hk1 : ∀ v : R2, ‖v‖ = 1 → k v = v := fun v hv => by simp [k, hv]; norm_num
  let E : C(I × R2, Z.carrier) := ⟨fun y => if ‖y.2‖ ≤ 1 / 2 then e ((8 : ℝ) • (y.2 - a))
      else D₀ ((1 - (y.1 : ℝ)) • k y.2),
    continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) fun y hy => by
      rw [he1 _ (hfar _ hy.ge), hk0 _ hy.le, smul_zero]⟩
  let B : C(I × R2, Z.carrier) := ⟨fun y => D₀ ((1 - (y.1 : ℝ)) • k y.2), by fun_prop⟩
  have hEB : ∀ s v, ‖v‖ = 1 → B (s, v) = E (s, v) := fun s v hv => by
    show _ = if _ then _ else _
    rw [if_neg (by rw [hv]; norm_num)]
    rfl
  let E₀ : C(R2, Z.carrier) := E.comp ⟨fun v => (0, v), by fun_prop⟩
  let B₀ : C(R2, Z.carrier) := B.comp ⟨fun v => (0, v), by fun_prop⟩
  let E₁ : C(R2, Z.carrier) := E.comp ⟨fun v => (1, v), by fun_prop⟩
  have hB : ∀ v, ‖v‖ = 1 → D₀ v = B₀ v := fun v hv => by simp [B₀, B, hk1 v hv]
  have hE : ∀ v, ‖v‖ = 1 → D₀ v = E₀ v := fun v hv => (hB v hv).trans (hEB 0 v hv)
  have hcentre : E₀ 0 = D₀ 0 := by
    show (if ‖(0 : R2)‖ ≤ 1 / 2 then e ((8 : ℝ) • (0 - a)) else _) = _
    rw [if_pos (by norm_num), he1 _ (by rw [zero_sub, norm_smul, norm_neg, ha]; norm_num)]
  obtain ⟨Φ, hΦ, hfix, hbd, hcl⟩ := exists_sweep_of_disc hc hce hD hE hcentre
  refine ⟨Φ, hΦ, hfix, hbd, fun γ => ?_⟩
  have hBE : ∀ v, ‖v‖ = 1 → B₀ v = E₀ v := fun v hv => hEB 0 v hv
  rw [hcl, ← push₂_glueCaps_add hB hBE γ]
  have hzero : push₂ (glueCaps D₀ B₀ hB) γ = 0 := by
    rw [push₂_glueCaps_homotopic_right (b := B₀) (b' := D₀)
      ⟨fun y : I × R2 => D₀ ((1 - (y.1 : ℝ)) • k y.2 + (y.1 : ℝ) • y.2), by fun_prop⟩
      (fun s v hv => by simp [hk1 v hv, ← add_smul]) (fun v _ => by simp [B₀, B])
      (fun v _ => by simp) hB fun _ _ => rfl]
    exact push₂_glueCaps_self D₀ γ
  have he₁ : ∀ v, ‖v‖ = 1 → ContinuousMap.const R2 (D₀ 0) v = E₁ v := fun v hv => by
    show _ = if ‖v‖ ≤ 1 / 2 then _ else _
    rw [if_neg (by rw [hv]; norm_num)]
    simp
  rw [hzero, zero_add, push₂_glueCaps_homotopic B E (a := B₀) (b := E₀)
    (a' := ContinuousMap.const R2 (D₀ 0)) (b' := E₁) hEB (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v _ => by simp [B]) (fun _ _ => rfl) _ he₁, ← hclass]
  refine LinearMap.congr_fun (push₂_glueCaps_homotopic_right (b := E₁) (b' := e)
    ⟨fun y : I × R2 => e ((1 + 7 * (1 - (y.1 : ℝ))) • (y.2 - (1 - (y.1 : ℝ)) • a)), by fun_prop⟩
    (fun s v hv => he1 _ ?_) (fun v _ => ?_) (fun v _ => by simp) he₁ he) γ
  · have hn := norm_sub_norm_le v ((1 - (s : ℝ)) • a)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [s.2.2]), ha, hv] at hn
    rw [norm_smul, Real.norm_of_nonneg (by linarith [s.2.2])]
    nlinarith [s.2.1, s.2.2, norm_nonneg (v - (1 - (s : ℝ)) • a)]
  · show e ((1 + 7 * (1 - ((0 : I) : ℝ))) • (v - (1 - ((0 : I) : ℝ)) • a)) =
      if ‖v‖ ≤ 1 / 2 then e ((8 : ℝ) • (v - a)) else D₀ ((1 - ((1 : I) : ℝ)) • k v)
    split_ifs with h
    · norm_num
    · rw [Set.Icc.coe_one, sub_self, zero_smul, Set.Icc.coe_zero, sub_zero, mul_one, one_smul]
      exact he1 _ (by norm_num; exact hfar v (not_le.1 h).le)

end HandleCalculus.Wall
