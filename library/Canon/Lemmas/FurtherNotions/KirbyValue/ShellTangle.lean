/-
The tangle in a shell round a foot of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbyValue.CubeTangle
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellLegs

/-!
# The tangle in a shell

Between two spheres round a foot of a 1-handle the cores of a family of bands lie in a cone, and
near the spheres they are radial.  In the coordinates of the shell these parts of the cores form a
ribbon diagram without coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isCubeFrame_footShell_iff`: the cores in the
  coordinates of the shell.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_shellTangle`: the diagram.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB CategoryTheory
open MonoidalCategory FurtherNotions.KirbyValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {φ : AttachingMap} {e top : Bool} {a b : ℝ} {q : ℝ × ℝ × ℝ}

/-- The reflection keeps the second coordinate of a vector. -/
theorem mirror_one (e : Bool) (v : Space) : mirror e v 1 = v 1 := by
  cases e <;> rfl

/-- The reflection keeps the third coordinate of a vector. -/
theorem mirror_two (e : Bool) (v : Space) : mirror e v 2 = v 2 := by
  cases e <;> rfl

/-- The reflected coordinates of a shell are a smooth function of the point of the cube. -/
theorem contDiff_mirror_shellBox (e top : Bool) (a b : ℝ) :
    ContDiff ℝ ∞ fun q => mirror e (shellBox top a b q) :=
  (contDiff_mirror e).comp (contDiff_shellBox top a b)

/-- The derivative of the reflected coordinates of a shell is the reflection of the derivative of
the coordinates. -/
theorem fderiv_mirror_shellBox (e top : Bool) (a b : ℝ) (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q => mirror e (shellBox top a b q)) q w =
      mirror e (fderiv ℝ (shellBox top a b) q w) := by
  rw [← fderiv_mirror e (shellBox top a b q)]
  exact DFunLike.congr_fun (fderiv_comp q ((contDiff_mirror e).differentiable (by simp) _)
    ((contDiff_shellBox top a b).differentiable (by simp) q)) w

/-- For `0 < a < b` the reflection of the derivative of the coordinates of a shell is bijective. -/
theorem bijective_mirror_fderiv_shellBox (e top : Bool) (ha : 0 < a) (hab : a < b)
    (q : ℝ × ℝ × ℝ) : Bijective fun w => mirror e (fderiv ℝ (shellBox top a b) q w) :=
  (Involutive.bijective (mirror_mirror e)).comp (bijective_fderiv_shellBox top ha hab q)

/-- For `0 < a < b` the derivative of the reflected coordinates of a shell is bijective. -/
theorem bijective_fderiv_mirror_shellBox (e top : Bool) (ha : 0 < a) (hab : a < b)
    (q : ℝ × ℝ × ℝ) : Bijective (fderiv ℝ (fun q => mirror e (shellBox top a b q)) q) := by
  rw [show ⇑(fderiv ℝ (fun q => mirror e (shellBox top a b q)) q) = _ from
    funext fun w => fderiv_mirror_shellBox e top a b q w]
  exact bijective_mirror_fderiv_shellBox e top ha hab q

/-- Radial vectors and vectors to the viewer in the coordinates. -/
theorem apply_eq_of_fderiv_shellBox_eq {w : ℝ × ℝ × ℝ} {α β : ℝ}
    (h : fderiv ℝ (shellBox top a b) q w =
      α • shellBox top a b q - EuclideanSpace.single 1 β) :
    w.2.1 = 0 ∧ 4 * boxFactor top a b q * w.1 = β := by
  have hc := boxFactor_pos top a b q
  set c := boxFactor top a b q
  rw [fderiv_shellBox, shellBox_eq_smul] at h
  set x := fderiv ℝ (boxFactor top a b) q w
  have h0 : c * (4 * w.2.1) + x * (4 * q.2.1 - 2) = α * (c * (4 * q.2.1 - 2)) - 0 :=
    congrArg (fun v : Space => v 0) h
  have h1 : c * -(4 * w.1) + x * (2 - 4 * q.1) = α * (c * (2 - 4 * q.1)) - β :=
    congrArg (fun v : Space => v 1) h
  have h2 : c * 0 + x * outward top = α * (c * outward top) - 0 :=
    congrArg (fun v : Space => v 2) h
  have hx : x = α * c := by
    linear_combination outward top * h2 - (x - α * c) * outward_mul_self top
  rw [hx] at h0 h1
  refine ⟨?_, by linear_combination -h1⟩
  have h3 : c * w.2.1 = 0 := by linear_combination h0 / 4
  exact (mul_eq_zero.1 h3).resolve_left hc.ne'

/-- Vertical vectors are radial. -/
theorem exists_fderiv_shellBox_eq (top : Bool) (ha : 0 < a) (hab : a < b) (q : ℝ × ℝ × ℝ) :
    ∃ c > (0 : ℝ), ∀ x, fderiv ℝ (shellBox top a b) q (0, 0, x) =
      (x * c * outward top) • boxDirection top (q.1, q.2.1) := by
  have h := sqrt_box_pos (q.1, q.2.1)
  refine ⟨_, mul_pos (fderiv_boxFactor_mul_outward_pos top ha hab q) h, fun x => ?_⟩
  have h1 : ((0, 0, x) : ℝ × ℝ × ℝ) = x • (0, 0, 1) := by simp
  rw [h1, map_smul, fderiv_shellBox, boxDirection, smul_smul, smul_add, smul_smul, smul_smul]
  have h2 : (!₂[4 * 0, -(4 * 0), 0] : Space) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [h2, smul_zero, zero_add]
  congr 1
  set y := √((4 * q.2.1 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1)
  have h3 := mul_inv_cancel₀ h.ne'
  linear_combination (-x * fderiv ℝ (boxFactor top a b) q (0, 0, 1)) *
    (outward_mul_self top + outward top * outward top * h3)

/-- The points inside the cone have coordinates in the open square. -/
theorem mem_openSquare_of_norm_shellBox_lt
    (h : ‖shellBox top a b q‖ < 2 * (outward top * shellBox top a b q 2)) :
    (q.1, q.2.1) ∈ openSquare := by
  rw [outward_mul_shellBox] at h
  have h2 := boxFactor_pos top a b q
  set c := boxFactor top a b q
  have h3 : ∀ {x : ℝ} (i : Fin 3), shellBox top a b q i = c * x → |x| < 2 := fun {x} i h' => by
    have h4 := (PiLp.norm_apply_le (shellBox top a b q) i).trans_lt h
    rw [h', Real.norm_eq_abs, abs_mul, abs_of_pos h2, mul_comm] at h4
    exact lt_of_mul_lt_mul_right h4 h2.le
  have h4 := abs_lt.1 (h3 (x := 4 * q.2.1 - 2) 0 (by rw [shellBox_eq_smul]; rfl))
  have h5 := abs_lt.1 (h3 (x := 2 - 4 * q.1) 1 (by rw [shellBox_eq_smul]; rfl))
  exact ⟨⟨by linarith [h5.2], by linarith [h5.1]⟩, by linarith [h4.1], by linarith [h4.2]⟩

/-- Near the bottom and the top of the cube the points of the shell are near its spheres. -/
theorem exists_norm_shellBox_mem (top : Bool) (ha : 0 < a) (hab : a < b) {a₁ b₁ : ℝ} (ha₁ : a < a₁)
    (hb₁ : b₁ < b) : ∃ δ > 0, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, q.2.2 ∉ Icc δ (1 - δ) →
      ‖shellBox top a b q‖ ∈ Icc a a₁ ∨ ‖shellBox top a b q‖ ∈ Icc b₁ b := by
  have hm := strictMono_boxRadius ha hab
  obtain ⟨x, hx⟩ := exists_boxRadius_eq ha hab (ha.trans ha₁)
  obtain ⟨y, hy⟩ := exists_boxRadius_eq ha hab (ha.trans_le (le_max_right b₁ a))
  have hx0 : 0 < x := hm.lt_iff_lt.1 (by rwa [boxRadius_zero ha, hx])
  have hy1 : y < 1 := hm.lt_iff_lt.1 <| by
    rw [boxRadius_one a (ha.trans hab), hy]
    exact max_lt hb₁ hab
  have key : ∀ z ∈ Icc (0 : ℝ) 1, z ∉ Icc (min x (1 - y)) (1 - min x (1 - y)) →
      boxRadius a b z ∈ Icc a a₁ ∨ boxRadius a b z ∈ Icc b₁ b := fun z hz h => by
    have h0 := hm.monotone hz.1
    have h1 := hm.monotone hz.2
    rw [boxRadius_zero ha] at h0
    rw [boxRadius_one a (ha.trans hab)] at h1
    by_cases h2 : z ≤ x
    · exact Or.inl ⟨h0, hx ▸ hm.monotone h2⟩
    · refine Or.inr ⟨(le_max_left b₁ a).trans (hy ▸ hm.monotone ?_), h1⟩
      by_contra h3
      refine h ⟨(min_le_left _ _).trans (not_le.1 h2).le, ?_⟩
      linarith [min_le_right x (1 - y), not_le.1 h3]
  refine ⟨min x (1 - y), lt_min hx0 (sub_pos.2 hy1), fun q hq h => ?_⟩
  rw [norm_shellBox]
  cases top
  · rw [if_neg (by simp), boxRadius_comm]
    exact key _ ⟨sub_nonneg.2 hq.2.2.2, sub_le_self _ hq.1.2.2⟩
      fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩
  · rw [if_pos rfl]
    exact key _ ⟨hq.1.2.2, hq.2.2.2⟩ h

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {a₁ b₁ : ℝ} {x₀ : V.region.Front}

/-- The cores in the coordinates of a shell. -/
theorem isCubeFrame_footShell_iff (ha : 0 < a) (hab : a < b)
    (hq : footShell φ e top a b q ∈ V.region.outside)
    (hφ : φ ∈ V.region.feet) {τ ν : ℝ × ℝ × ℝ} :
    IsCubeFrame (V.region.point x₀ ∘ footShell φ e top a b) g q τ ν ↔
      V.region.IsFrame (φ e) g (mirror e (shellBox top a b q))
        (mirror e (fderiv ℝ (shellBox top a b) q τ))
          (mirror e (fderiv ℝ (shellBox top a b) q ν)) := by
  have hB := contDiff_mirror_shellBox e top a b
  have hO : ∀ᶠ q' in 𝓝 q, footShell φ e top a b q' ∈ V.region.outside :=
    ((V.region.isFeet.contDiff φ hφ e).continuous.comp hB.continuous).continuousAt.eventually_mem
      (V.region.outside.isOpen.mem_nhds hq)
  constructor
  · rintro ⟨i, x, k, hk, hkg, rfl, rfl, rfl⟩
    have hd : fderiv ℝ (fun z => mirror e (shellBox top a b (k z))) (x, 0) =
        (fderiv ℝ (fun q => mirror e (shellBox top a b q)) (k (x, 0))).comp (fderiv ℝ k (x, 0)) :=
      fderiv_comp (x, 0) (hB.differentiable (by simp) _) (hk.differentiableAt (by simp))
    refine ⟨i, x, _, hB.contDiffAt.comp _ hk, ?_, rfl, ?_, ?_⟩
    · filter_upwards [hkg, hk.continuousAt.eventually hO] with z h1 h2
      exact (Region.mem_trace_iff_point h2).2 h1
    · rw [← fderiv_mirror_shellBox, ← ContinuousLinearMap.comp_apply, ← hd]
      rfl
    · rw [← fderiv_mirror_shellBox, ← ContinuousLinearMap.comp_apply, ← hd]
      rfl
  · rintro ⟨i, x, κ, hκ, hκg, hκq, h1, h2⟩
    have hb := bijective_fderiv_mirror_shellBox e top ha hab q
    obtain ⟨k, hk, hkq, hkκ⟩ := exists_lift_of_bijective hB.contDiffAt hb hκ hκq
    have hd : fderiv ℝ κ (x, 0) =
        (fderiv ℝ (fun q => mirror e (shellBox top a b q)) q).comp (fderiv ℝ k (x, 0)) := by
      rw [← EventuallyEq.fderiv_eq hkκ, ← hkq]
      exact fderiv_comp (x, 0) (hB.differentiable (by simp) _) (hk.differentiableAt (by simp))
    refine ⟨i, x, k, hk, ?_, hkq,
      hb.1 ((DFunLike.congr_fun hd (1, 0)).symm.trans (h1.trans (fderiv_mirror_shellBox ..).symm)),
      hb.1 ((DFunLike.congr_fun hd (0, 1)).symm.trans (h2.trans (fderiv_mirror_shellBox ..).symm))⟩
    rw [← hkq] at hO
    filter_upwards [hκg, hkκ, hk.continuousAt.eventually hO] with z h3 h4 h5
    refine (Region.mem_trace_iff_point (A := {g i z}) h5).1 ?_
    rw [footShell, h4]
    exact h3

/-- The cores in a shell form a tangle. -/
theorem isTangleBox_footShell (x₀ : V.region.Front) (hg : IsBandGerm (𝓡 3) g)
    (hφ : φ ∈ V.region.feet) (ha : 1 / 2 < a) (ha₁ : a < a₁) (hab : a < b) (hb₁ : b₁ < b)
    (hb : b < 2) (hcar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ e top a b q ∈ V.region.carrier)
    (hza : V.IsRadialZone g φ e (Icc a a₁)) (hzb : V.IsRadialZone g φ e (Icc b₁ b))
    (hc : ∀ v τ ν, ‖v‖ ∈ Icc a b → V.region.IsFrame (φ e) g v τ ν →
      ‖v‖ < 2 * (outward top * v 2)) :
    IsTangleBox (𝓡 3) (V.region.point x₀ ∘ footShell φ e top a b)
      {q | mirror e (shellBox top a b q) ∈ shell ∧ footShell φ e top a b q ∈ V.region.carrier}
        g := by
  have ha0 : 0 < a := by linarith
  have hB := contDiff_mirror_shellBox e top a b
  have hF := V.region.isFeet.contDiff φ hφ e
  have hout : ∀ q, mirror e (shellBox top a b q) ∈ shell →
      footShell φ e top a b q ∈ V.region.carrier → footShell φ e top a b q ∈ V.region.outside :=
    fun q => Region.apply_mem_outside hφ
  have hI : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ‖mirror e (shellBox top a b q)‖ ∈ Icc a b := fun q hq => by
    rw [norm_mirror]
    exact (norm_shellBox_mem_Icc_iff ha0 hab).2 ⟨hq.1.2.2, hq.2.2.2⟩
  have hsh : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, mirror e (shellBox top a b q) ∈ shell := fun q hq =>
    ⟨ha.trans_le (hI q hq).1, (hI q hq).2.trans_lt hb⟩
  have hf : ∀ {q τ ν}, q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      IsCubeFrame (V.region.point x₀ ∘ footShell φ e top a b) g q τ ν →
        V.region.IsFrame (φ e) g (mirror e (shellBox top a b q))
          (mirror e (fderiv ℝ (shellBox top a b) q τ))
            (mirror e (fderiv ℝ (shellBox top a b) q ν)) := fun {q _ _} hq =>
    (isCubeFrame_footShell_iff ha0 hab (hout q (hsh q hq) (hcar q hq)) hφ).1
  refine ⟨hg, ?_, fun q hq => ⟨hsh q hq, hcar q hq⟩, fun q hq => ?_, ?_, ?_, ?_⟩
  · exact (isOpen_shell.preimage hB.continuous).inter
      (V.region.carrier.isOpen.preimage (hF.continuous.comp hB.continuous))
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (footShell φ e top a b) q := by
      have hdet := V.region.det_ne_zero hφ e (mem_closedBall_of_mem_shell hq.1)
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun _ => (hF.comp hB).contDiffAt)
        ((hF.differentiable (by simp) _).hasFDerivAt.comp q
          (hB.differentiable (by simp) q).hasFDerivAt) ?_
      rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet]
      exact ((fderiv ℝ (φ e) _).toContinuousLinearEquivOfDetNeZero hdet).bijective.comp
        (bijective_fderiv_mirror_shellBox e top ha0 hab q)
    exact h1.comp (𝓡 3) V.region.Front (Region.isLocalDiffeomorphAt_point (hout q hq.1 hq.2))
  · intro q hq q' hq' h
    refine injective_shellBox top ha0 hab ((Involutive.injective (mirror_mirror e)) ?_)
    obtain h | ⟨ψ, hψ, d, u, hu, h1, h2⟩ :=
      (Region.point_eq_point_iff (hout q hq.1 hq.2) (hout q' hq'.1 hq'.2)).1 h
    · exact (V.region.isFeet.injective φ hφ φ hφ _ _ _ (mem_closedBall_of_mem_shell hq.1) _
        (mem_closedBall_of_mem_shell hq'.1) h).2.2
    · have h3 := (V.region.isFeet.injective φ hφ ψ hψ _ _ _ (mem_closedBall_of_mem_shell hq.1) u
        (mem_closedBall_of_mem_shell hu) h1).2.1
      have h4 := (V.region.isFeet.injective φ hφ ψ hψ _ _ _ (mem_closedBall_of_mem_shell hq'.1) _
        (mem_closedBall_of_mem_shell (invert_mem_shell hu)) h2).2.1
      simp [← h3] at h4
  · intro q τ ν hq hqI
    have h1 := hc _ _ _ (hI q hqI) (hf hqI hq)
    rw [mirror_two, norm_mirror] at h1
    exact mem_openSquare_of_norm_shellBox_lt h1
  · obtain ⟨δ, hδ, h⟩ := exists_norm_shellBox_mem top ha0 hab ha₁ hb₁
    refine ⟨δ, hδ, fun q τ ν hq hqI hqδ => ?_⟩
    have h1 := h q hqI hqδ
    rw [← norm_mirror e] at h1
    obtain ⟨h2, -, ⟨α, -, h3⟩, β, hβ, α', h4⟩ :=
      h1.elim (fun h => (hza _ _ _ h (hf hqI hq)).1) fun h => (hzb _ _ _ h (hf hqI hq)).1
    have hc := boxFactor_pos top a b q
    have e3 : fderiv ℝ (shellBox top a b) q τ =
        α • shellBox top a b q - EuclideanSpace.single 1 0 := by
      rw [← mirror_mirror e (fderiv ℝ _ q τ), h3, mirror_smul, mirror_mirror]
      exact (sub_eq_self.2 (by ext i; fin_cases i <;> simp)).symm
    have e4 : fderiv ℝ (shellBox top a b) q ν =
        α' • shellBox top a b q - EuclideanSpace.single 1 β := by
      rw [← mirror_mirror e (fderiv ℝ _ q ν), h4, mirror_sub, mirror_smul, mirror_mirror,
        mirror_single_one]
    have h5 := apply_eq_of_fderiv_shellBox_eq e3
    have h6 := apply_eq_of_fderiv_shellBox_eq e4
    have h7 : boxFactor top a b q * (2 - 4 * q.1) = 0 := by
      rw [← h2, mirror_one, shellBox_eq_smul]
      rfl
    refine ⟨?_, ?_, h5.1, ?_, h6.1⟩
    · linarith [(mul_eq_zero.1 h7).resolve_left hc.ne']
    · exact (mul_eq_zero.1 h5.2).resolve_left (by positivity)
    · exact pos_of_mul_pos_right (h6.2.symm ▸ hβ) (by positivity)

/-- On the side of the legs the balls of the feet lie in the region. -/
theorem footShell_mem_carrier (hφ : φ ∈ V.region.feet) (ha : 0 < a) (hab : a < b) (hb : b ≤ 2)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1) :
    footShell φ e (V.legSide φ) a b q ∈ V.region.carrier := by
  set v := mirror e (shellBox (V.legSide φ) a b q)
  have hv : v ∈ closedBall (0 : Space) 2 := by
    rw [mem_closedBall_zero_iff, norm_mirror]
    exact ((norm_shellBox_mem_Icc_iff ha hab).2 ⟨hq.1.2.2, hq.2.2.2⟩).2.trans hb
  have h0 : 0 < outward (V.legSide φ) * v 2 := by
    rw [mirror_two, outward_mul_shellBox]
    exact boxFactor_pos _ _ _ _
  have h1 := V.one_le_height
  have h2 := abs_le.1 (abs_apply_two_le hv)
  show 0 < φ e v 2 ∧ φ e v 2 < V.height
  by_cases h : φ ∈ standardFeet s 0 ∪ V.handles
  · have e1 : outward (V.legSide φ) = 1 := by simp [legSide, h, outward]
    rw [e1, one_mul] at h0
    obtain h | h := h
    · obtain ⟨i, -, rfl⟩ := id h
      rw [standardFoot_apply_two]
      exact ⟨by linarith, by linarith⟩
    · exact V.mem_slab φ h e v hv
  · have e1 : outward (V.legSide φ) = -1 := by simp [legSide, h, outward]
    rw [e1] at h0
    obtain ⟨i, -, rfl⟩ := hφ.resolve_left h
    rw [standardFoot_apply_two]
    exact ⟨by linarith, by linarith⟩

/-- The ribbons of the cores in the coordinates of a shell and in space. -/
theorem eq_cubeRibbons_footShell_iff {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X : C} {x₀ : V.region.Front} (hφ : φ ∈ V.region.feet) (ha : 1 / 2 < a)
    (hab : a < b) (hb : b < 2)
    (hcar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ e top a b q ∈ V.region.carrier) {T : Figure C}
    (hT : ∀ z ∈ T.1, z.1 ∈ Icc 0 1) :
    T = (cubeRibbons (V.region.point x₀ ∘ footShell φ e top a b) g X, ∅) ↔
      T.map (toCube V.height ∘ footShell φ e top a b) = (frameFigure V.height X
        fun p τ ν => V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1, ∅) := by
  have ha0 : 0 < a := by linarith
  have hB := contDiff_mirror_shellBox e top a b
  have hF := V.region.isFeet.contDiff φ hφ e
  have hI : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, mirror e (shellBox top a b q) ∈ shell := fun q hq => by
    have h := (norm_shellBox_mem_Icc_iff (top := top) ha0 hab).2 ⟨hq.1.2.2, hq.2.2.2⟩
    rw [← norm_mirror e] at h
    exact ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hiff : ∀ {q τ ν}, q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      (IsCubeFrame (V.region.point x₀ ∘ footShell φ e top a b) g q τ ν ↔
        V.region.IsFrame (φ e) g (mirror e (shellBox top a b q))
          (mirror e (fderiv ℝ (shellBox top a b) q τ))
            (mirror e (fderiv ℝ (shellBox top a b) q ν))) := fun {q _ _} hq =>
    isCubeFrame_footShell_iff ha0 hab (Region.apply_mem_outside hφ (hI q hq) (hcar q hq)) hφ
  have hsurj := fun q => (bijective_mirror_fderiv_shellBox e top ha0 hab q).2
  have hdc : ∀ q w, fderiv ℝ (toCube V.height ∘ footShell φ e top a b) q w =
      fderiv ℝ (toCube V.height) (footShell φ e top a b q) (fderiv ℝ (φ e)
        (mirror e (shellBox top a b q)) (mirror e (fderiv ℝ (shellBox top a b) q w))) := by
    intro q w
    have h1 := (hF.differentiable (by simp) _).hasFDerivAt.comp q
      (hB.differentiable (by simp) q).hasFDerivAt
    have h := ((contDiff_toCube V.height).differentiable (by simp)
      (footShell φ e top a b q)).hasFDerivAt.comp q h1
    rw [h.fderiv, ← fderiv_mirror_shellBox]
    rfl
  have hm : (Figure.map (toCube V.height ∘ footShell φ e top a b)
      (cubeRibbons (V.region.point x₀ ∘ footShell φ e top a b) g X, ∅)).1 =
        frameFigure V.height X fun p τ ν =>
          V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨q, hq, τ, ν, hf, α, hα, β, hβ, k, rfl⟩, rfl⟩
      refine ⟨_, _, _, ⟨(Region.isFrame_apply_iff hφ (mem_closedBall_of_mem_shell (hI q hq))).2
        ⟨_, _, (hiff hq).1 hf, rfl, rfl⟩, q, hq, rfl⟩, α, hα, β, hβ, k, ?_⟩
      simp only [map_add, map_smul]
      simp only [hdc]
      rfl
    · rintro _ ⟨_, _, _, ⟨h, q, hq, rfl⟩, α, hα, β, hβ, k, rfl⟩
      obtain ⟨τ, ν, hf, rfl, rfl⟩ :=
        (Region.isFrame_apply_iff hφ (mem_closedBall_of_mem_shell (hI q hq))).1 h
      obtain ⟨τ, rfl⟩ := hsurj q τ
      obtain ⟨ν, rfl⟩ := hsurj q ν
      refine ⟨_, ⟨q, hq, τ, ν, (hiff hq).2 hf, α, hα, β, hβ, k, rfl⟩, ?_⟩
      simp only [map_add, map_smul]
      simp only [hdc]
      rfl
  constructor
  · rintro rfl
    exact Prod.ext hm (image_empty _)
  intro h
  have hinj : InjOn (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      ((toCube V.height ∘ footShell φ e top a b) z.1,
        fderiv ℝ (toCube V.height ∘ footShell φ e top a b) z.1 z.2.1,
          fderiv ℝ (toCube V.height ∘ footShell φ e top a b) z.1 z.2.2.1, z.2.2.2))
        {z | z.1 ∈ Icc 0 1} := by
    rintro ⟨q, τ, ν, c⟩ hq ⟨q', τ', ν', c'⟩ hq' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, rfl⟩ := h
    obtain rfl : q = q' := by
      have h4 := congrArg (fromCube V.height) h1
      rw [comp_apply, comp_apply, fromCube_toCube V.height_pos, fromCube_toCube V.height_pos] at h4
      exact injective_shellBox top ha0 hab (Involutive.injective (mirror_mirror e)
        (V.region.isFeet.injective φ hφ φ hφ _ _ _ (mem_closedBall_of_mem_shell (hI q hq)) _
          (mem_closedBall_of_mem_shell (hI q' hq')) h4).2.2)
    have hd : Function.Injective (fderiv ℝ (toCube V.height ∘ footShell φ e top a b) q) := by
      intro v w h
      rw [hdc, hdc] at h
      have h4 := DFunLike.congr_fun (fderiv_fromCube_comp_fderiv_toCube V.height_pos
        (footShell φ e top a b q))
      replace h := (h4 _).symm.trans ((congrArg _ h).trans (h4 _))
      have hdet := V.region.det_ne_zero hφ e (mem_closedBall_of_mem_shell (hI q hq))
      have h5 : Function.Injective (fderiv ℝ (φ e) (mirror e (shellBox top a b q))) := by
        rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet]
        exact ((fderiv ℝ (φ e) _).toContinuousLinearEquivOfDetNeZero hdet).injective
      exact (bijective_mirror_fderiv_shellBox e top ha0 hab q).1 (h5 h)
    rw [hd h2, hd h3]
  refine Prod.ext ((hinj.image_eq_image_iff hT ?_).1 ((congrArg Prod.fst h).trans hm.symm))
    (image_eq_empty.1 (congrArg Prod.snd h))
  rintro _ ⟨q, hq, τ, ν, -, α, -, β, -, k, rfl⟩
  exact hq

/-- **The tangle in a shell.**  Round a foot of a 1-handle the cores of a family of bands lie in a
cone, and near two spheres they are radial.  Then their parts between the spheres form a ribbon
diagram without coupons. -/
theorem exists_shellTangle {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {X : C} (hX : Xᘁ = X) (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ V.region.feet) (ha : 1 / 2 < a)
    (ha₁ : a < a₁) (hab : a < b) (hb₁ : b₁ < b) (hb : b < 2)
    (hcar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ e top a b q ∈ V.region.carrier)
    (hza : V.IsRadialZone g φ e (Icc a a₁)) (hzb : V.IsRadialZone g φ e (Icc b₁ b))
    (hc : ∀ v τ ν, ‖v‖ ∈ Icc a b → V.region.IsFrame (φ e) g v τ ν →
      ‖v‖ < 2 * (outward top * v 2)) :
    ∃ (P Q : Boundary C) (T : Diagram P Q),
      P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) ''
        V.legPlaces g φ e top (if top then a else b) ∧
      Q.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) ''
        V.legPlaces g φ e top (if top then b else a) ∧
      T.figure.map (toCube V.height ∘ footShell φ e top a b) = (frameFigure V.height X
        fun p τ ν => V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1, ∅) := by
  obtain ⟨x₀⟩ : Nonempty V.region.Front := inferInstance
  have ha0 : 0 < a := by linarith
  have hT := isTangleBox_footShell x₀ hg hφ ha ha₁ hab hb₁ hb hcar hza hzb hc
  have hiff : ∀ {q τ ν}, q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      (IsCubeFrame (V.region.point x₀ ∘ footShell φ e top a b) g q τ ν ↔
        V.region.IsFrame (φ e) g (mirror e (shellBox top a b q))
          (mirror e (fderiv ℝ (shellBox top a b) q τ))
            (mirror e (fderiv ℝ (shellBox top a b) q ν))) := fun {q _ _} hq =>
    isCubeFrame_footShell_iff ha0 hab
      (Region.apply_mem_outside hφ (hT.Icc_subset hq).1 (hcar q hq)) hφ
  have hsurj := fun q => (bijective_mirror_fderiv_shellBox e top ha0 hab q).2
  have key : ∀ (d : Bool) (r : ℝ), (∀ y, shellBox top a b (1 / 2, y, level d) =
      r • boxDirection top (1 / 2, y)) → r ∈ Icc a b →
        {z | ∃ y ∈ Icc (0 : ℝ) 1, ∃ σ τ ν,
          IsCubeFrame (V.region.point x₀ ∘ footShell φ e top a b) g (1 / 2, y, level d) τ ν ∧
            0 < outward σ * τ.2.2 ∧ z = (((1 / 2, y), (1, 0), X, σ) :
              (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} =
          (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e top r := by
    intro d r hr hrab
    have hr0 : 0 < r := ha0.trans_le hrab.1
    have hn : ∀ y, ‖mirror e (r • boxDirection top (1 / 2, y))‖ = r := fun y => by
      rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]
    have hd := level_mem_Icc d
    obtain ⟨δ, hδ, hv⟩ := hT.exists_vertical
    ext z
    constructor
    · rintro ⟨y, hy, σ, τ, ν, hf, hσ, rfl⟩
      have hq : ((1 / 2, y, level d) : ℝ × ℝ × ℝ) ∈ Icc 0 1 :=
        ⟨⟨by norm_num, hy.1, hd.1⟩, by norm_num, hy.2, hd.2⟩
      obtain ⟨-, h1, h2, -⟩ := hv _ _ _ hf hq <| by
        cases d
        · exact fun h => hδ.not_ge h.1
        · exact fun h => hδ.not_ge (by simpa [level] using h.2)
      obtain ⟨c, hc, h3⟩ := exists_fderiv_shellBox_eq top ha0 hab (1 / 2, y, level d)
      have h4 := (hiff hq).1 hf
      rw [show τ = (0, 0, τ.2.2) from Prod.ext h1 (Prod.ext h2 rfl), h3, hr] at h4
      refine ⟨(y, σ), ⟨outward σ * τ.2.2 * c, mul_pos hσ hc,
        mirror e (fderiv ℝ (shellBox top a b) (1 / 2, y, level d) ν), ?_⟩, rfl⟩
      convert h4 using 3
      linear_combination τ.2.2 * c * outward top * outward_mul_self σ
    · rintro ⟨⟨y, σ⟩, ⟨k, hk, ν, hf⟩, rfl⟩
      have h1 := hc _ _ _ ((hn y).symm ▸ hrab) hf
      rw [← hr, norm_mirror, mirror_two] at h1
      have hy := (mem_openSquare_of_norm_shellBox_lt h1).2
      obtain ⟨c, hc, h3⟩ := exists_fderiv_shellBox_eq top ha0 hab (1 / 2, y, level d)
      obtain ⟨ν', rfl⟩ := hsurj (1 / 2, y, level d) ν
      refine ⟨y, ⟨hy.1.le, hy.2.le⟩, σ, (0, 0, k * outward σ / c), ν', ?_, ?_, rfl⟩
      · rw [hiff ⟨⟨by norm_num, hy.1.le, hd.1⟩, by norm_num, hy.2.le, hd.2⟩, h3, hr,
          div_mul_cancel₀ _ hc.ne', mul_assoc]
        exact hf
      · show 0 < outward σ * (k * outward σ / c)
        rw [← mul_div_assoc, mul_left_comm, outward_mul_self, mul_one]
        exact div_pos hk hc
  obtain ⟨P, Q, T, hpts, hfig⟩ := hT.exists_diagram hX
  refine ⟨P, Q, T, ?_, ?_, ?_⟩
  · refine (hpts false).trans (key false _ (fun y => ?_) ?_)
    · cases top <;> simp [shellBox, level, boxRadius_zero, ha0, ha0.trans hab]
    · cases top
      exacts [right_mem_Icc.2 hab.le, left_mem_Icc.2 hab.le]
  · refine (hpts true).trans (key true _ (fun y => ?_) ?_)
    · cases top <;> simp [shellBox, level, boxRadius_one, ha0, ha0.trans hab]
    · cases top
      exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
  refine (eq_cubeRibbons_footShell_iff hφ ha hab hb hcar ?_).1 hfig
  rw [hfig]
  rintro _ ⟨q, hq, τ, ν, -, α, -, β, -, k, rfl⟩
  exact hq

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
