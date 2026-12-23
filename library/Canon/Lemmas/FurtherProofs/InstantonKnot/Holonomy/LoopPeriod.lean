/-
One-forms and transports along the loops of a system after one period.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FieldTransform

/-!
# Forms along loops after one period

After one period a one-form along a loop is conjugated by the holonomy of the reference connection,
and the form carried back to the time zero by a connection is conjugated by the holonomy of the
connection.  Near the time zero the forms along all loops agree.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.carried`: a form carried back to the time zero.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.form_add_two_pi`: forms after one period.
* `FurtherProofs.InstantonKnot.LoopSystem.carried_add_two_pi`: carried forms after one period.
* `FurtherProofs.InstantonKnot.LoopSystem.carried_eq_carried`: carried forms near the time zero.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs

/-- A solution of `u' = -b u` on an interval about the time zero is a multiple of the transport. -/
theorem PropertyP.IsImaginaryPath.eq_transport_mul_of_mem {b u : ℝ → ℍ[ℝ]}
    (hb : PropertyP.IsImaginaryPath b) {s : Set ℝ} (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hu : ∀ t ∈ s, HasDerivAt u (-(b t * u t)) t) {t : ℝ} (ht : t ∈ s) :
    u t = PropertyP.transport b t * u 0 := by
  have h : ∀ r ∈ s, HasDerivWithinAt (fun r => star (PropertyP.transport b r) * u r) 0 s r :=
    fun r hr => by
      refine (((hb.hasDerivAt_star_transport r).mul (hu r hr)).congr_deriv ?_).hasDerivWithinAt
      noncomm_ring
  have h1 := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h (by simp) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, PropertyP.transport_zero hb.continuous, star_one,
    one_mul] at h1
  rw [← h1, ← mul_assoc, hb.transport_mul_star, one_mul]

namespace InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {t : ℝ} {y : Plane}

/-- The velocity of a loop is that of a curve in the manifold. -/
private theorem velocity_eq (j : ι) (t : ℝ) (y : Plane) :
    (⟨S.loop j (t, y), velocity I (S.loop j) (t, y)⟩ : TangentBundle I N) =
      tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) ⟨t, (1 : ℝ)⟩ := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Plane) (fun s : ℝ => (s, y)) t
      (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)).hasMFDerivAt
  have h2 := (((S.contMDiff_loop j).contMDiffAt (x := (t, y))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t h1
  exact congrArg (fun v : E => (⟨S.loop j (t, y), v⟩ : TangentBundle I N))
    (DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm

/-- A form along a loop in terms of the velocity of the curve. -/
private theorem form_eq (j : ι) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (t : ℝ) (y : Plane) :
    S.form j a (t, y) = S.bump (t, y) • (S.gauge j).turn (t, y)
      ((fun v : TangentBundle I N => T.value (a v.1) v.1 v.2)
        (tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) ⟨t, (1 : ℝ)⟩)) := by
  rw [← S.velocity_eq]
  rfl

/-- **A form along a loop after one period.** -/
theorem form_add_two_pi (j : ι) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (ht : t ∈ Icc (-S.width) (2 * Real.pi + S.width)) (hy : y ∈ S.core) :
    S.form j a (t + 2 * Real.pi, y) =
      star (S.monodromy j y) * S.form j a (t, y) * S.monodromy j y := by
  have h1 : tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) ⟨t + 2 * Real.pi, (1 : ℝ)⟩ =
      tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) ⟨t, (1 : ℝ)⟩ := by
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) (t + 2 * Real.pi) :=
      ((S.contMDiff_loop j).comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiable
        (by simp) _
    have h4 := h3.hasMFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).add_const (2 * Real.pi)).hasMFDerivAt
    have h5 : (fun s => S.loop j (s, y)) ∘ (fun s => id s + 2 * Real.pi) =
        fun s => S.loop j (s, y) := funext fun s => S.loop_add j s y
    refine Eq.trans ?_ (congrArg (fun f => tangentMap 𝓘(ℝ, ℝ) I f ⟨t, (1 : ℝ)⟩) h5)
    exact congrArg (fun v : E => (⟨S.loop j (t + 2 * Real.pi, y), v⟩ : TangentBundle I N))
      (DFunLike.congr_fun h4.mfderiv (1 : ℝ)).symm
  have h2 := Real.pi_pos
  rw [S.form_eq, S.form_eq, h1, S.turn_add j _ ht hy,
    S.bump_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy,
    S.bump_eq_one ⟨ht.1, by linarith [ht.2]⟩ hy, one_smul, one_smul]

theorem monodromy_mul_star (j : ι) (hy : y ∈ S.core) :
    S.monodromy j y * star (S.monodromy j y) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, S.norm_monodromy j hy]
  simp

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- **The forms along the loops agree near the time zero.** -/
theorem form_eq_form (j k : ι) (ha : F.forms.IsSmooth a) (ht : t ∈ Icc (-S.width) S.width)
    (hy : y ∈ S.core) : S.form j a (t, y) = S.form k a (t, y) := by
  have hc (j : ι) : Continuous fun s => S.form j a (s, y) :=
    (S.contDiff_form_const j ha).continuous.comp (Continuous.prodMk_left y)
  have h1 : EqOn (fun s => S.form j a (s, y)) (fun s => S.form k a (s, y))
      (Ioo (-S.width) S.width) := fun s hs => by
    have h2 : (fun s => S.loop j (s, y)) =ᶠ[𝓝 s] fun s => S.loop k (s, y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact S.loop_eq j k (Ioo_subset_Icc_self hr) hy
    have h3 : tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop j (s, y)) ⟨s, (1 : ℝ)⟩ =
        tangentMap 𝓘(ℝ, ℝ) I (fun s => S.loop k (s, y)) ⟨s, (1 : ℝ)⟩ :=
      Bundle.TotalSpace.ext h2.eq_of_nhds
        (heq_of_eq (DFunLike.congr_fun h2.mfderiv_eq (1 : ℝ)))
    show S.form j a (s, y) = S.form k a (s, y)
    rw [S.form_eq j, S.form_eq k, h3, S.turn_eq j k (Ioo_subset_Icc_self hs) hy]
  have h4 := h1.closure (hc j) (hc k)
  rw [closure_Ioo (by linarith [S.width_pos])] at h4
  exact h4 ht

/-- The transports along the loops agree near the time zero. -/
theorem transport_eq_transport (j k : ι) (hA : F.IsConnection A) (ht : t ∈ Icc (-S.width) S.width)
    (hy : y ∈ S.core) : PropertyP.transport (fun s => S.form j A (s, y)) t =
      PropertyP.transport (fun s => S.form k A (s, y)) t := by
  have hj := S.isImaginaryPath_form j hA y
  have h := (S.isImaginaryPath_form k hA y).eq_transport_mul_of_mem (convex_Icc _ _)
    (u := PropertyP.transport fun s => S.form j A (s, y)) ⟨neg_nonpos.2 S.width_pos.le,
      S.width_pos.le⟩ (fun s hs => by
        rw [← S.form_eq_form j k hA.1 hs hy]
        exact PropertyP.hasDerivAt_transport hj.continuous s) ht
  rwa [PropertyP.transport_zero hj.continuous, mul_one] at h

/-- **The transport along a loop after one period.** -/
theorem monodromy_mul_transport (j : ι) (hA : F.IsConnection A)
    (ht : t ∈ Icc (-S.width) (2 * Real.pi + S.width)) (hy : y ∈ S.core) :
    S.monodromy j y * PropertyP.transport (fun s => S.form j A (s, y)) (t + 2 * Real.pi) =
      PropertyP.transport (fun s => S.form j A (s, y)) t * S.holonomy A y j := by
  have hj := S.isImaginaryPath_form j hA y
  have h := hj.eq_transport_mul_of_mem (convex_Icc _ _) (u := fun s => S.monodromy j y *
    PropertyP.transport (fun s => S.form j A (s, y)) (s + 2 * Real.pi))
      ⟨neg_nonpos.2 S.width_pos.le, by linarith [S.width_pos, Real.pi_pos]⟩ (fun s hs => by
        refine (((PropertyP.hasDerivAt_transport hj.continuous _).comp_add_const s
          (2 * Real.pi)).const_mul (S.monodromy j y)).congr_deriv ?_
        rw [S.form_add_two_pi j A hs hy, mul_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          S.monodromy_mul_star j hy, one_mul, mul_assoc]) ht
  simp only [zero_add] at h
  exact h

/-- The form `a` along a loop, carried back to the time zero by the connection `A`. -/
def carried (j : ι) (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : ℍ[ℝ] :=
  PropertyP.dressed (fun s => S.form j A (s, p.2)) (fun s => S.form j a (s, p.2)) p.1

theorem continuous_carried (j : ι) (hA : F.IsConnection A) (ha : F.forms.IsSmooth a) (y : Plane) :
    Continuous fun t => S.carried j A a (t, y) := by
  have h1 := PropertyP.continuous_transport (S.isImaginaryPath_form j hA y).continuous
  have h2 : Continuous fun t => S.form j a (t, y) :=
    (S.contDiff_form_const j ha).continuous.comp (Continuous.prodMk_left y)
  exact ((PropertyP.conjugation.continuous.comp h1).mul h2).mul h1

theorem re_carried (j : ι) (hA : F.IsConnection A) (ha : F.IsConnection a) (p : ℝ × Plane) :
    (S.carried j A a p).re = 0 :=
  ((S.isImaginaryPath_form j hA p.2).dress (S.isImaginaryPath_form j ha p.2)).re p.1

/-- **The carried forms agree near the time zero.** -/
theorem carried_eq_carried (j k : ι) (hA : F.IsConnection A) (ha : F.forms.IsSmooth a)
    (ht : t ∈ Icc (-S.width) S.width) (hy : y ∈ S.core) :
    S.carried j A a (t, y) = S.carried k A a (t, y) := by
  simp only [carried, PropertyP.dressed]
  rw [S.transport_eq_transport j k hA ht hy, S.form_eq_form j k ha ht hy]

/-- **A carried form after one period** is conjugated by the holonomy. -/
theorem carried_add_two_pi (j : ι) (hA : F.IsConnection A)
    (ht : t ∈ Icc (-S.width) (2 * Real.pi + S.width)) (hy : y ∈ S.core) :
    S.carried j A a (t + 2 * Real.pi, y) =
      star (S.holonomy A y j) * S.carried j A a (t, y) * S.holonomy A y j := by
  have hm := S.monodromy_mul_star j hy
  have h1 := S.monodromy_mul_transport j hA ht hy
  simp only [carried, PropertyP.dressed]
  rw [S.form_add_two_pi j a ht hy]
  generalize PropertyP.transport (fun s => S.form j A (s, y)) (t + 2 * Real.pi) = w at *
  generalize PropertyP.transport (fun s => S.form j A (s, y)) t = u at *
  generalize S.form j a (t, y) = v
  generalize S.monodromy j y = m at *
  calc star w * (star m * v * m) * w = star (m * w) * v * (m * w) := by
        rw [star_mul]
        noncomm_ring
    _ = star (S.holonomy A y j) * (star u * v * u) * S.holonomy A y j := by
      rw [h1, star_mul]
      noncomm_ring

end InstantonKnot.LoopSystem

end FurtherProofs
