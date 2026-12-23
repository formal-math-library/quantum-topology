/-
Solutions on the ends of a four-dimensional orbifold as gradient lines with limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndLines
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd

/-!
# Solutions on the ends of an orbifold as gradient lines

A connection with limits solves the equation of anti-self-duality over a four-orbifold with
cylindrical ends, with perturbations of the slices on the ends.  If it has no component in the
direction of the time, it runs against the gradient of the perturbed Chern-Simons function on each
end, and tends to a critical connection.  If this has no parallel sections, the slices have none.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt.exists_isEndLine`: the limit.
* `FurtherProofs.Orbifold.SliceTerm.IsEndLine.eq_zero_of_covForm`: parallel sections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (pathForm pathVelocity timeSlice tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold

section Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {φ : ℝ → ℝ} {ε t : ℝ} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {f : N → ℍ[ℝ]}

/-- **The slices have no parallel sections**, because the limit has none. -/
theorem SliceTerm.IsEndLine.eq_zero_of_covForm (h : S.IsEndLine φ ε a b) (hS : S.IsRegular)
    (hφ : ∀ t, |φ t| ≤ 1) (hε : ε * ε = 1) (ht : 1 / 4 < ε * t) (hf : F.IsSmooth f)
    (hf' : ∀ x, (f x).re = 0) (h0 : F.covForm (a t) f = 0) : f = 0 := by
  have ha := h.isConnectionPath
  have hO : Convex ℝ {t | 1 / 4 < ε * t} :=
    (convex_Ioi (1 / 4 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ ε)
  have hs (t : ℝ) : F.HasSymmetries (a t) (fun x => φ (ε * t) • S.toFun (a t) x)
      S.majorant.bound := fun g hg => by
    have h1 := F.hasSymmetries_tsum (ι := Unit) (fun _ => S) (c := fun _ => φ (ε * t)) .of_finite
      (ha.isConnection t) g hg
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h1
    refine h1.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_of_le_one_left' ?_)) le_rfl)
    exact NNReal.coe_le_coe.1 (hφ _)
  have he (t : ℝ) (ht : 1 / 4 < ε * t) (x : N) (i : Fin 3) :
      F.cylinder.selfDualCurvature (pathForm a) i (t, x) + (φ (ε * t) • S.toFun (a t) x) i = 0 := by
    rw [ha.selfDualCurvature_pathForm, h.velocity_eq t x ht, PiLp.neg_apply,
      SliceTerm.gradient_apply]
    show -(_ + φ (ε * t) • S.toFun (a t) x i) + _ + φ (ε * t) • S.toFun (a t) x i = 0
    abel
  obtain ⟨ψ, h1, h2, h3, h4⟩ := ha.isConnection_pathForm.exists_covForm_eq_zero
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)) hO.ordConnected
    (q := fun t x => φ (ε * t) • S.toFun (a t) x) (fun t _ => ⟨_, .of_forall hs⟩)
    he ht ⟨hf, .of_compactSpace _, hf'⟩ h0
  -- the section does not depend on the time
  have h5 {s : ℝ} (hs : 1 / 4 < ε * s) (x : N) : ψ (s, x) = ψ (t, x) := by
    have h6 (s : ℝ) (hs : s ∈ {t | 1 / 4 < ε * t}) : HasDerivAt (fun s => ψ (s, x)) 0 s := by
      have h7 : F.cylinder.deriv 0 ψ (s, x) + ⁅(0 : ℍ[ℝ]), ψ (s, x)⁆ = 0 :=
        congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v 0) (h4 (s, x) hs)
      rw [Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero] at h7
      exact (MetricBundle.hasDerivAt_cylinder (h1.isDiffAt (s, x))).congr_deriv h7
    have h7 := hO.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs => (h6 s hs).hasDerivWithinAt) (fun t _ => by simp) ht hs
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h7
  set g : N → ℍ[ℝ] := fun x => ψ (t, x) with hg
  have h6 {s : ℝ} (hs : 1 / 4 < ε * s) (x : N) (i : Fin 3) :
      F.deriv i g x + ⁅a s x i, g x⁆ = 0 := by
    have h7 := congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v i.succ) (h4 (s, x) hs)
    have h8 : F.deriv i g x = F.cylinder.deriv i.succ ψ (s, x) :=
      (congrArg (fun g => F.deriv i g x) (funext fun x => (h5 hs x).symm)).trans
        (MetricBundle.cylinder_deriv_succ (h1.isDiffAt (s, x)) i).symm
    rw [h8, show g x = ψ (s, x) from (h5 hs x).symm]
    exact h7
  have h7 : F.covForm b g = 0 := funext fun x => PiLp.ext fun i => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
    obtain ⟨R, hR⟩ := h.exists_norm_sub_le (η / (2 * ‖g x‖ + 1)) (by positivity)
    have h8 : ε * (ε * max R 1) = max R 1 := by rw [← mul_assoc, hε, one_mul]
    have h9 := (PiLp.norm_apply_le _ i).trans
      (hR (ε * max R 1) ((le_max_left _ _).trans_eq h8.symm) x)
    have h10 := h6 (s := ε * max R 1)
      (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans_eq h8.symm)) x i
    have h11 : F.covForm b g x i = -⁅(a (ε * max R 1) x - b x) i, g x⁆ := by
      rw [QuaternionBundle.covForm_apply, eq_neg_of_add_eq_zero_left h10, PiLp.sub_apply]
      simp only [Ring.lie_def, sub_mul, mul_sub]
      abel
    rw [h11, norm_neg, zero_add]
    refine (PropertyP.Local.norm_lie_le _ _).trans ?_
    rw [le_div_iff₀ (by positivity)] at h9
    nlinarith [norm_nonneg ((a (ε * max R 1) x - b x) i)]
  have h8 : g = 0 := hS.eq_zero_of_covForm h.isCritical
    ⟨h1.slice t, .of_compactSpace _, fun x => h2 (t, x)⟩ h7
  exact funext fun x => norm_eq_zero.1 ((h3 (t, x)).symm.trans (norm_eq_zero.2 (congrFun h8 x)))

end Parallel

end FurtherProofs.Orbifold

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace} {k : κ} {φ : ℝ → ℝ}
  {Q : (M → FormSpace) → M → FormSpace} {x : ∀ k, (N k).CriticalClass}
  {a : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Solutions with limits are gradient lines with limits** on the ends. -/
theorem exists_isEndLine [ConnectedSpace (N k).Slice] (ha : W.IsPathAt k A a)
    (hN : (N k).term.IsRegular) (hφ : ∀ t, 1 ≤ t → φ t = 1) (hA : F.IsSolution Q A)
    (hQ : (W.toEnd k).IsWeightedTerm (N k).term (fun t => φ (ε k * t)) {t | 0 < ε k * t} Q)
    (hx : A ∈ W.withLimits x) : ∃ b, (N k).term.IsEndLine φ (ε k) a b := by
  obtain ⟨A₀, R₀, -, hn, hxR⟩ := hx
  have hv (t : ℝ) (y : (N k).Slice) (ht : 1 / 4 < ε k * t) :=
    ha.velocity_eq hA hQ (lt_trans (by norm_num) ht) ht y
  have hs : (W.toEnd k).IsSliceTermAfter Q 1 := fun B hB t y ht =>
    (hQ B hB t (one_pos.trans ht) y).trans ((congrArg (· • _) (hφ _ ht.le)).trans (one_smul ℝ _))
  obtain ⟨u, hu, D, B, -, hD, hDA⟩ := (hs.isSolutionAfter hA).exists_hasLimit hA.isConnection hn
    (hxR k) (r := max 1 R₀ + 1) (by linarith [le_max_left 1 R₀]) (by linarith [le_max_right 1 R₀])
    (by positivity)
  obtain ⟨R, δ, hδ, C, hC⟩ := (N k).exists_gradient_le_of_hasLimit hN hD
  -- the gradient decays
  have hε : ε k * ε k = 1 := W.sign_mul_self k
  have hε' : |ε k| = 1 := (W.toEnd k).toEnd.abs_sign
  set r := max (max 1 R₀ + 1) R with hr
  have hr1 {t : ℝ} (ht : r ≤ ε k * t) : 1 < ε k * t := by
    have h1 := (le_max_left _ _).trans ht
    linarith [le_max_left 1 R₀]
  have h1 (t : ℝ) (ht : r < ε k * t) (y : (N k).Slice) :
      ‖pathVelocity a t y‖ ≤ C * Real.exp (-δ * (ε k * t)) := by
    have h2 := hr1 ht.le
    have h3 : timeSlice D t = (N k).bundle.gaugeTransform
        (fun y => u ((W.toEnd k).toEnd.map (t, y))) (a t) := by
      rw [← ha.slice_eq (by linarith)]
      refine Eq.trans (funext fun y => PiLp.ext fun i => ?_)
        ((W.toEnd k).slice_gaugeTransform hu.1 A (one_pos.trans h2))
      exact congrArg (fun a : FormSpace => a i.succ)
        (hDA (t, y) ((le_max_left _ _).trans ht.le)).eq_of_nhds
    have h4 := (congrArg (fun b => ‖(N k).term.gradient b y‖) h3).symm.trans_le
      (hC t y ((le_max_right _ _).trans ht.le))
    have h5 := (N k).term.norm_gradient_gaugeTransform (ha.isConnectionPath.isConnection t)
      ((W.toEnd k).slice_mem_gaugeGroup hu (one_pos.trans h2)) y
    rw [hv t y (by linarith), hφ _ h2.le, one_smul_gradient, norm_neg]
    exact h5.symm.trans_le h4
  have h2 : (N k).term.IsFlowLine {t | r < ε k * t} a := by
    refine ⟨ha.isConnectionPath, fun t ht y => ?_⟩
    have h3 := hr1 (le_of_lt ht)
    have h4 := hv t y (by linarith)
    rw [hφ _ h3.le, one_smul_gradient] at h4
    exact h4 ▸ (MetricBundle.hasDerivAt_cylinder
      (ha.isConnectionPath.isSmooth.isDiffAt (t, y))).differentiableAt.hasDerivAt
  obtain ⟨X, hX, hd⟩ := h2.exists_isCritical_expDecays (N k).frame.finrank_eq hδ hε' h1
  refine ⟨X, ha.isConnectionPath, fun t y ht => hv t y ht, hX, fun η hη => ?_, fun η hη => ?_⟩
  · obtain ⟨K, hK⟩ := hd 0
    obtain ⟨R', hR'⟩ := eventually_atTop.1
      (hK.and ((tendsto_mul_exp hδ K).eventually_le_const hη))
    refine ⟨R', fun t ht y => ?_⟩
    obtain ⟨h3, h4⟩ := hR' _ ht
    beta_reduce at h3
    rw [show ε k * (ε k * t) = t by rw [← mul_assoc, hε, one_mul]] at h3
    have h5 := ((N k).bundle.forms.cylinder.enorm_le_orderSize 0
      (fun p : ℝ × (N k).Slice => a p.1 p.2 - X p.2) (t, y)).trans ((le_iSup (fun y =>
        (N k).bundle.forms.cylinder.orderSize 0 (fun p => a p.1 p.2 - X p.2) (t, y)) y).trans h3)
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    exact h5.trans h4
  · obtain ⟨R', hR'⟩ := eventually_atTop.1 ((tendsto_mul_exp hδ C).eventually_le_const hη)
    exact ⟨max R' (r + 1), fun t ht y => (h1 t (by linarith [(le_max_right _ _).trans ht]) y).trans
      (hR' _ ((le_max_left _ _).trans ht))⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends.IsPathAt
