/-
Connections over some charts of a bifold atlas extend to all charts.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Restriction
import Canon.Lemmas.GaugeAnalysis.Marking.Transport

/-!
# Connections and the charts of an atlas

A connection on a bifold bundle is given over some charts which cover the bifold: its components
over any other chart are the pulled back ones.

## Main definitions

* `InstantonWeb.pulledConnection`: the components of a connection pulled back along a change of
  charts and frames.

## Main results

* `InstantonWeb.pulledConnection_eq`: they do not depend on the chart from which they are pulled
  back.
* `InstantonWeb.exists_isConnection_part`: a connection over some charts extends to all charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)

noncomputable section

namespace InstantonWeb

variable {n : ℕ}

/-- The components of a connection pulled back along the change of charts `ψ` with the change of
frames `h`. -/
def pulledConnection (ψ : Coord n → Coord n) (h : Coord n → End3) (B : Coord n → Fin n → End3)
    (r : Coord n) (μ : Fin n) : End3 :=
  star (h r) * ((∑ ν, jacobian ψ r ν μ • B (ψ r) ν) * h r + pderiv μ h r)

/-- Pulling back along a composite. -/
theorem pulledConnection_comp {ψ φ : Coord n → Coord n} {h k : Coord n → End3} {r : Coord n}
    (hψ : DifferentiableAt ℝ ψ r) (hφ : DifferentiableAt ℝ φ (ψ r)) (hh : DifferentiableAt ℝ h r)
    (hk : DifferentiableAt ℝ k (ψ r)) (hkr : IsRotation (k (ψ r))) (B : Coord n → Fin n → End3)
    (μ : Fin n) : pulledConnection (φ ∘ ψ) (fun r => k (ψ r) * h r) B r μ =
      pulledConnection ψ h (pulledConnection φ k B) r μ := by
  set X : End3 := ∑ α, jacobian ψ r α μ • ∑ ν, jacobian φ (ψ r) ν α • B (φ (ψ r)) ν with hX
  set Y : End3 := ∑ α, jacobian ψ r α μ • pderiv α k (ψ r) with hY
  have h1 : pderiv μ (fun r => k (ψ r) * h r) r = Y * h r + k (ψ r) * pderiv μ h r := by
    refine (pderiv_mul_end (f := fun y => k (ψ y)) (hk.comp r hψ) hh μ).trans ?_
    rw [pderiv_comp hk hψ]
  have h2 : ∑ ν, jacobian (φ ∘ ψ) r ν μ • B ((φ ∘ ψ) r) ν = X := by
    have h (ν : Fin n) : jacobian (φ ∘ ψ) r ν μ • B (φ (ψ r)) ν =
        ∑ α, jacobian ψ r α μ • jacobian φ (ψ r) ν α • B (φ (ψ r)) ν := by
      rw [jacobian_comp hφ hψ, Matrix.mul_apply]
      refine (Finset.sum_smul (R := ℝ) (M := End3)).trans (Finset.sum_congr rfl fun α _ => ?_)
      exact (congrArg (· • B (φ (ψ r)) ν) (mul_comm _ _)).trans (mul_smul _ _ _)
    refine (Finset.sum_congr rfl fun ν _ => h ν).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun α _ => Finset.smul_sum.symm
  have h3 : ∑ α, jacobian ψ r α μ • pulledConnection φ k B (ψ r) α =
      star (k (ψ r)) * (X * k (ψ r) + Y) := by
    rw [hX, hY, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by
      rw [smul_mul_end3]
      exact (mul_smul_end3 _ _ _).symm.trans (congrArg _ (smul_add _ _ _))
  show star (k (ψ r) * h r) * (_ * (k (ψ r) * h r) + _) = star (h r) * (_ * h r + _)
  rw [h1, h2, h3, star_mul]
  have h4 : star (k (ψ r)) * (k (ψ r) * pderiv μ h r) = pderiv μ h r := by
    rw [← mul_assoc, hkr.1, one_mul]
  simp only [mul_add, add_mul, mul_assoc, h4]
  abel

/-- The pulled back components depend on the changes of charts and frames near the point and on the
connection at its image. -/
theorem pulledConnection_congr {ψ φ : Coord n → Coord n} {h k : Coord n → End3} {r : Coord n}
    (hψ : ψ =ᶠ[𝓝 r] φ) (hh : h =ᶠ[𝓝 r] k) {B B' : Coord n → Fin n → End3}
    (hB : B (ψ r) = B' (ψ r)) : pulledConnection ψ h B r = pulledConnection φ k B' r := by
  have h1 : ∀ ν μ, jacobian ψ r ν μ = jacobian φ r ν μ := fun ν μ => by
    simp only [jacobian, Matrix.of_apply, hψ.fderiv_eq]
  funext μ
  simp only [pulledConnection, h1, hh.self_of_nhds, ← hψ.self_of_nhds, hB, pderiv, hh.fderiv_eq]

/-- The law of a connection along a change of charts says that its components are pulled back. -/
theorem eq_pulledConnection_iff {ψ : Coord n → Coord n} {h : Coord n → End3} {r : Coord n}
    (hr : IsRotation (h r)) {B : Coord n → Fin n → End3} {b : End3} {μ : Fin n} :
    b = pulledConnection ψ h B r μ ↔
      (∑ ν, jacobian ψ r ν μ • B (ψ r) ν) * h r = h r * b - pderiv μ h r := by
  constructor
  · rintro rfl
    rw [pulledConnection, ← mul_assoc, mul_star_of_isRotation hr, one_mul, add_sub_cancel_right]
  · intro e
    rw [pulledConnection, e, sub_add_cancel, ← mul_assoc, hr.1, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index}
  {hκ : A.Covers κ} {Q : BifoldBundle A} {i i' : A.Index} {U V : Set (Coord n)}
  {ψ φ : Coord n → Coord n} {h k : Coord n → End3} {r : Coord n}

/-- Near each point of a chart there is a change of charts and frames to a chart `κ j`. -/
theorem exists_isFrameChange_part (hκ : A.Covers κ) (Q : BifoldBundle A) (hr : r ∈ A.domain i) :
    ∃ (j : ι) (V : Set (Coord n)) (φ : Coord n → Coord n) (h : Coord n → End3), r ∈ V ∧
      IsFrameChange Q i (κ j) V φ h := by
  obtain ⟨j, y, hy, e⟩ := hκ (A.chart i r)
  obtain ⟨V, φ, hV, hrV, hVd, -, hm, hφ, ho⟩ := A.exists_lift i (κ j) r hr y hy e.symm
  obtain ⟨h, hh⟩ := exists_isFrameChange Q (⟨hV, hVd, hm, hφ, ho⟩ : A.IsLift i (κ j) V φ)
  exact ⟨j, V, φ, h, hrV, hh⟩

/-- **Pulling back from a chart `κ j` does not depend on the chart.** -/
theorem pulledConnection_eq {B : FrameOneForm (A.part hκ)} (hB : (Q.part hκ).IsConnection B)
    {j j' : ι} (hh : IsFrameChange Q i (κ j) U ψ h) (hk : IsFrameChange Q i (κ j') V φ k)
    (hr : r ∈ U) (hr' : r ∈ V) :
    pulledConnection ψ h (B j) r = pulledConnection φ k (B j') r := by
  obtain ⟨W, χ, hχ, hrW, hχr, hW, hχψ⟩ := hh.isLift.exists_inverse hr
  obtain ⟨g, hg⟩ := exists_isFrameChange Q (hk.isLift.comp hχ)
  have hrg : ψ r ∈ W ∩ χ ⁻¹' V := ⟨hrW, by rwa [mem_preimage, hχr]⟩
  have hg' : IsFrameChange (Q.part hκ) j j' _ (φ ∘ χ) g := ⟨hg.isLift, hg.contDiffOn, hg.apply_eq⟩
  have h1 : B j (ψ r) = pulledConnection (φ ∘ χ) g (B j') (ψ r) := funext fun μ =>
    (eq_pulledConnection_iff (hg.isRotation hrg)).2 (hg'.mul_connection hB hrg μ)
  have hgh := hh.trans hg
  have hrgh : r ∈ U ∩ ψ ⁻¹' (W ∩ χ ⁻¹' V) := ⟨hr, hrg⟩
  have hd {f : Coord n → End3} {O : Set (Coord n)} {x : Coord n} (hf : ContDiffOn ℝ ∞ f O)
      (hO : IsOpen O) (hx : x ∈ O) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  rw [pulledConnection_congr (.refl _ _) (.refl _ _) h1]
  refine (funext fun μ => (pulledConnection_comp ((hh.contDiffAt hr).differentiableAt (by simp))
    ((hg.contDiffAt hrg).differentiableAt (by simp)) (hd hh.contDiffOn hh.isLift.1 hr)
    (hd hg.contDiffOn hg.isLift.1 hrg) (hg.isRotation hrg) _ _).symm).trans ?_
  have e1 : (φ ∘ χ) ∘ ψ =ᶠ[𝓝 r] φ := hχψ.mono fun q hq => congrArg φ hq
  refine pulledConnection_congr e1 ?_ rfl
  filter_upwards [e1.eventually_nhds, hgh.isLift.1.mem_nhds hrgh, hk.isLift.1.mem_nhds hr']
    with q hq hq1 hq2 using hgh.eq_of_eventuallyEq hk hq1 hq2 hq

/-- The components pulled back along a change of charts and frames are smooth. -/
theorem contDiffOn_pulledConnection (hh : IsFrameChange Q i i' U ψ h) {B : Coord n → Fin n → End3}
    (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) (A.domain i')) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun r => pulledConnection ψ h B r μ) U := by
  have h1 : ContDiffOn ℝ ∞ (fun r => pderiv μ h r) U :=
    (hh.contDiffOn.fderiv_of_isOpen hh.isLift.1 (m := ∞) le_rfl).clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun r => ∑ ν, jacobian ψ r ν μ • B (ψ r) ν) U :=
    ContDiffOn.sum fun ν _ => ContDiffOn.smul
      (fun x hx => (contDiffAt_jacobian (hh.contDiffAt hx) ν μ).contDiffWithinAt)
      ((hB ν).comp hh.isLift.2.2.2.1 hh.isLift.2.2.1)
  exact (BifoldConnection.contDiff_star.comp_contDiffOn hh.contDiffOn).mul
    ((h2.mul hh.contDiffOn).add h1)

/-- The components pulled back along a change of charts and frames are skew. -/
theorem star_pulledConnection (hh : IsFrameChange Q i i' U ψ h) (hr : r ∈ U)
    {B : Coord n → Fin n → End3} (hB : ∀ x μ, star (B x μ) = -B x μ) (μ : Fin n) :
    star (pulledConnection ψ h B r μ) = -pulledConnection ψ h B r μ := by
  have hrot := hh.isRotation hr
  have h1 : star (pderiv μ h r) = -(star (h r) * pderiv μ h r * star (h r)) := by
    rw [← GaugeAnalysis.Marking.pderiv_star, GaugeAnalysis.Marking.pderiv_star_rotation
      ((hh.contDiffOn.contDiffAt (hh.isLift.1.mem_nhds hr)).differentiableAt (by simp))
      (eventually_of_mem (hh.isLift.1.mem_nhds hr) fun t ht => hh.isRotation ht)]
  have h2 : star (∑ ν, jacobian ψ r ν μ • B (ψ r) ν) = -∑ ν, jacobian ψ r ν μ • B (ψ r) ν := by
    refine (map_sum (starL' ℝ : End3 ≃L[ℝ] End3) _ _).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine (map_smul (starL' ℝ : End3 ≃L[ℝ] End3) _ _).trans ?_
    exact (congrArg (jacobian ψ r ν μ • ·) (hB _ _)).trans (smul_neg _ _)
  rw [pulledConnection, star_mul, star_star, star_add_end3, star_mul, h1, h2, add_mul, neg_mul_end3,
    mul_neg_end3, neg_mul_end3, mul_assoc _ (star (h r)), hrot.1, mul_one, mul_add, neg_add,
    mul_assoc]

/-- The identity with the identity of frames is a change of charts and frames. -/
theorem isFrameChange_one (Q : BifoldBundle A) (i : A.Index) :
    IsFrameChange Q i i (A.domain i) id fun _ => 1 :=
  ⟨.refl i, contDiffOn_const, fun hr hf => (Q.transition_self i _ ⟨hr, hf⟩).symm⟩

/-- Pulling back along the identity. -/
theorem pulledConnection_id (B : Coord n → Fin n → End3) (r : Coord n) :
    pulledConnection id (fun _ => 1) B r = B r := by
  funext μ
  have h1 : ∑ ν, jacobian id r ν μ • B (id r) ν = B r μ := by
    refine (Finset.sum_eq_single μ (fun ν _ h => ?_) (by simp)).trans ?_
    · rw [jacobian_id, Matrix.one_apply_ne h]
      exact zero_smul ℝ (B r ν)
    · rw [jacobian_id, Matrix.one_apply_eq]
      exact one_smul ℝ (B r μ)
  rw [pulledConnection, h1]
  simp [pderiv]

/-- A connection is known from its components over some charts which cover. -/
theorem BifoldBundle.IsConnection.eq_of_part {B B' : FrameOneForm A} (hκ : A.Covers κ)
    (hB : Q.IsConnection B) (hB' : Q.IsConnection B') (h : B ∘ κ = B' ∘ κ) : B = B' := by
  funext i r μ
  by_cases hr : r ∈ A.domain i
  · obtain ⟨j, V, φ, k, hrV, hk⟩ := exists_isFrameChange_part hκ Q hr
    rw [(eq_pulledConnection_iff (hk.isRotation hrV)).2 (hk.mul_connection hB hrV μ),
      (eq_pulledConnection_iff (hk.isRotation hrV)).2 (hk.mul_connection hB' hrV μ),
      show B (κ j) = B' (κ j) from congrFun h j]
  · rw [hB.2.1 i r hr, hB'.2.1 i r hr]

/-- **A connection over some charts extends to all charts.** -/
theorem exists_isConnection_part {B : FrameOneForm (A.part hκ)}
    (hB : (Q.part hκ).IsConnection B) :
    ∃ B' : FrameOneForm A, Q.IsConnection B' ∧ B' ∘ κ = B := by
  classical
  choose j V φ h hrV hh using fun i r (hr : r ∈ A.domain i) => exists_isFrameChange_part hκ Q hr
  let B' : FrameOneForm A := fun i r => if hr : r ∈ A.domain i then
    pulledConnection (φ i r hr) (h i r hr) (B (j i r hr)) r else 0
  have hB' : ∀ {i : A.Index} {k : ι} {U ψ g r}, IsFrameChange Q i (κ k) U ψ g → r ∈ U →
      B' i r = pulledConnection ψ g (B k) r := fun {i k U ψ g r} hg hr => by
    have hri := hg.isLift.2.1 hr
    rw [show B' i r = _ from dif_pos hri]
    exact pulledConnection_eq hB (hh i r hri) hg (hrV i r hri) hr
  refine ⟨B', ⟨fun i μ r hr => ?_, fun i r hr => dif_neg hr, fun i r μ => ?_,
    fun i i' U ψ hψ r hr hf μ => ?_⟩, funext fun i => funext fun r => ?_⟩
  · refine (((contDiffOn_pulledConnection (hh i r hr) (hB.1 _) μ).contDiffAt
      ((hh i r hr).isLift.1.mem_nhds (hrV i r hr))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(hh i r hr).isLift.1.mem_nhds (hrV i r hr)] with q hq
    rw [hB' (hh i r hr) hq]
  · by_cases hr : r ∈ A.domain i
    · rw [hB' (hh i r hr) (hrV i r hr)]
      exact star_pulledConnection (hh i r hr) (hrV i r hr) (hB.2.2.1 _) μ
    · rw [show B' i r = 0 from dif_neg hr]
      exact (map_zero (starL' ℝ : End3 ≃L[ℝ] End3)).trans neg_zero.symm
  · obtain ⟨w, hw⟩ := exists_isFrameChange Q hψ
    obtain ⟨j, V, φ, k, hrV, hk⟩ := exists_isFrameChange_part hκ Q (hψ.2.2.1 hr)
    have hd {f : Coord n → End3} {O : Set (Coord n)} {x : Coord n} (hf : ContDiffOn ℝ ∞ f O)
        (hO : IsOpen O) (hx : x ∈ O) : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have h1 : B' i r μ = pulledConnection ψ w (B' i') r μ := by
      rw [hB' (hw.trans hk) ⟨hr, hrV⟩, pulledConnection_congr (.refl _ _) (.refl _ _) (hB' hk hrV)]
      exact pulledConnection_comp ((hw.contDiffAt hr).differentiableAt (by simp))
        ((hk.contDiffAt hrV).differentiableAt (by simp)) (hd hw.contDiffOn hψ.1 hr)
        (hd hk.contDiffOn hk.isLift.1 hrV) (hk.isRotation hrV) _ _
    have h2 : w =ᶠ[𝓝 r] fun t => Q.transition i i' t (ψ t) := by
      filter_upwards [hψ.1.mem_nhds hr, (isOpen_setOf_isFree (A.axes i)).mem_nhds hf] with t ht htf
        using hw.apply_eq ht htf
    have h3 := (eq_pulledConnection_iff (hw.isRotation hr)).1 h1
    rwa [hw.apply_eq hr hf, show pderiv μ w r = pderiv μ (fun t => Q.transition i i' t (ψ t)) r by
      simp only [pderiv, h2.fderiv_eq]] at h3
  · by_cases hr : r ∈ A.domain (κ i)
    · exact (hB' (isFrameChange_one Q (κ i)) hr).trans (pulledConnection_id _ _)
    · exact (dif_neg hr).trans (hB.2.1 i r hr).symm

end InstantonWeb
