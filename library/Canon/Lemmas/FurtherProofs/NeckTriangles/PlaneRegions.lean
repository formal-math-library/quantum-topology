/-
Compact regions of the plane and the maps into symmetric products that are holomorphic in them.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossAvoidance
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.DivisorIsolated

/-!
# Maps of compact regions of the plane

Every connected component of a compact set of the plane reaches its frontier.  So a map into a
symmetric product that satisfies the equation of a structure in the interior, the structure being
`i` where one of the points lies in an open set, meets the divisors of the points of this set at
isolated times if it does not meet them on the frontier; and a function that is holomorphic where
its values are in a cell, near the cross on the frontier and of little area stays near the cross.

## Main definitions

* `FurtherProofs.NeckTriangles.SolvesAt`: the equation of a structure at a time.

## Main results

* `FurtherProofs.NeckTriangles.exists_isPreconnected_reaching_frontier`: the components.
* `FurtherProofs.NeckTriangles.forall_exists_mem_points_of_frontier`: all divisors or none.
* `FurtherProofs.NeckTriangles.proj_mem_crossNbhd_of_isCompact`: staying near the cross.
* `FurtherProofs.NeckTriangles.SolvesAt.differentiableAt_lift`: the lift of a sum.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- Every point of a compact set of the plane lies in a connected part of it that reaches a point
of its frontier. -/
theorem exists_isPreconnected_reaching_frontier {Q : Set ℂ} (hQ : IsCompact Q) {z : ℂ}
    (hz : z ∈ Q) : ∃ L ⊆ Q, IsPreconnected L ∧ z ∈ L ∧ ∃ w ∈ L, w ∉ interior Q := by
  refine ⟨connectedComponentIn Q z, connectedComponentIn_subset Q z,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn hz, ?_⟩
  by_contra! h
  set L := connectedComponentIn Q z with hL
  have hLc : IsClosed L := by
    refine isClosed_of_closure_subset ?_
    have hsub : closure L ⊆ Q :=
      hQ.isClosed.closure_subset_iff.2 (connectedComponentIn_subset Q z)
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz)) hsub
  have hLo : IsOpen L := isOpen_iff_mem_nhds.2 fun w hw => by
    obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (h w hw))
    refine mem_of_superset (ball_mem_nhds w hr) ?_
    rw [hL, connectedComponentIn_eq hw]
    exact (convex_ball w r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hrQ
  exact noncompact_univ ℂ (hQ.of_isClosed_subset isClosed_univ
    ((IsClopen.eq_univ ⟨hLc, hLo⟩ ⟨z, mem_connectedComponentIn hz⟩) ▸
      connectedComponentIn_subset Q z))

/-- A number within one of the cross that is in no cell is within `7/8` of it. -/
theorem proj_mem_crossNbhd_of_notMem_frameCell {w : ℂ} (h : AngleTorus.proj w ∈ crossNbhd 1)
    (hw : ∀ m n : ℤ, w ∉ frameCell m n) : AngleTorus.proj w ∈ crossNbhd (7 / 8) := by
  have hπ := Real.pi_gt_three
  by_contra hcon
  simp only [proj_mem_crossNbhd_iff, not_or, not_exists, not_lt] at hcon
  have key : ∀ x : ℝ, (∀ m : ℤ, 7 / 8 ≤ |x - 2 * Real.pi * m|) → ∃ m : ℤ,
      x ∈ Ioo (2 * Real.pi * m + 3 / 4) (2 * Real.pi * (m + 1) - 3 / 4) ∧
      ((∃ j : ℤ, |x - 2 * Real.pi * j| < 1) → 3 / 4 < |x - (2 * Real.pi * m + Real.pi)|) := by
    intro x hx
    set m := ⌊x / (2 * Real.pi)⌋
    have h1 : 2 * Real.pi * m ≤ x := by
      have := Int.floor_le (x / (2 * Real.pi))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have h2 : x < 2 * Real.pi * (m + 1) := by
      have := Int.lt_floor_add_one (x / (2 * Real.pi))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
    have h3 := hx m
    have h4 := hx (m + 1)
    rw [abs_of_nonneg (sub_nonneg.2 h1)] at h3
    push_cast at h4
    rw [abs_of_nonpos (sub_nonpos.2 h2.le)] at h4
    refine ⟨m, ⟨lt_sub_iff_add_lt'.1 (lt_of_lt_of_le (by norm_num) h3), by linarith⟩, fun ⟨j, hj⟩ =>
        ?_⟩
    rw [abs_lt] at hj
    rcases le_or_gt j m with hle | hlt
    · have : (j : ℝ) ≤ m := by exact_mod_cast hle
      exact lt_abs.2 (Or.inr (by nlinarith))
    · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      exact lt_abs.2 (Or.inl (by nlinarith))
  obtain ⟨m, hm, hm'⟩ := key w.re hcon.1
  obtain ⟨n, hn, hn'⟩ := key w.im hcon.2
  exact hw m n ⟨⟨hm, hn⟩, (proj_mem_crossNbhd_iff.1 h).imp hm' hn'⟩

/-- **Little area keeps a function near the cross** on a compact region with frontier near it. -/
theorem proj_mem_crossNbhd_of_isCompact {F : ℂ → ℂ} {Q : Set ℂ} (hQ : IsCompact Q)
    (hF : ContinuousOn F Q)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → AngleTorus.proj (F z) ∈ crossNbhd (3 / 4))
    (hd : ∀ w ∈ interior Q, (∃ m n, F w ∈ frameCell m n) → ∀ᶠ y in 𝓝 w, DifferentiableAt ℂ F y)
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      ENNReal.ofReal (Real.pi / 4))
    {z : ℂ} (hz : z ∈ Q) : AngleTorus.proj (F z) ∈ crossNbhd (7 / 8) := by
  obtain ⟨L, hLQ, hL, hzL, z₀, hz₀, hz₀'⟩ := exists_isPreconnected_reaching_frontier hQ hz
  have hcell : ∀ y ∈ Q, ∀ m n : ℤ, F y ∉ frameCell m n := fun y hy m n =>
    notMem_of_lintegral_det_lt hQ hF (isOpen_frameCell m n) (isPreconnected_frameCell m n)
      (fun w hw hwi hwU => notMem_frameCell (hbd w hw hwi) m n hwU)
      (fun w hw hwU => hd w hw ⟨m, n, hwU⟩) (harea.trans_le (le_volume_frameCell m n)) hy
  exact proj_mem_crossNbhd_of_notMem_frameCell
    (proj_mem_crossNbhd_of_isPreconnected hL (hF.mono hLQ) (fun y hy => hcell y (hLQ hy)) hz₀
      (hbd z₀ (hLQ hz₀) hz₀') hzL) (hcell z hz)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {m : ℕ}

/-- The map `v` of the plane is differentiable at `z` and satisfies there the equation of the
structure `J`. -/
def SolvesAt (J : ∀ y : SymmetricProductSpace S m,
      TangentSpace 𝓘(ℝ, Fin m → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) y)
    (v : ℂ → SymmetricProductSpace S m) (z : ℂ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) v z ∧
    planeDeriv v z Complex.I = J (v z) (planeDeriv v z 1)

/-- **All divisors or none.**  Let a map of a compact region solve equations in the interior whose
structures are `i` where a point lies in an open set `W`.  If it does not meet on the frontier the
divisors of a connected set `P ⊆ W`, it meets all of them if it meets one. -/
theorem forall_exists_mem_points_of_frontier [CompactSpace S] {Q : Set ℂ} (hQ : IsCompact Q)
    {J : ℂ → ∀ y : SymmetricProductSpace S m,
      TangentSpace 𝓘(ℝ, Fin m → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) y}
    {v : ℂ → SymmetricProductSpace S m} (hvc : ContinuousOn v Q)
    (hv : ∀ z ∈ interior Q, SolvesAt (J z) v z) {W P : Set S} (hW : IsOpen W) (hPW : P ⊆ W)
    (hP : IsPreconnected P)
    (hJ : ∀ z ∈ interior Q, ∀ y : SymmetricProductSpace S m, (∃ a ∈ points y, a ∈ W) →
      ∀ ξ : Fin m → ℂ, J z y ξ = Complex.I • ξ)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → ∀ p ∈ P, p ∉ points (v z))
    {p₁ : S} (hp₁ : p₁ ∈ P) {z₁ : ℂ} (hz₁ : z₁ ∈ Q) (h₁ : p₁ ∈ points (v z₁)) :
    ∀ p ∈ P, ∃ z ∈ interior Q, p ∈ points (v z) := by
  set O : Set (SymmetricProductSpace S m) := {y | ∃ a ∈ points y, a ∈ W} with hO
  have hOo : IsOpen O := Bubble.isOpen_setOf_exists_mem hW
  have hhol : ∀ z ∈ interior Q, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) v z ∧
      (v z ∈ O → planeDeriv v z Complex.I = Complex.I • planeDeriv v z 1) := fun z hz =>
    ⟨(hv z hz).1, fun hzO => (hv z hz).2.trans (hJ z hz _ hzO _)⟩
  refine Bubble.forall_exists_mem_points hQ hP hOo hvc (fun p hp z hz hpz => ?_) hhol hp₁ hz₁ h₁
  have hzi : z ∈ interior Q := by_contra fun h => hbd z hz h p hp hpz
  refine ⟨hzi, ⟨p, hpz, hPW hp⟩, ?_⟩
  set H : Set ℂ := {w | p ∈ points (v w)} with hH
  -- at a meeting in the interior the meetings fill a neighbourhood or are isolated
  have hdich : ∀ w ∈ interior Q, w ∈ H → (∀ᶠ y in 𝓝 w, y ∈ H) ∨ ∀ᶠ y in 𝓝[≠] w, y ∉ H := by
    intro w hw hwH
    have hwc : ContinuousAt v w := hvc.continuousAt (mem_interior_iff_mem_nhds.1 hw)
    refine Bubble.eventually_mem_points_or_notMem hwc ?_ hwH
    filter_upwards [isOpen_interior.mem_nhds hw, hwc.preimage_mem_nhds
      (hOo.mem_nhds ⟨p, hwH, hPW hp⟩)] with y hy hyO using ⟨(hhol y hy).1, (hhol y hy).2 hyO⟩
  refine (hdich z hzi hpz).resolve_left fun hfill => ?_
  have hK : IsClosed (Q ∩ H) := by
    refine hvc.preimage_isClosed_of_isClosed hQ.isClosed (t := {s | p ∈ points s}) ?_
    rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage]
    simp only [preimage_ofPred_eq, SymmetricProductSpace.mem_points_mk]
    rw [ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_apply k) continuous_const
  -- the interior of the meetings is open and closed
  set G : Set ℂ := interior (Q ∩ H) with hG
  have hzG : z ∈ G := mem_interior_iff_mem_nhds.2
    (inter_mem (mem_interior_iff_mem_nhds.1 hzi) hfill)
  have hGc : IsClosed G := by
    refine isClosed_of_closure_subset fun b hb => ?_
    have hbK : b ∈ Q ∩ H := hK.closure_subset (closure_mono interior_subset hb)
    have hbi : b ∈ interior Q := by_contra fun h => hbd b hbK.1 h p hp hbK.2
    rcases hdich b hbi hbK.2 with h | h
    · exact mem_interior_iff_mem_nhds.2 (inter_mem (mem_interior_iff_mem_nhds.1 hbi) h)
    · by_contra hbG
      obtain ⟨y, hyH, hyG⟩ : ∃ y, y ∉ H ∧ y ∈ G := by
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hb _ (eventually_nhdsWithin_iff.1 h)
        exact ⟨y, hy1 fun e => hbG (e ▸ hy2), hy2⟩
      exact hyH (interior_subset hyG).2
  exact noncompact_univ ℂ (hQ.of_isClosed_subset isClosed_univ
    ((IsClopen.eq_univ ⟨hGc, isOpen_interior⟩ ⟨z, hzG⟩) ▸ fun y hy => (interior_subset hy).1))

variable {J : ∀ y : SymmetricProductSpace S m,
    TangentSpace 𝓘(ℝ, Fin m → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) y}
  {v : ℂ → SymmetricProductSpace S m} {z : ℂ}

/-- **The lift is complex differentiable** at a time at which the derivative of the sum turns the
structure into `i`. -/
theorem SolvesAt.differentiableAt_lift (hv : SolvesAt J v z)
    {σ : SymmetricProductSpace S m → AngleTorus} {F : ℂ → ℂ} (hFc : ContinuousAt F z)
    (hF : ∀ᶠ w in 𝓝 z, AngleTorus.proj (F w) = σ (v w))
    (hσ : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℂ) σ (v z))
    (hhol : ∀ a : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℂ) σ (v z) (J (v z) a) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℂ) σ (v z) a)) :
    DifferentiableAt ℂ F z := by
  set p := σ (v z) with hp
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (σ ∘ v) z := hσ.comp z hv.1
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (σ ∘ v) z with hL
  have hch := StandardDisk.hasFDerivAt_chartAt_comp hcomp hL
  have hFw : AngleTorus.proj (F z) = p := hF.self_of_nhds
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj p (F z) (hFw ▸ mem_chart_source ℂ p)
  have hev : (fun w => chartAt ℂ p (σ (v w)) - k) =ᶠ[𝓝 z] F := by
    filter_upwards [hF, hFc.eventually hk] with w hw hw'
    rw [← hw, hw', add_sub_cancel_right]
  have hder : HasFDerivAt F L z := (hch.sub_const k).congr_of_eventuallyEq hev.symm
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv, smul_eq_mul]
  have hval : ∀ a : ℂ, L a = mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℂ) σ (v z) (planeDeriv v z a) :=
    fun a => by
      rw [hL, mfderiv_comp z hσ hv.1]
      rfl
  rw [hval, hval, hv.2]
  exact hhol _

/-- A map of tuples that turns the structure of a solution into `i` gives a map that satisfies the
Cauchy–Riemann equations. -/
theorem SolvesAt.planeDeriv_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {m' : ℕ} (hv : SolvesAt J v z)
    {g : SymmetricProductSpace S m → SymmetricProductSpace S' m'}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m' → ℂ) g (v z))
    (hgJ : ∀ a : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m' → ℂ) g (v z) (J (v z) a) =
      Complex.I • (show Fin m' → ℂ from mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m' → ℂ) g (v z) a)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m' → ℂ) (fun w => g (v w)) z ∧
      planeDeriv (fun w => g (v w)) z Complex.I =
        Complex.I • planeDeriv (fun w => g (v w)) z 1 := by
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m' → ℂ) (g ∘ v) z := hg.comp z hv.1
  refine ⟨hcomp, ?_⟩
  have hval : ∀ a : ℂ, planeDeriv (fun w => g (v w)) z a =
      mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m' → ℂ) g (v z) (planeDeriv v z a) := fun a => by
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m' → ℂ) (g ∘ v) z a = _
    rw [mfderiv_comp z hg hv.1]
    rfl
  rw [hval, hval, hv.2]
  exact hgJ _

end FurtherProofs.NeckTriangles

end
