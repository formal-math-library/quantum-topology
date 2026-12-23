/-
Model connections of singular bundle data that are changed away from the surface and the sheet.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.Gauge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Data of a cobordism with another model connection

A model connection of singular bundle data over `ℝ × S³` may be changed arbitrarily away from the
surface and the sheet.  So the data of a cobordism have others beside them that differ from them
only near one point.

## Main results

* `SingularInstanton.IsSingularModelAlong.congr`: the condition on a model connection is one near
  the surface and the sheet.
* `SingularInstanton.CobordismData.exists_model_ne`: data that differ near a point.
-/

open Set Filter Metric
open scoped Quaternion ContDiff Topology

noncomputable section

namespace SingularInstanton

variable {A A' : PairPath} {γ : ℝ → ℝ × ℍ[ℝ]} {S R N : Set (ℝ × ℍ[ℝ])}

/-- Connections that agree along a curve have the same holonomy around it. -/
theorem holonomyCylinder_congr (h : ∀ τ, (A' (γ τ).1).1 (γ τ).2 = (A (γ τ).1).1 (γ τ).2 ∧
      ∀ k, (A' (γ τ).1).2 k (γ τ).2 = (A (γ τ).1).2 k (γ τ).2) :
    holonomyCylinder A' γ = holonomyCylinder A γ := by
  have h' : alongCurveCylinder A' γ = alongCurveCylinder A γ := funext fun τ => by
    rw [alongCurveCylinder, alongCurveCylinder, (h τ).1, alongCurve_congr (h τ).2]
  unfold holonomyCylinder IsTransportCylinder
  rw [h']

/-- A model connection of singular bundle data may be changed away from the surface and the
sheet. -/
theorem IsSingularModelAlong.congr (hA : IsSingularModelAlong S R A)
    (hA' : IsSmoothSection (sliceComplement S R) fun t => restrict (sliceComplement S R t) (A' t))
    (hN : IsOpen N) (hSR : S ∪ R ⊆ N)
    (h : ∀ t x, (t, x) ∈ N → (A' t).1 x = (A t).1 x ∧ ∀ k, (A' t).2 k x = (A t).2 k x) :
    IsSingularModelAlong S R A' := by
  refine ⟨hA', fun p hp => ?_, fun δ hδ h1 => ?_⟩
  · obtain ⟨U, n, E, β, hU, hpU, hn, hEβ, hF⟩ := hA.2.1 p hp
    refine ⟨U ∩ N, n, E, β, hU.inter hN, ⟨hpU, hSR hp⟩, hn.mono fun q hq => ⟨hq.1.1, hq.2⟩,
      fun k => ⟨(hEβ k).1.mono fun q hq => ⟨hq.1, hq.2.1⟩,
        (hEβ k).2.mono fun q hq => ⟨hq.1, hq.2.1⟩⟩, fun t x hx hxU => ?_⟩
    obtain ⟨hre, hn1, hcurv, hpar⟩ := hF t x hx hxU.1
    have ht : ∀ᶠ s in 𝓝 t, (s, x) ∈ N :=
      (Continuous.prodMk_left x).continuousAt.preimage_mem_nhds (hN.mem_nhds hxU.2)
    have hx' : ∀ᶠ y in 𝓝 x, (t, y) ∈ N :=
      (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (hN.mem_nhds hxU.2)
    have e (l k : Fin 3) : frameDeriv l ((A' t).2 k) x = frameDeriv l ((A t).2 k) x :=
      frameDeriv_congr_of_eventuallyEq l (hx'.mono fun y hy => (h t y hy).2 k)
    have h0 := h t x hxU.2
    refine ⟨hre, hn1, fun k => ⟨?_, ?_⟩, fun hne => ?_⟩
    · rw [← (hcurv k).1, curvatureElectric, curvatureElectric, covDeriv, covDeriv, h0.1, h0.2,
        frameDeriv_congr_of_eventuallyEq k (hx'.mono fun y hy => (h t y hy).1),
        EventuallyEq.deriv_eq (ht.mono fun s hs => (h s x hs).2 k)]
    · rw [← (hcurv k).2, curvatureForm, curvatureForm, e, e, h0.2, h0.2, h0.2]
    · rw [h0.1]
      refine ⟨(hpar hne).1, fun k => ?_⟩
      rw [covDeriv, h0.2]
      exact (hpar hne).2 k
  · have key (h0 : δ 0 ∈ S ∪ R) : ∀ᶠ r : ℝ in 𝓝[>] 0,
        holonomyCylinder A (fun τ => δ (r • !₂[Real.cos τ, Real.sin τ])) =
          holonomyCylinder A' fun τ => δ (r • !₂[Real.cos τ, Real.sin τ]) := by
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
        (hδ.continuous.continuousAt.preimage_mem_nhds (hN.mem_nhds (hSR h0)))
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      refine (holonomyCylinder_congr fun τ => h _ _ (hb ?_)).symm
      rw [mem_ball_zero_iff, norm_smul, EuclideanSpace.norm_eq]
      simpa [abs_of_pos hr.1] using hr.2
    exact ⟨fun hS hφ => ((hA.2.2 δ hδ h1).1 hS hφ).congr' ((key (.inl hS)).mono fun r hr => by
        rw [hr]), fun hR hS hφ => ((hA.2.2 δ hδ h1).2 hR hS hφ).congr' (key (.inr hR))⟩

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

/-- **Data that differ near a point.**  At a point off the surface and the sheet, between the two
ends, the model connection of the data of a cobordism may be changed, with changes only near this
point. -/
theorem CobordismData.exists_model_ne (c : CobordismData S a₁ a₀) (hS : IsClosed (S ∪ c.sheet))
    {t : ℝ} {x : ℍ[ℝ]} (h₀ : 0 < t) (h₁ : t < 1) (hx : x ∈ c.complement t) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : CobordismData S a₁ a₀, c'.sheet = c.sheet ∧ c'.metric = c.metric ∧
      c'.secondary₁ = c.secondary₁ ∧ c'.secondary₀ = c.secondary₀ ∧
      (c'.model t).1 x ≠ (c.model t).1 x ∧ ∀ s y, (s, y) ∉ ball (t, x) ε →
        (c'.model s).1 y = (c.model s).1 y ∧ ∀ k, (c'.model s).2 k y = (c.model s).2 k y := by
  have hO : {q : ℝ × ℍ[ℝ] | 0 < q.1 ∧ q.1 < 1} ∩ (S ∪ c.sheet)ᶜ ∈ 𝓝 (t, x) :=
    inter_mem ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const) |>.mem_nhds ⟨h₀, h₁⟩)
      (hS.isOpen_compl.mem_nhds fun h => h.elim hx.2.1 hx.2.2)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hO (ball_mem_nhds _ hε))
  let φ : ContDiffBump (t, x) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h0 {s : ℝ} {y : ℍ[ℝ]} (h : (s, y) ∉ closedBall (t, x) r) : φ (s, y) = 0 :=
    φ.zero_of_le_dist (not_le.1 h).le
  let A' : PairPath := fun s => (fun y => (c.model s).1 y + φ (s, y) • imUnit 0, (c.model s).2)
  have hA' (s : ℝ) (y : ℍ[ℝ]) (h : (s, y) ∉ closedBall (t, x) r) :
      (A' s).1 y = (c.model s).1 y ∧ ∀ k, (A' s).2 k y = (c.model s).2 k y :=
    ⟨by simp [A', h0 h], fun _ => rfl⟩
  have hs := c.isSingularModelAlong.1
  refine ⟨{ c with
      model := A'
      isSingularModelAlong := c.isSingularModelAlong.congr ⟨?_, hs.2.1, fun s y => ?_⟩
        isClosed_closedBall.isOpen_compl (fun q hq h => (hb h).1.2 hq) fun s y => hA' s y
      model_ends := ?_ }, rfl, rfl, rfl, rfl, ?_, fun s y h => hA' s y fun h' => h (hb h').2⟩
  · have hn {q : ℝ × ℍ[ℝ]} (hq : ‖q.2‖⁻¹ • q.2 ∈ c.complement q.1) : q.2 ≠ 0 := fun e => by
      simpa [e] using hq.1
    have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => φ (q.1, ‖q.2‖⁻¹ • q.2) • imUnit 0)
        {q | ‖q.2‖⁻¹ • q.2 ∈ c.complement q.1} :=
      (φ.contDiff.comp_contDiffOn (contDiffOn_fst.prodMk (((contDiffOn_snd.norm ℝ fun q hq =>
        hn hq).inv fun q hq => norm_ne_zero_iff.2 (hn hq)).smul contDiffOn_snd))).smul
          contDiffOn_const
    exact (hs.1.add hφ).congr fun q (hq : ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S c.sheet q.1) => by
      simp only [restrict, indicator_of_mem hq, A']
  · refine ⟨?_, fun h => indicator_of_notMem h _, (hs.2.2 s y).2.2⟩
    by_cases h : y ∈ sliceComplement S c.sheet s
    · have h1 := (hs.2.2 s y).1
      simp only [restrict, indicator_of_mem h] at h1 ⊢
      exact (congrArg₂ (· + ·) h1 (mul_zero (φ (s, y)))).trans (add_zero 0)
    · exact congrArg _ (indicator_of_notMem h _)
  · refine ⟨fun s hs y hy => ?_, fun s hs y hy => ?_⟩
    · have h := hA' s y fun h => (hb h).1.1.1.not_ge hs
      exact ⟨h.1.trans (c.model_ends.1 s hs y hy).1, (c.model_ends.1 s hs y hy).2⟩
    · have h := hA' s y fun h => (hb h).1.1.2.not_ge hs
      exact ⟨h.1.trans (c.model_ends.2 s hs y hy).1, (c.model_ends.2 s hs y hy).2⟩
  · have h1 : φ (t, x) = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
    have h2 : imUnit 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_imUnit])
    simpa [A', h1] using h2

end SingularInstanton
