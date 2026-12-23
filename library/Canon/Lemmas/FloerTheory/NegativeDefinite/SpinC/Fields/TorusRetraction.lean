/-
The retraction of a filling minus the core of the new solid torus onto the exterior of the torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FillingSplitting

/-!
# Off the core of the new solid torus

A filling minus the core of its new solid torus retracts radially onto the complement of the open
solid torus, and the points outside land on the boundary torus, which has no interior.  A homotopy
there is so lengthened to one off the core with no more zeros.

## Main results

* `FloerAnalysis.Surgery.Filling.exists_retraction`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FloerAnalysis.Surgery.Filling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
  {T : Knot.Tube K} {p q r s : ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM)

/-- The new open solid torus. -/
def openTorus : Set M := F.h '' (univ ×ˢ ball (0 : ℂ) 1)

/-- The core of the new solid torus. -/
def coreCircle : Set M := range fun t => F.h (t, 0)

/-- The parametrisation is an open map. -/
theorem isOpenMap_h : IsOpenMap F.h :=
  IsOpenMap.of_nhds_le fun x => (Manifold.map_nhds_eq_of_bijective_mfderiv
    ((F.contMDiff_h x).of_le (by simp)) (F.bijective_mfderiv_h x)).ge

/-- The open solid torus is open. -/
theorem isOpen_openTorus : IsOpen F.openTorus :=
  F.isOpenMap_h _ (isOpen_univ.prod isOpen_ball)

variable [T2Space M]

/-- The parametrisation repeats itself. -/
theorem h_periodic (w : ℂ) : Periodic (fun t => F.h (t, w)) (2 * Real.pi) := fun t =>
  Manifold3.SurgeryData.apply_add_two_pi (T := T) (p := fun _ => p) (q := fun _ => q)
    (r := fun _ => r) (s := fun _ => s) (h := fun _ : Fin 1 => F.h)
    (fun _ => F.contMDiff_h.continuous) F.glue' 0 t w

/-- The new solid torus is compact. -/
theorem isCompact_solidTorus : IsCompact F.solidTorus := by
  rw [show F.solidTorus = F.h '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) from ?_]
  · exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image F.contMDiff_h.continuous
  refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  obtain ⟨t', ht', e⟩ := (F.h_periodic w).exists_mem_Ico₀ Real.two_pi_pos t
  exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', hw⟩, e.symm⟩

/-- **The retraction.**  Off the core a filling retracts onto the complement of the open solid
torus, and the points outside it land in a set without interior. -/
theorem exists_retraction :
    ∃ (S : Set M) (r : ℝ × M → M), interior S = ∅ ∧
      ContinuousOn r (Icc 0 1 ×ˢ F.coreCircleᶜ) ∧
      MapsTo r (Icc 0 1 ×ˢ F.coreCircleᶜ) F.coreCircleᶜ ∧ (∀ y ∉ F.coreCircle, r (0, y) = y) ∧
      (∀ y ∉ F.coreCircle, r (1, y) ∈ F.openTorusᶜ) ∧
      (∀ (τ : ℝ), ∀ y ∈ F.coreCircleᶜ ∩ F.openTorusᶜ, r (τ, y) = y) ∧
      (∀ y ∈ F.coreCircleᶜ \ F.openTorusᶜ, r (1, y) ∈ S) ∧
      Disjoint F.openTorusᶜ F.coreCircle := by
  classical
  set P : Set (ℝ × ℂ) := univ ×ˢ (closedBall (0 : ℂ) 1 \ {0})
  have huniq : ∀ {x x' : ℝ × ℂ}, F.h x = F.h x' → x.2 = x'.2 := fun {x x'} e =>
    (F.h_injective e).1
  have hper : ∀ {x x' : ℝ × ℂ}, F.h x = F.h x' → ∀ a : ℂ, F.h (x.1, a) = F.h (x'.1, a) :=
    fun {x x'} e a => by
      obtain ⟨-, k, hk⟩ := F.h_injective e
      rw [show x.1 = x'.1 + k * (2 * Real.pi) by linarith]
      exact (F.h_periodic a).int_mul k x'.1
  set sc : ℝ → ℂ → ℂ := fun τ w => ((1 - τ + τ / ‖w‖ : ℝ) : ℂ) * w
  have hscn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1 \ {0},
      sc τ w ∈ closedBall (0 : ℂ) 1 \ {0} := fun τ hτ w hw => by
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw.1
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    have hpos : 0 < 1 - τ + τ / ‖w‖ := by
      rcases hτ.2.lt_or_eq with h | h
      · linarith [div_nonneg hτ.1 hw0.le]
      · rw [h, sub_self, zero_add]; positivity
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, add_mul,
        div_mul_cancel₀ _ hw0.ne']
      nlinarith [hτ.1, hτ.2]
    · exact mem_singleton_iff.not.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
        (mem_singleton_iff.not.1 hw.2))
  have hcoreP : ∀ x ∈ P, F.h x ∉ F.coreCircle := fun x hx ⟨t, ht⟩ => hx.2.2 (huniq ht).symm
  have hsolid : ∀ y ∈ F.solidTorus, y ∉ F.coreCircle → y ∈ F.h '' P := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ hc
    refine mem_image_of_mem _ ⟨mem_univ _, hw, ?_⟩
    rintro rfl
    exact hc ⟨t, rfl⟩
  let g : ℝ × M → M := fun q => F.h ((invFunOn F.h P q.2).1, sc q.1 (invFunOn F.h P q.2).2)
  have hg : ∀ τ, ∀ x ∈ P, g (τ, F.h x) = F.h (x.1, sc τ x.2) := fun τ x hx => by
    have he := invFunOn_apply_eq (f := F.h) hx
    show F.h (_, sc τ _) = _
    rw [huniq he, hper he]
  let R : ℝ × M → M := fun q => if q.2 ∈ F.openTorus then g q else q.2
  have hRg : ∀ τ, ∀ x ∈ P, R (τ, F.h x) = F.h (x.1, sc τ x.2) := fun τ x hx => by
    by_cases h : F.h x ∈ F.openTorus
    · simp only [R, if_pos h, hg τ x hx]
    · simp only [R, if_neg h]
      have h1 : ‖x.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx.2.1)
        (not_lt.1 fun hlt => h ⟨x, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩)
      simp [sc, h1]
  have hout : ∀ τ, ∀ y ∉ F.openTorus, R (τ, y) = y := fun τ y hy => if_neg hy
  have hopen_sub : F.openTorus ⊆ F.solidTorus :=
    image_mono (prod_mono subset_rfl ball_subset_closedBall)
  refine ⟨frontier F.openTorus, R, ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_,
    fun τ y hy => hout τ y hy.2, fun y hy => ?_, ?_⟩
  · rw [← frontier_compl]
    exact interior_frontier F.isOpen_openTorus.isClosed_compl
  · have hcont : ∀ q : ℝ × (ℝ × ℂ), q.2.2 ≠ 0 →
        ContinuousAt (fun q : ℝ × (ℝ × ℂ) => F.h (q.2.1, sc q.1 q.2.2)) q := fun q hq => by
      refine F.contMDiff_h.continuous.continuousAt.comp
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk ?_)
      show ContinuousAt (fun q : ℝ × (ℝ × ℂ) => ((1 - q.1 + q.1 / ‖q.2.2‖ : ℝ) : ℂ) * q.2.2) q
      fun_prop (disch := simpa using hq)
    have hsolidC : ContinuousOn R (Icc 0 1 ×ˢ (F.solidTorus ∩ F.coreCircleᶜ)) := by
      rintro ⟨τ, y⟩ ⟨-, hy, hyc⟩
      obtain ⟨x, hx, rfl⟩ := hsolid y hy hyc
      have hmap : map (Prod.map id F.h) (𝓝 (τ, x)) = 𝓝 (τ, F.h x) := by
        rw [nhds_prod_eq, ← prod_map_map_eq', map_id,
          Manifold.map_nhds_eq_of_bijective_mfderiv ((F.contMDiff_h x).of_le (by simp))
            (F.bijective_mfderiv_h x), ← nhds_prod_eq]
      show Tendsto R (𝓝[Icc 0 1 ×ˢ (F.solidTorus ∩ F.coreCircleᶜ)] (τ, F.h x)) (𝓝 (R (τ, F.h x)))
      rw [nhdsWithin, ← hmap, ← Filter.push_pull, tendsto_map'_iff, hRg τ x hx]
      refine ((hcont (τ, x) hx.2.2).tendsto.mono_left inf_le_left).congr' ?_
      filter_upwards [mem_inf_of_right (preimage_mem_comap (mem_principal_self _))] with q hq
      obtain ⟨-, ⟨x', ⟨-, hx'⟩, he⟩, hc⟩ := hq
      have hqP : q.2 ∈ P := by
        refine ⟨mem_univ _, huniq he ▸ hx', ?_⟩
        intro h0
        exact hc ⟨q.2.1, congrArg F.h (Prod.ext rfl (mem_singleton_iff.1 h0).symm)⟩
      exact (hRg q.1 q.2 hqP).symm
    intro q hq
    have hclA : IsClosed (Icc (0 : ℝ) 1 ×ˢ F.solidTorus) :=
      isClosed_Icc.prod F.isCompact_solidTorus.isClosed
    have hclB : IsClosed (Icc (0 : ℝ) 1 ×ˢ F.openTorusᶜ) :=
      isClosed_Icc.prod F.isOpen_openTorus.isClosed_compl
    refine (ContinuousWithinAt.union (s := Icc 0 1 ×ˢ (F.solidTorus ∩ F.coreCircleᶜ))
      (t := Icc 0 1 ×ˢ F.openTorusᶜ) ?_ ?_).mono fun q' hq' =>
        (em (q'.2 ∈ F.openTorus)).imp (fun h => ⟨hq'.1, hopen_sub h, hq'.2⟩) fun h => ⟨hq'.1, h⟩
    · by_cases h : q.2 ∈ F.solidTorus
      · exact hsolidC q ⟨hq.1, h, hq.2⟩
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (closure_minimal (prod_mono subset_rfl inter_subset_left) hclA hc).2
    · by_cases h : q.2 ∈ F.openTorusᶜ
      · exact continuousWithinAt_snd.congr (fun q' hq' => hout q'.1 q'.2 hq'.2) (hout q.1 q.2 h)
      · exact continuousWithinAt_of_notMem_closure fun hc => h (hclB.closure_eq.le hc).2
  · rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    by_cases h : y ∈ F.openTorus
    · obtain ⟨x, hx, rfl⟩ := hsolid y (hopen_sub h) hy
      rw [hRg τ x hx]
      exact hcoreP _ ⟨mem_univ _, hscn τ hτ _ hx.2⟩
    · rw [hout τ y h]
      exact hy
  · by_cases h : y ∈ F.openTorus
    · obtain ⟨x, hx, rfl⟩ := hsolid y (hopen_sub h) hy
      rw [hRg 0 x hx]
      simp [sc]
    · exact hout 0 y h
  · by_cases h : y ∈ F.openTorus
    · obtain ⟨x, hx, rfl⟩ := hsolid y (hopen_sub h) hy
      rintro ⟨x', ⟨-, hx'⟩, he⟩
      rw [hRg 1 x hx] at he
      have hx0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx.2.2
      have h1 : ‖sc 1 x.2‖ = 1 := by
        simp [sc, hx0.ne']
      rw [mem_ball_zero_iff, huniq he] at hx'
      exact hx'.ne h1
    · rw [hout 1 y h]
      exact h
  · obtain ⟨hyc, hy⟩ := hy
    obtain ⟨x, hx, rfl⟩ := hsolid y (hopen_sub (not_not.1 hy)) hyc
    rw [hRg 1 x hx]
    have hx0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx.2.2
    refine ⟨?_, fun hi => ?_⟩
    · refine map_mem_closure F.contMDiff_h.continuous ?_ fun z hz => mem_image_of_mem _ hz
      rw [closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
      exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (by simp [sc, hx0.ne'])⟩
    · rw [F.isOpen_openTorus.interior_eq] at hi
      obtain ⟨x', ⟨-, hx'⟩, he⟩ := hi
      rw [mem_ball_zero_iff, huniq he] at hx'
      simp [sc, hx0.ne'] at hx'
  · exact disjoint_left.2 fun y hy ⟨t, ht⟩ =>
      hy ⟨(t, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, ht⟩

end FloerAnalysis.Surgery.Filling

end
