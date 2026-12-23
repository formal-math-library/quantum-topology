/-
Values of killed cocycles along arcs moved in a capped surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.Sutured.Slides.CappingBasic
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Transport in a capped surface

A local cocycle with potentials on the circles of a capping is, after a change by a potential, the
cocycle of the capped surface.  So along arcs off the circles that are homotopic rel ends in the
capped surface it has the same values.

## Main results

* `IsLocalCocycle.values_eq_of_homotopy`: values along arcs homotopic rel ends.
* `Sutured.Slides.Capping.exists_capCocycle`: the cocycle of the capped surface.
* `Sutured.Slides.Capping.values_eq_of_homotopy`: values along arcs homotopic in it.
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace IsLocalCocycle

variable {E G : Type*} [TopologicalSpace E] [Group G] {φ : E → E → G}

/-- Along two arcs that are homotopic rel ends a local cocycle has the same values. -/
theorem values_eq_of_homotopy (hφ : IsLocalCocycle φ) {F : ℝ × ℝ → E} (hF : Continuous F)
    {x₀ x₁ : E} (h0 : ∀ t, F (t, 0) = x₀) (h1 : ∀ t, F (t, 1) = x₁) {ν ν' : ℝ → G}
    (hν : Follows φ (fun s => F (0, s)) ν) (hν' : Follows φ (fun s => F (1, s)) ν') :
    ν 1 * (ν 0)⁻¹ = ν' 1 * (ν' 0)⁻¹ := by
  have := FloerAnalysis.locallyConnectedSpace_unitInterval
  have hline : ∀ t : I, ∃ μ : I → G, Follows φ (fun s : I => F (t, s)) μ ∧ μ 0 = 1 := fun t =>
    hφ.exists_follows (by fun_prop) 1
  choose μ hμ hμ0 using hline
  have hall := hφ.follows_prod_of_row (F := fun q : I × I => F (q.1, q.2))
    (ν := fun q => μ q.1 q.2) (by fun_prop) hμ (s₀ := 0) fun t =>
      Eventually.of_forall fun t' => by simp [hμ0, h0, hφ.self]
  have hend : IsLocallyConstant fun t : I => μ t 1 :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      have h := hall.comp (f := fun t : I => (t, (1 : I))) (by fun_prop) t
      simp only [comp_apply, Icc.coe_one, h1, hφ.self, one_smul] at h
      exact h.mono fun t' ht' => ht'.symm
  -- a given transport is the one from `1` up to a factor at the start
  have hcomp : ∀ (t : I) (ρ : ℝ → G), Follows φ (fun s => F ((t : ℝ), s)) ρ →
      ρ 1 * (ρ 0)⁻¹ = μ t 1 := fun t ρ hρ => by
    have h := hρ.comp (f := fun s : I => (s : ℝ)) continuous_subtype_val
    have h' : Follows φ (fun s : I => F (t, s)) fun s : I => μ t s * ρ 0 := fun s =>
      (hμ t s).mono fun s' hs' => by
        simp only [smul_eq_mul] at hs' ⊢
        rw [hs', mul_assoc]
    have heq := congrFun (h.eq h' (s₀ := (0 : I)) (by simp [hμ0])) 1
    simp only [comp_apply, Icc.coe_one] at heq
    rw [heq, mul_inv_cancel_right]
  have e : μ (0 : I) 1 = μ 1 1 := hend.apply_eq_of_preconnectedSpace 0 1
  rw [hcomp 0 ν (by simpa using hν), hcomp 1 ν' (by simpa using hν'), e]

end IsLocalCocycle

namespace Sutured.Slides.Capping

open IsLocalCocycle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [RegularSpace X] {n : ℕ}
  {γ : Fin n → Circle → X} (C : Capping γ) {G : Type*} [Group G] {φ : X → X → G}

/-- **The cocycle of the capped surface.**  A cocycle with potentials on the circles agrees, off
them and after a change by a potential, with a cocycle of the capped surface. -/
theorem exists_capCocycle (hφ : IsLocalCocycle φ) (hk : ∀ i, Killed φ (range (γ i))) :
    ∃ (u : X → G) (ψ : C.Surface → C.Surface → G), IsLocalCocycle ψ ∧
      ∀ x y, x ∉ (⋃ i, range (γ i)) → y ∉ (⋃ i, range (γ i)) →
        ψ (C.incl x) (C.incl y) = (u x)⁻¹ * φ x y * u y := by
  classical
  have hd : Pairwise fun i l => Disjoint (range (γ i)) (range (γ l)) := fun i l hil =>
    (C.disjoint_band hil).mono (C.circle_subset_band i) (C.circle_subset_band l)
  have hkU : Killed φ (⋃ i, range (γ i)) :=
    Killed.iUnion (fun i => (C.isCompact_circle i).isClosed) hd hk
  obtain ⟨N, hN, hγN, u, hu⟩ :=
    hkU.exists_isOpen hφ (isCompact_iUnion fun i => C.isCompact_circle i)
  set Γ : Set X := ⋃ i, range (γ i)
  set φ' : X → X → G := fun x y => (u x)⁻¹ * φ x y * u y with hφ'
  have hφ'c : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, φ' x z = φ' x y * φ' y z := fun x =>
    (hφ.trans x).mono fun y hy => hy.mono fun z hz => by simp [hφ', hz, mul_assoc]
  have hφ'N : ∀ x ∈ N, ∀ᶠ y in 𝓝 x, φ' x y = 1 := fun x hx =>
    (hu x hx).mono fun y hy => by simp [hφ', mul_assoc, ← hy]
  -- the way back from the capped surface
  set back : C.Surface → C.Surface → G := fun z w =>
    if h : (∃ x ∉ Γ, C.incl x = z) ∧ ∃ y ∉ Γ, C.incl y = w then φ' h.1.choose h.2.choose else 1
  have hback : ∀ x y, x ∉ Γ → y ∉ Γ → back (C.incl x) (C.incl y) = φ' x y := fun x y hx hy => by
    have h : (∃ x' ∉ Γ, C.incl x' = C.incl x) ∧ ∃ y' ∉ Γ, C.incl y' = C.incl y :=
      ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩
    simp only [back, dif_pos h]
    rw [C.injOn_incl h.1.choose_spec.1 hx h.1.choose_spec.2,
      C.injOn_incl h.2.choose_spec.1 hy h.2.choose_spec.2]
  have hcentre : ∀ z ∈ range C.centre, ∀ w, back z w = 1 ∧ back w z = 1 := fun z hz w => by
    have h : ∀ x ∉ Γ, C.incl x ≠ z := fun x hx e =>
      C.image_incl.subset (mem_image_of_mem _ hx) (e ▸ hz)
    exact ⟨dif_neg fun ⟨⟨x, hx, e⟩, _⟩ => h x hx e, dif_neg fun ⟨_, ⟨x, hx, e⟩⟩ => h x hx e⟩
  have hcases : ∀ z, z ∈ range C.centre ∨ ∃ x ∉ Γ, C.incl x = z := fun z =>
    (em (z ∈ range C.centre)).imp_right fun h => C.image_incl.symm.subset h
  -- near a centre only points of `N` come
  have hnear : ∀ p, ∀ᶠ z in 𝓝 (C.centre p), z ∈ range C.centre ∨
      ∃ x ∈ N, x ∉ Γ ∧ C.incl x = z := fun p => by
    have hband : ∀ t, C.band p.1 (t, 0) ∈ N := fun t =>
      hγN (mem_iUnion.2 ⟨p.1, (C.band_mem_circle_iff p.1).2 rfl⟩)
    have htube : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, C.band p.1 (t, s) ∈ N :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
        have hc : Continuous fun q : ℝ × ℝ => C.band p.1 (q.2, q.1) :=
          (C.contMDiff_band p.1).continuous.comp (by fun_prop)
        exact hc.continuousAt.preimage_mem_nhds (hN.mem_nhds (hband t))
    obtain ⟨η, hη, hηN⟩ := Metric.eventually_nhds_iff.1 htube
    filter_upwards [(C.isOpenEmbedding_cap p).isOpenMap.image_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) hη)] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Or.inl ⟨p, rfl⟩
    set t := Complex.arg w / (2 * Real.pi)
    set r := ‖w‖
    have hr : 0 < r := norm_pos_iff.2 hw0
    refine Or.inr ⟨C.band p.1 (Int.fract t, bif p.2 then r else -r), ?_, ?_, ?_⟩
    · refine hηN ?_ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [mem_ball_zero_iff] at hw
      cases p.2 <;> simpa [r] using hw
    · exact C.band_notMem p.1 (by cases p.2 <;> simp [hr.ne'])
    · rw [← C.band_add_int p.1 (Int.fract t) (bif p.2 then r else -r) ⌊t⌋, Int.fract_add_floor,
        C.incl_band p.1 p.2 t r hr, capPolar_arg]
  refine ⟨u, back, ⟨fun z => ?_, fun z => ?_⟩, hback⟩
  · rcases hcases z with hz | ⟨x, hx, rfl⟩
    · exact (hcentre z hz z).1
    · rw [hback x x hx hx]
      simp [hφ', hφ.self]
  rcases hcases z with hz | ⟨x, hx, rfl⟩
  · obtain ⟨p, rfl⟩ := hz
    filter_upwards [hnear p] with y hy
    rcases hy with hy | ⟨x, hxN, hx, rfl⟩
    · refine Eventually.of_forall fun w => ?_
      rw [(hcentre _ (mem_range_self p) w).1, (hcentre y hy w).1,
        (hcentre _ (mem_range_self p) y).1, mul_one]
    · rw [← C.map_incl_nhds hx, eventually_map]
      filter_upwards [hφ'N x hxN, C.isClosed_circles.isOpen_compl.mem_nhds hx] with w hw hwΓ
      rw [(hcentre _ (mem_range_self p) _).1, (hcentre _ (mem_range_self p) _).1,
        hback x w hx hwΓ, hw, mul_one]
  · rw [← C.map_incl_nhds hx, eventually_map]
    filter_upwards [hφ'c x, C.isClosed_circles.isOpen_compl.mem_nhds hx] with y hy hyΓ
    rw [← C.map_incl_nhds hyΓ, eventually_map]
    filter_upwards [hy, C.isClosed_circles.isOpen_compl.mem_nhds hyΓ] with w hw hwΓ
    rw [hback x w hx hwΓ, hback x y hx hyΓ, hback y w hyΓ hwΓ, hw]

/-- **Arcs homotopic in the capped surface.**  If two arcs off the circles with common ends are
homotopic rel ends in the capped surface, a cocycle with potentials on the circles has the same
values along them. -/
theorem values_eq_of_homotopy (hφ : IsLocalCocycle φ) (hk : ∀ i, Killed φ (range (γ i)))
    {c c' : ℝ → X} (hc : ∀ s, c s ∉ ⋃ i, range (γ i)) (hc' : ∀ s, c' s ∉ ⋃ i, range (γ i))
    {F : ℝ × ℝ → C.Surface} (hF : Continuous F) (hFc : ∀ s, F (0, s) = C.incl (c s))
    (hFc' : ∀ s, F (1, s) = C.incl (c' s)) (hF0 : ∀ t, F (t, 0) = F (0, 0))
    (hF1 : ∀ t, F (t, 1) = F (0, 1)) {ν ν' : ℝ → G} (hν : Follows φ c ν)
    (hν' : Follows φ c' ν') : ν 1 * (ν 0)⁻¹ = ν' 1 * (ν' 0)⁻¹ := by
  obtain ⟨u, ψ, hψ, hψu⟩ := C.exists_capCocycle hφ hk
  have hlift : ∀ {b : ℝ → X} {ρ : ℝ → G}, (∀ s, b s ∉ ⋃ i, range (γ i)) → Follows φ b ρ →
      Follows ψ (fun s => C.incl (b s)) fun s => (u (b s))⁻¹ * ρ s := fun hb hρ s =>
    (hρ s).mono fun s' hs' => by
      simp only [smul_eq_mul] at hs' ⊢
      rw [hψu _ _ (hb s) (hb s'), hs']
      group
  have h := IsLocalCocycle.values_eq_of_homotopy hψ hF hF0 hF1
    (ν := fun s => (u (c s))⁻¹ * ν s) (ν' := fun s => (u (c' s))⁻¹ * ν' s)
    (by simpa only [hFc] using hlift hc hν) (by simpa only [hFc'] using hlift hc' hν')
  have e0 : c' 0 = c 0 := C.injOn_incl (hc' 0) (hc 0)
    ((hFc' 0).symm.trans ((hF0 1).trans (hFc 0)))
  have e1 : c' 1 = c 1 := C.injOn_incl (hc' 1) (hc 1)
    ((hFc' 1).symm.trans ((hF1 1).trans (hFc 1)))
  simp only [e0, e1, mul_inv_rev, inv_inv, mul_assoc, mul_right_inj] at h
  rw [← mul_assoc, ← mul_assoc] at h
  exact mul_right_cancel h

end Sutured.Slides.Capping

end
