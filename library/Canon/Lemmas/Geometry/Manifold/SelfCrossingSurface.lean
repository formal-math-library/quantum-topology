import Canon.Geometry.Manifold.GenericMap.Graphic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# A fold surface that crosses itself

The graphic in `ℝ² × I` with a single fold surface, the union of the planes `y₀ = 0` and `y₀ = y₁`.
The surface is connected and crosses itself along the line `y₀ = y₁ = 0`.
-/

open Set Filter
open scoped ContDiff Topology

namespace GenericMap.SelfCrossing

/-- The slopes of the two branches. -/
def slope : Fin 2 → ℝ := ![0, 1]

/-- The line `y₀ = 0` or `y₀ = y₁` of the plane. -/
def line (k : Fin 2) : Set (Fin 2 → ℝ) := {q | q 0 = slope k * q 1}

/-- The fold surface that is the pair of lines at every time. -/
def surface : Set (Fin 3 → ℝ) := {y | (∃ k, y 0 = slope k * y 1) ∧ y 2 ∈ Icc (0 : ℝ) 1}

theorem slope_injective : Function.Injective slope := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [slope] at h ⊢

/-- The two lines meet only at the origin. -/
theorem eq_zero_of_slope {k l : Fin 2} (h : k ≠ l) {s t : ℝ} (hk : s = slope k * t)
    (hl : s = slope l * t) : s = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    have h' : (slope k - slope l) * t = 0 := by rw [sub_mul, ← hk, ← hl, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (slope_injective.ne h))
  exact ⟨by rw [hk, ht, mul_zero], ht⟩

/-- The tangent directions of a line are its own. -/
theorem tangentConeAt_line {k : Fin 2} {p : Fin 2 → ℝ} (hp : p ∈ line k) :
    tangentConeAt ℝ (line k) p = line k := by
  have hp' : p 0 = slope k * p 1 := hp
  have hc (i : Fin 2) : Continuous fun q : Fin 2 → ℝ => q i := continuous_apply i
  refine subset_antisymm (fun v hv => ?_) fun v hv => ?_
  · have hcl : IsClosed (line k) := isClosed_eq (hc 0) (continuous_const.mul (hc 1))
    obtain ⟨α, l, hl, c, d, -, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
    refine hcl.mem_of_tendsto hcd (hd.mono fun n hn => ?_)
    have hn' : p 0 + d n 0 = slope k * (p 1 + d n 1) := hn
    show c n * d n 0 = slope k * (c n * d n 1)
    linear_combination c n * hn' - c n * hp'
  · have h := mem_tangentConeAt_of_segment_subset (x := p) (y := p + v) (s := line k) ?_
    · simpa using h
    · rintro q ⟨a, c, -, -, -, rfl⟩
      have hv' : v 0 = slope k * v 1 := hv
      show a * p 0 + c * (p 0 + v 0) = slope k * (a * p 1 + c * (p 1 + v 1))
      rw [hv', hp']
      ring

/-- The graphic in the plane with the two fold lines. -/
def lines : Graphic2D (univ : Set (Fin 2 → ℝ)) where
  Curve := Fin 2
  curve := line
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := subset_univ _
  isPreconnected := fun k => by
    refine Convex.isPreconnected fun x hx y hy a c _ _ _ => ?_
    have hx' : x 0 = slope k * x 1 := hx
    have hy' : y 0 = slope k * y 1 := hy
    show a * x 0 + c * y 0 = slope k * (a * x 1 + c * y 1)
    rw [hx', hy']
    ring
  isLocalGraph := fun k p _ => ⟨fun t => slope k * t, contDiffAt_const.mul contDiffAt_id, univ,
    univ_mem, by simp [line]⟩
  closure_subset := fun k => by
    have hc (i : Fin 2) : Continuous fun q : Fin 2 → ℝ => q i := continuous_apply i
    have h : IsClosed (line k) := isClosed_eq (hc 0) (continuous_const.mul (hc 1))
    rw [h.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun k l h p hp e => by
    rw [tangentConeAt_line hp.1, tangentConeAt_line hp.2] at e
    have hm : (![slope k, 1] : Fin 2 → ℝ) ∈ line l := e ▸ (by simp [line])
    exact h (slope_injective (by simpa [line] using hm))
  no_triple := fun c p _ => by
    have h := Fintype.card_le_of_embedding c
    simp at h
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- Two functions that agree on `ℝ × I` near a point of it have the same derivative there. -/
theorem fderiv_eq_of_slab {g c : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 1) (hg : DifferentiableAt ℝ g p) (hc : HasFDerivAt c L p)
    (h : ∀ᶠ u in 𝓝 p, u.2 ∈ Icc (0 : ℝ) 1 → g u = c u) : fderiv ℝ g p = L := by
  have hs : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) p :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)) p ⟨mem_univ _, hp⟩
  refine hs.eq hg.hasFDerivAt.hasFDerivWithinAt (hc.hasFDerivWithinAt.congr_of_eventuallyEq ?_
    (h.self_of_nhds hp))
  exact eventually_nhdsWithin_iff.2 (h.mono fun u hu hu' => hu hu'.2)

/-- A local branch of the surface at a point is one of the planes through it. -/
theorem exists_of_isLocalBranchAt {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => surface) p g) :
    ∃ k, p 0 = slope k * p 1 ∧ fderiv ℝ g (p 1, p 2) = slope k • ContinuousLinearMap.fst ℝ ℝ ℝ ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = slope k * u.1 := by
  obtain ⟨hg, hp0, ⟨⟩, ⟨⟨k₀, hk₀⟩, hp2⟩, U, hU, hb⟩ := h
  have hgd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have hgc : Tendsto g (𝓝 (p 1, p 2)) (𝓝 (p 0)) := hp0 ▸ hgd.continuousAt
  have hpt : ∀ c : ℝ × ℝ → ℝ, Tendsto c (𝓝 (p 1, p 2)) (𝓝 (p 0)) →
      Tendsto (fun u : ℝ × ℝ => ![c u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    intro c hc
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [hc, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have hval : ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → ∃ k, g u = slope k * u.1 := by
    have hr := hpt (fun u => slope k₀ * u.1)
      (hk₀ ▸ (continuous_const.mul continuous_fst).tendsto (p 1, p 2))
    filter_upwards [hpt g hgc hU, hr hU] with u hu hu' hu2
    exact (hb _ hu _ ⟨⟨⟨k₀, rfl⟩, hu2⟩, hu'⟩ rfl rfl rfl).1
  have key : ∃ k, p 0 = slope k * p 1 ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = slope k * u.1 := by
    by_cases h1 : p 1 = 0
    · have hs := (ContDiffAt.hasStrictFDerivAt hg (by simp)).isLittleO.def
        (show (0 : ℝ) < 1 / 3 by norm_num)
      have ht : Tendsto (fun u : ℝ × ℝ => (u, ((0 : ℝ), u.2))) (𝓝 (p 1, p 2))
          (𝓝 ((p 1, p 2), (p 1, p 2))) := by
        rw [h1]
        exact (Continuous.prodMk continuous_id
          (continuous_const.prodMk continuous_snd)).tendsto' _ _ rfl
      set a := fderiv ℝ g (p 1, p 2) (1, 0)
      have hs' : ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → |g u - u.1 * a| ≤ 1 / 3 * |u.1| := by
        filter_upwards [ht.eventually hs, ((continuous_snd.tendsto _).comp ht).eventually hval]
          with u hu hu0 hu2
        have e : u - ((0 : ℝ), u.2) = u.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
        have g0 : g (0, u.2) = 0 := by simpa using hu0 hu2
        simp only [e, g0, map_smul, norm_smul, smul_eq_mul, sub_zero, Real.norm_eq_abs,
          Prod.norm_mk, norm_one, norm_zero] at hu
        simpa using hu
      refine ⟨if a ≤ 1 / 2 then 0 else 1, by rw [hk₀, h1]; simp, ?_⟩
      filter_upwards [hval, hs'] with u hu hu' hu2
      obtain ⟨k, hgk⟩ := hu hu2
      have h3 := hu' hu2
      rw [hgk, mul_comm (slope k), ← mul_sub, abs_mul, mul_comm] at h3
      rw [hgk]
      by_cases hu0 : u.1 = 0
      · simp [hu0]
      · have h4 := abs_le.1 (le_of_mul_le_mul_right h3 (abs_pos.2 hu0))
        congr 2
        fin_cases k
        · have h5 : -(1 / 3) ≤ 0 - a := h4.1
          exact (if_pos (by linarith)).symm
        · have h5 : 1 - a ≤ 1 / 3 := h4.2
          exact (if_neg (by linarith)).symm
    · refine ⟨k₀, hk₀, ?_⟩
      have hne : ∀ k ≠ k₀, ∀ᶠ u in 𝓝 (p 1, p 2), g u - slope k * u.1 ≠ 0 := fun k hk => by
        refine (hgc.sub ((continuous_const.mul continuous_fst).tendsto (p 1, p 2))).eventually_ne
          fun h => h1 (eq_zero_of_slope hk (sub_eq_zero.1 h) hk₀).2
      filter_upwards [hval, eventually_all.2 fun k => eventually_imp_distrib_left.2 (hne k)]
        with u hu hu' hu2
      obtain ⟨k, hgk⟩ := hu hu2
      obtain rfl : k = k₀ := by
        by_contra hk
        exact hu' k hk (sub_eq_zero.2 hgk)
      exact hgk
  obtain ⟨k, hpk, h⟩ := key
  exact ⟨k, hpk, fderiv_eq_of_slab hp2 hgd (hasFDerivAt_fst.const_mul _) h, h⟩

/-- The two planes are local branches of the surface at each of their points. -/
theorem isLocalBranchAt {k : Fin 2} {p : Fin 3 → ℝ} (hp : p 0 = slope k * p 1)
    (hp2 : p 2 ∈ Icc (0 : ℝ) 1) :
    IsLocalBranchAt (fun _ : Unit => surface) p fun u => slope k * u.1 :=
  ⟨contDiffAt_const.mul contDiffAt_fst, hp.symm, (), ⟨⟨k, hp⟩, hp2⟩, univ, univ_mem,
    fun _ _ _ hr _ h2 hq => ⟨⟨k, hq⟩, h2 ▸ hr.1.2⟩⟩

/-- The differentials of the two branches are different. -/
theorem slope_smul_fst_injective :
    Function.Injective fun k => slope k • ContinuousLinearMap.fst ℝ ℝ ℝ := fun k l h =>
  slope_injective (by simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h)

/-- Two branches in different tangent planes meet in a line transverse to the time slices. -/
theorem eq_zero_of_tangent {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => surface) p g)
    (h' : IsLocalBranchAt (fun _ : Unit => surface) p g')
    (hne : fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)) {v : Fin 3 → ℝ} (hv : v 2 = 0)
    (h₁ : v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2))
    (h₂ : v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)) : v = 0 := by
  obtain ⟨k, -, e, -⟩ := exists_of_isLocalBranchAt h
  obtain ⟨l, -, e', -⟩ := exists_of_isLocalBranchAt h'
  have hkl : k ≠ l := fun hkl => hne (by rw [e, e', hkl])
  rw [e] at h₁
  rw [e'] at h₂
  obtain ⟨h₀, h₁⟩ := eq_zero_of_slope hkl h₁ h₂
  ext i
  fin_cases i
  exacts [h₀, h₁, hv]

/-- At most two branches of the surface have different tangent planes at a point. -/
theorem not_pairwise {n : ℕ} (hn : 2 < n) {p : Fin 3 → ℝ} {g : Fin n → ℝ × ℝ → ℝ}
    (h : ∀ i, IsLocalBranchAt (fun _ : Unit => surface) p (g i)) :
    ¬ Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2) := by
  intro hg
  choose k _ hk _ using fun i => exists_of_isLocalBranchAt (h i)
  have hinj : Function.Injective k := fun i j hij => by
    by_contra hne
    exact hg hne (by rw [hk, hk, hij])
  have := Fintype.card_le_of_injective k hinj
  simp at this
  omega

/-- The graphic in `ℝ² × I` with the surface that crosses itself. -/
def graphic : Graphic3D (univ : Set (Fin 2 → ℝ)) where
  Sheet := Unit
  sheet := fun _ => surface
  sheetIndex := fun _ => 1
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => lines
  subset := by
    rintro y ((hy | hy) | hy)
    · obtain ⟨-, hy⟩ := mem_iUnion.1 hy
      exact ⟨mem_univ _, hy.2⟩
    · obtain ⟨a, -⟩ := mem_iUnion.1 hy
      exact a.elim
    · simp at hy
  sheet_isPreconnected := fun _ => by
    have e : surface = ⋃ k, {y : Fin 3 → ℝ | y 0 = slope k * y 1 ∧ y 2 ∈ Icc (0 : ℝ) 1} := by
      ext y
      simp [surface]
    rw [e]
    refine isPreconnected_iUnion ⟨0, mem_iInter.2 fun k => by simp⟩ fun k =>
      Convex.isPreconnected ?_
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a c ha hc hac
    refine ⟨?_, (convex_Icc (0 : ℝ) 1) hx' hy' ha hc hac⟩
    show a * x 0 + c * y 0 = slope k * (a * x 1 + c * y 1)
    rw [hx, hy]
    ring
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun _ p _ => by
    refine ⟨2, fun k u => slope k * u.1, fun k => contDiffAt_const.mul contDiffAt_fst,
      fun k l hkl _ h => hkl ?_, univ, univ_mem, ?_⟩
    · rw [(hasFDerivAt_fst.const_mul _).fderiv, (hasFDerivAt_fst.const_mul _).fderiv] at h
      exact slope_smul_fst_injective h
    · ext q
      simp [surface, prism]
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun _ => by
    have hc (i : Fin 3) : Continuous fun y : Fin 3 → ℝ => y i := continuous_apply i
    have e : surface = (⋃ k, {y | y 0 = slope k * y 1}) ∩ (fun y => y 2) ⁻¹' Icc 0 1 := by
      ext y
      simp [surface]
    have h : IsClosed surface := e ▸ (isClosed_iUnion_of_finite fun k =>
      isClosed_eq (hc 0) (continuous_const.mul (hc 1))).inter (isClosed_Icc.preimage (hc 2))
    rw [h.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s s' h => absurd rfl h
  transverse_branch := fun p g g' h h' e => by
    obtain ⟨k, -, d, hk⟩ := exists_of_isLocalBranchAt h
    obtain ⟨l, -, d', hl⟩ := exists_of_isLocalBranchAt h'
    obtain rfl : k = l := slope_smul_fst_injective (d.symm.trans (e.trans d'))
    have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    refine ⟨_, ht.eventually (hk.and hl), fun q ⟨⟨hq, hq'⟩, hs⟩ => ?_⟩
    obtain ⟨-, hs⟩ := mem_iUnion.1 hs
    rw [hq hs.2, hq' hs.2]
  transverse_arc := fun _ a => a.elim
  no_quadruple := fun p g hg => not_pairwise (by norm_num) hg
  finite_events := by
    refine finite_empty.subset ?_
    rintro p ⟨g, g', h, h', hne, v, hv, hv2, h₁, h₂⟩
    exact hv (eq_zero_of_tangent h h' hne hv2 h₁ h₂)
  transverse_triple := fun p g hg h => (not_pairwise (by norm_num) hg h).elim
  nondegenerate_inversion := fun p g g' h h' hne v hv hv2 h₁ h₂ =>
    absurd (eq_zero_of_tangent h h' hne hv2 h₁ h₂) hv
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    ext y
    have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases j <;> simp
    simp only [mem_iUnion, mem_ofPred_eq, Graphic2D.foldLocus, lines, surface, line, exists_prop]
    simp [hj.1, hj.2, and_comm]
  ends_morse := fun j i => by
    ext y
    simp [Graphic2D.morseLocus, lines]
  ends_cusp := fun j i => by
    ext y
    simp [Graphic2D.cuspLocus, lines]

/-- The slab `ℝ² × I`. -/
abbrev slab : Set (Fin 3 → ℝ) := prism univ (Icc 0 1)

theorem convex_slab : Convex ℝ slab := fun _ hx _ hy _ _ ha hc hac =>
  ⟨mem_univ _, (convex_Icc (0 : ℝ) 1) hx.2 hy.2 ha hc hac⟩

/-- On which side of the two planes a point lies: `true` on the right. -/
noncomputable def side (q : Fin 3 → ℝ) (k : Fin 2) : Bool := decide (slope k * q 1 < q 0)

theorem ne_of_notMem_surface {q : Fin 3 → ℝ} (hq : q ∈ slab \ surface) (k : Fin 2) :
    q 0 ≠ slope k * q 1 := fun h => hq.2 ⟨⟨k, h⟩, hq.1.2⟩

/-- Off the surface the sides do not change. -/
theorem continuousOn_side : ContinuousOn side (slab \ surface) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi fun k => (continuous_bool_rng true).2 ?_
  have h₀ : Continuous fun q : ↥(slab \ surface) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h₁ : Continuous fun q : ↥(slab \ surface) => slope k * q.1 1 :=
    continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
  constructor
  · have h : (fun q : ↥(slab \ surface) => side q k) ⁻¹' {true} = {q | slope k * q.1 1 ≤ q.1 0} := by
      ext q
      simp only [side, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_ofPred_eq]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ne_of_notMem_surface q.2 k).symm⟩
    exact h ▸ isClosed_le h₁ h₀
  · have h : (fun q : ↥(slab \ surface) => side q k) ⁻¹' {true} = {q | slope k * q.1 1 < q.1 0} := by
      ext q
      simp [side]
    exact h ▸ isOpen_lt h₁ h₀

/-- The region of the slab on given sides of the planes. -/
def quarter (b : Fin 2 → Bool) : Set (Fin 3 → ℝ) :=
  slab ∩ ⋂ k, if b k then {q | slope k * q 1 < q 0} else {q | q 0 < slope k * q 1}

theorem convex_quarter (b : Fin 2 → Bool) : Convex ℝ (quarter b) := by
  refine convex_slab.inter (convex_iInter fun k => ?_)
  have h : IsLinearMap ℝ fun q : Fin 3 → ℝ => q 0 - slope k * q 1 :=
    ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  cases b k
  · simpa [sub_lt_zero] using convex_halfSpace_lt h 0
  · simpa [sub_pos] using convex_halfSpace_gt h 0

theorem quarter_subset (b : Fin 2 → Bool) : quarter b ⊆ slab \ surface := by
  rintro q ⟨hq, hb⟩
  refine ⟨hq, fun ⟨⟨k, hk⟩, _⟩ => ?_⟩
  have h := mem_iInter.1 hb k
  cases hbk : b k <;> rw [hbk] at h
  · exact absurd hk (ne_of_lt h)
  · exact absurd hk (ne_of_gt h)

theorem mem_quarter_side {q : Fin 3 → ℝ} (hq : q ∈ slab \ surface) : q ∈ quarter (side q) := by
  refine ⟨hq.1, mem_iInter.2 fun k => ?_⟩
  by_cases h : slope k * q 1 < q 0
  · rw [side, decide_eq_true h]
    exact h
  · rw [side, decide_eq_false h]
    exact lt_of_le_of_ne (not_lt.1 h) (ne_of_notMem_surface hq k)

theorem side_eq_of_mem_quarter {b : Fin 2 → Bool} {q : Fin 3 → ℝ} (h : q ∈ quarter b) :
    side q = b := by
  funext k
  have h := mem_iInter.1 h.2 k
  cases hbk : b k <;> rw [hbk] at h
  · exact decide_eq_false (not_lt.2 (le_of_lt h))
  · exact decide_eq_true h

/-- Two points of a subspace `K` lying in one preconnected subset of `K` are in one component. -/
theorem mk_eq_mk_of_mem {K A : Set (Fin 3 → ℝ)} (hA : IsPreconnected A) (hAK : A ⊆ K) {x y : ↥K}
    (hx : x.1 ∈ A) (hy : y.1 ∈ A) : ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [ConnectedComponents.coe_eq_coe']
  have h : IsPreconnected (Subtype.val ⁻¹' A : Set ↥K) := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAK]
  exact h.subset_connectedComponent hy hx

end GenericMap.SelfCrossing
