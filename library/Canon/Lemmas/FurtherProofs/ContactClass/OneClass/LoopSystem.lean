/-
Loops through a point of a surface and functions that vanish on them.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SameSide
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SquareSums
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StarProduct

/-!
# Loops through a point of a surface

Some smooth loops at a point of a closed surface, disjoint but for the point, which they leave and
reach along different rays, are the zero set near them of a function without other critical points
near them.  The function is a sum of squares of functions that vanish on the loops.

## Main definitions

* `FurtherProofs.ContactClass.IsLoopSystem g w χ a S`: the loops `g i` at `w`, the rays `a` in the
  chart `χ` and the strips `S i` that they cross.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.exists_function`: the function.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {Γ : Set X} {w : X}

/-- The function `Y` vanishes on `Γ` and is smooth off the point `w`. -/
structure IsFactor (Γ : Set X) (w : X) (Y : X → ℝ) : Prop where
  continuous : Continuous Y
  contMDiffAt : ∀ z ≠ w, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Y z
  eq_zero : ∀ z ∈ Γ, Y z = 0

/-- A function given near a point extends by zero. -/
theorem exists_isFactor [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {x : X}
    {h : X → ℝ} (hh : ∀ᶠ z in 𝓝 x, ContinuousAt h z ∧ (z ≠ w → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h z) ∧
      (z ∈ Γ → h z = 0)) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ Y, IsFactor (E := E) Γ w Y ∧ (∀ z ∉ N, Y z = 0) ∧ Y =ᶠ[𝓝 x] h := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1
    (inter_mem hN hh)
  have h0 : ∀ z ∉ tsupport f, (fun z => f z * h z) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  refine ⟨fun z => f z * h z, ⟨continuous_iff_continuousAt.2 fun z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩, fun z hz => ?_, ?_⟩
  · by_cases hs : z ∈ tsupport f
    · exact f.continuous.continuousAt.mul (hf hs).2.1
    · exact continuousAt_const.congr (h0 z hs).symm
  · by_cases hs : z ∈ tsupport f
    · exact f.contMDiffAt.smul ((hf hs).2.2.1 hz)
    · exact contMDiffAt_const.congr_of_eventuallyEq (h0 z hs)
  · by_cases hs : z ∈ tsupport f
    · exact mul_eq_zero_of_right _ ((hf hs).2.2.2 hz)
    · exact (h0 z hs).self_of_nhds
  · exact (h0 z fun hs => hz (hf hs).1).self_of_nhds
  · filter_upwards [f.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_mul]

/-- Near a point, curves come only from parameters near those of the point. -/
theorem eventually_exists_eq_of_mem [T2Space X] {κ : Type*} [Finite κ] {g : κ → ℝ → X}
    (hg : ∀ i, Continuous (g i)) {x : X} {V : κ → Set ℝ}
    (hV : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, g i u = x → V i ∈ 𝓝 u) :
    ∀ᶠ z in 𝓝 x, z ∈ (⋃ i, g i '' Icc 0 1) → ∃ i, ∃ u ∈ Icc (0 : ℝ) 1 ∩ V i, z = g i u := by
  have h1 : ∀ i, (g i '' (Icc 0 1 \ interior (V i)))ᶜ ∈ 𝓝 x := fun i => by
    refine ((isCompact_Icc.diff isOpen_interior).image (hg i)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨u, ⟨hu, hu'⟩, he⟩
    exact hu' (mem_interior_iff_mem_nhds.2 (hV i u hu he))
  filter_upwards [eventually_all.2 h1] with z hz hzΓ
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hzΓ
  by_contra! h
  exact hz i ⟨u, ⟨hu, fun hu' => h i u ⟨hu, interior_subset hu'⟩ rfl⟩, rfl⟩

/-- A critical point of a function is one in every chart. -/
theorem fderiv_eq_zero_of_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Y : X → ℝ}
    {c : E' → X} {G : E' → ℝ} {ζ : E'} (hc : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) c ζ)
    (hY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Y (c ζ)) (he : Y ∘ c =ᶠ[𝓝 ζ] G)
    (h0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Y (c ζ) = 0) : fderiv ℝ G ζ = 0 := by
  rw [← he.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp ζ hY hc, h0]
  exact ContinuousLinearMap.zero_comp _

/-- The curves `g i` are smooth loops at `w` on a surface, disjoint but for `w`, where they are
different rays of the chart `χ`, and at half the time they run along the middle lines of the strips
`S i`. -/
structure IsLoopSystem {κ : Type*} (g : κ → ℝ → X) (w : X) (χ : ℂ → X) (a : κ × Bool → ℂ)
    (S : κ → ℝ × ℝ → X) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (g i)
  mfderiv_ne_zero : ∀ i u, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (g i) u (1 : ℝ) ≠ 0
  apply_zero : ∀ i, g i 0 = w
  apply_one : ∀ i, g i 1 = w
  eq_of_eq : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v
  isLocalDiffeomorphAt_star : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ χ 0
  injective_ray : Injective a
  norm_ray : ∀ p, ‖a p‖ = 1
  apply_ray : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, g i u = χ (u * a (i, false)) ∧ g i (1 - u) = χ (u * a (i, true))
  isLocalDiffeomorphAt_strip : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (S i) (1 / 2, 0)
  exists_apply_half : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in 𝓝 0, g i (1 / 2 + u) = S i (1 / 2, c * u)

namespace IsLoopSystem

variable {κ : Type*} [Finite κ] {g : κ → ℝ → X} {χ : ℂ → X} {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X}
  (h : IsLoopSystem (E := E) g w χ a S)
include h

omit [Finite κ] in
/-- The loops are at the vertex at their ends only. -/
theorem apply_ne {i : κ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : g i u ≠ w := fun he =>
  hu.1.ne' (h.eq_of_eq i i u hu 0 (by simp) (he.trans (h.apply_zero i).symm)).2

/-- Off the vertex there is one branch only. -/
theorem eventually_branch [T2Space X] {i : κ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {V : Set ℝ}
    (hV : V ∈ 𝓝 u) :
    ∀ᶠ z in 𝓝 (g i u), z ∈ (⋃ i, g i '' Icc 0 1) → ∃ s ∈ V, z = g i s := by
  classical
  refine (eventually_exists_eq_of_mem (V := fun k => if k = i then V else ∅)
    (fun k => (h.contMDiff k).continuous) fun k v hv he => ?_).mono fun z hz hzΓ => ?_
  · obtain ⟨rfl, rfl⟩ := h.eq_of_eq i k u hu v hv he.symm
    simpa using hV
  · obtain ⟨k, s, ⟨-, hs⟩, rfl⟩ := hz hzΓ
    split_ifs at hs with hk
    · exact ⟨s, hs, by rw [hk]⟩
    · exact hs.elim

/-- A function about a point off the vertex that is not critical there. -/
theorem exists_isFactor_leg [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hE : Module.finrank ℝ E = 2) {i : κ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {N : Set X}
    (hN : N ∈ 𝓝 (g i u)) :
    ∃ Y, IsFactor (E := E) (⋃ i, g i '' Icc 0 1) w Y ∧ (∀ z ∉ N, Y z = 0) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Y (g i u) ≠ 0 := by
  obtain ⟨e, he⟩ : ∃ e : E, e = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (g i) u (1 : ℝ) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ h.mfderiv_ne_zero i u
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ {e} := by
    by_contra! hs
    have h1 := finrank_span_singleton (K := ℝ) he0
    rw [(Submodule.eq_top_iff'.2 hs), finrank_top, hE] at h1
    omega
  obtain ⟨f, hf, hf0, hfv, -⟩ := exists_function_of_curve (v := v) (w := v)
    (Eventually.of_forall fun s => h.contMDiff i s) he.symm he0 fun a _ b hab => hv
      (Submodule.mem_span_singleton.2 ⟨b, by rw [← hab, ← add_smul, sub_add_cancel, one_smul]⟩)
  obtain ⟨Y, hY, hYN, hYf⟩ := exists_isFactor (w := w) (h := f) (x := g i u) (E := E) (by
    filter_upwards [hf, h.eventually_branch hu hf0] with z hz hz1
    refine ⟨hz.continuousAt, fun _ => hz, fun hzΓ => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hz1 hzΓ
    exact hs) hN
  refine ⟨Y, hY, hYN, fun h0 => hfv.ne' ?_⟩
  exact congrArg (fun l : E →L[ℝ] ℝ => l v) (hYf.mfderiv_eq.symm.trans h0)

/-- The first coordinate of a strip about the middle of its loop. -/
theorem exists_isFactor_middle [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (i : κ) {N : Set X} (hN : N ∈ 𝓝 (g i (1 / 2))) :
    ∃ Y, IsFactor (E := E) (⋃ i, g i '' Icc 0 1) w Y ∧ (∀ z ∉ N, Y z = 0) ∧
      (∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), Y (S i p) = p.1 - 1 / 2) ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Y (g i (1 / 2)) ≠ 0 := by
  have hS := h.isLocalDiffeomorphAt_strip i
  obtain ⟨c, hc, hgS⟩ := h.exists_apply_half i
  have hx : g i (1 / 2) = S i (1 / 2, 0) := by simpa using hgS.self_of_nhds
  set σ := hS.localInverse
  have hσ : ∀ᶠ z in 𝓝 (S i (1 / 2, 0)), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ σ z := by
    filter_upwards [σ.open_source.mem_nhds hS.localInverse_mem_source] with z hz
    exact hS.localInverse_contMDiffOn.contMDiffAt (σ.open_source.mem_nhds hz)
  have hline : Tendsto (fun u : ℝ => ((1 / 2 : ℝ), c * (u - 1 / 2))) (𝓝 (1 / 2))
      (𝓝 ((1 / 2 : ℝ), (0 : ℝ))) := by
    have h1 : Continuous fun u : ℝ => ((1 / 2 : ℝ), c * (u - 1 / 2)) := by fun_prop
    exact h1.tendsto' _ _ (by simp)
  have hshift : Tendsto (fun u : ℝ => u - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
    have h1 : Continuous fun u : ℝ => u - 1 / 2 := by fun_prop
    exact h1.tendsto' _ _ (by simp)
  obtain ⟨Y, hY, hYN, hYf⟩ := exists_isFactor (w := w) (h := fun z => (σ z).1 - 1 / 2)
    (x := g i (1 / 2)) (E := E) (by
    rw [hx]
    have h1 := h.eventually_branch (i := i) (u := 1 / 2) (by norm_num)
      ((hline.eventually hS.localInverse_eventuallyEq_left).and (hshift.eventually hgS))
    rw [hx] at h1
    filter_upwards [hσ, h1] with z hz hz1
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => (σ z).1 - 1 / 2) z :=
      (contDiff_fst.sub contDiff_const).contMDiff.contMDiffAt.comp z hz
    refine ⟨h2.continuousAt, fun _ => h2, fun hzΓ => ?_⟩
    obtain ⟨s, ⟨hs, hs'⟩, rfl⟩ := hz1 hzΓ
    have h3 : g i s = S i (1 / 2, c * (s - 1 / 2)) := by simpa using hs'
    have h4 : σ (S i (1 / 2, c * (s - 1 / 2))) = (1 / 2, c * (s - 1 / 2)) := hs
    simp only [h3, h4, sub_self]) hN
  have hYS : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), Y (S i p) = p.1 - 1 / 2 := by
    rw [hx] at hYf
    filter_upwards [hS.contMDiffAt.continuousAt.eventually hYf, hS.localInverse_eventuallyEq_left]
      with p hp hp'
    rw [hp]
    have h4 : σ (S i p) = p := hp'
    rw [h4]
  refine ⟨Y, hY, hYN, hYS, fun h0 => ?_⟩
  have hw : g i (1 / 2) ≠ w := h.apply_ne (by norm_num)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((1 / 2 : ℝ), (0 : ℝ)) := hasFDerivAt_fst.sub_const _
  have h2 := fderiv_eq_zero_of_comp (hS.contMDiffAt.mdifferentiableAt (by simp))
    (hx ▸ (hY.contMDiffAt _ hw).mdifferentiableAt (by simp)) hYS (hx ▸ h0)
  have h3 := congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l (1, 0)) (h1.fderiv.symm.trans h2)
  simp at h3

/-- The functions that vanish on the rays at the vertex. -/
theorem exists_isFactor_star [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    [Nonempty κ] {N : Set X} (hN : N ∈ 𝓝 w) :
    ∃ Y : Bool → X → ℝ, (∀ b, IsFactor (E := E) (⋃ i, g i '' Icc 0 1) w (Y b)) ∧
      (∀ b, ∀ z ∉ N, Y b z = 0) ∧ ∀ᶠ z in 𝓝 w, z ≠ w →
        (z ∈ (⋃ i, g i '' Icc 0 1) ∧ ∃ b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y b) z ≠ 0) ∨
        (0 < ∑ b, Y b z ^ 2 ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ∑ b, Y b z ^ 2) z ≠ 0) := by
  have := Fintype.ofFinite κ
  have hS := h.isLocalDiffeomorphAt_star
  have hx : χ 0 = w := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    simpa [h.apply_zero i] using (h.apply_ray i).self_of_nhds.1.symm
  set σ := hS.localInverse
  have hσ0 : σ w = 0 := hx ▸ hS.localInverse_left_inv hS.localInverse_mem_target
  have hσ : ∀ᶠ z in 𝓝 w, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ σ z := by
    rw [← hx]
    filter_upwards [σ.open_source.mem_nhds hS.localInverse_mem_source] with z hz
    exact hS.localInverse_contMDiffOn.contMDiffAt (σ.open_source.mem_nhds hz)
  have hσc : Tendsto σ (𝓝 w) (𝓝 0) := hσ0 ▸ hσ.self_of_nhds.continuousAt
  have hχσ : ∀ᶠ z in 𝓝 w, χ (σ z) = z := hx ▸ hS.localInverse_eventuallyEq_right
  have hσχ : ∀ᶠ ζ in 𝓝 0, σ (χ ζ) = ζ := hS.localInverse_eventuallyEq_left
  have hχ : ∀ᶠ ζ in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ χ ζ := by
    obtain ⟨Φ, hΦ, he⟩ := hS
    filter_upwards [Φ.open_source.mem_nhds hΦ] with ζ hζ
    exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hζ, he⟩
  -- the loops near the vertex
  have hmul : ∀ p, Tendsto (fun u : ℝ => (u : ℂ) * a p) (𝓝 0) (𝓝 0) := fun p => by
    have h1 : Continuous fun u : ℝ => (u : ℂ) * a p := by fun_prop
    exact h1.tendsto' _ _ (by simp)
  have hzero : ∀ p (u : ℝ), 0 ≤ u → starProduct a (u * a p) = 0 := fun p u hu =>
    starProduct_eq_zero_iff.2 ⟨p, by simp [h.norm_ray, abs_of_nonneg hu]⟩
  have hΓ : ∀ᶠ z in 𝓝 w, z ∈ (⋃ i, g i '' Icc 0 1) → starProduct a (σ z) = 0 := by
    refine (eventually_exists_eq_of_mem (x := w)
      (V := fun i => {u | u ∈ Icc (0 : ℝ) 1 → starProduct a (σ (g i u)) = 0})
      (fun k => (h.contMDiff k).continuous) fun i v hv he => ?_).mono fun z hz hzΓ => ?_
    · have hv1 : v = 0 ∨ v = 1 := by
        by_contra! hv1
        exact h.apply_ne ⟨lt_of_le_of_ne hv.1 hv1.1.symm, lt_of_le_of_ne hv.2 hv1.2⟩ he
      rcases hv1 with rfl | rfl
      · filter_upwards [h.apply_ray i, (hmul (i, false)).eventually hσχ] with u hu hu' hu1
        rw [hu.1, hu', hzero _ _ hu1.1]
      · have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
          have h2 : Continuous fun u : ℝ => 1 - u := by fun_prop
          exact h2.tendsto' _ _ (by simp)
        filter_upwards [h1.eventually (h.apply_ray i), h1.eventually ((hmul (i, true)).eventually
          hσχ)] with u hu hu' hu1
        rw [← sub_sub_cancel 1 u, hu.2, hu', hzero _ _ (sub_nonneg.2 hu1.2)]
    · obtain ⟨i, u, ⟨hu, hu'⟩, rfl⟩ := hz hzΓ
      exact hu' hu
  have hΓ' : ∀ᶠ z in 𝓝 w, starProduct a (σ z) = 0 → z ∈ (⋃ i, g i '' Icc 0 1) := by
    have h1 : Tendsto (fun z => ‖σ z‖) (𝓝 w) (𝓝 0) := by simpa using hσc.norm
    filter_upwards [h1.eventually (eventually_all.2 h.apply_ray), hχσ,
      h1.eventually (Iic_mem_nhds one_pos)] with z hz hz1 hz2 hz0
    obtain ⟨⟨i, b⟩, hb⟩ := starProduct_eq_zero_iff.1 hz0
    cases b
    · exact mem_iUnion.2 ⟨i, ‖σ z‖, ⟨norm_nonneg _, hz2⟩, by rw [(hz i).1, ← hb, hz1]⟩
    · exact mem_iUnion.2 ⟨i, 1 - ‖σ z‖, ⟨sub_nonneg.2 hz2, sub_le_self _ (norm_nonneg _)⟩, by
        rw [(hz i).2, ← hb, hz1]⟩
  have hne : ∀ᶠ z in 𝓝 w, z ≠ w → σ z ≠ 0 := by
    filter_upwards [hχσ] with z hz hzw h0
    exact hzw (by rw [← hz, h0, hx])
  let G : Bool → ℂ →L[ℝ] ℝ := fun b => bif b then Complex.reCLM else Complex.imCLM
  have hfac : ∀ b : Bool, ∃ Y, IsFactor (E := E) (⋃ i, g i '' Icc 0 1) w Y ∧ (∀ z ∉ N, Y z = 0) ∧
      Y =ᶠ[𝓝 w] fun z => G b (starProduct a (σ z)) := by
    refine fun b => exists_isFactor ?_ hN
    filter_upwards [hσ, hΓ, hne] with z hz hz1 hz2
    refine ⟨(G b).continuous.continuousAt.comp (continuous_starProduct.continuousAt.comp
      hz.continuousAt), fun hzw => ?_, fun hzΓ => by rw [hz1 hzΓ, map_zero]⟩
    exact ((G b).contDiff.contDiffAt.comp _
      (contDiffAt_starProduct (hz2 hzw))).contMDiffAt.comp z hz
  choose Y hY hYN hYf using hfac
  refine ⟨Y, hY, hYN, ?_⟩
  filter_upwards [hσc.eventually (eventually_eventually_nhds.2 hσχ), hσc.eventually hχ, hχσ, hne,
    hΓ', eventually_all.2 fun b => eventually_eventually_nhds.2 (hYf b)]
    with z hz hz1 hz2 hz3 hz4 hz5 hzw
  have hζ := hz3 hzw
  have hYχ : ∀ b, Y b ∘ χ =ᶠ[𝓝 (σ z)] fun ζ => G b (starProduct a ζ) := fun b => by
    have h1 := hz1.continuousAt
    rw [ContinuousAt, hz2] at h1
    filter_upwards [h1.eventually (hz5 b), hz] with ζ h2 h3
    rw [comp_apply, h2, h3]
  have hYd : ∀ b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y b) (χ (σ z)) := fun b =>
    hz2.symm ▸ (hY b).contMDiffAt z hzw
  have hχd := hz1.mdifferentiableAt (by simp)
  have hsd := (contDiffAt_starProduct (a := a) hζ).differentiableAt (by simp)
  by_cases h0 : starProduct a (σ z) = 0
  · refine Or.inl ⟨hz4 h0, ?_⟩
    by_contra! hc
    obtain ⟨p, hp⟩ := starProduct_eq_zero_iff.1 h0
    refine fderiv_starProduct_ne_zero h.injective_ray h.norm_ray p (norm_pos_iff.2 hζ) ?_
    rw [← hp]
    have h1 : ∀ b, (G b).comp (fderiv ℝ (starProduct a) (σ z)) = 0 := fun b => by
      rw [← ((G b).hasFDerivAt.comp (σ z) hsd.hasFDerivAt).fderiv]
      exact fderiv_eq_zero_of_comp hχd ((hYd b).mdifferentiableAt (by simp)) (hYχ b)
        (hz2.symm ▸ hc b)
    ext1 v
    exact Complex.ext (congrArg (fun l : ℂ →L[ℝ] ℝ => l v) (h1 true))
      (congrArg (fun l : ℂ →L[ℝ] ℝ => l v) (h1 false))
  · have h1 : (fun z => ∑ b, Y b z ^ 2) ∘ χ =ᶠ[𝓝 (σ z)]
        fun ζ => (starProduct a ζ).re ^ 2 + (starProduct a ζ).im ^ 2 := by
      filter_upwards [hYχ true, hYχ false] with ζ h2 h3
      simp only [comp_apply, Fintype.sum_bool] at h2 h3 ⊢
      rw [h2, h3]
      rfl
    have : Nonempty (κ × Bool) := inferInstance
    refine Or.inr ⟨?_, fun hc => ?_⟩
    · have h2 := h1.self_of_nhds
      rw [comp_apply, hz2] at h2
      rw [h2]
      refine lt_of_le_of_ne (by positivity) fun h3 => h0 ?_
      rw [← Complex.normSq_eq_zero, Complex.normSq_apply, ← sq, ← sq]
      exact h3.symm
    · exact fderiv_sq_starProduct_ne_zero hζ h0 (fderiv_eq_zero_of_comp hχd
        ((contMDiffAt_sum_sq hYd).mdifferentiableAt (by simp)) h1 (hz2.symm ▸ hc))

/-- A function that vanishes on the loops and has no critical points near them off them. -/
theorem exists_function [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    [CompactSpace X] [Nonempty κ] (hE : Module.finrank ℝ E = 2) :
    ∃ F : X → ℝ, Continuous F ∧ (∀ z, 0 ≤ F z) ∧ (∀ z ∈ ⋃ i, g i '' Icc 0 1, F z = 0) ∧
      (∀ᶠ z in 𝓝ˢ (⋃ i, g i '' Icc 0 1), z ∈ (⋃ i, g i '' Icc 0 1) ∨
        0 < F z ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F z ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z ≠ 0) ∧
      ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), F (S i p) = (p.1 - 1 / 2) ^ 2 := by
  classical
  have := Fintype.ofFinite κ
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓ
  have hΓc : IsCompact Γ := isCompact_iUnion fun i =>
    isCompact_Icc.image (h.contMDiff i).continuous
  have hmid : ∀ i, g i (1 / 2) ≠ w := fun i => h.apply_ne (by norm_num)
  have hmem : ∀ x ∈ Γ, x ≠ w → ∃ i, ∃ u ∈ Ioo (0 : ℝ) 1, g i u = x := fun x hx hxw => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, u, ⟨lt_of_le_of_ne hu.1 fun h0 => hxw (h0 ▸ h.apply_zero i),
      lt_of_le_of_ne hu.2 fun h1 => hxw (h1 ▸ h.apply_one i)⟩, rfl⟩
  have hs := finite_range fun o : Option κ => o.elim w fun i => g i (1 / 2)
  obtain ⟨U, hU, hUd⟩ := hs.t2_separation
  have hUw : ∀ i, Disjoint (U w) (U (g i (1 / 2))) := fun i =>
    hUd ⟨none, rfl⟩ ⟨some i, rfl⟩ (hmid i).symm
  have hUi : ∀ i k, i ≠ k → Disjoint (U (g i (1 / 2))) (U (g k (1 / 2))) := fun i k hik =>
    hUd ⟨some i, rfl⟩ ⟨some k, rfl⟩ fun he => hik
      (h.eq_of_eq i k (1 / 2) (by norm_num) (1 / 2) (by norm_num) he).1
  obtain ⟨Yw, hYw, hYwN, hYw'⟩ := h.exists_isFactor_star ((hU w).2.mem_nhds (hU w).1)
  choose Ym hYm hYmN hYmS hYm' using fun i =>
    h.exists_isFactor_middle i ((hU (g i (1 / 2))).2.mem_nhds (hU _).1)
  -- the points where one of these functions is not critical
  have hsmooth : ∀ {Y : X → ℝ}, IsFactor (E := E) Γ w Y → ∀ z ≠ w,
      ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Y y := fun hY z hz => by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy using hY.contMDiffAt y hy
  let G : Set X := {z | z ≠ w → z ∈ Γ → (∃ b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Yw b) z ≠ 0) ∨
    ∃ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Ym i) z ≠ 0}
  have hGw : w ∈ interior G := mem_interior_iff_mem_nhds.2 (hYw'.mono fun z hz hzw hzΓ => by
    refine Or.inl ((hz hzw).elim And.right fun h1 => absurd h1.1 (not_lt.2 (le_of_eq ?_)))
    exact Finset.sum_eq_zero fun b _ => by rw [(hYw b).eq_zero z hzΓ, sq, mul_zero])
  have hGm : ∀ i, g i (1 / 2) ∈ interior G := fun i => mem_interior_iff_mem_nhds.2
    ((eventually_mfderiv_ne_zero (hsmooth (hYm i) _ (hmid i)) (hYm' i)).mono fun z hz _ _ =>
      Or.inr ⟨i, hz⟩)
  obtain ⟨K, hK, hsK, hKG⟩ := exists_compact_between hs.isCompact isOpen_interior
    (range_subset_iff.2 fun o => o.rec hGw hGm)
  have hKw : K ∈ 𝓝 w := mem_interior_iff_mem_nhds.1 (hsK ⟨none, rfl⟩)
  have hKm : ∀ i, K ∈ 𝓝 (g i (1 / 2)) := fun i => mem_interior_iff_mem_nhds.1 (hsK ⟨some i, rfl⟩)
  -- the functions along the rest of the loops
  have hleg : ∀ x ∈ Γ \ interior G, ∃ Y, IsFactor (E := E) Γ w Y ∧ (∀ z ∈ K, Y z = 0) ∧ x ≠ w ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Y x ≠ 0 := fun x hx => by
    have hxw : x ≠ w := fun he => hx.2 (he ▸ hGw)
    obtain ⟨i, u, hu, rfl⟩ := hmem x hx.1 hxw
    obtain ⟨Y, hY, hYN, hY'⟩ := h.exists_isFactor_leg hE hu
      (hK.isClosed.isOpen_compl.mem_nhds fun h1 => hx.2 (hKG h1))
    exact ⟨Y, hY, fun z hz => hYN z fun h1 => h1 hz, hxw, hY'⟩
  choose! Yl hYl hYlK hYlw hYl' using hleg
  obtain ⟨t, ht, htΓ⟩ := (hΓc.diff isOpen_interior).elim_nhds_subcover
    (fun x => {z | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Yl x) z ≠ 0}) fun x hx =>
      eventually_mfderiv_ne_zero (hsmooth (hYl x hx) x (hYlw x hx)) (hYl' x hx)
  let Y : Bool ⊕ κ ⊕ t → X → ℝ := Sum.elim Yw (Sum.elim Ym fun x => Yl x)
  have hY : ∀ j, IsFactor (E := E) Γ w (Y j) := by
    rintro (b | i | x)
    exacts [hYw b, hYm i, hYl x (ht x x.2)]
  have hYne : ∀ z ∈ Γ, z ≠ w → ∃ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y j) z ≠ 0 := fun z hz hzw => by
    by_cases hzG : z ∈ interior G
    · rcases interior_subset hzG hzw hz with ⟨b, hb⟩ | ⟨i, hi⟩
      exacts [⟨Sum.inl b, hb⟩, ⟨Sum.inr (Sum.inl i), hi⟩]
    · obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (htΓ ⟨hz, hzG⟩)
      exact ⟨Sum.inr (Sum.inr ⟨x, hx⟩), hxz⟩
  have hFw : (fun z => ∑ j, Y j z ^ 2) =ᶠ[𝓝 w] fun z => ∑ b, Yw b z ^ 2 := by
    filter_upwards [hKw, (hU w).2.mem_nhds (hU w).1] with z hz hz1
    have h1 : ∀ i, Ym i z = 0 := fun i => hYmN i z (disjoint_left.1 (hUw i) hz1)
    have h2 : ∀ x : t, Yl x z = 0 := fun x => hYlK x (ht x x.2) z hz
    simp [Y, Fintype.sum_sum_type, h1, h2]
  refine ⟨fun z => ∑ j, Y j z ^ 2, continuous_finsetSum _ fun j _ => (hY j).continuous.pow 2,
    fun z => Finset.sum_nonneg fun j _ => sq_nonneg _,
    fun z hz => Finset.sum_eq_zero fun j _ => by rw [(hY j).eq_zero z hz, sq, mul_zero],
    eventually_nhdsSet_iff_forall.2 fun x hx => ?_, fun i => ?_⟩
  · rcases eq_or_ne x w with rfl | hxw
    · filter_upwards [hYw', eventually_eventually_nhds.2 hFw] with z hz hz1
      rcases eq_or_ne z x with rfl | hzx
      · exact Or.inl hx
      · refine (hz hzx).imp And.left fun h1 => ⟨hz1.self_of_nhds ▸ h1.1,
          contMDiffAt_sum_sq fun j => (hY j).contMDiffAt z hzx, ?_⟩
        rw [Filter.EventuallyEq.mfderiv_eq hz1]
        exact h1.2
    · obtain ⟨i, u, hu, rfl⟩ := hmem x hx hxw
      obtain ⟨j, hj⟩ := hYne _ hx hxw
      have h1 := eventually_sum_sq_of_curve hE (h.contMDiff i u) (h.mfderiv_ne_zero i u)
        (fun j => hsmooth (hY j) _ hxw) (fun j => ?_) hj (Ioo_mem_nhds hu.1 hu.2)
      · filter_upwards [h1, isOpen_ne.mem_nhds hxw] with z hz hzw
        refine hz.imp ?_ fun h2 =>
          ⟨h2.1, contMDiffAt_sum_sq fun j => (hY j).contMDiffAt z hzw, h2.2⟩
        rintro ⟨s, hs, rfl⟩
        exact mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩
      · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
        exact (hY j).eq_zero _ (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩)
  · obtain ⟨c, -, hc⟩ := h.exists_apply_half i
    have hx : g i (1 / 2) = S i (1 / 2, 0) := by simpa using hc.self_of_nhds
    have hSc := (h.isLocalDiffeomorphAt_strip i).contMDiffAt.continuousAt
    rw [ContinuousAt, ← hx] at hSc
    filter_upwards [hSc.eventually (hKm i), hSc.eventually ((hU (g i (1 / 2))).2.mem_nhds (hU _).1),
      hYmS i] with p hp hp1 hp2
    have h1 : ∀ b, Yw b (S i p) = 0 := fun b => hYwN b _ (disjoint_right.1 (hUw i) hp1)
    have h2 : ∀ x : t, Yl x (S i p) = 0 := fun x => hYlK x (ht x x.2) _ hp
    have h3 : ∑ k, Ym k (S i p) ^ 2 = (p.1 - 1 / 2) ^ 2 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by
        rw [hYmN k _ (disjoint_left.1 (hUi i k hk.symm) hp1), sq, mul_zero]) (by simp), hp2]
    simp only [Y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h1, h2, h3]
    simp

end IsLoopSystem

end FurtherProofs.ContactClass
