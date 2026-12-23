/-
An affine parameter along a straight piece of a component of a link.
-/
import Canon.Lemmas.Knot.FlatEdge
import Canon.Lemmas.Knot.StandardCap.Reparam

/-!
# An affine parameter along a straight piece of a component of a link

A component of a link in `ℝ³` that runs, inside an open set `O`, along a line `c + ℝ T` can be
reparametrised so that its parameter is affine along a given segment of the line inside `O`.

* `Knot.exists_Icc_forall_deriv_inner_pos`: a simple closed regular curve that passes through `c`
  in the direction `T` and stays on the line `c + ℝ T` inside `O` has an interval of parameters,
  shorter than a period, on which it stays in `O` and its coordinate `⟪γ s - c, T⟫` along the line
  increases from below `-r` to above `r`.
* `Knot.exists_reparam_affine`: the change of parameter of the component.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {n : ℕ}

/-! ### An affine parameter along a straight piece of a component -/

/-- A simple closed regular curve `γ` passes through `c` with velocity a positive multiple of the
unit vector `T`, and inside the open set `O`, which contains the segment `c + [-r, r] T`, it
stays on the line `c + ℝ T`.  Then there are parameters `a < a' < b' < b` with `b - a < 2π` such
that on `[a, b]` the curve lies in `O` and its coordinate `⟪γ s - c, T⟫` has positive derivative,
with the values `-r` at `a'` and `r` at `b'`. -/
theorem exists_Icc_forall_deriv_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) {c T : E} (hT : ‖T‖ = 1)
    {O : Set E} (hO : IsOpen O) {r : ℝ} (hr : 0 < r) (hseg : ∀ t ∈ Icc (-r) r, c + t • T ∈ O)
    (hline : ∀ s, γ s ∈ O → ∃ b : ℝ, γ s = c + b • T) {t₀ κ : ℝ} (hκ : 0 < κ) (h0 : γ t₀ = c)
    (hv : deriv γ t₀ = κ • T) :
    ∃ a a' b' b : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ b - a < 2 * Real.pi ∧
      (∀ s ∈ Icc a b, γ s ∈ O ∧ 0 < deriv (fun s => inner ℝ (γ s - c) T) s) ∧
      inner ℝ (γ a' - c) T = -r ∧ inner ℝ (γ b' - c) T = r := by
  have hπ := Real.pi_pos
  have hTT : inner ℝ T T = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  -- the coordinate along the line
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun s => inner ℝ (γ s - c) T := ⟨_, rfl⟩
  have hf : ContDiff ℝ ∞ f := by
    rw [hfdef]
    exact (hγ.sub contDiff_const).inner ℝ contDiff_const
  have hfper : Function.Periodic f (2 * Real.pi) := fun s => by
    rw [hfdef]
    simp only [hper s]
  have hγd : ∀ s, HasDerivAt γ (deriv γ s) s := fun s =>
    (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hfd : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hfderiv : ∀ s, deriv f s = inner ℝ (deriv γ s) T := by
    intro s
    have h := (((hγd s).sub_const c).inner ℝ (hasDerivAt_const s T)).deriv
    rw [hfdef]
    simpa using h
  -- the parameters whose points lie in `O`
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℝ, U = γ ⁻¹' O := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]
    exact hO.preimage hγ.continuous
  have hfU : ∀ s ∈ U, γ s = c + f s • T := by
    intro s hs
    rw [hUdef] at hs
    obtain ⟨b, hb⟩ := hline s hs
    have : f s = b := by
      rw [hfdef]
      simp [hb, inner_smul_left, hT]
    rw [this, hb]
  have hne : ∀ s ∈ U, deriv f s ≠ 0 := by
    intro s hs h0'
    have heq : γ =ᶠ[𝓝 s] fun s' => c + f s' • T :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hs) hfU
    have h1 : deriv γ s = deriv f s • T := by
      rw [heq.deriv_eq]
      exact (((hfd s).smul_const T).const_add c).deriv
    exact hd s (by rw [h1, h0', zero_smul])
  have ht₀U : t₀ ∈ U := by
    rw [hUdef]
    change γ t₀ ∈ O
    have := hseg 0 ⟨by linarith, hr.le⟩
    rwa [zero_smul, add_zero, ← h0] at this
  have hft₀ : f t₀ = 0 := by
    rw [hfdef]
    simp [h0]
  have hfd₀ : 0 < deriv f t₀ := by
    rw [hfderiv, hv, inner_smul_left, hTT]
    simpa using hκ
  -- the interval of parameters round `t₀`
  obtain ⟨J, hJdef⟩ : ∃ J : Set ℝ, J = connectedComponentIn U t₀ := ⟨_, rfl⟩
  have hJU : J ⊆ U := hJdef ▸ connectedComponentIn_subset U t₀
  have hJo : IsOpen J := hJdef ▸ hU.connectedComponentIn
  have hJc : IsPreconnected J := hJdef ▸ isPreconnected_connectedComponentIn
  have ht₀J : t₀ ∈ J := hJdef ▸ mem_connectedComponentIn ht₀U
  have hJord : OrdConnected J := hJc.ordConnected
  have hpos : ∀ s ∈ J, 0 < deriv f s := by
    intro s hs
    by_contra hle
    have hlt : deriv f s ≤ 0 := not_lt.1 hle
    have hcont : ContinuousOn (deriv f) (uIcc t₀ s) :=
      (hf.continuous_deriv (by simp)).continuousOn
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hcont
      (mem_uIcc.2 (Or.inr ⟨hlt, hfd₀.le⟩) : (0 : ℝ) ∈ uIcc (deriv f t₀) (deriv f s))
    exact hne x (hJU (hJord.uIcc_subset ht₀J hs hx)) hx0
  have hmono : StrictMonoOn f J :=
    strictMonoOn_of_deriv_pos hJord.convex hf.continuous.continuousOn
      fun x hx => hpos x (interior_subset hx)
  -- the coordinate maps the interval onto an open set
  have hopen : IsOpen (f '' J) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    rw [← (hf.hasStrictDerivAt (by simp)).map_nhds_eq (hpos s hs).ne']
    exact Filter.image_mem_map (hJo.mem_nhds hs)
  -- which is closed in the segment
  have hclosed : IsClosed (range γ) :=
    (hper.compact_of_continuous (by positivity) hγ.continuous).isClosed
  have hclos : closure (f '' J) ∩ Icc (-r) r ⊆ f '' J := by
    rintro t ⟨htc, htr⟩
    have hsub : (fun τ : ℝ => c + τ • T) '' (f '' J) ⊆ range γ := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hfU s (hJU hs)⟩
    have hcont : Continuous fun τ : ℝ => c + τ • T := by fun_prop
    obtain ⟨s₁, hs₁⟩ : c + t • T ∈ range γ :=
      hclosed.closure_subset_iff.2 hsub (image_closure_subset_closure_image hcont ⟨t, htc, rfl⟩)
    have hs₁U : s₁ ∈ U := by
      rw [hUdef]
      change γ s₁ ∈ O
      rw [hs₁]
      exact hseg t htr
    have hfs₁ : f s₁ = t := by
      rw [hfdef]
      simp [hs₁, inner_smul_left, hT]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU s₁ hs₁U
    have hN : f '' ball s₁ δ ∈ 𝓝 t := by
      rw [← hfs₁, ← (hf.hasStrictDerivAt (by simp)).map_nhds_eq (hne s₁ hs₁U)]
      exact Filter.image_mem_map (ball_mem_nhds s₁ hδ)
    obtain ⟨_, ⟨s', hs', rfl⟩, s, hs, hss'⟩ := mem_closure_iff_nhds.1 htc _ hN
    have hγeq : γ s' = γ s := by rw [hfU s' (hball hs'), hfU s (hJU hs), hss']
    obtain ⟨k, hk⟩ := hinj s' s hγeq
    -- the translate of the small interval lies in the interval round `t₀`
    have hpre : IsPreconnected ((fun x : ℝ => x - k * (2 * Real.pi)) '' ball s₁ δ) :=
      (convex_ball s₁ δ).isPreconnected.image _ (by fun_prop : Continuous _).continuousOn
    have hsubU : (fun x : ℝ => x - k * (2 * Real.pi)) '' ball s₁ δ ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hUdef]
      change γ (x - k * (2 * Real.pi)) ∈ O
      rw [(hper.int_mul k).sub_eq x]
      have := hball hx
      rwa [hUdef] at this
    have hsmem : s ∈ (fun x : ℝ => x - k * (2 * Real.pi)) '' ball s₁ δ :=
      ⟨s', hs', by linarith⟩
    have hsubJ : (fun x : ℝ => x - k * (2 * Real.pi)) '' ball s₁ δ ⊆ J := by
      have hs2 : s ∈ connectedComponentIn U t₀ := hJdef ▸ hs
      rw [hJdef, connectedComponentIn_eq hs2]
      exact hpre.subset_connectedComponentIn hsmem hsubU
    refine ⟨s₁ - k * (2 * Real.pi), hsubJ ⟨s₁, mem_ball_self hδ, rfl⟩, ?_⟩
    rw [(hfper.int_mul k).sub_eq, hfs₁]
  have himg : Icc (-r) r ⊆ f '' J :=
    isPreconnected_Icc.subset_of_closure_inter_subset hopen
      ⟨0, ⟨by linarith, hr.le⟩, t₀, ht₀J, hft₀⟩ hclos
  obtain ⟨a', ha'J, hfa'⟩ := himg (left_mem_Icc.2 (by linarith))
  obtain ⟨b', hb'J, hfb'⟩ := himg (right_mem_Icc.2 (by linarith))
  have hab' : a' < b' := by
    by_contra hle
    have := hmono.monotoneOn hb'J ha'J (not_lt.1 hle)
    linarith
  -- a slightly larger interval
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hJo a' ha'J
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hJo b' hb'J
  have haJ : a' - ε₁ / 2 ∈ J := by
    refine h₁ ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hbJ : b' + ε₂ / 2 ∈ J := by
    refine h₂ ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hIcc : Icc (a' - ε₁ / 2) (b' + ε₂ / 2) ⊆ J := hJord.out haJ hbJ
  have hlen : b' + ε₂ / 2 - (a' - ε₁ / 2) < 2 * Real.pi := by
    by_contra hge
    have hmem : a' - ε₁ / 2 + 2 * Real.pi ∈ J := hIcc ⟨by linarith, by linarith [not_lt.1 hge]⟩
    have := hmono haJ hmem (by linarith)
    rw [hfper] at this
    exact lt_irrefl _ this
  refine ⟨a' - ε₁ / 2, a', b', b' + ε₂ / 2, by linarith, hab', by linarith, hlen,
    fun s hs => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := hJU (hIcc hs)
    rwa [hUdef] at this
  · have := hpos s (hIcc hs)
    rwa [hfdef] at this
  · rw [← hfa', hfdef]
  · rw [← hfb', hfdef]

/-- **An affine parameter along a straight piece of a component.**  Inside the open set `O` the
link `L` lies on the line `c + ℝ T`, the segment `c + [-r, r] T` lies in `O`, and the component
`j` passes through `c` with velocity a positive multiple of the unit vector `T`.  Then after a
change of parameter of the component `j` alone, it runs along the segment with an affine
parameter: it is at `c + t T` at the parameter `a + d t`, for `|t| ≤ r`. -/
theorem exists_reparam_affine (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j : Fin n)
    {c T : EuclideanSpace ℝ (Fin 3)} (hT : ‖T‖ = 1)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) {r : ℝ} (hr : 0 < r)
        (hseg : ∀ t ∈ Icc (-r) r, c + t • T ∈ O)
    (hcar : L.carrier ∩ O ⊆ {x | ∃ b : ℝ, x = c + b • T})
    (hthr : ∃ t₀ κ : ℝ, 0 < κ ∧ L j t₀ = c ∧ deriv (L j) t₀ = κ • T) :
    ∃ (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
      (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) (a d : ℝ), 0 < d ∧
      (∀ i, i ≠ j → φ i = id) ∧
      ∀ t ∈ Icc (-r) r, L.reparam φ hφ hpos hper j (a + d * t) = c + t • T := by
  obtain ⟨t₀, κ, hκ, h0, hv⟩ := hthr
  have hπ := Real.pi_pos
  have hline : ∀ s, L j s ∈ O → ∃ b : ℝ, L j s = c + b • T := fun s hs =>
    hcar ⟨mem_iUnion.2 ⟨j, s, rfl⟩, hs⟩
  obtain ⟨a, a', b', b, haa', hab', hbb', hlen, hI, hfa', hfb'⟩ :=
    exists_Icc_forall_deriv_inner_pos (L.contDiff j) (L.periodic j) (L.deriv_ne_zero j)
      (fun s t h => (L.injective h).2) hT hO hr hseg hline hκ h0 hv
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun s => inner ℝ (L j s - c) T := ⟨_, rfl⟩
  have hf : ContDiff ℝ ∞ f := by
    rw [hfdef]
    exact ((L.contDiff j).sub contDiff_const).inner ℝ contDiff_const
  have hfper : Function.Periodic f (2 * Real.pi) := fun s => by
    rw [hfdef]
    simp only [L.periodic j s]
  rw [← hfdef] at hI
  have hfa : f a' = -r := by rw [hfdef]; exact hfa'
  have hfb : f b' = r := by rw [hfdef]; exact hfb'
  -- the scale of the new parameter
  obtain ⟨d, hd, hdlt⟩ : ∃ d : ℝ, 0 < d ∧ d * f b - d * f a < 2 * Real.pi := by
    have h1 : 0 < 1 + |f b - f a| := by positivity
    refine ⟨Real.pi / (1 + |f b - f a|), by positivity, ?_⟩
    calc Real.pi / (1 + |f b - f a|) * f b - Real.pi / (1 + |f b - f a|) * f a
        = Real.pi / (1 + |f b - f a|) * (f b - f a) := by ring
      _ ≤ Real.pi / (1 + |f b - f a|) * |f b - f a| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ < Real.pi / (1 + |f b - f a|) * (1 + |f b - f a|) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = Real.pi := div_mul_cancel₀ _ h1.ne'
      _ < 2 * Real.pi := by linarith
  have hθ : ContDiff ℝ ∞ fun s => d * f s := contDiff_const.mul hf
  have hθper : Function.Periodic (fun s => d * f s) (2 * Real.pi) := fun s => by
    simp only [hfper s]
  have hθd : ∀ t ∈ Icc a b, 0 < deriv (fun s => d * f s) t := by
    intro t ht
    rw [deriv_const_mul_field]
    exact mul_pos hd (hI t ht).2
  obtain ⟨φ₀, hφ₀, hφ₀pos, hφ₀per, hφ₀inv⟩ :=
    StandardCap.exists_reparam hθ hθper hlen haa' hab' hbb' hθd hdlt
  -- the changes of parameter of all components
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin n → ℝ → ℝ, φ = fun i => if i = j then φ₀ else id := ⟨_, rfl⟩
  have hφj : φ j = φ₀ := by rw [hφdef]; exact if_pos rfl
  have hφne : ∀ i, i ≠ j → φ i = id := fun i hi => by rw [hφdef]; exact if_neg hi
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := by
    intro i
    by_cases hi : i = j
    · rw [hi, hφj]
      exact hφ₀
    · rw [hφne i hi]
      exact contDiff_id
  have hpos : ∀ i t, 0 < deriv (φ i) t := by
    intro i t
    by_cases hi : i = j
    · rw [hi, hφj]
      exact hφ₀pos t
    · rw [hφne i hi]
      simp
  have hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := by
    intro i t
    by_cases hi : i = j
    · rw [hi, hφj]
      exact hφ₀per t
    · rw [hφne i hi]
      rfl
  refine ⟨φ, hφ, hpos, hper, 0, d, hd, hφne, fun t ht => ?_⟩
  rw [Link.reparam_apply, hφj, zero_add]
  obtain ⟨hmem, heq⟩ := hφ₀inv (d * t)
    ⟨by rw [hfa]; exact mul_le_mul_of_nonneg_left ht.1 hd.le,
      by rw [hfb]; exact mul_le_mul_of_nonneg_left ht.2 hd.le⟩
  have hft : f (φ₀ (d * t)) = t := mul_left_cancel₀ hd.ne' heq
  obtain ⟨β, hβ⟩ := hline (φ₀ (d * t))
    (hI (φ₀ (d * t)) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩).1
  have hβt : β = t := by
    rw [← hft, hfdef]
    simp [hβ, inner_smul_left, hT]
  rw [hβ, hβt]

end Knot
