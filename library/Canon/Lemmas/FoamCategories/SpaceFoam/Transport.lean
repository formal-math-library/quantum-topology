/-
Reading a foam after a change of coordinates.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Reading

/-!
# Reading a foam after a change of coordinates

Two foams are read in the same way when one of them looks like the other in the coordinates
`a * re + b` from left to right and `θ im` upwards.

## Main definitions

* `FoamCat.SpaceFoam.IsTransport`: the foam `G` looks like `F` in other coordinates.

## Main results

* `FoamCat.SpaceFoam.IsTransport.reads`: then it is read in the same way.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

/-- A function into the plane is smooth when its parts are. -/
theorem contDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun q => (⟨f q, g q⟩ : ℂ) := by
  have h : (fun q => (⟨f q, g q⟩ : ℂ)) = fun q => Complex.ofRealCLM (f q) +
      Complex.ofRealCLM (g q) * Complex.I := by
    funext q
    apply Complex.ext <;> simp
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {a b p q : ℝ} {θ : ℝ → ℝ} {U : Set ℝ} {e : ι → ι'}

/-- A foam is read upwards. -/
theorem Reads.le {t₀ t₁ : ℝ} {x y : List ℕ} {D : List Layer} (h : F.Reads κ t₀ x D t₁ y) :
    t₀ ≤ t₁ := by
  induction h with
  | nil h => exact h
  | cons h₀ h₁ _ _ _ _ ih => exact h₀.le.trans (h₁.le.trans ih)

/-- Between the heights `p` and `q` the foam `G` looks like the foam `F` in the coordinates
`a * re + b` and `θ im`; this is so over the open set `U`, and outside of it there are no seams. The
dot `i` of `F` becomes the dot `e i` of `G`. -/
structure IsTransport (κ : ι → ℕ × ℕ × ℕ) (κ' : ι' → ℕ × ℕ × ℕ) (F : SpaceFoam ι) (G : SpaceFoam ι')
    (a b p q : ℝ) (θ : ℝ → ℝ) (U : Set ℝ) (e : ι → ι') : Prop where
  /-- The gaps of `F` are smooth. -/
  smooth : ∀ k, ContDiff ℝ ∞ (F.gap k)
  /-- The gaps of `G` are smooth. -/
  smooth' : ∀ k, ContDiff ℝ ∞ (G.gap k)
  /-- The new coordinate keeps left and right. -/
  pos : 0 < a
  /-- The new height is continuous. -/
  continuousOn : ContinuousOn θ (Icc p q)
  /-- The new height increases. -/
  strictMonoOn : StrictMonoOn θ (Icc p q)
  /-- The new height increases with a positive velocity. -/
  hasDerivAt : ∀ t ∈ Ioo p q, ∃ c, 0 < c ∧ HasDerivAt θ c t
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The gaps over `U`. -/
  gap : ∀ k z, z.im ∈ Icc p q → z.re ∈ U → G.gap k z = F.gap k ⟨a * z.re + b, θ z.im⟩
  /-- There are no seams outside of `U`. -/
  gap_ne : ∀ k z, z.im ∈ Icc p q → z.re ∉ U →
    G.gap k z ≠ 0 ∧ F.gap k ⟨a * z.re + b, θ z.im⟩ ≠ 0
  /-- The places of the dots. -/
  dot : ∀ i, (G.dot (e i)).im ∈ Icc p q ∧
    F.dot i = ⟨a * (G.dot (e i)).re + b, θ (G.dot (e i)).im⟩ ∧ κ' (e i) = κ i
  /-- There are no other dots. -/
  exists_dot : ∀ i', (G.dot i').im ∈ Icc p q → ∃ i, e i = i'

namespace IsTransport

variable (h : IsTransport κ κ' F G a b p q θ U e)

include h

theorem gap_eq_zero_iff {k : ℕ} {x t : ℝ} (ht : t ∈ Icc p q) :
    G.gap k ⟨x, t⟩ = 0 ↔ F.gap k ⟨a * x + b, θ t⟩ = 0 := by
  by_cases hx : x ∈ U
  · rw [h.gap k ⟨x, t⟩ ht hx]
  · exact iff_of_false (h.gap_ne k ⟨x, t⟩ ht hx).1 (h.gap_ne k ⟨x, t⟩ ht hx).2

theorem dx_eq {k : ℕ} {x t : ℝ} (ht : t ∈ Icc p q) (hx : x ∈ U) :
    dx (G.gap k) ⟨x, t⟩ = a * dx (F.gap k) ⟨a * x + b, θ t⟩ := by
  have h₁ := hasDerivAt_dx (((h.smooth' k).differentiable (by simp)) ⟨x, t⟩)
  have h₂ := hasDerivAt_dx (((h.smooth k).differentiable (by simp)) ⟨a * x + b, θ t⟩)
  have h₃ : HasDerivAt (fun x' : ℝ => a * x' + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h₄ := h₂.comp x h₃
  rw [mul_comm]
  refine h₁.unique (h₄.congr_of_eventuallyEq ?_)
  filter_upwards [h.isOpen.mem_nhds hx] with x' hx'
  exact h.gap k ⟨x', t⟩ ht hx'

theorem dx_dx_eq {k : ℕ} {x t : ℝ} (ht : t ∈ Icc p q) (hx : x ∈ U) :
    dx (dx (G.gap k)) ⟨x, t⟩ = a * a * dx (dx (F.gap k)) ⟨a * x + b, θ t⟩ := by
  have h₁ := hasDerivAt_dx (((contDiff_dx (h.smooth' k)).differentiable (by simp)) ⟨x, t⟩)
  have h₂ := hasDerivAt_dx
    (((contDiff_dx (h.smooth k)).differentiable (by simp)) ⟨a * x + b, θ t⟩)
  have h₃ : HasDerivAt (fun x' : ℝ => a * x' + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h₄ := (h₂.comp x h₃).const_mul a
  rw [mul_assoc, mul_comm a (dx _ _)]
  refine h₁.unique (h₄.congr_of_eventuallyEq ?_)
  filter_upwards [h.isOpen.mem_nhds hx] with x' hx'
  exact h.dx_eq ht hx'

theorem exists_dt_eq {t : ℝ} (ht : t ∈ Ioo p q) : ∃ c, 0 < c ∧ ∀ k, ∀ x ∈ U,
    dt (G.gap k) ⟨x, t⟩ = c * dt (F.gap k) ⟨a * x + b, θ t⟩ := by
  obtain ⟨c, hc, h₃⟩ := h.hasDerivAt t ht
  refine ⟨c, hc, fun k x hx => ?_⟩
  have h₁ := hasDerivAt_dt (((h.smooth' k).differentiable (by simp)) ⟨x, t⟩)
  have h₂ := hasDerivAt_dt (((h.smooth k).differentiable (by simp)) ⟨a * x + b, θ t⟩)
  have h₄ := h₂.comp t h₃
  rw [mul_comm]
  refine h₁.unique (h₄.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
  exact h.gap k ⟨x, t'⟩ (Ioo_subset_Icc_self ht') hx

/-- The slices are the same. -/
theorem isSlice {I : Set ℝ} {t : ℝ} {w : List ℕ} (ht : t ∈ Icc p q) (hs : F.IsSlice I (θ t) w) :
    G.IsSlice ((fun x => a * x + b) ⁻¹' I) t w := by
  have ha := h.pos
  rw [isSlice_iff] at hs ⊢
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, h₄⟩ := hs
  refine ⟨⟨L.map (Prod.map (fun y => (y - b) / a) id), by simp, ?_, fun x k => ?_⟩,
    fun x hx k hk => ?_, fun i hi => ?_⟩
  · rw [List.map_map, List.pairwise_map]
    rw [List.pairwise_map] at h₁
    exact h₁.imp fun h' => div_lt_div_of_pos_right (sub_lt_sub_right h' b) ha
  · rw [h.gap_eq_zero_iff ht]
    refine (h₂ (a * x + b) k).trans ⟨fun h' => List.mem_map.2 ⟨_, h', ?_⟩, fun h' => ?_⟩
    · simp [ha.ne']
    · obtain ⟨⟨y, l⟩, h', he⟩ := List.mem_map.1 h'
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rwa [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  · have hU : x ∈ U := by
      by_contra hU
      exact (h.gap_ne k ⟨x, t⟩ ht hU).1 hk
    rw [h.dx_eq ht hU]
    exact mul_ne_zero ha.ne' (h₃ _ hx k ((h.gap_eq_zero_iff ht).1 hk))
  · obtain ⟨j, rfl⟩ := h.exists_dot i (hi ▸ ht)
    have := h₄ j (by rw [(h.dot j).2.1, hi])
    rwa [(h.dot j).2.1] at this

/-- The nodes are the same. -/
theorem isNodeAt {x t : ℝ} {g : Node} (ht : t ∈ Ioo p q)
    (hg : F.IsNodeAt κ ⟨a * x + b, θ t⟩ g) : G.IsNodeAt κ' ⟨x, t⟩ g := by
  have ha := h.pos
  have ht' := Ioo_subset_Icc_self ht
  have hk := fun k => h.gap_eq_zero_iff (k := k) (x := x) ht'
  have hU : ∀ {k}, F.gap k ⟨a * x + b, θ t⟩ = 0 → x ∈ U := fun {k} h' => by
    by_contra hU
    exact (h.gap_ne k ⟨x, t⟩ ht' hU).2 h'
  have hd : ∀ i, G.dot (e i) = ⟨x, t⟩ ↔ F.dot i = ⟨a * x + b, θ t⟩ := fun i => by
    rw [(h.dot i).2.1]
    refine ⟨fun h' => by rw [h'], fun h' => ?_⟩
    rw [Complex.mk.injEq] at h'
    exact Complex.ext (mul_left_cancel₀ ha.ne' (add_right_cancel h'.1))
      (h.strictMonoOn.injOn (h.dot i).1 ht' h'.2)
  have hd' : (∀ i, F.dot i ≠ ⟨a * x + b, θ t⟩) → ∀ i, G.dot i ≠ ⟨x, t⟩ := fun h' i hi => by
    obtain ⟨j, rfl⟩ := h.exists_dot i (by rwa [hi])
    exact h' j ((hd j).1 hi)
  obtain ⟨c, hc, hdt⟩ := h.exists_dt_eq ht
  cases g with
  | cup k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hg
    refine ⟨(hk k).2 h₀, by rw [h.dx_eq ht' (hU h₀), h₁, mul_zero], ?_,
      fun l hl => mt (hk l).1 (h₃ l hl), hd' h₄⟩
    rw [h.dx_dx_eq ht' (hU h₀), hdt k x (hU h₀), mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (by positivity) h₂
  | cap k =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hg
    refine ⟨(hk k).2 h₀, by rw [h.dx_eq ht' (hU h₀), h₁, mul_zero], ?_,
      fun l hl => mt (hk l).1 (h₃ l hl), hd' h₄⟩
    rw [h.dx_dx_eq ht' (hU h₀), hdt k x (hU h₀), mul_mul_mul_comm]
    exact mul_pos (by positivity) h₂
  | cross k l =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
    refine ⟨(hk k).2 h₀, (hk l).2 h₁, ?_, ?_, ?_, fun m h h' => mt (hk m).1 (h₅ m h h'), hd' h₆⟩
    · rw [h.dx_eq ht' (hU h₀)]
      exact mul_ne_zero ha.ne' h₂
    · rw [h.dx_eq ht' (hU h₀)]
      exact mul_ne_zero ha.ne' h₃
    · rw [h.dx_eq ht' (hU h₀), h.dx_eq ht' (hU h₀), hdt k x (hU h₀), hdt l x (hU h₀),
        mul_div_mul_comm, mul_div_mul_comm]
      exact mul_lt_mul_of_pos_left h₄ (by positivity)
  | dot b c j =>
    obtain ⟨h₀, i, h₁, h₂, h₃⟩ := hg
    refine ⟨fun k => mt (hk k).1 (h₀ k), e i, (hd i).2 h₁, (h.dot i).2.2.trans h₂, fun i' hi' => ?_⟩
    obtain ⟨i', rfl⟩ := h.exists_dot i' (by rwa [hi'])
    rw [h₃ i' ((hd i').1 hi')]

/-- The layers are the same. -/
theorem isLayerAt {t : ℝ} {l : Layer} (ht : t ∈ Ioo p q) (hl : F.IsLayerAt κ (θ t) l) :
    G.IsLayerAt κ' t l := by
  have ha := h.pos
  obtain ⟨x, h₀, h₁, h₂⟩ := hl
  have hx : a * ((x - b) / a) + b = x := by
    rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  refine ⟨(x - b) / a, h.isNodeAt ht (by rwa [hx]), ?_, ?_⟩
  · convert h.isSlice (Ioo_subset_Icc_self ht) h₁ using 1
    ext y
    simp [lt_div_iff₀ ha, lt_sub_iff_add_lt, mul_comm]
  · convert h.isSlice (Ioo_subset_Icc_self ht) h₂ using 1
    ext y
    simp [div_lt_iff₀ ha, sub_lt_iff_lt_add, mul_comm]

/-- **The foams are read in the same way.** -/
theorem reads {u v : ℝ} {x y : List ℕ} {D : List Layer} (hu : u ∈ Icc p q) (hv : v ∈ Icc p q)
    (hr : F.Reads κ (θ u) x D (θ v) y) : G.Reads κ' u x D v y := by
  have hm := h.strictMonoOn
  have hs : ∀ {t w}, t ∈ Icc p q → F.IsSlice univ (θ t) w → G.IsSlice univ t w := fun ht h' => by
    simpa using h.isSlice ht h'
  generalize hu' : θ u = u', hv' : θ v = v' at hr
  induction hr generalizing u with
  | nil h₀ slice =>
    subst hu' hv'
    refine .nil ((hm.le_iff_le hu hv).1 h₀) fun t ht => ?_
    have ht' : t ∈ Icc p q := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    exact hs ht' (slice _ ⟨(hm.le_iff_le hu ht').2 ht.1, (hm.le_iff_le ht' hv).2 ht.2⟩)
  | @cons t₀ t t' t₁ l r y g D h₀ h₁ below node above rest ih =>
    subst hu' hv'
    have hle := rest.le
    have huv : u ≤ v := (hm.le_iff_le hu hv).1 (h₀.le.trans (h₁.le.trans hle))
    have hc : ContinuousOn θ (Icc u v) := h.continuousOn.mono (Icc_subset_Icc hu.1 hv.2)
    obtain ⟨s, hs₀, rfl⟩ := intermediate_value_Icc huv hc ⟨h₀.le, h₁.le.trans hle⟩
    obtain ⟨s', hs₁, rfl⟩ := intermediate_value_Icc huv hc ⟨h₀.le.trans h₁.le, hle⟩
    have hs₂ : s ∈ Icc p q := ⟨hu.1.trans hs₀.1, hs₀.2.trans hv.2⟩
    have hs₃ : s' ∈ Icc p q := ⟨hu.1.trans hs₁.1, hs₁.2.trans hv.2⟩
    have h₂ : u < s := (hm.lt_iff_lt hu hs₂).1 h₀
    have h₃ : s < s' := (hm.lt_iff_lt hs₂ hs₃).1 h₁
    refine .cons h₂ h₃ (fun r hr => ?_) (h.isLayerAt ⟨hu.1.trans_lt h₂, h₃.trans_le hs₃.2⟩ node)
      (fun r hr => ?_) (ih hs₃ rfl rfl)
    · have hr' : r ∈ Icc p q := ⟨hu.1.trans hr.1, hr.2.le.trans hs₂.2⟩
      exact hs hr' (below _ ⟨(hm.le_iff_le hu hr').2 hr.1, (hm.lt_iff_lt hr' hs₂).2 hr.2⟩)
    · have hr' : r ∈ Icc p q := ⟨hs₂.1.trans hr.1.le, hr.2.trans hs₃.2⟩
      exact hs hr' (above _ ⟨(hm.lt_iff_lt hs₂ hr').2 hr.1, (hm.le_iff_le hr' hs₃).2 hr.2⟩)

end IsTransport

end FoamCat.SpaceFoam
