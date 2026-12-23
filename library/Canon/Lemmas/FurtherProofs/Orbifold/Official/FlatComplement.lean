/-
Functions which are constant near each point off a flat set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatCurve

/-!
# The complement of a flat set

A flat subset of codimension two does not separate small neighbourhoods of its points.  So functions
which are constant near each point off this subset extend uniquely to such functions everywhere.

## Main results

* `FurtherProofs.Orbifold.Official.IsFlatAt.exists_isConnected`: the connected complements.
* `FurtherProofs.Orbifold.Official.exists_eventually_eq_of_isFlatAt`: extensions.
* `FurtherProofs.Orbifold.Official.eq_of_isFlatAt`: they are unique.
-/

open scoped Topology
open Set Filter Metric

namespace FurtherProofs.Orbifold.Official

/-- A disc without its centre is connected. -/
private theorem isConnected_ball_sdiff_zero {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : ℂ) r \ {0}) := by
  have h1 : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) =
      ball (0 : ℂ) r \ {0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := hp.1.1
      simp [Complex.norm_exp, abs_of_pos h1, hp.1.2, h1.ne', Complex.exp_ne_zero]
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 h2, mem_ball_zero_iff.1 h1⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← h1]
  exact ((isConnected_Ioo hr).prod isConnected_univ).image _ (by fun_prop)

variable {M G : Type*} [TopologicalSpace M] {w V : Set M}

/-- **A flat set does not separate** small neighbourhoods of its points. -/
theorem IsFlatAt.exists_isConnected {m : M} (h : IsFlatAt w m) (hm : m ∈ w) (hV : V ∈ 𝓝 m) :
    ∃ N, IsOpen N ∧ m ∈ N ∧ N ⊆ V ∧ IsConnected (N \ w) := by
  obtain ⟨k, φ, hφ, h⟩ := h
  have h0 : (φ m).1 = 0 := (h m hφ).1 hm
  have h1 := inter_mem (φ.open_target.mem_nhds (φ.map_source hφ))
    (φ.symm.continuousAt (φ.map_source hφ) (by rwa [φ.left_inv hφ]))
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : ball (φ m) r = ball 0 r ×ˢ ball (φ m).2 r := by
    rw [← ball_prod_same, h0]
  refine ⟨φ.symm '' ball (φ m) r, φ.symm.isOpen_image_of_subset_source isOpen_ball fun x hx =>
    (h2 hx).1, ⟨φ m, mem_ball_self hr, φ.left_inv hφ⟩, image_subset_iff.2 fun x hx => (h2 hx).2, ?_⟩
  have h4 : φ.symm '' ball (φ m) r \ w =
      φ.symm '' ((ball 0 r \ {0}) ×ˢ ball (φ m).2 r) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ?_, rfl⟩
      rw [h _ (φ.map_target (h2 hx).1), φ.right_inv (h2 hx).1] at hy
      rw [h3] at hx
      exact ⟨⟨hx.1, hy⟩, hx.2⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ ball (φ m) r := h3 ▸ ⟨hx.1.1, hx.2⟩
      refine ⟨⟨x, hx', rfl⟩, ?_⟩
      rw [h _ (φ.map_target (h2 hx').1), φ.right_inv (h2 hx').1]
      exact hx.1.2
  rw [h4]
  exact ((isConnected_ball_sdiff_zero hr).prod
    ((convex_ball _ r).isConnected ⟨_, mem_ball_self hr⟩)).image _
      (φ.symm.continuousOn.mono fun x hx => (h2 (h3 ▸ ⟨hx.1.1, hx.2⟩)).1)

/-- Locally constant functions are constant on connected sets. -/
theorem exists_eq_of_isPreconnected [Nonempty G] {f : M → G} (hV : IsPreconnected V)
    (hf : ∀ m ∈ V, ∀ᶠ y in 𝓝 m, f y = f m) : ∃ c, ∀ m ∈ V, f m = c := by
  obtain rfl | ⟨x, hx⟩ := V.eq_empty_or_nonempty
  · exact ⟨Classical.arbitrary G, fun _ => False.elim⟩
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact ⟨f x, fun y hy => hV.constant (fun z hz => ((tendsto_pure.2 (hf z hz)).mono_right
    (pure_le_nhds _)).mono_left nhdsWithin_le_nhds) hy hx⟩

/-- Locally constant functions which agree off a flat set agree. -/
theorem eq_of_isFlatAt {f g : M → G} {m : M} (hf : ∀ᶠ y in 𝓝 m, f y = f m)
    (hg : ∀ᶠ y in 𝓝 m, g y = g m) (hw : m ∈ w → IsFlatAt w m)
    (h : ∀ᶠ y in 𝓝 m, y ∉ w → f y = g y) : f m = g m := by
  by_cases hm : m ∈ w
  · obtain ⟨N, hN, hmN, hNV, hc⟩ := (hw hm).exists_isConnected hm (inter_mem (inter_mem hf hg) h)
    obtain ⟨y, hy, hyw⟩ := hc.nonempty
    have h1 := hNV hy
    exact h1.1.1.symm.trans ((h1.2 hyw).trans h1.1.2)
  · exact h.self_of_nhds hm

/-- **Locally constant functions** off a flat set extend. -/
theorem exists_eventually_eq_of_isFlatAt (hV : IsOpen V) (hwc : IsClosed w)
    (hw : ∀ m ∈ V ∩ w, IsFlatAt w m) {f : M → G} (hf : ∀ m ∈ V \ w, ∀ᶠ y in 𝓝 m, f y = f m) :
    ∃ g : M → G, EqOn g f (V \ w) ∧ ∀ m ∈ V, ∀ᶠ y in 𝓝 m, g y = g m := by
  classical
  -- the function is constant near the points of the flat set
  have h1 (m : M) (hm : m ∈ V ∩ w) : ∃ N x, IsOpen N ∧ m ∈ N ∧ N ⊆ V ∧
      ∀ y ∈ N \ w, f y = f x := by
    obtain ⟨N, hN, hmN, hNV, hc⟩ := (hw m hm).exists_isConnected hm.2 (hV.mem_nhds hm.1)
    obtain ⟨x, hx⟩ := hc.nonempty
    have : Nonempty G := ⟨f x⟩
    obtain ⟨c, h1⟩ := exists_eq_of_isPreconnected hc.isPreconnected
      fun z hz => hf z ⟨hNV hz.1, hz.2⟩
    exact ⟨N, x, hN, hmN, hNV, fun y hy => (h1 y hy).trans (h1 x hx).symm⟩
  choose! N c hN hmN hNV hc using h1
  let g (m : M) : G := if m ∈ w then f (c m) else f m
  have hg {m y : M} (hm : m ∈ V ∩ w) (hy : y ∈ N m) : g y = f (c m) := by
    by_cases hyw : y ∈ w
    · have hyV : y ∈ V ∩ w := ⟨hNV m hm hy, hyw⟩
      obtain ⟨O, -, -, hO, h3⟩ := (hw y hyV).exists_isConnected hyw
        (((hN m hm).inter (hN y hyV)).mem_nhds ⟨hy, hmN y hyV⟩)
      obtain ⟨z, hz, hzw⟩ := h3.nonempty
      exact (if_pos hyw).trans ((hc y hyV z ⟨(hO hz).2, hzw⟩).symm.trans
        (hc m hm z ⟨(hO hz).1, hzw⟩))
    · exact (if_neg hyw).trans (hc m hm y ⟨hy, hyw⟩)
  refine ⟨g, fun m hm => if_neg hm.2, fun m hm => ?_⟩
  by_cases hmw : m ∈ w
  · filter_upwards [(hN m ⟨hm, hmw⟩).mem_nhds (hmN m ⟨hm, hmw⟩)] with y hy
    rw [hg ⟨hm, hmw⟩ hy, hg ⟨hm, hmw⟩ (hmN m ⟨hm, hmw⟩)]
  · filter_upwards [hf m ⟨hm, hmw⟩, hwc.isOpen_compl.mem_nhds hmw] with y hy hyw
    exact (if_neg hyw).trans (hy.trans (if_neg hmw).symm)

end FurtherProofs.Orbifold.Official
