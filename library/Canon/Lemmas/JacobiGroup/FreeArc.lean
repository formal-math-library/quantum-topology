/-
Short arcs of a 1-manifold that start at a given point.
-/
import Canon.Topology.Knot.StringLink.LowerCentral

/-!
# Short oriented arcs

From a point of a union of circles and intervals that is not a boundary point there is an oriented
arc that stays off a given closed set.

## Main results

* `LinkPattern.Link.exists_isOrientedArc`: the arc.
* `LinkPattern.Link.IsOrientedArc.injective`: it does not meet itself.
-/

open Function Set unitInterval

namespace LinkPattern.Link

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M}

/-- An oriented arc does not meet itself. -/
theorem IsOrientedArc.injective {f : I → P.Source} (hf : IsOrientedArc f) : Injective f := by
  obtain ⟨θ, -, hθ, ⟨hlt, c, hc⟩ | ⟨a, ha⟩⟩ := hf
  · refine .of_lt_imp_ne fun s t hst h => ?_
    rw [hc, hc] at h
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 := hθ hst
    have h2 := hθ.monotone (nonneg' (t := s))
    have h3 := hθ.monotone (le_one' (t := t))
    have hπ := Real.pi_pos
    rcases lt_or_ge m 0 with hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
  · intro s t h
    obtain ⟨h0, h0'⟩ := ha s
    obtain ⟨h1, h1'⟩ := ha t
    rw [h0', h1'] at h
    simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.mk.injEq] at h
    exact hθ.injective h

/-- A piece of an oriented arc is an oriented arc. -/
theorem IsOrientedArc.comp {f : I → P.Source} (hf : IsOrientedArc f) {g : I → I}
    (hg : Continuous g) (hg' : StrictMono g) : IsOrientedArc (f ∘ g) := by
  obtain ⟨θ, hθc, hθ, h⟩ := hf
  refine ⟨θ ∘ g, hθc.comp hg, hθ.comp hg', ?_⟩
  rcases h with ⟨hlt, c, hc⟩ | ⟨a, ha⟩
  · refine .inl ⟨?_, c, fun t => hc _⟩
    have h1 := hθ.monotone (le_one' (t := g 1))
    have h2 := hθ.monotone (nonneg' (t := g 0))
    simp only [Function.comp_apply]
    linarith
  · exact .inr ⟨a, fun t => ha _⟩

/-- From a point that is not on the boundary starts an oriented arc that misses a given closed set
without this point. -/
theorem exists_isOrientedArc {x : P.Source} (hx : x ∉ P.sourceBoundary) {s : Set P.Source}
    (hs : IsClosed s) (hxs : x ∉ s) :
    ∃ f : I → P.Source, Continuous f ∧ IsOrientedArc f ∧ f 0 = x ∧ ∀ t, f t ∉ s := by
  obtain ⟨g, hg, hga, hg0⟩ : ∃ g : I → P.Source, Continuous g ∧ IsOrientedArc g ∧ g 0 = x := by
    rcases x with ⟨c, z⟩ | ⟨a, u⟩
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨fun t => .inl ⟨c, Circle.exp (θ + t)⟩, continuous_inl.comp (continuous_sigmaMk.comp
        (Circle.exp.continuous.comp (by fun_prop))), ⟨fun t => θ + t, by fun_prop,
        fun s t h => by simpa using h, .inl ⟨?_, c, fun _ => rfl⟩⟩, by simp⟩
      simp only [Icc.coe_one, Icc.coe_zero]
      linarith [Real.two_le_pi]
    · have hu : (u : ℝ) < 1 := u.2.2.lt_of_ne fun h => hx ⟨(a, true), by
        simp only [boundaryPoint, if_true]
        congr
        exact Subtype.ext h.symm⟩
      have hmem (t : I) : (u : ℝ) + (1 - u) * t ∈ I :=
        ⟨add_nonneg u.2.1 (mul_nonneg (by linarith) t.2.1), by nlinarith [t.2.2]⟩
      refine ⟨fun t => .inr ⟨a, ⟨u + (1 - u) * t, hmem t⟩⟩, continuous_inr.comp
        (continuous_sigmaMk.comp (Continuous.subtype_mk (by fun_prop) hmem)),
        ⟨fun t => u + (1 - u) * t, by fun_prop, fun s t h => ?_,
          .inr ⟨a, fun t => ⟨hmem t, rfl⟩⟩⟩, by simp⟩
      have : (s : ℝ) < t := h
      nlinarith
  have h0 : {t : I | g t ∉ s} ∈ nhds (0 : I) :=
    hg.continuousAt.preimage_mem_nhds (hs.isOpen_compl.mem_nhds (by rwa [mem_compl_iff, hg0]))
  obtain ⟨u, hu, hus⟩ := exists_Ico_subset_of_mem_nhds h0 ⟨1, zero_lt_one⟩
  obtain ⟨δ, hδ, hδu⟩ := exists_between hu
  refine ⟨fun t => g (δ * t), by fun_prop, hga.comp (g := fun t => δ * t) (by fun_prop)
    fun s t hst => Subtype.coe_lt_coe.1 (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 hst)
      (Subtype.coe_lt_coe.2 hδ)), by simp [hg0], fun t => ?_⟩
  exact hus ⟨nonneg', unitInterval.mul_le_left.trans_lt hδu⟩

end LinkPattern.Link
