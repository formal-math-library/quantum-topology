import Canon.Lemmas.Hyperbolic.GeodesicLine
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Short paths of hyperbolic 3-space that avoid a point

The length of a path `c` of a metric space is its variation `eVariationOn c Set.univ`. In
hyperbolic 3-space two points are joined by a path along a geodesic line whose length is their
distance, and a path that has to avoid a third point can be chosen with a length as close to the
distance as one wishes: if the geodesic path meets the point, it is replaced by two geodesic paths
through a nearby point off the geodesic line.

Hence the length distance of hyperbolic 3-space minus a point is the hyperbolic distance, and the
metric completion of the punctured space is hyperbolic 3-space itself.

## Main results

* `Path.eVariationOn_trans_le`: the length of a concatenation of two paths is at most the sum of
  their lengths.
* `Hyperbolic.exists_path_eVariationOn_le`: two points of hyperbolic 3-space are joined by a path
  along a geodesic line, of length at most their distance.
* `Hyperbolic.exists_path_forall_ne_eVariationOn_lt`: the detour lemma.
* `Hyperbolic.iInf_eVariationOn_compl_singleton`: the infimum of the lengths of the paths of
  hyperbolic 3-space minus a point between two points is their hyperbolic distance.
-/

open Set unitInterval Topology
open scoped ENNReal NNReal

section Paths

variable {M : Type*} [PseudoEMetricSpace M]

/-- The length of a concatenation of two paths is at most the sum of their lengths. -/
theorem Path.eVariationOn_trans_le {a b c : M} (γ : Path a b) (γ' : Path b c) :
    eVariationOn (γ.trans γ') univ ≤ eVariationOn γ univ + eVariationOn γ' univ := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hsplit : eVariationOn (γ.trans γ') univ = eVariationOn (γ.trans γ') (Iic ⟨1 / 2, hhalf⟩) +
      eVariationOn (γ.trans γ') (Ici ⟨1 / 2, hhalf⟩) := by
    rw [← eVariationOn.union (γ.trans γ') isGreatest_Iic isLeast_Ici, Iic_union_Ici]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have hmono : Monotone fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t) := fun s t hst =>
      monotone_projIcc _ (by
        have h : (s : ℝ) ≤ t := hst
        change 2 * (s : ℝ) ≤ 2 * t
        linarith)
    have heq : EqOn (γ.trans γ') (γ ∘ fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t))
        (Iic ⟨1 / 2, hhalf⟩) := fun t ht => by
      rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _ ht]
      rfl
    rw [eVariationOn.congr heq]
    exact eVariationOn.comp_le_of_monotoneOn γ _ (hmono.monotoneOn _) (mapsTo_univ _ _)
  · have hmono : Monotone fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) := fun s t hst =>
      monotone_projIcc _ (by
        have h : (s : ℝ) ≤ t := hst
        change 2 * (s : ℝ) - 1 ≤ 2 * t - 1
        linarith)
    have heq : EqOn (γ.trans γ') (γ' ∘ fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1))
        (Ici ⟨1 / 2, hhalf⟩) := fun t ht => by
      rw [← Path.extend_extends', Path.extend_trans_of_half_le _ _ ht]
      rfl
    rw [eVariationOn.congr heq]
    exact eVariationOn.comp_le_of_monotoneOn γ' _ (hmono.monotoneOn _) (mapsTo_univ _ _)

/-- The length of a path is at least the sum of the distances from an intermediate point to its
end points. -/
theorem Path.edist_add_edist_le_eVariationOn {a b : M} (γ : Path a b) (t : I) :
    edist a (γ t) + edist (γ t) b ≤ eVariationOn γ univ := by
  have hsplit : eVariationOn γ univ = eVariationOn γ (Iic t) + eVariationOn γ (Ici t) := by
    rw [← eVariationOn.union γ isGreatest_Iic isLeast_Ici, Iic_union_Ici]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have h := eVariationOn.edist_le γ (s := Iic t) (x := 0) (y := t)
      (mem_Iic.2 unitInterval.nonneg') (mem_Iic.2 le_rfl)
    rwa [γ.source] at h
  · have h := eVariationOn.edist_le γ (s := Ici t) (x := t) (y := 1)
      (mem_Ici.2 le_rfl) (mem_Ici.2 unitInterval.le_one')
    rwa [γ.target] at h

/-- The path that runs through the segment from `s₀` to `s₁` of a line `γ : ℝ → M`. -/
def Path.segmentOfLine {γ : ℝ → M} (hγ : Continuous γ) (s₀ s₁ : ℝ) : Path (γ s₀) (γ s₁) where
  toFun t := γ (s₀ + t * (s₁ - s₀))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The length of a segment of an isometrically embedded line is at most the distance of its end
points. -/
theorem Path.eVariationOn_segmentOfLine_le {γ : ℝ → M} (hγ : Isometry γ) (s₀ s₁ : ℝ) :
    eVariationOn (Path.segmentOfLine hγ.continuous s₀ s₁) univ ≤ edist (γ s₀) (γ s₁) := by
  have hnorm : ENNReal.ofReal |s₁ - s₀| = (‖s₁ - s₀‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ← enorm_eq_nnnorm, ← ofReal_norm]
  have hlip : LipschitzOnWith ‖s₁ - s₀‖₊ (fun x : ℝ => γ (s₀ + x * (s₁ - s₀))) univ := by
    intro x _ y _
    rw [hγ.edist_eq, edist_add_left, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ← sub_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hnorm]
  have hcoe : eVariationOn (fun t : I => (t : ℝ)) univ = 1 := by
    have h := (Subtype.mono_coe (· ∈ Icc (0 : ℝ) 1)).monotoneOn univ |>.eVariationOn_eq
      (mem_univ (0 : I)) (mem_univ (1 : I))
    have hI : (univ : Set I) ∩ Icc 0 1 = univ := by
      ext t
      exact ⟨fun _ => mem_univ t, fun _ => ⟨mem_univ t, unitInterval.nonneg', unitInterval.le_one'⟩⟩
    rw [hI] at h
    rw [h]
    simp
  have h := hlip.comp_eVariationOn_le (g := fun t : I => (t : ℝ)) (s := univ) (mapsTo_univ _ _)
  rw [hcoe, mul_one] at h
  refine h.trans (le_of_eq ?_)
  rw [hγ.edist_eq, edist_comm, edist_dist, Real.dist_eq, hnorm]

end Paths

namespace Hyperbolic

open UpperHalfSpace Geodesic Matrix

/-- Two points of hyperbolic 3-space are joined by a path that runs in a geodesic line, the range
of an isometric map of the real line, and whose length is at most the distance of the points. -/
theorem exists_path_eVariationOn_le (p q : UpperHalfSpace) :
    ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧ ∃ c : Path p q,
      (∀ t, c t ∈ range γ) ∧ eVariationOn c univ ≤ edist p q := by
  obtain ⟨g, ⟨p₀, hp₀, hp⟩, ⟨q₀, hq₀, hq⟩⟩ := exists_image_axis_mem_mem p q
  have hγ : Isometry fun s : ℝ => g • axisPoint s := Isometry.of_dist_eq fun s s' => by
    rw [dist_smul, dist_axisPoint, Real.dist_eq]
  have hp' : p = g • axisPoint (Real.log p₀.t) := by
    rw [← hp]
    exact congrArg (g • ·) (UpperHalfSpace.ext hp₀ (Real.exp_log p₀.t_pos).symm)
  have hq' : q = g • axisPoint (Real.log q₀.t) := by
    rw [← hq]
    exact congrArg (g • ·) (UpperHalfSpace.ext hq₀ (Real.exp_log q₀.t_pos).symm)
  refine ⟨_, hγ, (Path.segmentOfLine hγ.continuous (Real.log p₀.t) (Real.log q₀.t)).cast hp' hq',
    fun t => ⟨_, rfl⟩, ?_⟩
  rw [Path.cast_coe]
  refine (Path.eVariationOn_segmentOfLine_le hγ _ _).trans (le_of_eq ?_)
  rw [hp', hq']

/-- Two geodesic lines of hyperbolic 3-space with two distinct common points are equal. -/
theorem range_eq_range_of_isometry {γ γ' : ℝ → UpperHalfSpace} (hγ : Isometry γ)
    (hγ' : Isometry γ') {a b : UpperHalfSpace} (hab : a ≠ b) (ha : a ∈ range γ)
    (hb : b ∈ range γ) (ha' : a ∈ range γ') (hb' : b ∈ range γ') : range γ = range γ' := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  obtain ⟨h, hh⟩ := exists_range_eq_image_axis_of_isometry hγ'
  rw [hg] at ha hb ⊢
  rw [hh] at ha' hb' ⊢
  exact image_axis_eq_of_two_points g h hab ha hb ha' hb'

/-- Near each point of a geodesic line of hyperbolic 3-space there are points off the line. -/
theorem exists_notMem_range_dist_lt {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ)
    {p : UpperHalfSpace} (hp : p ∈ range γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, m ∉ range γ ∧ dist m p < δ := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  rw [hg] at hp ⊢
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  have hcont : Continuous fun η : ℝ => mk (η : ℂ) p₀.t p₀.t_pos := by
    have h : Continuous fun η : ℝ => (⟨((η : ℂ), p₀.t), p₀.t_pos⟩ : {q : ℂ × ℝ // 0 < q.2}) :=
      Continuous.subtype_mk (Complex.continuous_ofReal.prodMk continuous_const) _
    exact homeomorphSubtype.symm.continuous.comp h
  have h0 : mk ((0 : ℝ) : ℂ) p₀.t p₀.t_pos = p₀ := UpperHalfSpace.ext hp₀.symm rfl
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, dist (mk (η : ℂ) p₀.t p₀.t_pos) p₀ < δ := by
    have h1 : ∀ᶠ η : ℝ in 𝓝 0, dist (mk (η : ℂ) p₀.t p₀.t_pos) p₀ < δ := by
      have h2 := (hcont.tendsto 0).eventually (Metric.ball_mem_nhds _ hδ)
      rw [h0] at h2
      exact h2
    exact h1.filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨g • mk (η : ℂ) p₀.t p₀.t_pos, ?_, ?_⟩
  · rintro ⟨x, hx, hxe⟩
    have hxe' : x = mk (η : ℂ) p₀.t p₀.t_pos := smul_left_cancel g hxe
    have hz : ((η : ℝ) : ℂ) = 0 := by
      have := congrArg UpperHalfSpace.z hxe'
      rw [mk_z] at this
      rw [← this]
      exact hx
    exact (ne_of_gt hpos) (Complex.ofReal_eq_zero.1 hz)
  · change dist (g • mk (η : ℂ) p₀.t p₀.t_pos) (g • p₀) < δ
    rwa [dist_smul]

/-- **Detour lemma.** Two points of hyperbolic 3-space other than `p₀` are joined by a path that
avoids `p₀` and whose length exceeds their distance by less than a given `ε > 0`. -/
theorem exists_path_forall_ne_eVariationOn_lt (p₀ : UpperHalfSpace) {a b : UpperHalfSpace}
    (ha : a ≠ p₀) (hb : b ≠ p₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Path a b, (∀ t, c t ≠ p₀) ∧ eVariationOn c univ < edist a b + ENNReal.ofReal ε := by
  obtain ⟨γ₁, hγ₁, c₁, hc₁, hv₁⟩ := exists_path_eVariationOn_le a b
  by_cases h : ∃ t, c₁ t = p₀
  · obtain ⟨t₀, ht₀⟩ := h
    have hp₁ : p₀ ∈ range γ₁ := ht₀ ▸ hc₁ t₀
    have ha₁ : a ∈ range γ₁ := c₁.source ▸ hc₁ 0
    have hb₁ : b ∈ range γ₁ := c₁.target ▸ hc₁ 1
    obtain ⟨m, hm, hmd⟩ := exists_notMem_range_dist_lt hγ₁ hp₁ (half_pos hε)
    obtain ⟨γ₂, hγ₂, c₂, hc₂, hv₂⟩ := exists_path_eVariationOn_le a m
    obtain ⟨γ₃, hγ₃, c₃, hc₃, hv₃⟩ := exists_path_eVariationOn_le m b
    have hm₂ : m ∈ range γ₂ := c₂.target ▸ hc₂ 1
    have hm₃ : m ∈ range γ₃ := c₃.source ▸ hc₃ 0
    have ha₂ : a ∈ range γ₂ := c₂.source ▸ hc₂ 0
    have hb₃ : b ∈ range γ₃ := c₃.target ▸ hc₃ 1
    refine ⟨c₂.trans c₃, fun t ht => ?_, ?_⟩
    · have hmem : (c₂.trans c₃) t ∈ range c₂ ∪ range c₃ := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rw [ht] at hmem
      rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hp₂ : p₀ ∈ range γ₂ := hs ▸ hc₂ s
        exact hm ((range_eq_range_of_isometry hγ₁ hγ₂ ha ha₁ hp₁ ha₂ hp₂).symm ▸ hm₂)
      · have hp₃ : p₀ ∈ range γ₃ := hs ▸ hc₃ s
        exact hm ((range_eq_range_of_isometry hγ₁ hγ₃ hb hb₁ hp₁ hb₃ hp₃).symm ▸ hm₃)
    · have h1 : edist a p₀ + edist p₀ b ≤ edist a b := by
        have := (c₁.edist_add_edist_le_eVariationOn t₀).trans hv₁
        rwa [ht₀] at this
      have h2 : 2 * edist m p₀ < ENNReal.ofReal ε := by
        rw [edist_dist, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul zero_le_two]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
      calc eVariationOn (c₂.trans c₃) univ
          ≤ eVariationOn c₂ univ + eVariationOn c₃ univ := Path.eVariationOn_trans_le c₂ c₃
        _ ≤ edist a m + edist m b := add_le_add hv₂ hv₃
        _ ≤ (edist a p₀ + edist p₀ m) + (edist m p₀ + edist p₀ b) :=
          add_le_add (edist_triangle _ _ _) (edist_triangle _ _ _)
        _ = (edist a p₀ + edist p₀ b) + 2 * edist m p₀ := by
          rw [edist_comm p₀ m]
          ring
        _ ≤ edist a b + 2 * edist m p₀ := add_le_add h1 le_rfl
        _ < edist a b + ENNReal.ofReal ε := ENNReal.add_lt_add_left (edist_ne_top a b) h2
  · exact ⟨c₁, fun t ht => h ⟨t, ht⟩, hv₁.trans_lt
      (ENNReal.lt_add_right (edist_ne_top a b) (ENNReal.ofReal_pos.2 hε).ne')⟩

/-- The detour lemma for paths of the complement of a point: two points of hyperbolic 3-space
minus `p₀` are joined by a path of the punctured space whose length in hyperbolic 3-space exceeds
their distance by less than a given `ε > 0`. -/
theorem exists_path_compl_singleton_eVariationOn_lt (p₀ : UpperHalfSpace)
    (a b : ({p₀}ᶜ : Set UpperHalfSpace)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Path a b, eVariationOn (fun t => (c t : UpperHalfSpace)) univ <
      edist (a : UpperHalfSpace) b + ENNReal.ofReal ε := by
  obtain ⟨c, hc, hv⟩ := exists_path_forall_ne_eVariationOn_lt p₀ a.2 b.2 hε
  exact ⟨⟨⟨fun t => ⟨c t, hc t⟩, c.continuous.subtype_mk _⟩, Subtype.ext c.source,
    Subtype.ext c.target⟩, hv⟩

/-- The length distance of hyperbolic 3-space minus a point is the hyperbolic distance: the
infimum of the lengths, measured in hyperbolic 3-space, of the paths of the punctured space
between two points is their distance. -/
theorem iInf_eVariationOn_compl_singleton (p₀ : UpperHalfSpace)
    (a b : ({p₀}ᶜ : Set UpperHalfSpace)) :
    ⨅ c : Path a b, eVariationOn (fun t => (c t : UpperHalfSpace)) univ =
      edist (a : UpperHalfSpace) b := by
  refine le_antisymm ?_ (le_iInf fun c => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨c, hc⟩ := exists_path_compl_singleton_eVariationOn_lt p₀ a b (NNReal.coe_pos.2 hε)
    refine (iInf_le _ c).trans (hc.le.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_coe_nnreal]
  · have h := eVariationOn.edist_le (fun t => (c t : UpperHalfSpace)) (s := univ)
      (mem_univ (0 : I)) (mem_univ (1 : I))
    simpa using h

end Hyperbolic
