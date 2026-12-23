/-
Short paths of hyperbolic 3-space that avoid a vertical geodesic.
-/
import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Short paths of hyperbolic 3-space that avoid a vertical geodesic

Two points of hyperbolic 3-space off the vertical geodesic over `z₀` are joined by a path that
avoids this geodesic and whose length is as close to their distance as one wishes: the complex
coordinates of the points of a geodesic line lie on a real line, and a small horizontal translation
moves this line off the point `z₀`.

## Main result

* `Hyperbolic.exists_path_forall_z_ne_eVariationOn_lt`: the detour around a vertical geodesic.
-/

open Set Topology Matrix
open scoped ENNReal unitInterval

namespace Hyperbolic

open UpperHalfSpace Geodesic

/-- The complex coordinates of the points of a geodesic line lie on a real line of `ℂ`, or they are
equal. -/
theorem exists_forall_mem_range_z_eq {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) :
    ∃ a v : ℂ, ∀ p ∈ range γ, ∃ x : ℝ, p.z = a + x * v := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  rw [hg]
  by_cases hc : g 1 0 = 0
  · refine ⟨g 0 1 / g 1 1, 0, fun p hp => ⟨0, ?_⟩⟩
    rw [image_axis_of_lower_left_eq_zero g hc] at hp
    simpa using hp
  by_cases hd : g 1 1 = 0
  · refine ⟨g 0 0 / g 1 0, 0, fun p hp => ⟨0, ?_⟩⟩
    rw [image_axis_of_lower_right_eq_zero g hd] at hp
    simpa using hp
  · refine ⟨(g 0 1 / g 1 1 + g 0 0 / g 1 0) / 2, g 0 0 / g 1 0 - g 0 1 / g 1 1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, smul_z_axis_eq g hc hd hp⟩

/-- A small translation, in a suitable direction, moves a real line of `ℂ` off a given point. -/
theorem exists_forall_ne_of_line (a v z₀ : ℂ) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℂ, ‖u‖ < T ∧ ∀ x : ℝ, a + x * v + u ≠ z₀ := by
  by_cases h : ∃ y : ℝ, a + y * v = z₀
  · obtain ⟨y, rfl⟩ := h
    rcases eq_or_ne v 0 with rfl | hv
    · refine ⟨(T / 2 : ℝ), by rw [Complex.norm_real, Real.norm_of_nonneg] <;> linarith,
        fun x hx => ?_⟩
      have h1 : ((T / 2 : ℝ) : ℂ) = 0 := by linear_combination hx
      exact (half_pos hT).ne' (Complex.ofReal_eq_zero.1 h1)
    · refine ⟨(T / 2 : ℝ) * Complex.I * (v / ‖v‖), ?_, fun x hx => ?_⟩
      · rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          norm_norm, div_self (norm_ne_zero_iff.2 hv), Real.norm_of_nonneg] <;> linarith
      · have h1 : ((T / 2 / ‖v‖ : ℝ) : ℂ) * Complex.I = ((y - x : ℝ) : ℂ) := by
          apply mul_right_cancel₀ hv
          push_cast
          push_cast at hx
          linear_combination hx
        have h2 := congrArg Complex.im h1
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im] at h2
        exact (div_pos (half_pos hT) (norm_pos_iff.2 hv)).ne' h2
  · exact ⟨0, by simpa using hT, fun x hx => h ⟨x, by simpa using hx⟩⟩

/-- The detour around a vertical geodesic: two points of hyperbolic 3-space off the vertical
geodesic over `z₀` are joined by a path that avoids this geodesic and whose length exceeds their
distance by less than a given `ε > 0`. -/
theorem exists_path_forall_z_ne_eVariationOn_lt (z₀ : ℂ) {p q : UpperHalfSpace} (hp : p.z ≠ z₀)
    (hq : q.z ≠ z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Path p q, (∀ t, (c t).z ≠ z₀) ∧ eVariationOn c univ < edist p q + ENNReal.ofReal ε := by
  obtain ⟨γ, hγ, c, hc, hv⟩ := exists_path_eVariationOn_le p q
  obtain ⟨a, v, hav⟩ := exists_forall_mem_range_z_eq hγ
  have hopen : IsOpen {r : UpperHalfSpace | r.z ≠ z₀} :=
    isOpen_ne_fun (continuous_fst.comp continuous_coords) continuous_const
  -- a small translation moves a point by a short path that avoids the geodesic
  have hshort : ∀ r : UpperHalfSpace, r.z ≠ z₀ → ∃ T > 0, ∀ u : ℂ, ‖u‖ < T →
      ∃ d : Path r (translation u r), (∀ t, (d t).z ≠ z₀) ∧
        eVariationOn d univ ≤ ENNReal.ofReal (ε / 3) := by
    intro r hr
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen r hr
    have hcont : Continuous fun u : ℂ => translation u r :=
      isOpenEmbedding_coords.isInducing.continuous_iff.2
        ((continuous_const.add continuous_id).prodMk continuous_const)
    have h0 : translation 0 r = r := (translation_apply_eq_self_iff 0 r).2 rfl
    obtain ⟨T, hT, hTr⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) (min ρ (ε / 3))
      (lt_min hρ (by positivity))
    refine ⟨T, hT, fun u hu => ?_⟩
    have hur := hTr (by rwa [dist_zero_right])
    rw [h0] at hur
    obtain ⟨-, -, d, -, hdv⟩ := exists_path_eVariationOn_le r (translation u r)
    refine ⟨d, fun t => hball ?_, hdv.trans ?_⟩
    · have h1 := ((self_le_add_right _ _).trans (d.edist_add_edist_le_eVariationOn t)).trans hdv
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm r,
        dist_comm r] at h1
      exact h1.trans_lt (hur.trans_le (min_le_left _ _))
    · rw [edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hur.le.trans (min_le_right _ _))
  obtain ⟨T, hT, hTp⟩ := hshort p hp
  obtain ⟨T', hT', hTq⟩ := hshort q hq
  obtain ⟨u, hu, hline⟩ := exists_forall_ne_of_line a v z₀ (lt_min hT hT')
  obtain ⟨d, hd, hdv⟩ := hTp u (hu.trans_le (min_le_left _ _))
  obtain ⟨d', hd', hdv'⟩ := hTq u (hu.trans_le (min_le_right _ _))
  refine ⟨(d.trans (c.map (translation u).continuous)).trans d'.symm, fun t => ?_, ?_⟩
  · have hmem := mem_range_self (f := (d.trans (c.map (translation u).continuous)).trans d'.symm) t
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
    obtain (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ := hmem
    · exact hs ▸ hd s
    · obtain ⟨x, hx⟩ := hav _ (hc s)
      rw [← hs, Path.map_coe, Function.comp_apply, translation_apply_z, hx]
      exact hline x
    · exact hs ▸ hd' s
  · have h1 : eVariationOn (c.map (translation u).continuous) univ ≤ edist p q := by
      refine le_trans ?_ hv
      simpa using (translation u).isometry.lipschitz.lipschitzOnWith.comp_eVariationOn_le
        (g := c) (mapsTo_univ _ univ)
    have h2 : eVariationOn d'.symm univ = eVariationOn d' univ := by
      change eVariationOn (d' ∘ unitInterval.symm) univ = _
      rw [eVariationOn.comp_eq_of_antitoneOn d' unitInterval.symm fun s _ t _ hst =>
        Subtype.coe_le_coe.1 (sub_le_sub_left (Subtype.coe_le_coe.2 hst) 1),
        image_univ_of_surjective unitInterval.symm_bijective.surjective]
    have h3 : ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
    calc eVariationOn ((d.trans (c.map (translation u).continuous)).trans d'.symm) univ
        ≤ eVariationOn d univ + eVariationOn (c.map (translation u).continuous) univ +
          eVariationOn d'.symm univ := (Path.eVariationOn_trans_le _ _).trans
            (add_le_add (Path.eVariationOn_trans_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (ε / 3) + edist p q + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add hdv h1) (h2 ▸ hdv')
      _ = edist p q + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by ring
      _ < edist p q + ENNReal.ofReal ε := ENNReal.add_lt_add_left (edist_ne_top p q) h3

end Hyperbolic
