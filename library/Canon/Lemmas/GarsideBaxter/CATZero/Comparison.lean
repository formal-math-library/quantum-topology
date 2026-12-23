import Canon.Geometry.Metric.CATZero
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.EMetricSpace.Basic

/-!
# The comparison inequality from the midpoint inequality

The midpoint inequality of Bruhat and Tits says that the squared distance from a point to the
middle of a geodesic is at most what it is in the plane. Along a geodesic it makes the squared
distance from a point minus the square of the parameter convex, and two uses of that give the
comparison inequality for two points on the sides of a triangle.

* `GarsideBaxter.CATZero.IsMidpointCN`: the midpoint inequality.
* `GarsideBaxter.CATZero.IsMidpointCN.sq_dist_geodesic_le`: the inequality at every point of a
  geodesic.
* `GarsideBaxter.CATZero.IsMidpointCN.isCATZero`: a geodesic space with it is CAT(0).
-/

open Set EMetric

namespace GarsideBaxter.CATZero

/-- A continuous function that is midpoint convex near each point of an interval lies below its
chord. -/
theorem le_chord_of_local_midpoint {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousOn f (Icc 0 L))
    (hmid : ∀ c ∈ Ioo (0 : ℝ) L, ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c → c + h ≤ L →
      f c ≤ (f (c - h) + f (c + h)) / 2)
    {s : ℝ} (hs : s ∈ Icc 0 L) : f s ≤ (1 - s / L) * f 0 + s / L * f L := by
  have hL : 0 ≤ L := hs.1.trans hs.2
  rcases hL.eq_or_lt with rfl | hL
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    simp
  set g : ℝ → ℝ := fun u => f u - ((1 - u / L) * f 0 + u / L * f L) with hg
  suffices h : g s ≤ 0 by simpa [hg] using h
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩
    (show ContinuousOn g (Icc 0 L) from hf.sub (Continuous.continuousOn (by fun_prop)))
  have hgm : 0 < g m := hpos.trans_le (hmax hs)
  have hclosed : IsClosed {u ∈ Icc (0 : ℝ) L | g u = g m} :=
    (show ContinuousOn g (Icc 0 L) from
      hf.sub (Continuous.continuousOn (by fun_prop))).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := g m))
  obtain ⟨c, ⟨hc, hcm⟩, hmin⟩ := ((isCompact_Icc.of_isClosed_subset hclosed
    (sep_subset _ _)).exists_isLeast ⟨m, hm, rfl⟩)
  have hc0 : 0 < c := hc.1.lt_of_ne fun h => by
    rw [← h] at hcm
    simp [hg] at hcm hgm
    linarith
  have hcL : c < L := hc.2.lt_of_ne fun h => by
    rw [h] at hcm
    simp [hg, div_self hL.ne'] at hcm hgm
    linarith
  obtain ⟨δ₀, hδ₀, hloc⟩ := hmid c ⟨hc0, hcL⟩
  set δ := min δ₀ (min c (L - c))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hc0 (sub_pos.2 hcL))
  have hδc : δ ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hδL : δ ≤ L - c := (min_le_right _ _).trans (min_le_right _ _)
  have hu : c - δ ∈ Icc 0 L := ⟨sub_nonneg.2 hδc, by linarith⟩
  have hv : c + δ ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have h1 : g (c - δ) < g m := (hmax hu).lt_of_ne fun h => by
    linarith [hmin (show c - δ ∈ {u ∈ Icc (0 : ℝ) L | g u = g m} from ⟨hu, h⟩)]
  have h2 : g (c + δ) ≤ g m := hmax hv
  have h3 := hloc δ ⟨hδ, min_le_left _ _⟩ hδc (by linarith)
  simp only [hg] at hcm h1 h2
  field_simp at hcm h1 h2 h3
  nlinarith

/-- A continuous midpoint convex function lies below its chord. -/
theorem le_chord_of_midpoint {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousOn f (Icc 0 L))
    (hmid : ∀ u ∈ Icc (0 : ℝ) L, ∀ v ∈ Icc (0 : ℝ) L, f ((u + v) / 2) ≤ (f u + f v) / 2)
    {s : ℝ} (hs : s ∈ Icc 0 L) : f s ≤ (1 - s / L) * f 0 + s / L * f L := by
  refine le_chord_of_local_midpoint hf (fun c hc => ⟨1, one_pos, fun h hh hhc hcL => ?_⟩) hs
  have := hmid (c - h) ⟨sub_nonneg.2 hhc, by linarith [hc.2, hh.1]⟩ (c + h)
    ⟨by linarith [hc.1, hh.1], hcL⟩
  rwa [show (c - h + (c + h)) / 2 = c by ring] at this

/-- A function that grows at least like the square near each point of an interval lies below its
chord by that of the square. -/
theorem le_chord_sub_of_local_midpoint {g : ℝ → ℝ} {L : ℝ} (hg : ContinuousOn g (Icc 0 L))
    (hmid : ∀ c ∈ Ioo (0 : ℝ) L, ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c → c + h ≤ L →
      g c + h ^ 2 ≤ (g (c - h) + g (c + h)) / 2)
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    g s ≤ (1 - s / L) * g 0 + s / L * g L - s / L * (1 - s / L) * L ^ 2 := by
  have key := le_chord_of_local_midpoint (f := fun u => g u - u ^ 2)
    (hg.sub (continuousOn_id.pow 2)) (fun c hc => ?_) hs
  · rcases (hs.1.trans hs.2).eq_or_lt with rfl | hL
    · simp [le_antisymm hs.2 hs.1]
    · field_simp at key ⊢
      linear_combination key
  obtain ⟨δ, hδ, h⟩ := hmid c hc
  exact ⟨δ, hδ, fun k hk hkc hck => by linear_combination h k hk hkc hck⟩

variable (X : Type*) [PseudoEMetricSpace X]

/-- The midpoint inequality of Bruhat and Tits, for the middle of every geodesic. -/
def IsMidpointCN : Prop :=
  ∀ (z x y : X) (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y →
    (edist z (γ (L / 2))).toReal ^ 2 ≤
      ((edist z x).toReal ^ 2 + (edist z y).toReal ^ 2) / 2 - L ^ 2 / 4

variable {X} {γ : ℝ → X} {L : ℝ} {x y : X}

/-- The distance of two points of a geodesic. -/
theorem toReal_edist_geodesic (h : IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L)
    (ht : t ∈ Icc 0 L) : (edist (γ s) (γ t)).toReal = |s - t| := by
  rw [h.2.2.2 s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- A piece of a geodesic is a geodesic. -/
theorem isGeodesic_shift (h : IsGeodesic γ L x y) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ L) : IsGeodesic (fun r => γ (u + r)) (v - u) (γ u) (γ v) := by
  refine ⟨sub_nonneg.2 huv, by simp, by simp, fun s hs t ht => ?_⟩
  rw [h.2.2.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
    ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp

variable (hfin : ∀ p q : X, edist p q ≠ ⊤)
include hfin

/-- The triangle inequality for the real distance. -/
theorem toReal_edist_triangle (p q r : X) :
    (edist p r).toReal ≤ (edist p q).toReal + (edist q r).toReal := by
  rw [← ENNReal.toReal_add (hfin p q) (hfin q r)]
  exact ENNReal.toReal_mono (by simp [hfin]) (edist_triangle p q r)

/-- **The inequality at every point of a geodesic.** -/
theorem IsMidpointCN.sq_dist_geodesic_le (hcn : IsMidpointCN X) (h : IsGeodesic γ L x y) (z : X)
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    (edist z (γ s)).toReal ^ 2 ≤ (1 - s / L) * (edist z x).toReal ^ 2 +
      s / L * (edist z y).toReal ^ 2 - s / L * (1 - s / L) * L ^ 2 := by
  have hL : 0 ≤ L := h.1
  have hcont : ContinuousOn (fun r => (edist z (γ r)).toReal) (Icc 0 L) := by
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε, hε, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hab <;>
      [have := toReal_edist_triangle hfin z (γ a) (γ b);
       have := toReal_edist_triangle hfin z (γ b) (γ a)] <;>
      simp only [toReal_edist_geodesic h, ha, hb, abs_sub_comm b a] at this <;> linarith
  have key := le_chord_sub_of_local_midpoint (g := fun r => (edist z (γ r)).toReal ^ 2)
    (hcont.pow 2) (fun c _ => ⟨1, one_pos, fun k hk hkc hck => ?_⟩) hs
  · simpa only [h.2.1, h.2.2.1] using key
  have := hcn z _ _ _ _ (isGeodesic_shift h (sub_nonneg.2 hkc)
    (by linarith [hk.1] : c - k ≤ c + k) hck)
  rw [show c - k + (c + k - (c - k)) / 2 = c by ring] at this
  linear_combination this

omit hfin in
/-- Squared distance from a point to a point on a segment in an inner product space. -/
theorem sq_dist_lineMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p a b : E)
    (u : ℝ) : dist p (AffineMap.lineMap a b u) ^ 2 =
      (1 - u) * dist p a ^ 2 + u * dist p b ^ 2 - u * (1 - u) * dist a b ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module]
  have h1 : p - ((1 - u) • a + u • b) = (1 - u) • (p - a) + u • (p - b) := by module
  rw [h1, show a - b = (p - b) - (p - a) by abel]
  generalize p - a = P, p - b = Q
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_comm P Q]
  ring

/-- Two consecutive sides: the distance is at most that of the comparison points. -/
theorem IsMidpointCN.sq_dist_sides_le (hcn : IsMidpointCN X) {w : X} {γ' : ℝ → X} {L' L'' : ℝ}
    (h : IsGeodesic γ L x y) (h' : IsGeodesic γ' L' y w)
    (hw : (edist w x).toReal = L'') {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : dist a b = L) (hbc : dist b c = L') (hca : dist c a = L'') {s t : ℝ}
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L') :
    (edist (γ s) (γ' t)).toReal ^ 2 ≤
      dist (AffineMap.lineMap a b (s / L)) (AffineMap.lineMap b c (t / L')) ^ 2 := by
  have hs1 : s / L ≤ 1 := div_le_one_of_le₀ hs.2 h.1
  have hw' : (edist (γ s) w).toReal ^ 2 ≤ dist (AffineMap.lineMap a b (s / L)) c ^ 2 := by
    rw [edist_comm, dist_comm, sq_dist_lineMap, hca, hab, dist_comm c b, hbc]
    refine (hcn.sq_dist_geodesic_le hfin h w hs).trans_eq ?_
    have hy : (edist w y).toReal = L' := by
      rw [edist_comm]
      conv_lhs => rw [← h'.2.1, ← h'.2.2.1]
      rw [toReal_edist_geodesic h' (left_mem_Icc.2 h'.1) (right_mem_Icc.2 h'.1), zero_sub,
        abs_neg, abs_of_nonneg h'.1]
    rw [hw, hy]
  have hy : (edist (γ s) y).toReal = dist (AffineMap.lineMap a b (s / L)) b := by
    conv_lhs => rw [← h.2.2.1]
    rw [toReal_edist_geodesic h hs (right_mem_Icc.2 h.1), dist_lineMap_right, hab,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hs.2]),
      abs_of_nonneg (sub_nonneg.2 hs1)]
    rcases h.1.eq_or_lt with rfl | hL
    · simp [le_antisymm hs.2 hs.1]
    · field_simp
  rw [sq_dist_lineMap, hbc, ← hy]
  refine (hcn.sq_dist_geodesic_le hfin h' (γ s) ht).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hw' (div_nonneg ht.1 h'.1)]

omit hfin in
/-- **A geodesic space with the midpoint inequality is CAT(0).** -/
theorem IsMidpointCN.isCATZero (hcn : IsMidpointCN X) (hsep : ∀ p q : X, edist p q = 0 → p = q)
    (hgeo : ∀ p q : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L p q) : EMetric.IsCATZero X := by
  have hfin : ∀ p q : X, edist p q ≠ ⊤ := fun p q => by
    obtain ⟨γ, L, h⟩ := hgeo p q
    rw [← h.2.1, ← h.2.2.1, h.2.2.2 0 (left_mem_Icc.2 h.1) L (right_mem_Icc.2 h.1)]
    exact ENNReal.ofReal_ne_top
  refine ⟨hsep, hgeo, fun a γ L b hγ hb i j s hs t ht => ?_⟩
  rw [← ENNReal.toReal_le_toReal (hfin _ _) (edist_ne_top _ _), ← dist_edist,
    ← sq_le_sq₀ ENNReal.toReal_nonneg dist_nonneg]
  have hlen : ∀ k, (edist (a k) (a (k + 1))).toReal = L k := fun k => by
    conv_lhs => rw [← (hγ k).2.1, ← (hγ k).2.2.1]
    rw [toReal_edist_geodesic (hγ k) (left_mem_Icc.2 (hγ k).1) (right_mem_Icc.2 (hγ k).1),
      zero_sub, abs_neg, abs_of_nonneg (hγ k).1]
  have next : ∀ k, ∀ u ∈ Icc 0 (L k), ∀ v ∈ Icc 0 (L (k + 1)),
      (edist (γ k u) (γ (k + 1) v)).toReal ^ 2 ≤
        dist (AffineMap.lineMap (b k) (b (k + 1)) (u / L k))
          (AffineMap.lineMap (b (k + 1)) (b (k + 1 + 1)) (v / L (k + 1))) ^ 2 := by
    intro k u hu v hv
    have e : k + 1 + 1 + 1 = k := by fin_cases k <;> rfl
    refine hcn.sq_dist_sides_le hfin (hγ k) (hγ (k + 1)) (L'' := L (k + 1 + 1)) ?_ (hb k)
      (hb (k + 1)) ?_ hu hv
    · have := hlen (k + 1 + 1)
      rwa [e] at this
    · have := hb (k + 1 + 1)
      rwa [e] at this
  rcases (show j = i ∨ j = i + 1 ∨ i = j + 1 by fin_cases i <;> fin_cases j <;> simp) with
    rfl | rfl | rfl
  · rw [toReal_edist_geodesic (hγ j) hs ht, dist_lineMap_lineMap, hb, Real.dist_eq]
    rcases (hγ j).1.eq_or_lt with h0 | h0
    · have hs0 := hs.2; have ht0 := ht.2
      rw [← h0] at hs0 ht0
      simp [le_antisymm hs0 hs.1, le_antisymm ht0 ht.1]
    · rw [← sub_div, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']
  · exact next i s hs t ht
  · rw [edist_comm, dist_comm]
    exact next j t ht s hs

end GarsideBaxter.CATZero
