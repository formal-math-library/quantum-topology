import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.GluedClasses
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The open star of a vertex of glued tetrahedra

The tetrahedra of a class of flags under the changes of the first three entries meet at one
vertex, that of the last entry. When their opposite triangles glue to a sphere, the points with
positive last coordinate in these tetrahedra form an open three-space, in which the distance
from the vertex is a function of the last coordinate alone and each ray is a segment of a
tetrahedron.

## Main definitions

* `LatticeConjectures.SimplexGluing.coneSimplex`: the point over a triangle with given last
  coordinate.

## Main results

* `LatticeConjectures.SimplexGluing.exists_coneChart`: the star is an open three-space.
-/

noncomputable section

namespace LatticeConjectures.SimplexGluing

open Set Function Topology Filter

/-- The point with last coordinate `s` on the segment over a point of the opposite triangle. -/
def coneSimplex (u : stdSimplex ℝ (Fin 3)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    stdSimplex ℝ (Fin 4) :=
  ⟨Fin.snoc (fun i => (1 - s) * (u : Fin 3 → ℝ) i) s, fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        exact hs.1
      · rw [Fin.snoc_castSucc]
        exact mul_nonneg (sub_nonneg.2 hs.2) (u.2.1 j), by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
      rw [show ∑ i, (u : Fin 3 → ℝ) i = 1 from u.2.2]
      ring⟩

/-- The last coordinate of a cone point. -/
theorem coneSimplex_last (u : stdSimplex ℝ (Fin 3)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (coneSimplex u s hs).1 3 = s :=
  Fin.snoc_last (α := fun _ => ℝ) s fun i => (1 - s) * (u : Fin 3 → ℝ) i

/-- The first coordinates of a cone point. -/
theorem coneSimplex_castSucc (u : stdSimplex ℝ (Fin 3)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (i : Fin 3) : (coneSimplex u s hs).1 i.castSucc = (1 - s) * u.1 i := by
  change (Fin.snoc (fun i => (1 - s) * u.1 i) s : Fin 4 → ℝ) i.castSucc = _
  rw [Fin.snoc_castSucc]

/-- The point of the opposite triangle under a point that is not the last vertex. -/
def coneBase (t : stdSimplex ℝ (Fin 4)) (ht : t.1 3 < 1) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => t.1 i.castSucc / (1 - t.1 3), fun i => div_nonneg (t.2.1 _) (sub_pos.2 ht).le, by
    rw [← Finset.sum_div, div_eq_one_iff_eq (sub_pos.2 ht).ne']
    have h := t.2.2
    rw [Fin.sum_univ_castSucc] at h
    change _ + t.1 3 = 1 at h
    linarith⟩

/-- The base of a cone point. -/
theorem coneBase_coneSimplex (u : stdSimplex ℝ (Fin 3)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (coneSimplex u s hs).1 3 < 1) : coneBase (coneSimplex u s hs) h = u := by
  rw [coneSimplex_last] at h
  refine Subtype.ext (funext fun i => ?_)
  change (coneSimplex u s hs).1 i.castSucc / (1 - (coneSimplex u s hs).1 3) = _
  rw [coneSimplex_castSucc, coneSimplex_last, mul_div_cancel_left₀ _ (sub_pos.2 h).ne']

/-- Points over one base with one last coordinate are equal. -/
theorem eq_of_coneBase_eq {t t' : stdSimplex ℝ (Fin 4)} (h : t.1 3 < 1) (h' : t'.1 3 < 1)
    (hb : coneBase t h = coneBase t' h') (h3 : t.1 3 = t'.1 3) : t = t' := by
  refine Subtype.ext (funext fun i => ?_)
  refine Fin.lastCases h3 (fun j => ?_) i
  have := congrFun (congrArg Subtype.val hb) j
  change t.1 j.castSucc / _ = t'.1 j.castSucc / _ at this
  rw [← h3, div_left_inj' (sub_pos.2 h).ne'] at this
  exact this

variable {Φ : Type*} (c : Fin 4 → Φ → Φ) (K : Quotient (changeSetoid c {i | i ≠ 3}))

/-- The changes of the first three entries are among those that keep the class. -/
theorem castSucc_ne_three (i : Fin 3) : i.castSucc ∈ ({i | i ≠ 3} : Set (Fin 4)) :=
  fun h => Fin.castSucc_lt_last i |>.ne h

/-- The triangles opposite to the vertex of a class. -/
abbrev Link : Type _ :=
  Space (classChange c {i | i ≠ 3} K Fin.castSucc castSucc_ne_three)

variable {c K} (e : Link c K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

open Classical in
/-- The cone coordinates of a point: a vector of length `s (1 - s)` towards its base, and the
last coordinate `s`; zero off the class. -/
def coneCoordinates (a : Σ _ : Φ, stdSimplex ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  if ha : Quotient.mk _ a.1 = K then
    (if ht : a.2.1 3 < 1 then
      (a.2.1 3 * (1 - a.2.1 3)) •
        (e (mk _ ⟨a.1, ha⟩ (coneBase a.2 ht)) : EuclideanSpace ℝ (Fin 3))
    else 0, a.2.1 3)
  else (0, 0)

/-- Cone coordinates agree on points that are glued. -/
theorem coneCoordinates_glued (a b : Σ _ : Φ, stdSimplex ℝ (Fin 4))
    (h : ∃ i, b.1 = c i a.1 ∧ a.2 = b.2 ∧ (a.2 : Fin 4 → ℝ) i = 0) :
    coneCoordinates e a = coneCoordinates e b := by
  classical
  obtain ⟨f, t⟩ := a
  obtain ⟨g, t'⟩ := b
  obtain ⟨i, rfl, rfl, hi⟩ := h
  induction i using Fin.lastCases with
  | last =>
    change t.1 3 = 0 at hi
    simp only [coneCoordinates, hi, zero_mul, zero_smul, ite_self, dite_eq_ite]
  | cast j =>
    have hmk : Quotient.mk (changeSetoid c {i | i ≠ 3}) (c j.castSucc f) = Quotient.mk _ f :=
      (Quotient.sound (changeSetoid_change c (castSucc_ne_three j) f)).symm
    simp only [coneCoordinates]
    by_cases hf : Quotient.mk _ f = K
    · rw [dif_pos hf, dif_pos (hmk.trans hf)]
      split_ifs with ht
      · refine congrArg (fun y => ((t.1 3 * (1 - t.1 3)) • (e y : EuclideanSpace ℝ (Fin 3)), t.1 3))
          (Quot.sound ⟨j, Subtype.ext rfl, rfl, ?_⟩)
        change t.1 j.castSucc / _ = 0
        rw [show t.1 j.castSucc = 0 from hi, zero_div]
      · rfl
    · rw [dif_neg hf, dif_neg fun h => hf (hmk.symm.trans h)]

/-- Cone coordinates are continuous on each tetrahedron. -/
theorem continuous_coneCoordinates (f : Φ) :
    Continuous fun t => coneCoordinates e ⟨f, t⟩ := by
  classical
  by_cases hf : Quotient.mk _ f = K
  swap
  · simp only [coneCoordinates, dif_neg hf]
    exact continuous_const
  have h3 : Continuous fun t : stdSimplex ℝ (Fin 4) => t.1 3 :=
    continuous_simplexCoord 3
  simp only [coneCoordinates, dif_pos hf]
  refine Continuous.prodMk ?_ h3
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t.1 3 < 1
  · let U : Set (stdSimplex ℝ (Fin 4)) := {t | t.1 3 < 1}
    have hU : IsOpen U := isOpen_lt h3 continuous_const
    have hbase : Continuous fun t : U => coneBase t.1 t.2 := by
      refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div ?_ ?_ ?_) _
      · exact (continuous_simplexCoord i.castSucc).comp continuous_subtype_val
      · exact continuous_const.sub (h3.comp continuous_subtype_val)
      · exact fun t => (sub_pos.2 t.2).ne'
    have hon : ContinuousOn (fun t : stdSimplex ℝ (Fin 4) => if ht : t.1 3 < 1 then
        (t.1 3 * (1 - t.1 3)) • (e (mk _ ⟨f, hf⟩ (coneBase t ht)) : EuclideanSpace ℝ (Fin 3))
        else 0) U := by
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr (f := fun t : U =>
        (t.1.1 3 * (1 - t.1.1 3)) •
          (e (mk _ ⟨f, hf⟩ (coneBase t.1 t.2)) : EuclideanSpace ℝ (Fin 3)))
        (((h3.comp continuous_subtype_val).mul
          (continuous_const.sub (h3.comp continuous_subtype_val))).smul
          (continuous_subtype_val.comp
            (e.continuous.comp ((continuous_mk _ _).comp hbase)))) fun t => ?_)
      rw [domRestrict_apply, dif_pos (show t.1.1 3 < 1 from t.2)]
    exact hon.continuousAt (hU.mem_nhds ht)
  · rw [ContinuousAt, dif_neg ht]
    have h1 : t.1 3 = 1 := le_antisymm (stdSimplex.le_one t 3) (not_lt.1 ht)
    refine squeeze_zero_norm (a := fun t : stdSimplex ℝ (Fin 4) => t.1 3 * (1 - t.1 3))
      (fun t => ?_) ?_
    · split_ifs with ht
      · rw [norm_smul, mem_sphere_zero_iff_norm.1 (e _).2, mul_one, Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (t.2.1 3) (sub_nonneg.2 ht.le))]
      · rw [norm_zero]
        exact mul_nonneg (t.2.1 3) (sub_nonneg.2 (stdSimplex.le_one t 3))
    · have h := (h3.mul ((continuous_const (y := (1 : ℝ))).sub h3)).tendsto t
      simpa [h1, Pi.mul_def, Pi.sub_def] using h

omit e in
/-- If the last coordinate of a point is one, the others are zero. -/
theorem eq_zero_of_last_eq_one {t : stdSimplex ℝ (Fin 4)} (ht : t.1 3 = 1) {i : Fin 4}
    (hi : i ≠ 3) : t.1 i = 0 := by
  have hsum := t.2.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4)), ht, add_eq_left] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => t.2.1 j).1 hsum i
    (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

/-- The last cone coordinate is positive exactly on the open star. -/
theorem coneCoordinates_snd_pos_iff (f : Φ) (t : stdSimplex ℝ (Fin 4)) :
    0 < (coneCoordinates e ⟨f, t⟩).2 ↔ Quotient.mk _ f = K ∧ 0 < t.1 3 := by
  by_cases hf : Quotient.mk _ f = K <;> simp [coneCoordinates, hf]

open Classical in
/-- The vector of the cone coordinates over the square of the last one is the ray through the base,
as long as the ratio of the other coordinates to the last. -/
theorem inv_sq_smul_coneCoordinates {f : Φ} {t : stdSimplex ℝ (Fin 4)}
    (hf : Quotient.mk _ f = K) (h0 : 0 < t.1 3) :
    ((coneCoordinates e ⟨f, t⟩).2 ^ 2)⁻¹ • (coneCoordinates e ⟨f, t⟩).1 =
      ((1 - t.1 3) / t.1 3) •
        (if ht : t.1 3 < 1 then (e (mk _ ⟨f, hf⟩ (coneBase t ht)) : EuclideanSpace ℝ (Fin 3))
        else 0) := by
  simp only [coneCoordinates, dif_pos hf]
  split_ifs with ht
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [smul_zero, smul_zero]

/-- The length of that ray. -/
theorem norm_inv_sq_smul_coneCoordinates {f : Φ} {t : stdSimplex ℝ (Fin 4)}
    (hf : Quotient.mk _ f = K) (h0 : 0 < t.1 3) :
    ‖((coneCoordinates e ⟨f, t⟩).2 ^ 2)⁻¹ • (coneCoordinates e ⟨f, t⟩).1‖ =
      (1 - t.1 3) / t.1 3 := by
  rw [inv_sq_smul_coneCoordinates e hf h0, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 (show t.1 3 ≤ 1 from stdSimplex.le_one t 3)) h0.le)]
  split_ifs with ht
  · rw [mem_sphere_zero_iff_norm.1 (e _).2, mul_one]
  · rw [le_antisymm (show t.1 3 ≤ 1 from stdSimplex.le_one t 3) (not_lt.1 ht)]
    simp

/-- The rays tell the points of the open star apart. -/
theorem mk_eq_of_inv_sq_smul_eq {f f' : Φ} {t t' : stdSimplex ℝ (Fin 4)}
    (hf : Quotient.mk _ f = K) (hf' : Quotient.mk _ f' = K) (h0 : 0 < t.1 3) (h0' : 0 < t'.1 3)
    (h : ((coneCoordinates e ⟨f, t⟩).2 ^ 2)⁻¹ • (coneCoordinates e ⟨f, t⟩).1 =
      ((coneCoordinates e ⟨f', t'⟩).2 ^ 2)⁻¹ • (coneCoordinates e ⟨f', t'⟩).1) :
    mk c f t = mk c f' t' := by
  have hs : t.1 3 = t'.1 3 := by
    have hn := congrArg norm h
    rw [norm_inv_sq_smul_coneCoordinates e hf h0, norm_inv_sq_smul_coneCoordinates e hf' h0',
      div_eq_div_iff h0.ne' h0'.ne'] at hn
    linarith
  refine (mk_eq_iff c f f' t t').2 ?_
  by_cases ht : t.1 3 < 1
  · rw [inv_sq_smul_coneCoordinates e hf h0, inv_sq_smul_coneCoordinates e hf' h0', dif_pos ht,
      dif_pos (hs ▸ ht),
      show (1 - t'.1 3) / t'.1 3 = (1 - t.1 3) / t.1 3 by rw [hs]] at h
    have hb := smul_right_injective _ (div_pos (sub_pos.2 ht) h0).ne' h
    obtain ⟨hu, hc⟩ := (mk_eq_iff _ _ _ _ _).1 (e.injective (Subtype.ext hb))
    refine ⟨eq_of_coneBase_eq ht (hs ▸ ht) hu hs, changeSetoid_mono c ?_
      ((changeSetoid_classChange_iff _ _ _).1 hc)⟩
    rintro _ ⟨i, hi, rfl⟩
    change t.1 i.castSucc / (1 - t.1 3) = 0 at hi
    exact (div_eq_zero_iff.1 hi).resolve_right (sub_pos.2 ht).ne'
  · have h1 : t.1 3 = 1 := le_antisymm (stdSimplex.le_one t 3) (not_lt.1 ht)
    refine ⟨Subtype.ext (funext fun i => ?_), changeSetoid_mono c
      (fun i hi => eq_zero_of_last_eq_one h1 hi) (Quotient.exact (hf.trans hf'.symm))⟩
    by_cases hi : i = 3
    · subst hi
      exact hs
    · rw [eq_zero_of_last_eq_one h1 hi, eq_zero_of_last_eq_one (hs ▸ h1) hi]

/-- The point at distance `r` on the ray through a point of the link. -/
theorem inv_sq_smul_coneCoordinates_coneSimplex (f : ClassFlag c {i | i ≠ 3} K)
    (u : stdSimplex ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) (hs : 1 / (1 + r) ∈ Icc (0 : ℝ) 1) :
    ((coneCoordinates e ⟨f.1, coneSimplex u (1 / (1 + r)) hs⟩).2 ^ 2)⁻¹ •
        (coneCoordinates e ⟨f.1, coneSimplex u (1 / (1 + r)) hs⟩).1 =
      r • (e (mk _ f u) : EuclideanSpace ℝ (Fin 3)) := by
  have hlast := coneSimplex_last u (1 / (1 + r)) hs
  rw [inv_sq_smul_coneCoordinates e f.2 (by rw [hlast]; positivity)]
  rcases hr.eq_or_lt with rfl | hr
  · rw [dif_neg (by rw [hlast]; norm_num)]
    simp
  · have h1 : (coneSimplex u (1 / (1 + r)) hs).1 3 < 1 := by
      rw [coneSimplex_last, div_lt_one (by positivity)]
      linarith
    rw [dif_pos h1, coneBase_coneSimplex, hlast]
    congr 1
    field_simp
    ring

omit e in
/-- Every point is its norm times a point of the unit sphere. -/
theorem exists_sphere_norm_smul_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖x‖ • (q : EuclideanSpace ℝ (Fin 3)) = x := by
  by_cases h : x = 0
  · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [h]⟩
  · refine ⟨⟨‖x‖⁻¹ • x, ?_⟩, smul_inv_smul₀ (norm_ne_zero_iff.2 h) x⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- **The star of a vertex whose link is a sphere is an open three-space.** The point at distance
`r` towards a point of the link has last coordinate `1 / (1 + r)` and lies over that point. -/
theorem exists_coneChart [Finite Φ] :
    ∃ b : EuclideanSpace ℝ (Fin 3) → Space c, IsOpenEmbedding b ∧
      range b = {y | ∃ f t, Quotient.mk _ f = K ∧ 0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧
        mk c f t = y} ∧
      ∀ (f : ClassFlag c {i | i ≠ 3} K) (u : stdSimplex ℝ (Fin 3)) (r : ℝ) (hr : 0 ≤ r),
        b (r • (e (mk _ f u) : EuclideanSpace ℝ (Fin 3))) =
          mk c f.1 (coneSimplex u (1 / (1 + r))
            ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩) := by
  classical
  let H : Space c → EuclideanSpace ℝ (Fin 3) × ℝ :=
    Quot.lift (coneCoordinates e) (coneCoordinates_glued e)
  have hH : Continuous H :=
    continuous_quot_lift _ (continuous_sigma fun f => continuous_coneCoordinates e f)
  let O : Set (Space c) := {y | 0 < (H y).2}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_snd.comp hH)
  have hmem : ∀ f t, mk c f t ∈ O ↔ Quotient.mk _ f = K ∧ 0 < t.1 3 :=
    fun f t => coneCoordinates_snd_pos_iff e f t
  let θ : O → EuclideanSpace ℝ (Fin 3) := fun y => ((H y.1).2 ^ 2)⁻¹ • (H y.1).1
  have hθ : Continuous θ :=
    ((((continuous_snd.comp hH).comp continuous_subtype_val).pow 2).inv₀
      fun y => (pow_pos y.2 2).ne').smul ((continuous_fst.comp hH).comp continuous_subtype_val)
  have hinj : Injective θ := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    obtain ⟨f', t', rfl⟩ := exists_mk_eq c y'
    obtain ⟨hf, h0⟩ := (hmem f t).1 hy
    obtain ⟨hf', h0'⟩ := (hmem f' t').1 hy'
    exact Subtype.ext (mk_eq_of_inv_sq_smul_eq e hf hf' h0 h0' h)
  have hcone : ∀ (f : ClassFlag c {i | i ≠ 3} K) (u : stdSimplex ℝ (Fin 3)) (r : ℝ)
      (_ : 0 ≤ r) (hs : 1 / (1 + r) ∈ Icc (0 : ℝ) 1),
      ∃ hy : mk c f.1 (coneSimplex u (1 / (1 + r)) hs) ∈ O,
        θ ⟨_, hy⟩ = r • (e (mk _ f u) : EuclideanSpace ℝ (Fin 3)) := fun f u r hr hs =>
    ⟨(hmem _ _).2 ⟨f.2, by rw [coneSimplex_last]; positivity⟩,
      inv_sq_smul_coneCoordinates_coneSimplex e f u hr hs⟩
  have hsurj : Surjective θ := by
    intro x
    obtain ⟨q, hq⟩ := exists_sphere_norm_smul_eq x
    obtain ⟨f, u, hfu⟩ := exists_mk_eq _ (e.symm q)
    obtain ⟨hy, h⟩ := hcone f u ‖x‖ (norm_nonneg x)
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [norm_nonneg x])⟩
    exact ⟨⟨_, hy⟩, by rw [h, hfu, Homeomorph.apply_symm_apply, hq]⟩
  have hproper : IsProperMap θ := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hθ, fun {C} hC => ?_⟩
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    let R' := max R 0
    have hδ : 0 < 1 / (1 + R') := by positivity
    have hclosed : IsClosed {y : Space c | 1 / (1 + R') ≤ (H y).2} :=
      isClosed_le continuous_const (continuous_snd.comp hH)
    have hcpt : IsCompact (Subtype.val ⁻¹' {y : Space c | 1 / (1 + R') ≤ (H y).2} : Set O) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
        Subtype.range_coe,
        inter_eq_self_of_subset_left (show {y : Space c | 1 / (1 + R') ≤ (H y).2} ⊆ O from
          fun y hy => lt_of_lt_of_le hδ hy)]
      exact hclosed.isCompact
    refine hcpt.of_isClosed_subset (hC.isClosed.preimage hθ) ?_
    rintro ⟨y, hy⟩ hyC
    obtain ⟨f, t, rfl⟩ := exists_mk_eq c y
    obtain ⟨hf, h0⟩ := (hmem f t).1 hy
    have h := (hR _ hyC).trans (le_max_left R 0)
    change ‖((coneCoordinates e ⟨f, t⟩).2 ^ 2)⁻¹ • (coneCoordinates e ⟨f, t⟩).1‖ ≤ R' at h
    rw [norm_inv_sq_smul_coneCoordinates e hf h0, div_le_iff₀ h0] at h
    change 1 / (1 + R') ≤ (coneCoordinates e ⟨f, t⟩).2
    simp only [coneCoordinates, dif_pos hf]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let h : O ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Equiv.ofBijective θ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hθ hproper.isClosedMap
  refine ⟨fun x => (h.symm x).1, hO.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding, ?_,
    fun f u r hr => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨f, t, hft⟩ := exists_mk_eq c (h.symm x).1
      obtain ⟨hf, h0⟩ := (hmem f t).1 (hft ▸ (h.symm x).2)
      exact ⟨f, t, hf, h0, hft⟩
    · rintro ⟨f, t, hf, h0, rfl⟩
      exact ⟨h ⟨_, (hmem f t).2 ⟨hf, h0⟩⟩, congrArg Subtype.val (h.symm_apply_apply _)⟩
  · obtain ⟨hy, hθy⟩ := hcone f u r hr
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    change (h.symm _).1 = _
    rw [← hθy]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨_, hy⟩)

end LatticeConjectures.SimplexGluing
