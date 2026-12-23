/-
Cones over curves of a slab of four-space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.FlatCones

/-!
# Lifted cones

The flat cone over a curve of space is lifted to end on a curve close to the slice `{0} × ℝ³`.
The index of a flat cone and a lifted one is still the linking number of their curves, and this
may be computed after a straight motion of the second curve that avoids the first and the vertex.

## Main definitions

* `Lasagna.GlTwo.slab`: the points of height between `-1` and `η`.
* `Lasagna.GlTwo.spatial`: the three coordinates along the slice.
* `Lasagna.GlTwo.liftedCone`: the cone.

## Main results

* `Lasagna.GlTwo.exists_index_liftedCone_eq`: the index with a flat cone.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Lasagna.GlTwo

/-- The points of height between `-1` and `η`. -/
def slab (η : ℝ) : Set R4 := {z | z 0 ∈ Ioo (-1) η}

theorem isOpen_slab (η : ℝ) : IsOpen (slab η) := isOpen_Ioo.preimage (continuous_coord 0)

theorem convex_slab (η : ℝ) : Convex ℝ (slab η) :=
  (convex_Ioo (-1 : ℝ) η).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap

/-- The three coordinates along the slice. -/
def spatial : R4 →L[ℝ] Space3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 1, z 2, z 3]
      map_add' := fun z w => by ext i; fin_cases i <;> rfl
      map_smul' := fun a z => by ext i; fin_cases i <;> rfl }

@[simp]
theorem spatial_point4 (h : ℝ) (x : Space3) : spatial (point4 h x) = x := by
  ext i
  fin_cases i <;> rfl

theorem point4_spatial (z : R4) : point4 (z 0) (spatial z) = z := by
  ext i
  fin_cases i <;> rfl

theorem norm_point4_le (h : ℝ) (x : Space3) : ‖point4 h x‖ ≤ |h| + ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, add_sq, EuclideanSpace.norm_sq_eq x, Fin.sum_univ_four,
    Fin.sum_univ_three, sq_abs]
  simp [point4]
  nlinarith [mul_nonneg (abs_nonneg h) (norm_nonneg x)]

theorem point4_sub (h h' : ℝ) (x x' : Space3) :
    point4 h x - point4 h' x' = point4 (h - h') (x - x') := by
  ext i
  fin_cases i <;> rfl

/-- The cone with vertex `c` at the height `h` over the curve `β` at the heights `k`. -/
def liftedCone (h : ℝ) (c : Space3) (k : ℝ → ℝ) (β : ℝ → Space3) : ℝ × ℝ → R4 := fun p =>
  point4 (h * (1 - lift p.1) + lift p.1 * k p.2) (c + spread p.1 • (β p.2 - c))

theorem liftedCone_const_zero (h : ℝ) (c : Space3) (β : ℝ → Space3) :
    liftedCone h c (fun _ => 0) β = flatCone h c β := by
  funext p
  simp [liftedCone, flatCone]

theorem liftedCone_one (h : ℝ) (c : Space3) (k : ℝ → ℝ) (β : ℝ → Space3) (θ : ℝ) :
    liftedCone h c k β (1, θ) = point4 (k θ) (β θ) := by
  simp [liftedCone, spread_of_ge (show (3 / 8 : ℝ) ≤ 1 by norm_num),
    lift_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

theorem liftedCone_zero (h : ℝ) (c : Space3) (k : ℝ → ℝ) (β : ℝ → Space3) (θ : ℝ) :
    liftedCone h c k β (0, θ) = point4 h c := by
  simp [liftedCone, spread_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    lift_of_le (show (0 : ℝ) ≤ 5 / 8 by norm_num)]

theorem isSquare_liftedCone (h : ℝ) (c : Space3) {k : ℝ → ℝ} {β : ℝ → Space3}
    (hk : ContDiff ℝ 2 k) (hβ : ContDiff ℝ 2 β) (hkp : Periodic k (2 * Real.pi))
    (hβp : Periodic β (2 * Real.pi)) : IsSquare (liftedCone h c k β) := by
  refine ⟨?_, fun r θ => by simp [liftedCone, hkp θ, hβp θ]⟩
  have hl : ContDiff ℝ 2 fun p : ℝ × ℝ => lift p.1 :=
    (contDiff_infty.1 contDiff_lift 2).comp contDiff_fst
  have hs : ContDiff ℝ 2 fun p : ℝ × ℝ => spread p.1 :=
    (contDiff_infty.1 contDiff_spread 2).comp contDiff_fst
  exact (contDiff_point4 (n := 2)).comp
    (((contDiff_const.mul (contDiff_const.sub hl)).add (hl.mul (hk.comp contDiff_snd))).prodMk
      (contDiff_const.add (hs.smul ((hβ.comp contDiff_snd).sub contDiff_const))))

theorem lift_mem_Icc (r : ℝ) : lift r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Where a cone is not spread out it is at the height of its vertex. -/
theorem lift_eq_zero_or_spread_eq_one (r : ℝ) : lift r = 0 ∨ spread r = 1 :=
  (le_total r (5 / 8)).imp lift_of_le fun h => spread_of_ge (by linarith)

theorem flatCone_mem_slab {η h : ℝ} (hh : -1 < h) (hh' : h ≤ 0) (hη : 0 < η) (c : Space3)
    (α : ℝ → Space3) (p : ℝ × ℝ) : flatCone h c α p ∈ slab η := by
  have hl := lift_mem_Icc p.1
  exact ⟨by show -1 < h * (1 - lift p.1); nlinarith [hl.1, hl.2],
    by show h * (1 - lift p.1) < η; nlinarith [hl.1, hl.2]⟩

theorem liftedCone_mem_slab {η h : ℝ} (hh : -1 < h) (hh' : h ≤ 0) (c : Space3) {k : ℝ → ℝ}
    (β : ℝ → Space3) (p : ℝ × ℝ) (hk : |k p.2| < min η 1) :
    liftedCone h c k β p ∈ slab η := by
  have hl := lift_mem_Icc p.1
  obtain ⟨h1, h2⟩ := abs_lt.1 (hk.trans_le (min_le_left _ _))
  obtain ⟨h3, -⟩ := abs_lt.1 (hk.trans_le (min_le_right _ _))
  have hη : 0 < η := (abs_nonneg _).trans_lt (hk.trans_le (min_le_left _ _))
  refine ⟨?_, ?_⟩
  · show -1 < h * (1 - lift p.1) + lift p.1 * k p.2
    rcases eq_or_lt_of_le hl.1 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (by linarith : (0 : ℝ) ≤ h + 1),
        mul_pos e (by linarith : (0 : ℝ) < k p.2 + 1)]
  · show h * (1 - lift p.1) + lift p.1 * k p.2 < η
    rcases eq_or_lt_of_le hl.1 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hl.2) (neg_nonneg.2 hh'),
        mul_nonneg (sub_nonneg.2 hl.2) hη.le, mul_pos e (sub_pos.2 h2)]

/-- A flat cone and a lifted one are apart: the curves are disjoint, the second misses the
vertex and its heights are small. -/
theorem edgesApart_liftedCone {c : Space3} {α β : ℝ → Space3} {k : ℝ → ℝ}
    (hne : ∀ s t, α s ≠ β t) (hc : ∀ t, β t ≠ c) (hk : ∀ t, |k t| < 1 / 4) :
    EdgesApart (flatCone (-1 / 2) c α) (liftedCone (-3 / 4) c k β) := by
  intro r _ θ θ' s hs
  have hl := lift_mem_Icc r
  rcases hs with rfl | rfl
  · rw [flatCone_zero, liftedCone_zero]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e0, e1⟩ := point4_injective e
      rcases lift_eq_zero_or_spread_eq_one r with h | h
      · rw [h] at e0; norm_num at e0
      · exact hc θ' (by simpa [h] using e1.symm)
    · have e0 := (point4_injective e).1
      nlinarith [hl.1]
  · rw [flatCone_one, liftedCone_one]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e0, e1⟩ := point4_injective e
      rcases lift_eq_zero_or_spread_eq_one r with h | h
      · rw [h] at e0; norm_num at e0
      · exact hne θ θ' (by simpa [h] using e1)
    · obtain ⟨e0, e1⟩ := point4_injective e
      rcases lift_eq_zero_or_spread_eq_one r with h | h
      · rw [h] at e0
        obtain ⟨h1, -⟩ := abs_lt.1 (hk θ)
        linarith
      · exact hne θ' θ (by simpa [h] using e1.symm)

/-- **The index of a flat and a lifted cone.**  It is the linking number of the first curve and
any curve to which the second moves straight without meeting the first or the vertex. -/
theorem exists_index_liftedCone_eq {c : Space3} {α β β' : ℝ → Space3} {k : ℝ → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (hβ' : ContDiff ℝ 2 β') (hk : ContDiff ℝ 2 k)
    (hαp : Periodic α (2 * Real.pi)) (hβp : Periodic β (2 * Real.pi))
    (hβ'p : Periodic β' (2 * Real.pi)) (hkp : Periodic k (2 * Real.pi))
    (hk4 : ∀ t, |k t| < 1 / 4)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      α s ≠ (1 - u) • β t + u • β' t ∧ (1 - u) • β t + u • β' t ≠ c) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      index δ (squareCurrent (flatCone (-1 / 2) c α))
          (squareCurrent (liftedCone (-3 / 4) c k β)) =
        Knot.linkingIntegral α β' / (4 * Real.pi) := by
  let F : ℝ × (ℝ × ℝ) → R4 := fun q => flatCone (-1 / 2) c α q.2
  let G : ℝ × (ℝ × ℝ) → R4 := fun q => liftedCone (-3 / 4) c (fun t => (1 - q.1) * k t)
    (fun t => (1 - q.1) • β t + q.1 • β' t) q.2
  have hFs : IsSquare (flatCone (-1 / 2) c α) := isSquare_flatCone _ c hα hαp
  have hGc : Continuous G := by
    have c1 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
    have c2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
    have hl := contDiff_lift.continuous.comp c1
    exact (contDiff_point4 (n := 0)).continuous.comp
      (((continuous_const.mul (continuous_const.sub hl)).add (hl.mul
        ((continuous_const.sub continuous_fst).mul (hk.continuous.comp c2)))).prodMk
      (continuous_const.add ((contDiff_spread.continuous.comp c1).smul
        ((((continuous_const.sub continuous_fst).smul (hβ.continuous.comp c2)).add
          (continuous_fst.smul (hβ'.continuous.comp c2))).sub continuous_const))))
  have hGs : ∀ u, IsSquare fun p => G (u, p) := fun u =>
    isSquare_liftedCone _ c (k := fun t => (1 - u) * k t)
      (β := fun t => (1 - u) • β t + u • β' t) (contDiff_const.mul hk)
      ((hβ.const_smul (1 - u)).add (hβ'.const_smul u))
      (fun t => by simp only [hkp t]) fun t => by simp only [hβp t, hβ'p t]
  obtain ⟨δ₁, hδ₁, e⟩ := exists_index_eq_of_path (F := F) (G := G)
    (hFs.contDiff.continuous.comp continuous_snd) hGc (fun _ _ => hFs) (fun u _ => hGs u)
    (fun _ r θ => hFs.periodic r θ) (fun u r θ => (hGs u).periodic r θ)
    fun u hu => edgesApart_liftedCone (k := fun t => (1 - u) * k t)
      (β := fun t => (1 - u) • β t + u • β' t) (fun s t => (hne u hu s t).1)
      (fun t => (hne u hu 0 t).2)
      fun t => by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - u from sub_nonneg.2 hu.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hu.1)).trans_lt (hk4 t)
  obtain ⟨δ₂, hδ₂, e'⟩ := exists_index_flatCone_eq c (hα.of_le one_le_two)
    (hβ'.of_le one_le_two) hαp hβ'p
    fun s t => by simpa using (hne 1 (right_mem_Icc.2 zero_le_one) s t).1
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hlt => ?_⟩
  rw [← e' δ hδ (hlt.trans_le (min_le_right _ _))]
  have h := e δ (hlt.trans_le (min_le_left _ _))
  simp only [F, G, sub_self, zero_mul, zero_smul, one_smul, zero_add, sub_zero, one_mul,
    add_zero] at h
  rw [← liftedCone_const_zero (-3 / 4) c β', h]

end Lasagna.GlTwo

end
