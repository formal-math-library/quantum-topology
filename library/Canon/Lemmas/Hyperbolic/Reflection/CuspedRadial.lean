/-
The ideal vertices of a cusped pattern are cusps of full rank of its reflection group.
-/
import Canon.Lemmas.Hyperbolic.Reflection.ConicalEverywhere
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspRank

/-!
# Radial and bounded parabolic points of a cusped reflection group

At an uncovered point of a cusped pattern the normals of the planes through it lie in no closed
half-plane, and any two of them are orthogonal or opposite.  So there are two pairs of planes
tangent there with independent normals, whose products of reflections translate in two
independent directions in the coordinates with that point at `∞`: the point is bounded parabolic
on the whole sphere.  By the dichotomy for curves to infinity every other point is radial.

## Main results

* `Hyperbolic.RightAngledWalls.IsCuspedPattern.isBoundedParabolicPoint_sphereMap`: the translates
  of the uncovered points are bounded parabolic.
* `Hyperbolic.RightAngledWalls.IsCuspedPattern.isRadialPoint_or_isBoundedParabolicPoint`: every
  point of the sphere is radial or bounded parabolic.
-/

open Set Metric Filter Topology Complex ComplexConjugate
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable {u v : Wall}

/-- Two tangent planes through one point at infinity have opposite normals there. -/
theorem idealNormal_eq_neg {x : OnePoint ℂ} (hu : u.idealValue x = 0) (hv : v.idealValue x = 0)
    (h : u.inner v = -1) : v.idealNormal x = -u.idealNormal x := by
  rw [u.inner_eq_re_idealNormal _ hu hv] at h
  have h1 := u.normSq_idealNormal hu
  have h2 := v.normSq_idealNormal hv
  simp only [normSq_apply, mul_re, conj_re, conj_im] at h h1 h2
  have e : normSq (u.idealNormal x + v.idealNormal x) = 0 := by
    simp only [normSq_apply, add_re, add_im]
    linear_combination h1 + h2 + 2 * h
  exact eq_neg_of_add_eq_zero_right (normSq_eq_zero.1 e)

/-- The reflection in the image of a plane under a reflection. -/
theorem refl_reflect_eq (u v : Wall) : (u.reflect v).refl = u.refl * v.refl * u.refl := by
  rw [← conj_refl (g := u.refl) (u := v) (v := u.reflect v)
    fun p => by rw [value_reflect, refl_refl], inv_eq_of_mul_eq_one_right u.refl_mul_refl]

/-- The product of the reflections in two tangent vertical planes is a translation across
them. -/
theorem refl_mul_refl_of_vertical (hu : u.a = 0) (hv : v.a = 0) (hb : v.b = -u.b) :
    u.refl * v.refl = moebius (translationMatrix (-((u.d + v.d : ℝ) * u.b))) := by
  have hn : u.b * conj u.b = 1 := by
    have h := u.normal
    rw [hu, zero_mul, sub_zero] at h
    rw [mul_conj, h, ofReal_one]
  have e : u.reflMatrix * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix =
      -translationMatrix (-((u.d + v.d : ℝ) * u.b)) := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    have eM : ∀ i j, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix i j =
        conj (v.reflMatrix i j) := fun _ _ => rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, eM, eM,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [reflMatrix, translationMatrix, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, hu, hv, hb, map_mul, map_neg, conj_I, conj_conj, conj_ofReal,
        ofReal_zero, ofReal_add, map_zero] <;>
      ring_nf <;> simp only [I_sq] <;>
      first | linear_combination -hn | linear_combination hn | ring
  have hfac : u.refl * v.refl =
      moebius (u.reflMatrix * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix) := by
    rw [map_mul, ← reflection_mul_moebius_mul_reflection, refl, refl]
    simp only [mul_assoc]
  rw [hfac, e, ← neg_one_mul, map_mul, (moebius_eq_one_iff _).2 (Or.inr rfl), one_mul]

end Wall

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι}

/-- At an uncovered point there are two pairs of tangent planes with independent normals. -/
theorem IsCuspedPattern.exists_two_tangent (hP : P.IsCuspedPattern) {x : OnePoint ℂ}
    (hx : x ∈ P.uncovered) :
    ∃ i j k l, (P.wall i).idealValue x = 0 ∧ (P.wall j).idealValue x = 0 ∧
      (P.wall k).idealValue x = 0 ∧ (P.wall l).idealValue x = 0 ∧
      (P.wall i).inner (P.wall j) = -1 ∧ (P.wall k).inner (P.wall l) = -1 ∧
      ((P.wall k).idealNormal x / (P.wall i).idealNormal x).im ≠ 0 := by
  obtain ⟨i, j, hi, hj, hij⟩ := hP.exists_tangent hx
  have hni : (P.wall i).idealNormal x ≠ 0 := fun e => by
    simpa [e] using (P.wall i).normSq_idealNormal hi
  obtain ⟨k, hk, hlt⟩ := hP.cusp hx (z := I * (P.wall i).idealNormal x) (mul_ne_zero I_ne_zero hni)
  have hnk : (P.wall k).idealNormal x ≠ 0 := fun e => by simp [e] at hlt
  obtain ⟨l, hl, hlt'⟩ := hP.cusp hx (z := (P.wall k).idealNormal x) hnk
  rw [← (P.wall l).inner_eq_re_idealNormal _ hl hk, Wall.inner_comm] at hlt'
  have hne : k ≠ l := fun e => by
    subst e
    rw [Wall.inner_self] at hlt'
    linarith
  have hkl : (P.wall k).inner (P.wall l) = -1 := by
    rcases P.inner_eq_zero_or_le k l hne with h | h
    · linarith
    refine le_antisymm h ?_
    rw [(P.wall k).inner_eq_re_idealNormal _ hk hl]
    have h1 := (P.wall k).normSq_idealNormal hk
    have h2 := (P.wall l).normSq_idealNormal hl
    simp only [normSq_apply, mul_re, conj_re, conj_im] at h1 h2 ⊢
    nlinarith [sq_nonneg (((P.wall k).idealNormal x).re + ((P.wall l).idealNormal x).re),
      sq_nonneg (((P.wall k).idealNormal x).im + ((P.wall l).idealNormal x).im)]
  refine ⟨i, j, k, l, hi, hj, hk, hl, hij, hkl, fun h0 => hlt.ne ?_⟩
  have e : (P.wall k).idealNormal x =
      ((P.wall k).idealNormal x / (P.wall i).idealNormal x).re * (P.wall i).idealNormal x := by
    conv_lhs => rw [← div_mul_cancel₀ ((P.wall k).idealNormal x) hni]
    congr 1
    exact Complex.ext (by simp) (by simp [h0])
  rw [e]
  simp only [map_mul, conj_ofReal, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    I_re, I_im]
  ring

/-- **An uncovered point of a cusped pattern is a cusp of full rank.** -/
theorem IsCuspedPattern.isBoundedParabolicPoint (hP : P.IsCuspedPattern) {x : OnePoint ℂ}
    (hx : x ∈ P.uncovered) :
    Kleinian.IsBoundedParabolicPoint (P.group.comap moebius) Set.univ x := by
  obtain ⟨i, j, k, l, hi, hj, hk, hl, hij, hkl, hind⟩ := hP.exists_two_tangent hx
  have hgen : ∀ i, (P.wall i).refl ∈ P.group := fun i =>
    Subgroup.subset_closure (mem_range_self (f := fun i => (P.wall i).refl) i)
  have key : ∃ (C : SL(2, ℂ)) (f : ℂ → ℂ), moebiusAtInfinity C ∞ = x ∧
      (∀ a b : ℂ, (b / a).im ≠ 0 → (f b / f a).im ≠ 0) ∧
      ∀ i j, (P.wall i).idealValue x = 0 → (P.wall j).idealValue x = 0 →
        (P.wall i).inner (P.wall j) = -1 → ∃ s : ℝ, s ≠ 0 ∧
          C * translationMatrix (f (s * (P.wall i).idealNormal x)) * C⁻¹ ∈
            P.group.comap moebius := by
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨1, id, by rw [moebiusAtInfinity_one], fun _ _ h => h, fun i j hi hj hij => ?_⟩
      have hb := Wall.idealNormal_eq_neg hi hj hij
      rw [Wall.idealValue_infty] at hi hj
      change (P.wall j).b = -(P.wall i).b at hb
      have hd : 0 < (P.wall i).d + (P.wall j).d := by
        have h := Wall.value_add_pos P.base hij.le
          (add_pos (P.value_base_pos i) (P.value_base_pos j))
        have e : (P.wall i).value P.base + (P.wall j).value P.base =
            ((P.wall i).d + (P.wall j).d) * Wall.coordD P.base := by
          simp only [Wall.value, hi, hj, hb, map_neg, neg_mul, neg_re]
          ring
        rw [e] at h
        exact pos_of_mul_pos_left h (one_div_pos.2 P.base.t_pos).le
      have hmem : translationMatrix (-(((P.wall i).d + (P.wall j).d : ℝ) * (P.wall i).b)) ∈
          P.group.comap moebius := by
        rw [Subgroup.mem_comap, ← Wall.refl_mul_refl_of_vertical hi hj hb]
        exact mul_mem (hgen i) (hgen j)
      refine ⟨-((P.wall i).d + (P.wall j).d), by linarith, ?_⟩
      convert hmem using 3
      simp only [id_eq, Wall.idealNormal]
      rw [one_mul, inv_one, mul_one]
      congr 1
      change ((-((P.wall i).d + (P.wall j).d) : ℝ) : ℂ) * (P.wall i).b = _
      push_cast
      ring
    | coe z =>
      set c := Wall.circle z
      set M := c.reflMatrix
      have hM : c.refl = moebius M * reflection := rfl
      have hMM : moebius (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) M) = (moebius M)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← reflection_mul_moebius_mul_reflection, ← mul_assoc, ← mul_assoc]
        exact c.refl_mul_refl
      refine ⟨M, conj, ?_, fun a b h => by rwa [← map_div₀, conj_im, neg_ne_zero],
        fun i j hi hj hij => ?_⟩
      · have h := Wall.sphereMap_refl_pole c (z := z) (by simp [c, Wall.circle])
        rw [← Wall.sphereMap_refl_refl c (z : OnePoint ℂ), h, Wall.sphereMap_refl,
          OnePoint.map_infty]
        rfl
      rw [Wall.idealValue_coe] at hi hj
      have hi' : (c.reflect (P.wall i)).a = 0 := by rw [(Wall.reflect_circle _ z).1, hi]
      have hj' : (c.reflect (P.wall j)).a = 0 := by rw [(Wall.reflect_circle _ z).1, hj]
      have hbi := (Wall.reflect_circle (P.wall i) z).2 hi
      have hbj := (Wall.reflect_circle (P.wall j) z).2 hj
      have hb : (c.reflect (P.wall j)).b = -(c.reflect (P.wall i)).b := by
        rw [hbi, hbj]
        exact Wall.idealNormal_eq_neg (x := (z : OnePoint ℂ)) hi hj hij
      set ui := c.reflect (P.wall i)
      set uj := c.reflect (P.wall j)
      have hd : 0 < ui.d + uj.d := by
        have hpos : ∀ i, 0 < (c.reflect (P.wall i)).value (c.refl P.base) := fun i => by
          rw [Wall.value_reflect, Wall.refl_refl]
          exact P.value_base_pos i
        have h := add_pos (hpos i) (hpos j)
        have e : ui.value (c.refl P.base) + uj.value (c.refl P.base) =
            (ui.d + uj.d) * Wall.coordD (c.refl P.base) := by
          simp only [Wall.value, hi', hj', hb, map_neg, neg_mul, neg_re]
          ring
        rw [e] at h
        exact pos_of_mul_pos_left h (one_div_pos.2 (c.refl P.base).t_pos).le
      have hmem : M * translationMatrix (conj (-((ui.d + uj.d : ℝ) * ui.b))) * M⁻¹ ∈
          P.group.comap moebius := by
        have hcc : c.refl * c.refl = 1 := c.refl_mul_refl
        have e : (P.wall i).refl * (P.wall j).refl = c.refl * (ui.refl * uj.refl) * c.refl := by
          have hcc' : ∀ f, c.refl * (c.refl * f) = f := fun f => by rw [← mul_assoc, hcc, one_mul]
          simp only [ui, uj, Wall.refl_reflect_eq, mul_assoc, hcc', hcc, mul_one]
        have hT : Matrix.SpecialLinearGroup.map (starRingEnd ℂ)
            (translationMatrix (-((ui.d + uj.d : ℝ) * ui.b))) =
            translationMatrix (conj (-((ui.d + uj.d : ℝ) * ui.b))) := by
          refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
          change conj (translationMatrix (-((ui.d + uj.d : ℝ) * ui.b)) i j) = _
          fin_cases i <;> fin_cases j <;> simp [translationMatrix]
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, ← hMM, ← hT,
          ← reflection_mul_moebius_mul_reflection, ← reflection_mul_moebius_mul_reflection,
          ← Wall.refl_mul_refl_of_vertical hi' hj' hb]
        have := mul_mem (hgen i) (hgen j)
        rw [e] at this
        convert this using 1
        change _ = moebius M * reflection * _ * (moebius M * reflection)
        simp only [mul_assoc]
        rw [← mul_assoc reflection reflection, reflection_mul_reflection, one_mul]
      refine ⟨-(ui.d + uj.d), by linarith, ?_⟩
      rw [hbi] at hmem
      convert hmem using 4
      congr 1
      change ((-(ui.d + uj.d) : ℝ) : ℂ) * (P.wall i).normalAt z = _
      push_cast
      ring
  obtain ⟨C, f, hC, hf, hCt⟩ := key
  obtain ⟨s, hs, ha⟩ := hCt i j hi hj hij
  obtain ⟨t, ht, hb⟩ := hCt k l hk hl hkl
  rw [← hC]
  refine Kleinian.isBoundedParabolicPoint_univ_of_translations ha hb (hf _ _ ?_)
  rw [mul_div_mul_comm, ← ofReal_div, im_ofReal_mul]
  exact mul_ne_zero (div_ne_zero ht hs) hind

/-- **The translates of the uncovered points are cusps of full rank.** -/
theorem IsCuspedPattern.isBoundedParabolicPoint_sphereMap (hP : P.IsCuspedPattern)
    {x : OnePoint ℂ} (hx : x ∈ P.uncovered) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ P.group) :
    Kleinian.IsBoundedParabolicPoint (P.group.comap moebius) Set.univ (sphereMap g x) := by
  let ψ : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toFun := sphereMap g
      invFun := sphereMap g⁻¹
      left_inv := sphereMap_inv_apply g
      right_inv := sphereMap_apply_inv g
      continuous_toFun := continuous_sphereMap g
      continuous_invFun := continuous_sphereMap g⁻¹ }
  have h := (hP.isBoundedParabolicPoint hx).map (Γ' := P.group.comap moebius) ψ fun δ hδ => by
    obtain ⟨δ', hδ'⟩ : g * moebius δ * g⁻¹ ∈ orientationPreserving := by
      rw [mul_mem_orientationPreserving_iff, mul_mem_orientationPreserving_iff, inv_mem_iff]
      simp [show moebius δ ∈ orientationPreserving from ⟨δ, rfl⟩]
    refine ⟨δ', ?_, fun y => ?_⟩
    · rw [Subgroup.mem_comap, hδ']
      exact mul_mem (mul_mem hg hδ) (inv_mem hg)
    show moebiusAtInfinity δ' (sphereMap g y) = sphereMap g (moebiusAtInfinity δ y)
    rw [← sphereMap_moebius, ← sphereMap_moebius, hδ', sphereMap_mul, sphereMap_mul,
      sphereMap_inv_apply]
  rwa [Set.image_univ, ψ.surjective.range_eq] at h

/-- **Every point of the sphere is radial or bounded parabolic** for the orientation preserving
part of the reflection group of a cusped pattern. -/
theorem IsCuspedPattern.isRadialPoint_or_isBoundedParabolicPoint [Finite ι]
    (hP : P.IsCuspedPattern) (z : OnePoint ℂ) :
    Kleinian.IsRadialPoint (P.group.comap moebius) z ∨
      Kleinian.IsBoundedParabolicPoint (P.group.comap moebius) Set.univ z := by
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq z
  set F := G * Kleinian.Uniformisation.flipMatrix
  have hF : moebiusAtInfinity F ((0 : ℂ) : OnePoint ℂ) = z := by
    rw [moebiusAtInfinity_mul, Kleinian.Uniformisation.moebiusAtInfinity_flipMatrix.1, ← hG]
  set f : ℝ → UpperHalfSpace := fun s =>
    F • UpperHalfSpace.mk 0 (Real.exp (-s)) (Real.exp_pos _)
  have hfc : Continuous f := by
    refine (moebius F).continuous.comp ?_
    refine isOpenEmbedding_coords.isInducing.continuous_iff.2 ?_
    exact (continuous_const (y := (0 : ℂ))).prodMk (Real.continuous_exp.comp continuous_neg)
  have hft : Tendsto f atTop (idealNhds z) := by
    rw [← hF, ← sphereMap_moebius]
    exact (tendsto_sphereMap (moebius F) _).comp (tendsto_idealNhds_coe_iff.2
      (tendsto_const_nhds.prodMk_nhds (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)))
  rcases hP.near_orbit_or_eq_sphereMap hfc hft with ⟨R, hR⟩ | ⟨v, hv, g, hg, he⟩
  · refine Or.inl ?_
    rw [← hF]
    refine Kleinian.isRadialPoint_of_dist_axis (C := dist basePoint P.base + R) fun ε hε => ?_
    obtain ⟨s, hs, g, hg, ⟨A, hA⟩, hd⟩ := hR (-Real.log ε + 1)
    refine ⟨Real.exp (-s), Real.exp_pos _, ?_, A, ?_, ?_⟩
    · rw [← Real.lt_log_iff_exp_lt hε]
      linarith
    · show moebius A ∈ P.group
      rw [hA]
      exact hg
    · subst hA
      calc dist (A • basePoint) (f s)
          ≤ dist (A • basePoint) (A • P.base) + dist (A • P.base) (f s) := dist_triangle _ _ _
        _ ≤ dist basePoint P.base + R := by rw [dist_smul]; exact add_le_add le_rfl hd
  · exact Or.inr (he ▸ hP.isBoundedParabolicPoint_sphereMap hv hg)

end RightAngledWalls

end Hyperbolic
