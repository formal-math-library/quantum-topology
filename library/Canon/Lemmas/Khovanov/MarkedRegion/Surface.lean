/-
The homology of compact surfaces in the cylinder over a region of the plane is of finite type.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureFinite

/-!
# Compact surfaces in the cylinder over a region

Let `u` be a smooth function on the plane whose differential does not vanish at its zeros.  The
points with `u ≤ 0` are a closed region with a smooth boundary.  A surface in the cylinder over this
region, transverse to the side wall, to the two ends and to their common edges, has a boundary and
corners.  Its double along the wall and along the two ends has neither: it consists of the points
`((w, h), (s, t))` with `u w + h ^ 2 = 0` and `s ^ 2 + t ^ 2 = 1` over the points `(w, (1 + s) / 2)`
of the surface.  So the double is a closed manifold, and the surface is a retract of it.

## Main results

* `Supplements.MarkedRegion.exists_isHomologyFinite_of_surface`: the homology of a compact surface
  is of finite type.
-/

open Set Topology AlgebraicTopology ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

noncomputable section

namespace Supplements.MarkedRegion

variable {u : ℂ → ℝ} {C : Set (ℂ × ℝ)}

/-- The double, along the side wall and along the two ends, of a set in the cylinder over the region
`u ≤ 0`. -/
def double (u : ℂ → ℝ) (C : Set (ℂ × ℝ)) : Set DoubleSpace :=
  {x | u x.1.1 + x.1.2 ^ 2 = 0 ∧ x.2.1 ^ 2 + x.2.2 ^ 2 = 1 ∧ fold x ∈ C}

/-- The double of a compact set is compact: a point of it is determined by its image under the fold
and by two signs. -/
theorem isCompact_double (hu : Continuous u) (hC : IsCompact C) : IsCompact (double u C) := by
  have hs : IsCompact ({1, -1} : Set ℝ) := (toFinite _).isCompact
  refine ((hC.prod (hs.prod hs)).image (f := fun y : (ℂ × ℝ) × ℝ × ℝ =>
    (((y.1.1, y.2.1 * √(-u y.1.1)), 2 * y.1.2 - 1, y.2.2 * √(1 - (2 * y.1.2 - 1) ^ 2)) :
      DoubleSpace)) (by fun_prop)).of_isClosed_subset ?_ ?_
  · refine (isClosed_eq ?_ continuous_const).inter ((isClosed_eq ?_ continuous_const).inter
      (hC.isClosed.preimage contDiff_fold.continuous))
    · fun_prop
    · fun_prop
  · rintro ⟨⟨w, h⟩, s, t⟩ ⟨h1, h2, h3⟩
    have key : ∀ a b : ℝ, b = a ^ 2 → ∃ e ∈ ({1, -1} : Set ℝ), e * √b = a := fun a b hb => by
      rw [hb, Real.sqrt_sq_eq_abs]
      rcases abs_choice a with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h, neg_mul_neg, one_mul]⟩
    simp only at h1 h2
    obtain ⟨e, he, he'⟩ := key h (-u w) (by linarith)
    obtain ⟨f, hf, hf'⟩ := key t (1 - (2 * ((1 + s) / 2) - 1) ^ 2) (by
      rw [show 2 * ((1 + s) / 2) - 1 = s by ring]
      linarith)
    exact ⟨(fold ((w, h), s, t), e, f), ⟨h3, he, hf⟩, by
      refine Prod.ext (Prod.ext rfl he') (Prod.ext ?_ hf')
      show 2 * ((1 + s) / 2) - 1 = s
      ring⟩

/-- Near each of its points the double of a surface is given by a submersion. -/
theorem exists_equation_double (hu : ContDiff ℝ ∞ u) (hu' : ∀ z, u z = 0 → fderiv ℝ u z ≠ 0)
    (hC : ∀ p ∈ C, ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ v : ℂ × ℝ, (u p.1 = 0 → fderiv ℝ u p.1 v.1 = 0) ∧ (p.2 = 0 ∨ p.2 = 1 → v.2 = 0) ∧
        fderiv ℝ g p v ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ u q.1 ≤ 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ g q = 0)
    {x : DoubleSpace} (hx : x ∈ double u C) : ∃ (U : Set DoubleSpace) (G : DoubleSpace → ℝ × ℝ × ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiff ℝ ∞ G ∧ Function.Surjective (fderiv ℝ G x) ∧
        ∀ q ∈ U, (q ∈ double u C ↔ G q = 0) := by
  obtain ⟨g, hg, ⟨v, hv1, hv2, hne⟩, hCU⟩ := hC _ hx.2.2
  obtain ⟨U, hUC, hU, hxU⟩ := eventually_nhds_iff.1 hCU
  let f₁ := ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℝ × ℝ)
  let f₂ := ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℝ × ℝ)
  let a : DoubleSpace →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp f₁
  let c : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℂ ℝ).comp f₁
  let s : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp f₂
  let t : DoubleSpace →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp f₂
  let G : DoubleSpace → ℝ × ℝ × ℝ := fun y =>
    (u (a y) + c y ^ 2, s y ^ 2 + t y ^ 2 - 1, g (fold y))
  have hG : ContDiff ℝ ∞ G := ((hu.comp a.contDiff).add (c.contDiff.pow 2)).prodMk
    ((((s.contDiff.pow 2).add (t.contDiff.pow 2)).sub contDiff_const).prodMk
      (hg.comp contDiff_fold))
  refine ⟨fold ⁻¹' U, G, hU.preimage contDiff_fold.continuous, hxU, hG, ?_, fun q hq => ?_⟩
  · have hd : HasFDerivAt G (((fderiv ℝ u (a x)).comp a + (2 * c x) • c).prod
        (((2 * s x) • s + (2 * t x) • t).prod ((fderiv ℝ g (fold x)).comp foldDeriv))) x :=
      (((hu.differentiable (by simp) _).hasFDerivAt.comp x a.hasFDerivAt).add
        (hasFDerivAt_sq c x)).prodMk ((((hasFDerivAt_sq s x).add (hasFDerivAt_sq t x)).sub_const
          1).prodMk ((hg.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_fold x)))
    rw [hd.fderiv]
    set L := ((fderiv ℝ u (a x)).comp a + (2 * c x) • c).prod
      (((2 * s x) • s + (2 * t x) • t).prod ((fderiv ℝ g (fold x)).comp foldDeriv)) with hL
    obtain ⟨⟨⟨w, h⟩, σ, υ⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
    have hLy : ∀ y : DoubleSpace, L y = (fderiv ℝ u w y.1.1 + 2 * h * y.1.2,
        2 * σ * y.2.1 + 2 * υ * y.2.2,
        fderiv ℝ g (fold ((w, h), σ, υ)) (y.1.1, 2⁻¹ * y.2.1)) := fun y => rfl
    obtain ⟨h1, h2, -⟩ := hx
    simp only at h1 h2
    have hw : h = 0 → u w = 0 := by
      rintro rfl
      linarith
    -- a vector on which only the third equation does not vanish
    let y : DoubleSpace :=
      ((v.1, -fderiv ℝ u w v.1 / (2 * h)), 2 * v.2, -(σ * (2 * v.2)) / υ)
    have hy : L y = (0, 0, fderiv ℝ g (fold ((w, h), σ, υ)) v) := by
      rw [hLy]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show fderiv ℝ u w v.1 + 2 * h * (-fderiv ℝ u w v.1 / (2 * h)) = 0
        rcases eq_or_ne h 0 with hh | hh
        · have h3 : fderiv ℝ u w v.1 = 0 := hv1 (hw hh)
          rw [h3]
          ring
        · field_simp
          ring
      · show 2 * σ * (2 * v.2) + 2 * υ * (-(σ * (2 * v.2)) / υ) = 0
        rcases eq_or_ne υ 0 with rfl | hh
        · have hσ : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 (by linarith)
          have := hv2 (by
            rcases hσ with rfl | rfl
            · right; norm_num [fold]
            · left; norm_num [fold])
          rw [this]
          ring
        · field_simp
          ring
      · have : ((v.1, 2⁻¹ * (2 * v.2)) : ℂ × ℝ) = v := Prod.ext rfl (by ring)
        exact congrArg (fderiv ℝ g (fold ((w, h), σ, υ))) this
    -- a vector on which the first equation takes the value one
    obtain ⟨m, n, hmn⟩ : ∃ (m : ℂ) (n : ℝ), fderiv ℝ u w m + 2 * h * n = 1 := by
      rcases eq_or_ne h 0 with hh | hh
      · obtain ⟨m, hm⟩ : ∃ m, fderiv ℝ u w m ≠ 0 := by
          by_contra hcon
          exact hu' w (hw hh) (ContinuousLinearMap.ext fun m => by_contra fun h3 => hcon ⟨m, h3⟩)
        refine ⟨(fderiv ℝ u w m)⁻¹ • m, 0, ?_⟩
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm]
        ring
      · exact ⟨0, (2 * h)⁻¹, by rw [map_zero, zero_add]; field_simp⟩
    rintro ⟨α, β, γ⟩
    let y₀ : DoubleSpace := ((α • m, α * n), β / 2 * σ, β / 2 * υ)
    refine ⟨y₀ + ((γ - (L y₀).2.2) / fderiv ℝ g (fold ((w, h), σ, υ)) v) • y, ?_⟩
    rw [map_add, map_smul, hy]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have : (L y₀).1 = α := by
        rw [hLy]
        simp only [y₀, map_smul, smul_eq_mul]
        linear_combination α * hmn
      simp [this]
    · have : (L y₀).2.1 = β := by
        rw [hLy]
        simp only [y₀]
        linear_combination β * h2
      simp [this]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ hne]
      ring
  · have hmem : q ∈ double u C ↔ u q.1.1 + q.1.2 ^ 2 = 0 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = 1 ∧
        g (fold q) = 0 := by
      refine and_congr_right fun h1 => and_congr_right fun h2 => (hUC _ hq).trans
        ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
      · simp only [fold]
        nlinarith [sq_nonneg q.1.2]
      · have := abs_le_of_sq_le_sq' (a := q.2.1) (b := 1) (by nlinarith [sq_nonneg q.2.2])
          zero_le_one
        simp only [fold, mem_Icc]
        constructor <;> linarith [this.1, this.2]
    rw [hmem]
    show _ ↔ (_, _, _) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))
    simp only [Prod.mk.injEq, sub_eq_zero]
    rfl

/-- **Compact surfaces in the cylinder over a region have homology of finite type.**  The region
consists of the points with `u ≤ 0`, for a smooth function `u` that is regular at its zeros, and
near each of its points the surface is the part in the cylinder of the zero set of a smooth
function, transverse to the side wall, to the two ends and to their common edges. -/
theorem exists_isHomologyFinite_of_surface (hu : ContDiff ℝ ∞ u)
    (hu' : ∀ z, u z = 0 → fderiv ℝ u z ≠ 0) (hc : IsCompact C)
    (hC : ∀ p ∈ C, ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ v : ℂ × ℝ, (u p.1 = 0 → fderiv ℝ u p.1 v.1 = 0) ∧ (p.2 = 0 ∨ p.2 = 1 → v.2 = 0) ∧
        fderiv ℝ g p v ≠ 0) ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ u q.1 ≤ 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ g q = 0) :
    ∃ N, IsHomologyFinite C N := by
  have huc : Continuous u := hu.continuous
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_equations (n := 2) (F := ℝ × ℝ × ℝ)
    (by simp [DoubleSpace, Complex.finrank_real_complex]) (isCompact_double huc hc)
    fun x hx => exists_equation_double hu hu' hC hx
  have hmem : ∀ p : C, (((p : ℂ × ℝ).1, √(-u (p : ℂ × ℝ).1)), 2 * (p : ℂ × ℝ).2 - 1,
      √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2)) ∈ double u C := fun p => by
    obtain ⟨g, -, -, h⟩ := hC p p.2
    obtain ⟨h1, h2, -⟩ := h.self_of_nhds.1 p.2
    refine ⟨?_, ?_, ?_⟩
    · show u (p : ℂ × ℝ).1 + √(-u (p : ℂ × ℝ).1) ^ 2 = 0
      rw [Real.sq_sqrt (by linarith)]
      ring
    · show (2 * (p : ℂ × ℝ).2 - 1) ^ 2 + √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2) ^ 2 = 1
      rw [Real.sq_sqrt (by nlinarith [h2.1, h2.2])]
      ring
    · have : fold (((p : ℂ × ℝ).1, √(-u (p : ℂ × ℝ).1)), 2 * (p : ℂ × ℝ).2 - 1,
          √(1 - (2 * (p : ℂ × ℝ).2 - 1) ^ 2)) = p := Prod.ext rfl (by simp [fold])
      rw [this]
      exact p.2
  exact ⟨N, hN.of_retract ⟨fun p => ⟨_, hmem p⟩, by fun_prop⟩
    ⟨fun x => ⟨fold x, x.2.2.2⟩,
      (contDiff_fold.continuous.comp continuous_subtype_val).subtype_mk _⟩
    (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (by simp [fold])))⟩

end Supplements.MarkedRegion
