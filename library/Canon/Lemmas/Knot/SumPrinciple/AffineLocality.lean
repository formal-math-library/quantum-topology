/-
Locality of the cut of a knot along a sphere, up to an affine change of parameter.
-/
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong
import Canon.Lemmas.Knot.SumPrinciple.LevelShift
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Braid.ConfLoop

/-!
# Locality of a cut, up to an affine change of parameter

The type of an arc into which a sphere cuts a knot only depends on the knot near that arc
(`Knot.SplitsAlong.of_eqOn`).  Here the second knot may run through the arc at another constant
speed: two closed braids with different numbers of strands that share an arc are parametrised by
the angle around the axis, and run through the arc at speeds whose ratio is the ratio of the
numbers of strands.

## Main statements

* `Knot.exists_reparam_eqOn_affine`: a change of parameter of the circle that is a given affine
  map of slope at most `1` near an interval shorter than a period.
* `Knot.SplitsAlong.reparam`: a cut of a knot is a cut of its reparametrisations.
* `Knot.SplitsAlong.of_eqOn_affine`: locality of the cut for a knot that runs through the arc at
  another constant speed.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- **A change of parameter of the circle that is affine near an interval.**  For an interval
`[a, b]` shorter than a period and a slope `0 < c ≤ 1` there is a lift `ψ` of an
orientation-preserving diffeomorphism of the circle (a smooth map of the line with positive
derivative that commutes with the translation by `2π`) which is the affine map
`t ↦ d + c (t - a)` on a neighbourhood of the interval. -/
theorem exists_reparam_eqOn_affine {a b c : ℝ} (d : ℝ) (hab : a ≤ b)
    (hba : b < a + 2 * Real.pi) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ ε > 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧
      ∀ t ∈ Set.Ioo (a - ε) (b + ε), ψ t = d + c * (t - a) := by
  have hπ := Real.pi_pos
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (a + 2 * Real.pi - b) / 3 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε3 : 3 * ε = a + 2 * Real.pi - b := by rw [hε]; ring
  have hL : ∀ (e t : ℝ), HasDerivAt (fun t : ℝ => e + c * (t - a)) c t := fun e t => by
    simpa using (((hasDerivAt_id t).sub_const a).const_mul c).const_add e
  refine ⟨ε, hε0, ?_⟩
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · exact ⟨fun t => d + 1 * (t - a), by fun_prop, fun t => by rw [(hL d t).deriv]; exact one_pos,
      fun t => by ring, fun t _ => rfl⟩
  -- a monotone interpolation between the affine map and its translate by a period
  have hL₁ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => d + c * (t - 2 * Real.pi - a) + 2 * Real.pi) c t :=
    fun t => by
      simpa using ((((hasDerivAt_id t).sub_const (2 * Real.pi)).sub_const a).const_mul c).const_add
        d |>.add_const (2 * Real.pi)
  obtain ⟨φ, hφ, hφpos, hφ₀, hφ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := b + ε) (b := a - ε + 2 * Real.pi) (by linarith)
    (f₀ := fun t => d + c * (t - a))
    (f₁ := fun t => d + c * (t - 2 * Real.pi - a) + 2 * Real.pi)
    isOpen_univ isOpen_univ (Set.subset_univ _) (Set.subset_univ _)
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => d + c * (t - a)).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => d + c * (t - 2 * Real.pi - a) + 2 * Real.pi).contDiffOn
    (fun t _ => by rw [(hL d t).deriv]; exact hc0) (fun t _ => by rw [(hL₁ t).deriv]; exact hc0)
    (fun t _ => by nlinarith)
  -- the periodic extension of its difference with the affine map
  have hc1'' : (1 - c) ≠ 0 := by linarith
  obtain ⟨Φ, hΦ, hΦper, hΦeq⟩ := Braid.exists_reparam_extension
    (φ := fun θ => (φ (a + θ) - (d + c * (a + θ - a))) / (1 - c))
    (((hφ.comp (contDiff_const.add contDiff_id)).sub (by fun_prop)).div_const _)
    (fun θ hθ => by
      rw [hφ₀ _ (by linarith)]
      simp)
    (fun θ hθ => by
      rw [hφ₁ _ (by linarith)]
      field_simp
      ring)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ t, ψ t = d + c * (t - a) + (1 - c) * Φ (t - a) :=
    ⟨_, fun _ => rfl⟩
  have hψφ : ∀ t ∈ Set.Ico a (a + 2 * Real.pi), ψ t = φ t := fun t ht => by
    rw [hψ, hΦeq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    have h1 : a + (t - a) = t := by ring
    rw [h1]
    field_simp
    ring
  have hper : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi := fun t => by
    have h1 : t + 2 * Real.pi - a = t - a + 2 * Real.pi := by ring
    rw [hψ, hψ, h1, hΦper]
    ring
  have haff : ∀ t ∈ Set.Ioo (a - ε) (b + ε), ψ t = d + c * (t - a) := fun t ht => by
    rcases le_or_gt a t with h | h
    · rw [hψφ t ⟨h, by linarith [ht.2]⟩, hφ₀ t ht.2.le]
    · have h2 := hper t
      rw [hψφ (t + 2 * Real.pi) ⟨by linarith [ht.1], by linarith⟩,
        hφ₁ _ (by linarith [ht.1])] at h2
      linarith
  refine ⟨ψ, ?_, fun t => ?_, hper, haff⟩
  · rw [funext hψ]
    exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => d + c * (t - a)).add
      (contDiff_const.mul (hΦ.comp (contDiff_id.sub contDiff_const)))
  · -- the derivative is that of the affine map near the interval and that of `φ` elsewhere
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t a
    rw [zsmul_eq_mul] at hn
    have hshift := Link.add_int_mul_two_pi_of_add_two_pi hper
    have h1 : ψ = fun x => ψ (x + n * (2 * Real.pi)) - n * (2 * Real.pi) :=
      funext fun x => by rw [hshift x n]; ring
    rw [h1, deriv_sub_const, deriv_comp_add_const]
    rcases lt_or_ge (t + n * (2 * Real.pi)) (b + ε) with h | h
    · have hev : ψ =ᶠ[𝓝 (t + n * (2 * Real.pi))] fun t => d + c * (t - a) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t + n * (2 * Real.pi) ∈ Set.Ioo (a - ε) (b + ε)
          from ⟨by linarith [hn.1], h⟩)] with x hx
        exact haff x hx
      rw [hev.deriv_eq, (hL d _).deriv]
      exact hc0
    · have hev : ψ =ᶠ[𝓝 (t + n * (2 * Real.pi))] φ := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t + n * (2 * Real.pi) ∈
          Set.Ioo a (a + 2 * Real.pi) from ⟨by linarith, hn.2⟩)] with x hx
        exact hψφ x ⟨hx.1.le, hx.2⟩
      rw [hev.deriv_eq]
      exact hφpos _

namespace SplitsAlong

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {j X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- **Cutting a reparametrised knot.**  If a set cuts the knot `j` at the parameters `ψ a` and
`ψ b` into the types `X` and `Y`, it cuts the knot `j ∘ ψ` at `a` and `b` into the same
types. -/
theorem reparam {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ t, 0 < deriv ψ t)
    (hper : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi)
    (h : SplitsAlong S j (ψ a) (ψ b) X Y) :
    SplitsAlong S (j.reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hpos) (fun _ => hper)) a b
      X Y := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨χ, hχ, hχpos, hχper, hψχ, hχψ⟩ := exists_inverse_reparam hψ hpos hper
  have hd : ∀ t, HasDerivAt (fun s => χ (φ s)) (deriv χ (φ t) * deriv φ t) t := fun t =>
    ((hχ.differentiable (by simp) (φ t)).hasDerivAt).comp t
      ((hφ.contDiff.differentiable (by simp) t).hasDerivAt)
  refine ⟨fun s => χ (φ s), j', κ₁, κ₂, τ, ⟨hχ.comp hφ.contDiff, fun t => ?_, fun t => ?_, ?_, ?_⟩,
    fun t => ?_, hτ, h₁, h₂, hκ₁, hκ₂⟩
  · rw [(hd t).deriv]
    exact mul_pos (hχpos _) (hφ.deriv_pos t)
  · rw [hφ.add_two_pi, hχper]
  · rw [hφ.apply_left, hχψ]
  · rw [hφ.apply_right, hχψ]
  · rw [hj', Link.reparam_apply, hψχ]

/-- **Locality, up to an affine change of parameter.**  Let a set with the sum principle cut the
knot `j` at `a` and `b` into the types `X` and `Y`.  Let `j₂` be a knot that runs through the
arc `[a, b]` of `j`, and a little beyond on both sides, `c ≥ 1` times slower, starting at the
parameter `a₂`, and that meets the set only at the ends `a₂` and `a₂ + c (b - a)` of this arc
and their translates.  Then the set cuts `j₂` at these two parameters into the same first type
`X` and some second type. -/
theorem of_eqOn_affine (hS : HasFramedSumPrinciple S) (h : SplitsAlong S j a b X Y)
    {j₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a₂ c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hlen : c * (b - a) < 2 * Real.pi)
    (heq : ∀ t ∈ Set.Ioo (a - ε) (b + ε), j₂ 0 (a₂ + c * (t - a)) = j 0 t)
    (hcross : ∀ t, j₂ 0 t ∈ S →
      ∃ n : ℤ, t = a₂ + n * (2 * Real.pi) ∨ t = a₂ + c * (b - a) + n * (2 * Real.pi)) :
    ∃ Y₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      SplitsAlong S j₂ a₂ (a₂ + c * (b - a)) X Y₂ := by
  have hc0 : 0 < c := by linarith
  have hab := h.lt
  have hcab : 0 < c * (b - a) := mul_pos hc0 (by linarith)
  obtain ⟨δ, hδ, ψ, hψ, hψpos, hψper, hψeq⟩ := exists_reparam_eqOn_affine (a := a₂)
    (b := a₂ + c * (b - a)) (c := c⁻¹) a (by linarith) (by linarith) (inv_pos.2 hc0)
    (inv_le_one_of_one_le₀ hc)
  have hψa : ψ a₂ = a := by
    rw [hψeq a₂ ⟨by linarith, by linarith⟩]
    ring
  have hψb : ψ (a₂ + c * (b - a)) = b := by
    rw [hψeq _ ⟨by linarith, by linarith⟩]
    field_simp
    ring
  have h' : SplitsAlong S (j.reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
      (fun _ => hψper)) a₂ (a₂ + c * (b - a)) X Y :=
    reparam hψ hψpos hψper (by rw [hψa, hψb]; exact h)
  refine h'.of_eqOn hS (ε := min δ (c * ε)) (lt_min hδ (mul_pos hc0 hε)) (fun t ht => ?_) hcross
  have ht1 : a₂ - δ < t := lt_of_le_of_lt (by linarith [min_le_left δ (c * ε)]) ht.1
  have ht2 : t < a₂ + c * (b - a) + δ := lt_of_lt_of_le ht.2 (by linarith [min_le_left δ (c * ε)])
  have ht3 : a₂ - c * ε < t := lt_of_le_of_lt (by linarith [min_le_right δ (c * ε)]) ht.1
  have ht4 : t < a₂ + c * (b - a) + c * ε :=
    lt_of_lt_of_le ht.2 (by linarith [min_le_right δ (c * ε)])
  rw [Link.reparam_apply, hψeq t ⟨ht1, ht2⟩]
  have hmem : a + c⁻¹ * (t - a₂) ∈ Set.Ioo (a - ε) (b + ε) := by
    constructor
    · have : -ε < c⁻¹ * (t - a₂) := by
        rw [lt_inv_mul_iff₀ hc0]
        linarith
      linarith
    · have : c⁻¹ * (t - a₂) < b - a + ε := by
        rw [inv_mul_lt_iff₀ hc0]
        linarith
      linarith
  rw [← heq _ hmem]
  congr 1
  field_simp
  ring

end SplitsAlong

end Knot
