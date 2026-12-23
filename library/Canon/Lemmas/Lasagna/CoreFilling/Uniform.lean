/-
One handle chart for the cores of all cables.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Class

/-!
# One chart for all cables

The flat discs of a handle chart built with the seam correction faded out quadratically stay, over
each point `p` of the disc, within `(1 - ‖p‖)² / 4` of `p`.  These discs about the coordinates of
the strands are disjoint for every cable, so in this one chart the flat cores of every cable have
the class of the fillings by parallel cores.

## Main results

* `Lasagna.IsHandleMaps.exists_handleChart_forall_cores`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The gap between two copy radii is at least the sum of the radii of their discs. -/
theorem sq_add_sq_le_abs_copyRadius_sub {j l : ℕ} (h : j ≠ l) :
    (1 - copyRadius j) ^ 2 / 4 + (1 - copyRadius l) ^ 2 / 4 ≤ |copyRadius j - copyRadius l| := by
  wlog hlt : j < l generalizing j l
  · rw [abs_sub_comm, add_comm]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)
  have key : ∀ n : ℕ, 1 - copyRadius n = 1 / (n + 2 : ℝ) := fun n => by
    unfold copyRadius
    field_simp
    ring
  have hl : (1 : ℝ) / (l + 2) ≤ 1 / (j + 3) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (j : ℝ) + 1 ≤ l := by exact_mod_cast hlt
    linarith
  have hjl : (1 : ℝ) / (l + 2) ≤ 1 / (j + 2) :=
    hl.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hgap : 1 / (j + 2 : ℝ) - 1 / (j + 3) ≥ (1 / (j + 2)) ^ 2 / 2 := by
    rw [ge_iff_le, div_sub_div _ _ (by positivity) (by positivity), div_pow, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ j from j.cast_nonneg]
  rw [key, key, abs_of_nonpos (by linarith [key j, key l])]
  nlinarith [key j, key l, pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (l + 2)) hjl 2]

/-- The discs of radius `(1 - ‖p‖)² / 4` about the coordinates of the strands are disjoint. -/
theorem isSeparatingRadii_sq (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    IsSeparatingRadii k fun a => (1 - ‖a.point‖) ^ 2 / 4 := by
  refine ⟨fun a => div_pos (pow_pos (sub_pos.2 a.norm_point_lt) 2) four_pos, fun a => ?_,
    fun a b hab hne => ?_⟩
  · nlinarith [norm_nonneg a.point, a.norm_point_lt]
  obtain ⟨i, x⟩ := a
  obtain ⟨i', y⟩ := b
  obtain rfl : i = i' := hab
  have hnorm : ∀ n : ℕ, ‖(copyRadius n : ℂ)‖ = copyRadius n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Strand.copyRadius_pos n).le]
  have hhalf : ∀ n : ℕ, 1 / 2 ≤ copyRadius n ∧ copyRadius n < 1 := fun n => by
    unfold copyRadius
    constructor
    · rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    · rw [div_lt_one (by positivity)]; linarith
  rcases x with x | x <;> rcases y with y | y
  · simpa [Strand.point, hnorm, ← Complex.ofReal_sub, Complex.norm_real] using
      sq_add_sq_le_abs_copyRadius_sub (fun e => hne (by rw [Fin.ext e]) : (x : ℕ) ≠ y)
  · simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, hnorm, norm_neg, sub_neg_eq_add,
      ← Complex.ofReal_add]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hhalf x, hhalf y])]
    nlinarith [hhalf x, hhalf y]
  · simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, hnorm, norm_neg, ← neg_add',
      ← Complex.ofReal_add]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hhalf x, hhalf y])]
    nlinarith [hhalf x, hhalf y]
  · simp only [Strand.point, Sum.elim_inr, hnorm, norm_neg, neg_sub_neg, ← Complex.ofReal_sub]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact sq_add_sq_le_abs_copyRadius_sub fun e => hne (by rw [Fin.ext e])

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **One chart for all cables**: a handle chart in which the flat cores of every cable have the
class of its fillings by parallel cores. -/
theorem IsHandleMaps.exists_handleChart_forall_cores (h : IsHandleMaps o T g η) :
    ∃ H : HandleChart o g η T, ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ)
      (C F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      H.IsCores r C → IsCoreFilling g η T F →
      ∀ {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} (d : Fin 1 → ℤ × ℤ)
        (v : ∀ i, A.space (cable T k) (d i)),
        (SkeinModule.mk ⟨1, fun _ => cable T k, C, d, v⟩ : SkeinModule A o _) =
          SkeinModule.mk ⟨1, fun _ => cable T k, F, d, v⟩ := by
  obtain ⟨H, z, hz⟩ := h.exists_handleChart one_pos
  refine ⟨H, fun k r C F hC hF {R} _ {N} {A} d v => ?_⟩
  have hp : ∀ a : Strand k, ‖a.point‖ < 1 := fun a => a.norm_point_lt
  set δ : Strand k → ℝ := fun a => (1 - ‖a.point‖) ^ 2 / 4
  have hδ : IsSeparatingRadii k δ := isSeparatingRadii_sq k
  -- a chart whose flat cores are parallel cores and lie in these discs
  obtain ⟨δ₀, hδ₀⟩ := Strand.exists_separation k
  obtain ⟨ε, hε0, hεδ₀, hεδ⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ₀ ∧ ∀ a, ε ≤ δ a := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ε ≤ δ a :=
      eventually_all.2 fun a => nhdsWithin_le_nhds (Iic_mem_nhds (hδ.1 a))
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ₀ := nhdsWithin_le_nhds (Iic_mem_nhds hδ₀.1)
    obtain ⟨ε, hε, h2, h1⟩ := 
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and (h2.and h1)).exists
    exact ⟨ε, hε, h2, h1⟩
  obtain ⟨H', z', hz'⟩ := h.exists_handleChart hε0
  have hsep : IsSeparating k ε := ⟨hε0, fun a => by linarith [hδ₀.2.1 a],
    fun a b hab hne => by linarith [hδ₀.2.2 a b hab hne]⟩
  obtain ⟨C', hC'⟩ := H'.exists_isCores h k hC.1
  have hprof : IsCoreProfile k fun a => z' a.1 a.point := ⟨ε, hsep,
    fun a => ⟨(hz' a.1 _ (hp a)).1.continuous.continuousOn, (hz' a.1 _ (hp a)).1.contDiffOn⟩,
    fun a w hw => (hz' a.1 _ (hp a)).2.1 w (mem_sphere_zero_iff_norm.1 hw),
    fun a w _ => ((hz' a.1 _ (hp a)).2.2.1 w).2.1⟩
  rw [← h.mk_coreFilling_eq (hC'.isCoreFilling h hprof fun a => (hz' a.1 _ (hp a)).2.2.2) hF d v]
  -- both lie in the discs about the strands
  have hcar : ∀ (K : HandleChart o g η T) (y : Fin m → ℂ → ℂ → ℂ), (∀ a : Strand k,
      (fun w => K a.1 (w, a.point)) '' closedBall (0 : ℂ) 1 =
        (fun w => η a.1 (w, y a.1 a.point w)) '' closedBall (0 : ℂ) 1) →
      K.coreCarrier k r = profileCarrier g η T r fun a => y a.1 a.point := fun K y hy => by
    rw [K.coreCarrier_eq hC.1, profileCarrier]
    congr 1
    ext x
    refine exists_congr fun a => ?_
    rw [hy a]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩
  have hwith : ∀ (y : Fin m → ℂ → ℂ → ℂ), (∀ i p, ‖p‖ < 1 → ContDiff ℝ ∞ (y i p) ∧
      (∀ w, ‖w‖ = 1 → y i p w = p)) →
      (∀ (a : Strand k) w, ‖y a.1 a.point w - a.point‖ < δ a) →
      IsProfileWithin k δ fun a => y a.1 a.point := fun y hy hyd =>
    ⟨fun a => ⟨(hy a.1 _ (hp a)).1.continuous.continuousOn, (hy a.1 _ (hp a)).1.contDiffOn⟩,
      fun a w hw => (hy a.1 _ (hp a)).2 w (mem_sphere_zero_iff_norm.1 hw), fun a w _ => hyd a w⟩
  obtain ⟨ψ, G, hψ, hGb, hGc⟩ := h.exists_isIsotopyTo_carrier_of_within hC.1 hC.2.1 hC'.2.1 hδ
    (hwith z (fun i p hp => ⟨(hz i p hp).1, (hz i p hp).2.1⟩)
      fun a w => ((hz a.1 _ (hp a)).2.2.1 w).2.2)
    (hwith z' (fun i p hp => ⟨(hz' i p hp).1, (hz' i p hp).2.1⟩)
      fun a w => ((hz' a.1 _ (hp a)).2.2.1 w).2.1.trans_le (hεδ a))
    (hC.2.2.1.trans (hcar H z fun a => (hz a.1 _ (hp a)).2.2.2))
    (hC'.2.2.1.trans (hcar H' z' fun a => (hz' a.1 _ (hp a)).2.2.2))
  exact (hψ.mk_eq d v).trans (hC'.mk_eq_of_carrier h hGb (hGc.trans hC'.2.2.1) d v)

end Lasagna

end
