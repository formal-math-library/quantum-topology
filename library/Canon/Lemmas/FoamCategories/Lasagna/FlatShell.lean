/-
Shells over link cobordisms at height zero.
-/
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Lemmas.FoamCategories.Lasagna.ShellOrientation
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell

/-!
# Shells over flat cobordisms

A link cobordism all of whose levels lie in the plane `x₂ = 0` is nowhere tangent to the vertical
direction.  So it has a shell between the vertically framed copies of its two links in the sphere.
If it is connected and has an end at the top, the shell is oriented by it up to isotopy.

## Main results

* `Knot.LinkCobordism.isotopicB_of_isPreconnected`: a connected surface with an end at the top has
  one orientation.
* `FoamCat.exists_isOrientedShellOver_of_flat`: the shell over a flat connected cobordism.
* `FoamCat.RoundCircle.exists_isOrientedShellOver_cap`: the shell over the cap.
-/

open scoped Manifold ContDiff Topology
open Filter Knot Lasagna Set

noncomputable section

namespace Knot.LinkCobordism

variable {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Two cobordisms with the same connected set of points, which reaches the top, have the same
orientation, so they are isotopic. -/
theorem isotopicB_of_isPreconnected {S T : LinkCobordism L M} (h : T.carrier = S.carrier)
    (hS : IsPreconnected S.carrier) (j : Fin m) : T.IsotopicB S := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  obtain ⟨ε', hε', hb'⟩ := T.top'
  have hj : (M j 0, 1) ∈ S.carrier :=
    ((hb 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨j, 0, rfl⟩)
  have htop : orientationTurn S.carrier S.coframe T.coframe (M j 0, 1) = false :=
    orientationTurn_turnCoframe S.exists_chart' hj
      (((hb' 1 (by linarith)).2 j 0).trans ((hb 1 (by linarith)).2 j 0).symm)
  have hturn : ∀ p ∈ S.carrier, orientationTurn S.carrier S.coframe T.coframe p =
      orientationTurn S.carrier S.coframe S.coframe p := fun p hp =>
    ((hS.constant (continuousOn_orientationTurn S.exists_chart' (T.exists_chart_of_carrier h))
      hp hj).trans htop).trans (orientationTurn_turnCoframe S.exists_chart' hp rfl).symm
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (image_id _).trans h, fun V φ hφ => ?_⟩
  exact (h ▸ hφ : IsPositiveChart S.carrier T.coframe V φ).of_orientationTurn_eq S.exists_chart'
    (T.exists_chart_of_carrier h) S.exists_chart' hturn

end Knot.LinkCobordism

namespace FoamCat

/-- A cobordism at height zero has a shell between the vertically framed links. -/
theorem exists_isShellOver_of_flat {n m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (S : LinkCobordism L M) (hS : ∀ q ∈ S.carrier, q.1 2 = 0) {K K' : SphereLink}
    (hK : IsVerticalLink K L) (hK' : IsVerticalLink K' M) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => K) K', E.IsShellOver S := by
  refine exists_isShellOver_of_field S hK.1 hK'.1
    (ν := fun _ => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ), 0)) isOpen_univ (subset_univ _)
    contDiffOn_const ?_ ?_ ?_
  · rintro V χ hχ q hq - ⟨v, hv⟩
    let π₂ : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    have h0 : (fun x => π₂ (χ x)) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hχ.isOpen.mem_nhds hq] with x hx using hS _ (hχ.mapsTo hx)
    have h1 : π₂ (fderiv ℝ χ q v) = 0 := by
      have h2 := (π₂.hasFDerivAt.comp q (hχ.differentiableAt hq).hasFDerivAt).fderiv
      exact DFunLike.congr_fun (h2.symm.trans (h0.fderiv_eq.trans (fderiv_const_apply 0))) v
    rw [show fderiv ℝ χ q v = _ from hv] at h1
    simp [π₂] at h1
  · intro v hv
    rw [hK.2] at hv
    obtain ⟨i, t, rfl⟩ := hv
    exact ⟨L i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl, rfl⟩
  · intro v hv
    rw [hK'.2] at hv
    obtain ⟨i, t, rfl⟩ := hv
    exact ⟨M i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl, rfl⟩

/-- **The shell over a flat connected cobordism** that reaches the top. -/
theorem exists_isOrientedShellOver_of_flat {n m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (S : LinkCobordism L M) (hS : ∀ q ∈ S.carrier, q.1 2 = 0) (hc : IsPreconnected S.carrier)
    (j : Fin m) {K K' : SphereLink} (hK : IsVerticalLink K L) (hK' : IsVerticalLink K' M) :
    ∃ (E : Lasagna.Diagram (fun _ : Unit => K) K') (T : LinkCobordism L M),
      T.IsotopicB S ∧ IsOrientedShellOver E T := by
  obtain ⟨E, hE⟩ := exists_isShellOver_of_flat S hS hK hK'
  obtain ⟨T, hT, hET⟩ := exists_isOrientedShellOver hK hK' hE
  exact ⟨E, T, LinkCobordism.isotopicB_of_isPreconnected hT hc j, hET⟩

namespace RoundCircle

/-- The cap is connected. -/
theorem isPreconnected_cap : IsPreconnected cap.carrier := by
  have h : cap.carrier = (fun p : ℝ × ℝ => ((√(capProfile p.1) * Real.cos p.2) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + (√(capProfile p.1) * Real.sin p.2) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ), p.1)) '' (Ici (1 / 2) ×ˢ univ) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨h2, h⟩
      have ht : 1 / 2 ≤ t := by
        by_contra hlt
        have := capProfile_neg (not_le.1 hlt)
        have h' : x 0 ^ 2 + x 1 ^ 2 = capProfile t := h
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hn : √(capProfile t) = ‖(⟨x 0, x 1⟩ : ℂ)‖ := by
        rw [← h, Complex.norm_def, Complex.normSq_mk, sq, sq]
      refine ⟨(t, Complex.arg ⟨x 0, x 1⟩), ⟨ht, mem_univ _⟩, Prod.ext ?_ rfl⟩
      change (√(capProfile t) * Real.cos _) • _ + (√(capProfile t) * Real.sin _) • _ = x
      rw [hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      exact eq_of_apply_two_eq_zero h2
    · rintro ⟨⟨s, θ⟩, ⟨hs, -⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      have hs' : 0 ≤ capProfile s := by
        rcases (show 1 / 2 ≤ s from hs).eq_or_lt with rfl | h
        · rw [capProfile_of_le (by norm_num)]
          norm_num
        · exact (capProfile_pos h).le
      refine ⟨by simp, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      simp only [Fin.isValue, one_ne_zero, zero_ne_one, if_true, if_false, mul_one, mul_zero,
        add_zero, zero_add]
      rw [mul_pow, mul_pow, Real.sq_sqrt hs', ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [h]
  refine ((convex_Ici _).prod convex_univ).isPreconnected.image _ (Continuous.continuousOn ?_)
  have := contDiff_capProfile.continuous
  fun_prop

/-- **The shell over the cap**, between the empty link and the vertically framed circle. -/
theorem exists_isOrientedShellOver_cap {K K' : SphereLink} (hK : IsVerticalLink K source.link)
    (hK' : IsVerticalLink K' target.link) :
    ∃ (E : Lasagna.Diagram (fun _ : Unit => K) K') (S : LinkCobordism source.link target.link),
      S.IsotopicB cap ∧ IsOrientedShellOver E S :=
  exists_isOrientedShellOver_of_flat cap (fun _ h => h.1) isPreconnected_cap (0 : Fin 1) hK hK'

end RoundCircle

end FoamCat

end
