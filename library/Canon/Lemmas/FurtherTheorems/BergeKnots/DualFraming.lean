/-
The framing of the surgery that undoes a surgery on a knot.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.UnitFramedBracket

/-!
# The framing of the dual knot

A surgery on a knot framed by the parallel of a tube is undone by an integral surgery on the dual
knot.  The parallel of the dual knot that frames it is the reversed meridian of the old knot, and
the meridian of the dual knot is the parallel of the old knot.  So, if the framing of the old knot
is `k`, the framing of the dual knot is `-1 / k`.

## Main results

* `FurtherTheorems.BergeKnots.exists_dual_framing`: the dual knot with the tube of the surgery back.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BergeKnots

open Manifold3 Knot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Link (𝓡 3) Y 1} {T : Tube K}
  {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- **The framing of the dual knot.**  Let the tube `T` of a knot have the framing `k`.  The surgery
framed by the parallel of `T` is undone by a surgery framed by the parallel of a tube of the dual
knot, and the meridian of this tube is homologous to `-k` times its parallel. -/
theorem exists_dual_framing (hg : IsSurgeryMap oY T ![0] ![1] oM g) {k : ℤ}
    (hk : T.HasFraming 0 k) :
    ∃ (_ : T2Space M) (C : Link (𝓡 3) M 1) (U : Tube C), C.carrier = (g '' K.carrierᶜ)ᶜ ∧
      U.meridianHomology 0 = U.parallelHomology 0 ^ (-k) ∧
        IsOrientedDehnSurgery oM U ![0] ![1] oY := by
  obtain ⟨hM, hT, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  obtain ⟨C, T', e', hT', he', hes', heo', hcov', -, hglue'⟩ :=
    SurgeryData.exists_dual he hes heo hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
    hglue (K := C) fun i t => by rw [← T'.core, hT']
  have hs : IsOrientedDehnSurgery oM T' s (-![1]) oY := by
    refine ⟨inferInstance, fun i => by rw [show T' i = h i from funext (hT' i)]; exact hho i, e',
      fun i => T i, -r, ![0], he', hes', heo', fun i => T.contMDiff_self i, hT, hcov', fun i => ?_,
      hglue'⟩
    simp only [Pi.neg_apply]
    linear_combination hdet i
  have hr0 : r 0 = -1 := by simpa [neg_eq_iff_eq_neg] using hdet 0
  -- the complement of the knot as the complement of the dual knot
  have hK : ∀ y ∈ (range (K 0))ᶜ, y ∈ K.complement := fun y hy => by
    rwa [← Link.carrier_eq_range] at hy
  have hC : ∀ y ∈ (range (K 0))ᶜ, g y ∈ (range (C 0))ᶜ := fun y hy => by
    rw [← Link.carrier_eq_range]
    exact hr.subset ⟨⟨y, hK y hy⟩, rfl⟩
  let G : C(↥(range (K 0))ᶜ, ↥(range (C 0))ᶜ) := ⟨fun y => ⟨g y, hC y y.2⟩, (he.continuous.comp
    (f := fun y : ↥(range (K 0))ᶜ => (⟨y, hK y y.2⟩ : K.complement)) (by fun_prop)).subtype_mk _⟩
  refine ⟨hM, C, T'.twist (-s), ?_, ?_, ?_⟩
  · have h1 : g '' K.carrierᶜ = C.carrierᶜ := (image_eq_range g K.carrierᶜ).trans hr
    rw [h1, compl_compl]
  · have key : ∀ (y : ↥(range (C 0))ᶜ) (_ : y = G (T.framingBase 0)) (m l : Path y y),
        (∀ t, m t = G (T.parallelLoop 0 t)) → (∀ t, l t = G ((T.meridianLoop 0).symm t)) →
        Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) =
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ^ (-k) := by
      rintro _ rfl m l hm hl
      obtain rfl : m = (T.parallelLoop 0).map G.continuous := Path.ext (funext hm)
      obtain rfl : l = ((T.meridianLoop 0).map G.continuous).symm := Path.ext (funext hl)
      have h1 := congrArg (Abelianization.map (FundamentalGroup.map G (T.framingBase 0))) hk
      rw [map_zpow] at h1
      refine h1.trans ?_
      rw [zpow_neg, ← inv_zpow, ← map_inv]
      exact congrArg (fun x => Abelianization.of x ^ k) (inv_inv (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((T.meridianLoop 0).map G.continuous)))).symm
    have hU : ∀ t w, T'.twist (-s) 0 (t, w) = h 0 (t, Complex.exp (-(s 0 * t) * Complex.I) * w) :=
      fun t w => by
        change T' 0 (Tube.twistMap (-s 0) (t, w)) = _
        rw [hT', Tube.twistMap]
        push_cast
        ring_nf
    refine key _ ?_ (Tube.meridianLoop _ 0) (Tube.parallelLoop _ 0) (fun t => ?_) fun t => ?_
    · refine Subtype.ext ((hU _ _).trans ((hglue 0 ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
        0 0 0 (by simp)).trans ?_).symm)
      simp
    · refine Subtype.ext ((hU _ _).trans ((hglue 0 ⟨T 0 (2 * Real.pi * t, 1),
        T.mem_complement 0 _ one_ne_zero⟩ 0 0 (2 * Real.pi * t) (by simp)).trans ?_).symm)
      simp
    · refine Subtype.ext ((hU _ _).trans ((hglue 0 ⟨T 0 (0, Complex.exp (2 * Real.pi *
        (unitInterval.symm t : ℝ) * Complex.I)), T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩
        (2 * Real.pi * t) 0 (-(s 0 * (2 * Real.pi * t))) ?_).trans ?_).symm)
      · refine congrArg (T 0) (Prod.ext (by simp) ?_)
        rw [hr0, unitInterval.coe_symm_eq, show 2 * (Real.pi : ℂ) * ((1 - (t : ℝ) : ℝ) : ℂ) *
          Complex.I = 2 * Real.pi * Complex.I + -(2 * Real.pi * t * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I]
        simp
      · simp
  · refine (IsOrientedDehnSurgery.twist (k := -s) (p := ![0]) (q := -![1]) ?_).neg_coefficients
      fun i => Or.inr (by fin_cases i; simp)
    convert hs using 1
    exact funext fun i => by fin_cases i; simp

end FurtherTheorems.BergeKnots

end
