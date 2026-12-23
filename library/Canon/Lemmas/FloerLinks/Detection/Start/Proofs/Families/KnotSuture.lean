/-
Lemmas only: the suture of the thick surface of a knot is a knot of its class, turning one way.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.ZeroLink
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface
import Canon.Lemmas.GordonLitherland.LineLink
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# The suture of the thick surface of a knot

The suture of a thick surface is cut out transversely, so it is the image of a regularly
parametrised knot.  Its image gives the class up to the direction, which is then chosen, and the
tangent with the two gradients makes a frame of constant sense.

## Main results

* `FloerLinks.Detection.IsThickSurface.exists_turned_suture`
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {H S : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- Where two smooth functions vanish and are transverse, their common zeros are a line in a
chart. -/
theorem exists_lineChart_zeros (hH : ContDiff ℝ ∞ H) (hS : ContDiff ℝ ∞ S)
    {p : EuclideanSpace ℝ (Fin 3)} (h : Surjective (fderiv ℝ (fun y => (H y, S y)) p)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source ∧
      ∀ q ∈ φ.source, (q ∈ {x | H x = 0 ∧ S x = 0} ↔ φ q 0 = 0 ∧ φ q 1 = 0) := by
  rw [(hH.differentiable (by simp) p).fderiv_prodMk (hS.differentiable (by simp) p)] at h
  obtain ⟨v, hv⟩ := h (1, 0)
  obtain ⟨w, hw⟩ := h (0, 1)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv hw
  obtain ⟨φ, hφ, hp, -, hco⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv isOpen_univ
    (mem_univ p) hH.contMDiff.contMDiffOn hS.contMDiff.contMDiffOn (v := v) (w := w)
    (by rw [mfderiv_eq_fderiv]; exact hv.1.trans_ne (one_ne_zero (α := ℝ)))
    (by rw [mfderiv_eq_fderiv]; exact hw.1)
    (by rw [mfderiv_eq_fderiv]; exact hw.2.trans_ne (one_ne_zero (α := ℝ)))
  refine ⟨φ, hφ, hp, fun q hq => ?_⟩
  rw [(hco q hq).1, (hco q hq).2]
  rfl

/-- **The suture as a knot.**  The suture of the thick surface of a knot is the image of a knot of
the same class, along which the two differentials turn in one sense. -/
theorem IsThickSurface.exists_turned_suture
    {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {height sign : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsThickSurface ⟨k.toPeriodOne, rfl⟩ height sign) :
    ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (σ : ℝ), σ ≠ 0 ∧ L'.IsotopicB k ∧
      (⋃ i, range (L' i)) = {x | height x = 0 ∧ sign x = 0} ∧
      ∀ i t v w, 0 < σ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![deriv (L' i) t, v, w] →
        0 < fderiv ℝ height (L' i t) v * fderiv ℝ sign (L' i t) w -
          fderiv ℝ height (L' i t) w * fderiv ℝ sign (L' i t) v := by
  have hH := h.contDiff_height
  have hS := h.contDiff_sign
  obtain ⟨γ, hγ, -, hrange, hiso⟩ := h.exists_suture
  obtain ⟨m, c, hc⟩ := Knot.GordonLitherland.exists_link_of_lineCharts
    (K := {x | height x = 0 ∧ sign x = 0})
    (hrange ▸ isCompact_range hγ.continuous) fun p hp =>
      exists_lineChart_zeros hH hS (h.transverse p hp.1 hp.2)
  -- a single component
  obtain rfl : m = 1 := by
    obtain ⟨j, hj⟩ := c.exists_subset_range_of_subset_carrier
      (isPreconnected_range hγ.continuous) (range_nonempty _) (hc.symm ▸ hrange.le)
    rw [hrange, ← hc] at hj
    have hone : ∀ i, i = j := fun i => by
      obtain ⟨s, hs⟩ := hj (Knot.Link.mem_carrier.2 ⟨i, 0, rfl⟩)
      exact ((c.injective hs).1).symm
    have : Subsingleton (Fin m) := ⟨fun a b => (hone a).trans (hone b).symm⟩
    have h1 : m ≤ 1 := by simpa using (Fintype.card_le_one_iff_subsingleton (α := Fin m)).2 this
    have h2 : 0 < m := j.pos
    omega
  -- of the class of the knot, after choosing the direction
  have hclass : c.IsotopicB k ∨ c.reverse.IsotopicB k := by
    refine Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere ?_
    rw [← Knot.Link.sphereImage_toPeriodOne, ← Knot.Link.sphereImage_toPeriodOne]
    rw [range_comp' toSphereThree γ, hrange, ← hc, ← Knot.Link.image_toPeriodOne c] at hiso
    exact hiso.symm
  obtain ⟨L', hLc, hLiso⟩ : ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L'.carrier = c.carrier ∧ L'.IsotopicB k := by
    rcases hclass with h' | h'
    · exact ⟨c, rfl, h'⟩
    · exact ⟨c.reverse, Knot.Link.carrier_reverse c, h'⟩
  have hcar : (⋃ i, range (L' i)) = {x | height x = 0 ∧ sign x = 0} := hLc.trans hc
  have hon : ∀ i t, height (L' i t) = 0 ∧ sign (L' i t) = 0 := fun i t =>
    hcar.le (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hL : ∀ i, ContDiff ℝ ∞ (L' i) := L'.contDiff
  have hkill : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q → ∀ i,
      (∀ t, Q (L' i t) = 0) → ∀ t, fderiv ℝ Q (L' i t) (deriv (L' i) t) = 0 :=
    fun {Q} hQ i hz t => by
    have hd := (hQ.differentiable (by simp) (L' i t)).hasFDerivAt.comp_hasDerivAt t
      ((hL i).differentiable (by simp) t).hasDerivAt
    rw [show Q ∘ L' i = fun _ => (0 : ℝ) from funext hz] at hd
    exact hd.unique (hasDerivAt_const t 0)
  have hsur : ∀ i t, Surjective fun v =>
      (fderiv ℝ height (L' i t) v, fderiv ℝ sign (L' i t) v) := fun i t => by
    have := h.transverse _ (hon i t).1 (hon i t).2
    rwa [(hH.differentiable (by simp) (L' i t)).fderiv_prodMk
      (hS.differentiable (by simp) (L' i t))] at this
  -- the sense of turning
  let d := fun t => tripleDet (deriv (L' 0) t) (formVector (fderiv ℝ height (L' 0 t)))
    (formVector (fderiv ℝ sign (L' 0 t)))
  have hd0 : ∀ t, d t ≠ 0 := fun t =>
    tripleDet_formVector_ne_zero (hkill hH 0 (fun s => (hon 0 s).1) t)
      (hkill hS 0 (fun s => (hon 0 s).2) t) (L'.deriv_ne_zero 0 t) (hsur 0 t)
  have hvec : ∀ {Q : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ ∞ Q →
      Continuous fun t => formVector (fderiv ℝ Q (L' 0 t)) := fun {Q} hQ =>
    (contDiff_formVector (H := fun _ => Q) (hQ.comp contDiff_snd)).continuous.comp
      (continuous_const.prodMk (hL 0).continuous : Continuous fun t => ((0 : ℝ), L' 0 t))
  have hdc : Continuous d :=
    continuous_tripleDet ((hL 0).continuous_deriv (by simp)) (hvec hH) (hvec hS)
  refine ⟨L', d 0, hd0 0, hLiso, hcar, fun i t v w hvw => ?_⟩
  obtain rfl := Fin.fin_one_eq_zero i
  refine formPair_pos_of_turning (hkill hH 0 (fun s => (hon 0 s).1) t)
    (hkill hS 0 (fun s => (hon 0 s).2) t) ?_ hvw
  by_contra hle
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
    (hdc.const_mul (d 0)).continuousOn
    (show (0 : ℝ) ∈ Icc (d 0 * d t) (d 0 * d 0) from ⟨not_lt.1 hle, mul_self_nonneg _⟩)
  exact hd0 u ((mul_eq_zero.1 hu).resolve_left (hd0 0))

end FloerLinks.Detection

end
