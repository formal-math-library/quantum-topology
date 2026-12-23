/-
A limit of tautological maps as a map of the closed disc.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BaseRay
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitEdge
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitEnds

/-!
# The limit on the closed disc

A limit of tautological maps tends to generators at the two ends of the strip, so it is a map of
the closed disc.  The twist does nothing near the points of these generators, far down and far up,
and no point of the limit lies on the ray of the basepoint.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.exists_disc`: the map of the disc.
* `BorderedFloer.Isotopy.IsLimitMap.notMem_baseRay`: the basepoint is avoided.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}

namespace IsLimitMap

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **The limit is a map of the disc**, with generators at `∓i`. -/
theorem exists_disc (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ (x y : H.Generator)
      (wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      (∀ p ∈ closedStrip, stripForm wW p = W p) ∧
      ((SymmetricProductSpace.points (diskExtension wW (-Complex.I))).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension wW (-Complex.I)) ↔ a ∈ x.1) ∧
      ((SymmetricProductSpace.points (diskExtension wW Complex.I)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (diskExtension wW Complex.I) ↔ a ∈ y.1) ∧
      (∀ a ∈ x.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.bot z b = b) ∧
      ∀ a ∈ y.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.top z b = b := by
  have hbot : ∀ R : ℝ, ∀ᶠ s in (atBot : Filter ℝ), R ≤ |s| := fun R =>
    (eventually_le_atBot (-R)).mono fun s hs => (le_neg_of_le_neg hs).trans (neg_le_abs s)
  have htop : ∀ R : ℝ, ∀ᶠ s in (atTop : Filter ℝ), R ≤ |s| := fun R =>
    (eventually_ge_atTop R).mono fun s hs => hs.trans (le_abs_self s)
  obtain ⟨x, Qm, hxn, hx, hQm, hxT⟩ := h.exists_end hJ hbot fun t ht => by
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 ht
    exact ⟨Iic R, Iic_mem_atBot R, hR, isPreconnected_Iic⟩
  obtain ⟨y, Qp, hyn, hy, hQp, hyT⟩ := h.exists_end hJ htop fun t ht => by
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
    exact ⟨Ici R, Ici_mem_atTop R, hR, isPreconnected_Ici⟩
  set S : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1}
  set f : ℂ → SymmetricProductSpace H.Surface H.genus := fun z => W (z.re, z.im)
  have hmap : ∀ l : Filter ℝ, Tendsto (fun z : ℂ => (z.re, z.im)) (comap Complex.im l ⊓ 𝓟 S)
      (comap Prod.snd l ⊓ 𝓟 closedStrip) := fun l => by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact (tendsto_comap (f := Complex.im) (x := l)).mono_left inf_le_left
    · exact mem_inf_of_right fun z hz => ⟨hz, mem_univ _⟩
  obtain ⟨U, hUm, hU0, hUp, hU⟩ := exists_continuousMap_of_ends (f := f) (x := Qm) (v := Qp)
    (y := f 0) (h.continuousOn_plane.mono sdiff_subset) (hQm.comp (hmap atBot))
    (hQp.comp (hmap atTop))
    (((h.continuousOn_plane 0 (by simp)).mono sdiff_subset).tendsto)
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨x, y, U, fun p hp => ?_, ?_, ?_, fun a ha => (hxT a ha).mono fun b hb z => ?_,
    fun a ha => (hyT a ha).mono fun b hb z => ?_⟩
  · have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
    have hmem := StripDisc.stripMap_mem_closedBall hre
    have hE := exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
    rw [stripForm, diskExtension, dif_pos hmem]
    by_cases h0 : (p.1 : ℂ) + p.2 * Complex.I = 0
    · rw [hU0 _ (show stripMap _ = -1 by rw [h0]; exact stripMap_zero_eq)]
      have h1 : p.1 = 0 := by simpa using congrArg Complex.re h0
      have h2 : p.2 = 0 := by simpa using congrArg Complex.im h0
      show W ((0 : ℂ).re, (0 : ℂ).im) = W p
      rw [Complex.zero_re, Complex.zero_im, show p = (0, 0) from Prod.ext h1 h2]
    · rw [hU _ (stripMap_ne_neg_I hE) (fun e => h0 ((stripMap_eq_neg_one_iff hre).1 e))
        (stripMap_ne_I hre), stripInv_stripMap hre]
      simp [f]
  · rw [StripDisc.diskExtension_apply hnI, hUm ⟨_, hnI⟩ rfl]
    exact ⟨hxn, hx⟩
  · rw [StripDisc.diskExtension_apply hI, hUp ⟨_, hI⟩ rfl]
    exact ⟨hyn, hy⟩
  · obtain ⟨s, hs, hs'⟩ := (hb.and (eventually_le_atBot (-H.twist.height))).exists
    have := hs (z.re + s * Complex.I) (by simp)
    rw [H.twist.apply_eq_bot (by simpa using hs')] at this
    simpa [Twist.bot, Twist.slice] using this
  · obtain ⟨s, hs, hs'⟩ := (hb.and (eventually_ge_atTop H.twist.height)).exists
    have := hs (z.re + s * Complex.I) (by simp)
    rw [H.twist.apply_eq_top (by simpa using hs')] at this
    simpa [Twist.top, Twist.slice] using this

/-- **The ray of the basepoint is avoided.**  The late curves miss a common neighbourhood of it. -/
theorem notMem_baseRay (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) {a : H.Surface} (ha : a ∈ SymmetricProductSpace.points (W p)) :
    a ∉ H.baseRay := by
  obtain ⟨D, r, -, hcur⟩ := h.curves
  have hbase : IsOpen D.twisted.baseComponent := D.twisted.isOpen_baseComponent
  set K : Set (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk '' {P | ∀ i, P i ∈ D.twisted.baseComponentᶜ}
  have hK : IsClosed K := by
    refine SymmetricProductSpace.isClosedMap_mk _ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => hbase.isClosed_compl.preimage (continuous_apply i)
  obtain ⟨P, hP, hPW⟩ := hK.mem_of_tendsto (h.tendsto_point hp) (.of_forall fun n => by
    obtain ⟨x, y, ρs, X, _, _, Pm, Pp, E, u, v, m, hc, -, -, hT⟩ := hcur n
    obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (stripForm (w n) p)
    refine ⟨P, fun i => ?_, hP⟩
    have hi : P i ∈ SymmetricProductSpace.points (stripForm (w n) p) :=
      hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩
    rw [hT.unique hw', hpts p hp.1] at hi
    obtain ⟨q, -, -, hu⟩ := hi
    exact hu ▸ (isSimpleCurve_of_isCurve hc).notMem_baseComponent hJ q)
  rw [← hPW, SymmetricProductSpace.mem_points_mk] at ha
  obtain ⟨i, rfl⟩ := ha
  exact fun hr => hP i (D.twisted.baseRay_subset hr)

end IsLimitMap

end BorderedFloer.Isotopy

end
