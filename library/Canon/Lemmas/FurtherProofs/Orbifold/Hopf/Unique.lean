/-
The bundle of a Hopf map is determined by the map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift

/-!
# The bundle of a Hopf map is determined by the map

Two Hopf bundles over parts of a manifold with the same Hopf map are the same where the parts meet.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_frame_of_sq_eq`: frames for given
  values of the square roots.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.isCovered`: maps of the manifolds which
  respect the Hopf maps are covered by isomorphisms of the bundles.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ}

/-- Roots of opposite sign. -/
theorem rootSign_mul {a : ℤˣ} {u : ℂ} (h : a = 1 ∨ u ≠ 0) :
    rootSign ((a : ℤ) * u) = a * rootSign u := by
  obtain rfl | rfl := Int.units_eq_one_or a
  · simp
  · have hu : u ≠ 0 := h.resolve_left (by decide)
    have h1 : (0 < -u.re ∨ -u.re = 0 ∧ 0 ≤ -u.im) ↔ ¬(0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im) := by
      rcases lt_trichotomy u.re 0 with h2 | h2 | h2
      · simp [h2, h2.le, h2.ne]
      · have h3 : u.im ≠ 0 := fun h3 => hu (Complex.ext h2 h3)
        simp [h2, lt_iff_le_and_ne, h3]
      · simp [h2, h2.le, h2.ne']
    simp only [rootSign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Complex.neg_re, Complex.neg_im, h1]
    split_ifs <;> simp_all

/-- **The frames of a Hopf bundle** near a point, for any given values of the square roots. -/
theorem QuaternionBundle.IsHopfBy.exists_frame_of_sq_eq {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {T : MetricFrame I X n} {F : QuaternionBundle T} {ψ : X → ℂ × ℂ}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfBy ψ U) {x : X} {c : ℂ × ℂ}
    (hc : (c.1 ^ 2, c.2 ^ 2) = ψ x) : ∃ W r, ∃ V : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], lift x ∈ W ∧
      IsRoot I ψ W r ∧ (∀ p, ∀ y ∈ W, F.cover.IsSmoothAt (fun z => V z p) y) ∧
        (∀ y ∈ W, y ∈ insert (lift x) regular →
          V y = (signTurn (rootSign (r y).1) (rootSign (r y).2)).trans (U (proj y))) ∧
            r (lift x) = c := by
  obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := hF.exists_frame x
  have h1 := (hr.sq_eq hx).trans ((congrArg ψ (proj_lift x)).trans hc.symm)
  have key {u v : ℂ} (h : u ^ 2 = v ^ 2) : ∃ a : ℤˣ, (a = 1 ∨ u ≠ 0) ∧ (a : ℤ) * u = v := by
    obtain rfl | h1 := sq_eq_sq_iff_eq_or_eq_neg.1 h
    · exact ⟨1, .inl rfl, by simp⟩
    · obtain rfl | h0 := eq_or_ne v 0
      · exact ⟨1, .inl rfl, by simpa using h1⟩
      · exact ⟨-1, .inr (h1 ▸ neg_ne_zero.2 h0), by simp [h1]⟩
  obtain ⟨a, ha, hac⟩ := key (congrArg Prod.fst h1)
  obtain ⟨b, hb, hbc⟩ := key (congrArg Prod.snd h1)
  have hsq (a : ℤˣ) : ((a : ℤ) : ℂ) ^ 2 = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or a <;> simp
  have hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => (((a : ℤ) : ℂ) * p.1, ((b : ℤ) : ℂ) * p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hO : IsOpen {p : ℂ × ℂ | (a = 1 ∨ p.1 ≠ 0) ∧ (b = 1 ∨ p.2 ≠ 0)} :=
    (isOpen_const.union (isOpen_ne_fun continuous_fst continuous_const)).inter
      (isOpen_const.union (isOpen_ne_fun continuous_snd continuous_const))
  refine ⟨W ∩ r ⁻¹' {p | (a = 1 ∨ p.1 ≠ 0) ∧ (b = 1 ∨ p.2 ≠ 0)},
    fun y => ((a : ℤ) * (r y).1, (b : ℤ) * (r y).2), fun y => (signTurn a b).trans (V y),
    ⟨hx, ha, hb⟩, ⟨hr.contMDiffOn.continuousOn.isOpen_inter_preimage hr.isOpen hO,
      hg.contMDiff.comp_contMDiffOn (hr.contMDiffOn.mono inter_subset_left), fun hy => ?_⟩,
    fun p y hy => hV _ y hy.1, fun y hy hyr => ?_, Prod.ext hac hbc⟩
  · rw [← hr.sq_eq hy.1, mul_pow, mul_pow, hsq, hsq, one_mul, one_mul]
  · refine LinearIsometryEquiv.ext fun p => ?_
    rw [LinearIsometryEquiv.trans_apply, hVU y hy.1 hyr, rootSign_mul hy.2.1, rootSign_mul hy.2.2,
      LinearIsometryEquiv.trans_apply, signTurn_signTurn, mul_comm, mul_comm _ b]
    rfl

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [OrbifoldSpace I' M'] {ψ' : M' → ℂ × ℂ}
  {j : OpenPartialHomeomorph M' M}

/-- **The bundle is determined by the map.** -/
theorem QuaternionBundle.IsHopfBy.isCovered (hψ : IsHopfMap I ψ) (h : IsHopfSpace I ψ)
    (h' : IsHopfSpace I' ψ') {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U U'} (hF' : F'.IsHopfBy ψ' U')
    (hF : F.IsHopfBy ψ U) (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) (hψ' : ∀ x ∈ j.source, ψ (j x) = ψ' x) :
    F'.IsCovered F.toMetricBundle j fun x => (U' x).symm.trans (U (j x)) := by
  intro x hx
  obtain ⟨W', r', V', hxW', hr', hV', hVU'⟩ := hF'.exists_frame x
  obtain ⟨W, r, V, hxW, hr, hV, hVU, hrx⟩ := hF.exists_frame_of_sq_eq (x := j x)
    (c := r' (lift x)) (by rw [hψ' x hx, hr'.sq_eq hxW', proj_lift])
  obtain ⟨e, he, her⟩ := IsHopfSpace.exists_isLift hψ h h' hj hj' hψ' hx hr hr' hxW hxW' hrx
  have hO : IsOpen (e.source ∩ e ⁻¹' W ∩ W') := (e.isOpen_inter_preimage hr.isOpen).inter hr'.isOpen
  refine ⟨e.restrOpen _ hO, fun y => (V' y).symm.trans (V (e y)),
    he.restr hO ⟨⟨he.lift_mem_source, by rwa [mem_preimage, he.apply_lift]⟩, hxW'⟩, ?_, ?_⟩
  · refine InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_
    obtain ⟨hye, ⟨-, hyW⟩, hyW'⟩ := hy
    set b := stdOrthonormalBasis ℝ ℍ[ℝ]
    have h1 (i) : F'.cover.IsSmoothAt (fun z => ⟪V (e z) (b i), φ (e z)⟫ • V' z (b i)) y :=
      InstantonKnot.MetricBundle.IsSmoothAt.smul (ContMDiffAt.comp y
        (F.cover.isParallelPairing_inner.isSmoothAt (hV (b i) (e y) hyW) hφ) (he.contMDiffAt hye))
        (hV' (b i) y hyW')
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_finsetSum (t := Finset.univ)
      fun i _ => h1 i) (.of_forall fun z => ?_)
    have h2 : V' z ((V (e z)).symm (φ (e z))) = ∑ i, ⟪V (e z) (b i), φ (e z)⟫ • V' z (b i) := by
      conv_lhs => rw [← b.sum_repr' ((V (e z)).symm (φ (e z))), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← (V (e z)).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact (congrArg (F'.cover.turn _ z) h2).trans (map_sum _ _ _)
  · intro y hy hyr
    obtain ⟨hye, ⟨-, hyW⟩, hyW'⟩ := hy
    have h1 : e y ∈ insert (lift (j x)) (regular : Set (Cover I M)) :=
      hyr.imp (fun h1 => by rw [h1, he.apply_lift]) (he.mem_regular_iff hye).2
    refine LinearIsometryEquiv.ext fun p => ?_
    rw [hVU' y hyW' hyr, hVU _ hyW h1, her y hye, he.proj_apply hye]
    exact congrArg (U (j (proj y))) (LinearIsometryEquiv.apply_symm_apply _ _)

end FurtherProofs.Orbifold
