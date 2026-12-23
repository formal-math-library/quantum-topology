/-
The bundle of two coordinates of the torus.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.TorusField
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Window

/-!
# The bundle of the two coordinates of the torus

A map to the two-torus is a pair of complex functions without zeros.  Their bundle is that of a
field of complex lines.

## Main definitions

* `FurtherProofs.Orbifold.torusLine`: the lines.
* `FurtherProofs.Orbifold.torusTurn`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.Orbifold.isLineOf_torusLine`: the lines are dual to a point.
* `FurtherProofs.Orbifold.QuaternionBundle.isHopfBy_of_torusLine`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ofPair unitVector)

open Classical in
/-- The automorphism of the quaternions which carries the plane of the vectors to the line. -/
private def rootTurn (r : ℂ × ℂ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  if h : r.1 ≠ 0 ∧ r.2 ≠ 0 then (isPlaneFrame_torusFrame h.1 h.2).exists_turn.choose
  else .refl ℝ ℍ[ℝ]

private theorem rootTurn_map_mul (r : ℂ × ℂ) (p q : ℍ[ℝ]) :
    rootTurn r (p * q) = rootTurn r p * rootTurn r q := by
  by_cases h : r.1 ≠ 0 ∧ r.2 ≠ 0
  · rw [rootTurn, dif_pos h]
    exact (isPlaneFrame_torusFrame h.1 h.2).exists_turn.choose_spec.1 p q
  · rw [rootTurn, dif_neg h]
    rfl

private theorem rootTurn_apply {r : ℂ × ℂ} (h1 : r.1 ≠ 0) (h2 : r.2 ≠ 0) :
    rootTurn r (torusUnit r) = ofPair Complex.I 0 ∧ ∀ a, rootTurn r (torusFrame r a) =
      √(∑ c, ‖torusFrame r c‖ ^ 2) • ofPair 0 (conj (unitVector (rootLine r) a)) := by
  rw [rootTurn, dif_pos ⟨h1, h2⟩]
  exact (isPlaneFrame_torusFrame h1 h2).exists_turn.choose_spec.2

private theorem signTurn_trans_rootTurn {r : ℂ × ℂ} (h1 : r.1 ≠ 0) (h2 : r.2 ≠ 0) (c d : ℤˣ) :
    (signTurn c d).trans (rootTurn (c • r.1, d • r.2)) = rootTurn r := by
  obtain ⟨h3, h4⟩ := rootTurn_apply h1 h2
  obtain ⟨h5, h6⟩ := rootTurn_apply (r := (c • r.1, d • r.2)) ((smul_ne_zero_iff_ne c).2 h1)
    ((smul_ne_zero_iff_ne d).2 h2)
  refine (isPlaneFrame_torusFrame h1 h2).turn_eq (fun p q => ?_) (rootTurn_map_mul r) ?_ fun a => ?_
  · simp only [LinearIsometryEquiv.trans_apply, signTurn_map_mul, rootTurn_map_mul]
  · rw [LinearIsometryEquiv.trans_apply, ← torusUnit_units_smul, h5, h3]
  · rw [LinearIsometryEquiv.trans_apply, ← torusFrame_units_smul, h6, h4, rootLine_units_smul]
    simp only [torusFrame_units_smul, LinearIsometryEquiv.norm_map]

/-- The automorphism does not depend on the signs of the roots. -/
private def signedTurn (r : ℂ × ℂ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (signTurn (rootSign r.1) (rootSign r.2)).trans (rootTurn r)

private theorem signedTurn_eq {r s : ℂ × ℂ} (h1 : s.1 ≠ 0) (h2 : s.2 ≠ 0) (h3 : r.1 ^ 2 = s.1 ^ 2)
    (h4 : r.2 ^ 2 = s.2 ^ 2) : signedTurn r = signedTurn s := by
  refine eq_of_sq_eq (fun c d => ?_) h3 h4
  have h5 {u : ℂ} (hu : u ≠ 0) (c : ℤˣ) : rootSign (c • u) = c * rootSign u := by
    rw [Units.smul_def, zsmul_eq_mul, rootSign_mul (.inr hu)]
  refine LinearIsometryEquiv.ext fun p => ?_
  rw [signedTurn, signedTurn, ← signTurn_trans_rootTurn h1 h2 c d]
  show rootTurn _ (signTurn (rootSign (c • s.1)) (rootSign (d • s.2)) p) =
    rootTurn _ (signTurn c d (signTurn _ _ p))
  rw [signTurn_signTurn, h5 h1, h5 h2]

/-- A field of complex lines over the two-torus. -/
def torusLine (z : Circle × Circle) : Matrix (Fin 2) (Fin 2) ℂ := rootLine (torusRoot z)

/-- The lines are dual to the point `1`. -/
theorem isLineOf_torusLine : InstantonKnot.IsLineOf ((𝓡 1).prod (𝓡 1)) {1} torusLine :=
  isLineOf_rootLine

/-- Automorphisms of the quaternions over the two-torus, which carry the bundle of the lines to that
of the two coordinates. -/
def torusTurn (z : Circle × Circle) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := signedTurn (torusRoot z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I M n} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} {e : M ≃ₜ X} {f : M → Circle × Circle}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The bundle of the lines** over a manifold with a map to the two-torus is that of the two
coordinates. -/
theorem QuaternionBundle.isHopfBy_of_torusLine (hf : ContMDiff I ((𝓡 1).prod (𝓡 1)) ∞ f)
    (hF : F.IsWindow G.toMetricBundle e) (hG : G.IsLineBy (fun x => torusLine (f x)) U) :
    F.IsHopfBy (fun x => ((f (e.symm x)).1, (f (e.symm x)).2))
      fun x => (torusTurn (f (e.symm x))).trans (U (e.symm x)) := by
  refine ⟨fun x p q => ?_, fun x => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, torusTurn, signedTurn, signTurn_map_mul,
      rootTurn_map_mul,
      hG.map_mul]
  obtain ⟨x, rfl⟩ := e.surjective x
  have hf1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ((f y).1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp hf)
  have hf2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ((f y).2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp hf)
  obtain ⟨ρ, hρ⟩ := exists_squareRoot (Circle.coe_ne_zero (f x).1)
  obtain ⟨τ, hτ⟩ := exists_squareRoot (Circle.coe_ne_zero (f x).2)
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.1 ((hf1.continuous.continuousAt.eventually hρ).and
    (hf2.continuous.continuousAt.eventually hτ))
  obtain ⟨j, hx, hxj, hj, hG'⟩ := hF.exists_sheet (proj_lift (e x))
  let r (y : M) : ℂ × ℂ := (ρ (f y).1, τ (f y).2)
  have hr {y : M} (hy : y ∈ s) : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ r y :=
    ((hs hy).1.1.comp_contMDiffAt (f := fun y => ((f y).1 : ℂ)) hf1.contMDiffAt).prodMk_space
      ((hs hy).2.1.comp_contMDiffAt (f := fun y => ((f y).2 : ℂ)) hf2.contMDiffAt)
  have hr2 {y : M} (hy : y ∈ s) : (r y).1 ^ 2 = (f y).1 ∧ (r y).2 ^ 2 = (f y).2 :=
    ⟨(hs hy).1.2, (hs hy).2.2⟩
  have h0 {y : M} (hy : y ∈ s) : (r y).1 ≠ 0 ∧ (r y).2 ≠ 0 :=
    ⟨fun h => Circle.coe_ne_zero _ ((hr2 hy).1.symm.trans (by rw [h, zero_pow two_ne_zero])),
      fun h => Circle.coe_ne_zero _ ((hr2 hy).2.symm.trans (by rw [h, zero_pow two_ne_zero]))⟩
  have hjs {y : Cover I X} (hy : y ∈ j.target) : e.symm (proj y) = j.symm y := by
    have h1 := hj _ (j.map_target hy)
    rw [j.right_inv hy] at h1
    rw [h1, e.symm_apply_apply]
  refine ⟨j.target ∩ j.symm ⁻¹' s, fun y => r (e.symm (proj y)),
    fun y => (rootTurn (r (e.symm (proj y)))).trans (U (e.symm (proj y))), ?_,
    ⟨j.isOpen_inter_preimage_symm hso, fun y hy => ?_, fun {y} hy => ?_⟩, fun p y hy => ?_,
    fun y hy _ => ?_⟩
  · rw [← hxj]
    exact ⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩
  · refine (((hr hy.2).comp y (hG'.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds hy.1))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [j.open_target.mem_nhds hy.1] with z hz
    exact congrArg r (hjs hz)
  · have h1 := hr2 hy.2
    rw [← hjs hy.1] at h1
    exact Prod.ext h1.1 h1.2
  · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ j.source, j z = y :=
      ⟨j.symm y, j.map_target hy.1, j.right_inv hy.1⟩
    have hzs : z ∈ s := by
      have h1 := hy.2
      rwa [mem_preimage, j.left_inv hz] at h1
    refine (hG'.contMDiffAt_read_comp_iff hz (T.cover.mem_source_index _)
      (S.mem_source_index z)).1 ?_
    have h1 : G.IsSmoothAt (fun y => U y (rootTurn (r y) p)) z := by
      refine hG.isSmoothAt_turn (u := fun y => torusUnit (r y)) (q := fun y => torusFrame (r y))
        ((contDiffAt_torusUnit (h0 hzs).1 (h0 hzs).2).comp_contMDiffAt (hr hzs))
        (fun a => (contDiffAt_torusFrame (h0 hzs).1 (h0 hzs).2 a).comp_contMDiffAt (hr hzs)) ?_ p
      filter_upwards [hso.mem_nhds hzs] with y hy
      obtain ⟨h1, h2⟩ := rootTurn_apply (h0 hy).1 (h0 hy).2
      refine ⟨isPlaneFrame_torusFrame (h0 hy).1 (h0 hy).2, rootTurn_map_mul _, h1, fun a => ?_⟩
      rw [h2, torusLine, rootLine_eq ((torusRoot_sq (f y)).1.trans (hr2 hy).1.symm)
        ((torusRoot_sq (f y)).2.trans (hr2 hy).2.symm)]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hz] with y hy
    show U (e.symm (proj (j y))) (rootTurn (r (e.symm (proj (j y)))) p) = _
    rw [hj y hy, e.symm_apply_apply]
  · have hys : e.symm (proj y) ∈ s := by
      rw [hjs hy.1]
      exact hy.2
    have h1 := signedTurn_eq (h0 hys).1 (h0 hys).2
      ((torusRoot_sq (f (e.symm (proj y)))).1.trans (hr2 hys).1.symm)
      ((torusRoot_sq (f (e.symm (proj y)))).2.trans (hr2 hys).2.symm)
    refine LinearIsometryEquiv.ext fun p => congrArg (U (e.symm (proj y))) ?_
    show _ = signedTurn (torusRoot (f (e.symm (proj y)))) (signTurn _ _ p)
    rw [h1, signedTurn, LinearIsometryEquiv.trans_apply, signTurn_signTurn, Int.units_mul_self,
      Int.units_mul_self, signTurn_one]
    rfl

end FurtherProofs.Orbifold
