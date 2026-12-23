/-
Lifts of the reflections of the projective plane to the odd bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Axis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Symmetry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Tautological

/-!
# Lifts of the reflections of the projective plane

The bundle of quaternion algebras of the tautological line is the odd bundle on the projective
plane.  The turns of the plane about a vertex are symmetries of this bundle: in the affine chart of
the vertex each line has a unit vector with a positive coordinate, which is kept.  Near the opposite
line, where the turn is complex conjugation, the lift reverses the imaginary unit.

## Main definition

* `FurtherProofs.InstantonKnot.Circuit.planeLift`: the lift.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.isSymmetry_planeLift`: the turns are symmetries.
* `FurtherProofs.InstantonKnot.Circuit.planeLift_apply`: the imaginary unit is reversed.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : ProjectivePlane → Fin 3 → ℂ} {k : Fin 3}

private theorem apply_ne_zero {p : ProjectivePlane} {a : Fin 3} (hp : p ∈ affine a) :
    tautological p a a ≠ 0 := fun h => share_ne_zero_iff.2 hp (by
  show (tautological p a a).re = 0
  rw [h, Complex.zero_re])

/-- Where the map is complex conjugation, all coordinates give the same map of the fibres. -/
private theorem axisMap_eq (hs : ∀ p, ProjectsOnto (tautological p) (s p)) {p : ProjectivePlane}
    {a b : Fin 3} (ha : p ∈ affine a) (hb : p ∈ affine b) {c : Circle} (hc : (c : ℂ) = -1) :
    axisMap U s a c p (conjugate p) = axisMap U s b c p (conjugate p) := by
  have h1 {a : Fin 3} (ha : p ∈ affine a) : conjugate p ∈ affine a := by
    rwa [← share_ne_zero_iff, share_conjugate, share_ne_zero_iff]
  have h2 : direction (s (conjugate p) a) * (direction (s (conjugate p) b))⁻¹ =
      direction (s p b) * (direction (s p a))⁻¹ := by
    rw [← (hs _).direction_apply (apply_ne_zero (h1 ha)) (apply_ne_zero (h1 hb)),
      ← (hs p).direction_apply (apply_ne_zero hb) (apply_ne_zero ha)]
    refine congrArg direction ((pairing_conjugate p a b).trans ?_)
    show conj (tautological p a b) = _
    rw [(hs p).apply_eq, (hs p).apply_eq, map_mul, Complex.conj_conj, mul_comm]
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (lineCoordinate U s a p).surjective v
  have h3 : lineCoordinate U s a p v = lineCoordinate U s b p
      (lineTurn (direction (s p b) * (direction (s p a))⁻¹) v) := by
    simp only [lineCoordinate, LinearIsometryEquiv.trans_apply, lineTurn_lineTurn]
    rw [inv_mul_cancel_left]
  conv_rhs => rw [h3]
  rw [axisMap_lineCoordinate, axisMap_lineCoordinate, axisTurn_lineTurn hc, ← h2]
  simp only [lineCoordinate, LinearIsometryEquiv.trans_apply, lineTurn_lineTurn]
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_left]

open Classical in
/-- The lift of a turn of the plane to the bundle of the tautological line. -/
def planeLift (U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : ProjectivePlane → Fin 3 → ℂ)
    (k : Fin 3) (u : ℝ → Circle) (p : ProjectivePlane) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  axisMap U s (if p ∈ affine k then k else index p) (u (share k p)) p (planeEquiv k u p)

private theorem planeLift_eq (hs : ∀ p, ProjectsOnto (tautological p) (s p)) {u : ℝ → Circle}
    (h0 : (u 0 : ℂ) = -1) {p : ProjectivePlane} {a : Fin 3} (hp : p ∈ affine a)
    (ha : a = k ∨ (u (share k p) : ℂ) = -1) :
    planeLift U s k u p = axisMap U s a (u (share k p)) p (planeEquiv k u p) := by
  have h1 {b : Fin 3} (hb : p ∈ affine b) (hc : (u (share k p) : ℂ) = -1) :
      axisMap U s b (u (share k p)) p (planeEquiv k u p) =
        axisMap U s a (u (share k p)) p (planeEquiv k u p) := by
    rw [show planeEquiv k u p = conjugate p from planeTurn_eq_conjugate hc]
    exact axisMap_eq hs hb hp hc
  by_cases hk : p ∈ affine k
  · rw [planeLift, if_pos hk]
    rcases ha with rfl | ha
    exacts [rfl, h1 hk ha]
  · rw [planeLift, if_neg hk]
    refine h1 (exists_mem_affine p).choose_spec ?_
    rwa [show share k p = 0 from not_not.1 (share_ne_zero_iff.not.2 hk)]

private theorem mem_affine_of_eq_one {u : ℝ → Circle} (h0 : (u 0 : ℂ) = -1) {p : ProjectivePlane}
    (h : u (share k p) = 1) : p ∈ affine k := by
  by_contra hp
  rw [not_not.1 (share_ne_zero_iff.not.2 hp)] at h
  rw [h, Circle.coe_one] at h0
  norm_num at h0

/-- Where nothing moves the lift is the identity. -/
theorem planeLift_eq_refl (hs : ∀ p, ProjectsOnto (tautological p) (s p)) {u : ℝ → Circle}
    (h0 : (u 0 : ℂ) = -1) {p : ProjectivePlane} (h : u (share k p) = 1) :
    planeLift U s k u p = .refl ℝ ℍ[ℝ] := by
  have hp := mem_affine_of_eq_one h0 h
  rw [planeLift_eq hs h0 hp (.inl rfl), h, show planeEquiv k u p = p from planeTurn_eq_self hp h]
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (lineCoordinate U s k p).surjective v
  rw [axisMap_lineCoordinate, axisTurn_one]
  rfl

/-- **Near the line the lift reverses the imaginary unit.** -/
theorem planeLift_apply {u : ℝ → Circle} {p : ProjectivePlane} (h : (u (share k p) : ℂ) = -1) :
    planeLift U s k u p (U p (ofPair Complex.I 0)) = -U (conjugate p) (ofPair Complex.I 0) := by
  have h1 (a : Fin 3) (q : ProjectivePlane) :
      lineCoordinate U s a q (ofPair Complex.I 0) = U q (ofPair Complex.I 0) :=
    congrArg (U q) ((lineTurn_ofPair _ _ _).trans (by rw [mul_zero]))
  have h2 (a : Fin 3) : axisMap U s a (u (share k p)) p (conjugate p) (U p (ofPair Complex.I 0)) =
      -U (conjugate p) (ofPair Complex.I 0) := by
    rw [← h1 a, axisMap_lineCoordinate, ← h1 a, ← map_neg]
    refine congrArg _ ?_
    ext <;> simp [axisTurn_apply, h]
  rw [planeLift, show planeEquiv k u p = conjugate p from planeTurn_eq_conjugate h]
  exact h2 _

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {n : ℕ}
  {T : MetricFrame (𝓡 4) ProjectivePlane n} {F : QuaternionBundle T}
  (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hs : ∀ p, ProjectsOnto (tautological p) (s p))
  (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
  (hf : ∀ a, F.IsSmooth fun x => U x (ofPair 0 (conj (s x a))))

include hU hs hi hf in
/-- **The turns of the plane are symmetries of the odd bundle.** -/
theorem isSymmetry_planeLift {u : Λ → ℝ → Circle}
    (hu : ContDiff ℝ ∞ fun q : Λ × ℝ => (u q.1 q.2 : ℂ))
    (h0 : ∀ l, ∀ᶠ q in 𝓝 (l, (0 : ℝ)), (u q.1 q.2 : ℂ) = -1) {C : Set ProjectivePlane}
    (hC : ∀ l, ∀ p ∉ C, u l (share k p) = 1) :
    F.IsSymmetry (fun l => planeEquiv k (u l)) (fun l => planeLift U s k (u l)) C where
  contMDiff := contMDiff_planeEquiv hu h0
  contMDiff_symm := contMDiff_planeEquiv_symm hu h0
  exists_matrix l := exists_matrix_planeEquiv
    (hu.comp (contDiff_const.prodMk contDiff_id))
      (((Continuous.prodMk_right l).tendsto 0).eventually (h0 l)) T
  map_mul l p v w := axisMap_mul hU v w
  contMDiffAt_lift {k' m q} hk hm := by
    have h1 (l : Λ) : (u l 0 : ℂ) = -1 := (h0 l).self_of_nhds
    have h2 : ContMDiff (𝓘(ℝ, Λ).prod (𝓡 4)) 𝓘(ℝ, Λ × ℝ) ∞
        fun q : Λ × ProjectivePlane => (q.1, share k q.2) :=
      contMDiff_fst.prodMk_space ((contMDiff_share k).comp contMDiff_snd)
    obtain ⟨a, ha, ha', h⟩ : ∃ a, q.2 ∈ affine a ∧ planeEquiv k (u q.1) q.2 ∈ affine a ∧
        ∀ᶠ q' in 𝓝 q, a = k ∨ (u q'.1 (share k q'.2) : ℂ) = -1 := by
      by_cases hq : q.2 ∈ affine k
      · exact ⟨k, hq, planeTurn_mem_affine_iff.2 hq, .of_forall fun _ => .inl rfl⟩
      · have h3 : share k q.2 = 0 := not_not.1 (share_ne_zero_iff.not.2 hq)
        have ha : q.2 ∈ affine (index q.2) := (exists_mem_affine _).choose_spec
        refine ⟨index q.2, ha, ?_, (h2.continuous.continuousAt.eventually (h3 ▸ h0 q.1)).mono
          fun _ => .inr⟩
        rwa [show planeEquiv k (u q.1) q.2 = conjugate q.2 from planeTurn_of_notMem hq,
          ← share_ne_zero_iff, share_conjugate, share_ne_zero_iff]
    have h4 := contMDiffAt_axisMap (a := a) hU hi hf (contMDiff_snd q)
      (contMDiff_planeEquiv (k := k) hu h0 q) ((hu.contMDiff.comp h2) q)
      ((hs _).ne_zero (apply_ne_zero ha)) ((hs _).ne_zero (apply_ne_zero ha')) hk hm
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [h, continuous_snd.continuousAt.eventually ((isOpen_affine a).mem_nhds ha)]
      with p hp hpa
    rw [planeLift_eq hs (h1 p.1) hpa hp]
  apply_eq l {p} hp := planeTurn_eq_self
    (mem_affine_of_eq_one (h0 l).self_of_nhds (hC l p hp)) (hC l p hp)
  lift_eq l {p} hp := planeLift_eq_refl hs (h0 l).self_of_nhds (hC l p hp)

end FurtherProofs.InstantonKnot.Circuit
