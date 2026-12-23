/-
Smooth maps on the 3-sphere of unit quaternions from smooth maps on space.
-/
import Canon.Lemmas.FurtherProofs.SingularModel.HopfMapAlong
import Canon.Lemmas.FurtherProofs.SingularModel.Submersion

/-!
# Maps on the 3-sphere from maps on space

A map on `ℝ³` that is constant far away is the composite of the inverse stereographic projection and
a map on the quaternions, which is smooth if the first one is.  A map on `ℝ × ℝ³` to the pairs of
complex numbers that describes a surface with a sheet gives one on `ℝ × S³`.

## Main definitions

* `FurtherProofs.SingularModel.fromSpace`: the map on the quaternions.
* `FurtherProofs.SingularModel.IsSpaceHopfMap`: maps on `ℝ × ℝ³` that describe a surface with a
  sheet.

## Main results

* `FurtherProofs.SingularModel.fromSpace_stereoInv`,
  `FurtherProofs.SingularModel.contDiff_fromSpace`.
* `FurtherProofs.SingularModel.surjective_surfaceDeriv`: the differential on `ℝ × S³`.
* `FurtherProofs.SingularModel.IsSpaceHopfMap.isHopfMapAlong`: the surface with its sheet in
  `ℝ × S³`.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace ComplexOrder
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map on the quaternions that is `f` after the stereographic projection on the unit sphere
away from the pole, and `c` near the pole. -/
def fromSpace (R : ℝ) (c : V) (f : EuclideanSpace ℝ (Fin 3) → V) (x : ℍ[ℝ]) : V :=
  c + Real.smoothTransition ((R ^ 2 + 1) * (1 - x.imK) - 1) •
    (f (Knot.stereoProj (Quaternion.linearIsometryEquivTuple x)) - c)

variable {R : ℝ} {c : V}

/-- At the pole the value is the constant. -/
theorem fromSpace_of_imK_eq_one (f : EuclideanSpace ℝ (Fin 3) → V) {x : ℍ[ℝ]} (hx : x.imK = 1) :
    fromSpace R c f x = c := by
  simp [fromSpace, hx, Real.smoothTransition.zero_of_nonpos]

/-- On the sphere the map is `f` after the stereographic projection. -/
theorem fromSpace_stereoInv {f : EuclideanSpace ℝ (Fin 3) → V} (hf : ∀ p, R ≤ ‖p‖ → f p = c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    fromSpace R c f (toQuaternion (Knot.stereoInv p)) = f p := by
  have h1 : Knot.stereoProj (Quaternion.linearIsometryEquivTuple
      (toQuaternion (Knot.stereoInv p))) = p :=
    (congrArg Knot.stereoProj (Quaternion.linearIsometryEquivTuple.apply_symm_apply
      (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)))).trans (Knot.stereoProj_stereoInv p)
  rw [fromSpace, h1]
  rcases le_total R ‖p‖ with h | h
  · rw [hf p h, sub_self, smul_zero, add_zero]
  · have h1 : 1 ≤ (R ^ 2 + 1) * (1 - (toQuaternion (Knot.stereoInv p)).imK) - 1 := by
      have h2 : 0 < ‖p‖ ^ 2 + 1 := by positivity
      have h3 : 1 - (toQuaternion (Knot.stereoInv p)).imK = 2 / (‖p‖ ^ 2 + 1) := by
        change 1 - (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4)) 3 = _
        rw [Knot.stereoInv_apply]
        simp
        field_simp
        ring
      have h4 : ‖p‖ ^ 2 ≤ R ^ 2 := by gcongr
      rw [h3, le_sub_iff_add_le, mul_div_assoc', le_div_iff₀ h2]
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, one_smul, add_sub_cancel]

/-- A smooth family of maps on space gives a smooth family. -/
theorem contDiff_fromSpace {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : T → EuclideanSpace ℝ (Fin 3) → V} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun τ => fromSpace R c (f τ)) := by
  have h2 : ContDiff ℝ ∞ fun q : T × ℍ[ℝ] => Quaternion.linearIsometryEquivTuple q.2 :=
    Quaternion.linearIsometryEquivTuple.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : T × ℍ[ℝ] => q.2.imK := contDiff_euclidean.1 h2 3
  have h4 : ContDiff ℝ ∞ fun q : T × ℍ[ℝ] => (R ^ 2 + 1) * (1 - q.2.imK) - 1 :=
    (contDiff_const.mul (contDiff_const.sub h3)).sub contDiff_const
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2.imK = 1
  · refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [h4.continuous.continuousAt.eventually_lt continuousAt_const
      (show (R ^ 2 + 1) * (1 - q.2.imK) - 1 < 0 by simp [hq])] with y hy
    rw [Function.uncurry, fromSpace, Real.smoothTransition.zero_of_nonpos hy.le, zero_smul,
      add_zero]
  · have h5 : ContDiffAt ℝ ∞ Knot.stereoProj (Quaternion.linearIsometryEquivTuple q.2) :=
      Knot.contDiffOn_stereoProj.contDiffAt ((isOpen_ne.preimage
        (contDiff_euclidean (n := ∞).1 contDiff_id 3).continuous).mem_nhds hq)
    exact contDiffAt_const.add ((Real.smoothTransition.contDiff.comp h4).contDiffAt.smul
      ((hf.contDiffAt.comp q (contDiffAt_fst.prodMk (h5.comp q h2.contDiffAt))).sub
        contDiffAt_const))

/-- **The differential on `ℝ × S³` of a map that is given on `ℝ × ℝ³`** is onto when that of the
map on `ℝ × ℝ³` is. -/
theorem surjective_surfaceDeriv {F : ℝ → ℍ[ℝ] → V} (hF : ContDiff ℝ ∞ (Function.uncurry F))
    {G : ℝ × EuclideanSpace ℝ (Fin 3) → V}
    (hG : ∀ t p, F t (toQuaternion (Knot.stereoInv p)) = G (t, p)) {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : Function.Surjective (fderiv ℝ G (t, p))) :
    Function.Surjective (surfaceDeriv F (t, toQuaternion (Knot.stereoInv p))) := by
  let j : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p => toQuaternion (Knot.stereoInv p)
  have hj : ContDiff ℝ ∞ j := contDiff_toQuaternion.comp Knot.contDiff_coe_stereoInv
  have hn (p) : ‖j p‖ = 1 := (norm_toQuaternion _).trans
    (mem_sphere_zero_iff_norm.1 (Knot.stereoInv p).2)
  have hD := (hF.differentiable (by simp) (t, j p)).hasFDerivAt
  have hjp := (hj.differentiable (by simp) p).hasFDerivAt
  intro z
  obtain ⟨⟨r, v⟩, rfl⟩ := h z
  have h1 : inner ℝ (j p) (fderiv ℝ j p v) = (0 : ℝ) :=
    inner_fderiv_eq_zero (hj.differentiable (by simp) p) (.of_forall hn) v
  have h2 : fderiv ℝ G (t, p) = (fderiv ℝ (Function.uncurry F) (t, j p)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        ((fderiv ℝ j p).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) := by
    have h3 : G = fun y => Function.uncurry F (y.1, j y.2) := funext fun y => (hG y.1 y.2).symm
    rw [h3]
    exact (HasFDerivAt.comp (g := Function.uncurry F) (f := fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (y.1, j y.2)) (t, p) hD (hasFDerivAt_fst.prodMk
        (HasFDerivAt.comp (g := j) (t, p) hjp hasFDerivAt_snd))).fderiv
  let D := fderiv ℝ (Function.uncurry F) (t, j p)
  have h4 : deriv (fun s => F s (j p)) t = D (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (l := Function.uncurry F) (f := fun s => (s, j p)) t hD
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (j p)))).deriv
  have h5 (a : Fin 3) : frameDeriv a (F t) (j p) =
      D.comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ]) (j p * imUnit a) :=
    frameDeriv_eq_of_hasFDerivAt a (hD.comp (j p) (hasFDerivAt_prodMk_right t (j p)))
  refine ⟨Fin.cons r fun a => inner ℝ (fderiv ℝ j p v) (j p * imUnit a), ?_⟩
  calc surfaceDeriv F (t, j p) (Fin.cons r fun a => inner ℝ (fderiv ℝ j p v) (j p * imUnit a))
      = r • D (1, 0) + ∑ a : Fin 3, inner ℝ (fderiv ℝ j p v) (j p * imUnit a) •
          D.comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ]) (j p * imUnit a) := by
        simp only [surfaceDeriv, Fin.cons_zero, Fin.cons_succ, h4, h5]
    _ = D (r, fderiv ℝ j p v) := by
        simp only [← map_smul, ← map_sum, sum_inner_smul_mul_imUnit (hn p) h1]
        rw [ContinuousLinearMap.comp_apply, ← map_add]
        simp
    _ = fderiv ℝ G (t, p) (r, v) := by
        rw [h2]
        rfl

/-- The map `Φ` on `ℝ × ℝ³` describes the surface `S` with the sheet `T`: they are the preimages of
the pairs in which one of the numbers is `0`, and of those in which both are real and not negative,
transversely. -/
structure IsSpaceHopfMap (S T : Set (ℝ × EuclideanSpace ℝ (Fin 3)))
    (Φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ × ℂ) : Prop where
  ne_zero : ∀ q, Φ q ≠ 0
  mem_surface_iff : ∀ q, q ∈ S ↔ (Φ q).1 = 0 ∨ (Φ q).2 = 0
  mem_sheet_iff : ∀ q, q ∈ T ↔ 0 ≤ (Φ q).1 ∧ 0 ≤ (Φ q).2
  surjective_fst : ∀ q, (Φ q).1 = 0 → Function.Surjective (fderiv ℝ (fun y => (Φ y).1) q)
  surjective_snd : ∀ q, (Φ q).2 = 0 → Function.Surjective (fderiv ℝ (fun y => (Φ y).2) q)
  surjective_im : ∀ q ∈ T, q ∉ S → Function.Surjective (fderiv ℝ (fun y => imPair (Φ y)) q)

/-- A map on `ℝ × S³` that agrees on `ℝ × ℝ³` with one that describes a surface with a sheet
describes their images, if its values at the pole are those of points off them. -/
theorem IsSpaceHopfMap.isHopfMapAlong {S T : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {Φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ × ℂ} (h : IsSpaceHopfMap S T Φ) {F : ℝ × ℍ[ℝ] → ℂ × ℂ}
    (hF : ContDiff ℝ ∞ F) (hΦ : ∀ t p, F (t, toQuaternion (Knot.stereoInv p)) = Φ (t, p))
    (hc : ∀ t (x : ℍ[ℝ]), x.imK = 1 → (F (t, x)).1 ≠ 0 ∧ (F (t, x)).2 < 0)
    {S' T' : Set (ℝ × ℍ[ℝ])}
    (hS : ∀ t x, (t, x) ∈ S' ↔ ∃ p, (t, p) ∈ S ∧ x = toQuaternion (Knot.stereoInv p))
    (hT : ∀ t x, (t, x) ∈ T' ↔ ∃ p, (t, p) ∈ T ∧ x = toQuaternion (Knot.stereoInv p)) :
    IsHopfMapAlong S' T' F := by
  have hx (x : ℍ[ℝ]) (hx : ‖x‖ = 1) :
      x.imK = 1 ∨ ∃ p, x = toQuaternion (Knot.stereoInv p) := by
    obtain ⟨y, rfl⟩ := exists_toQuaternion_eq hx
    rcases eq_or_ne ((y : EuclideanSpace ℝ (Fin 4)) 3) 1 with h1 | h1
    · exact .inl h1
    · exact .inr ⟨Knot.stereoProj y, congrArg toQuaternion
        (Knot.stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 y.2) h1).symm⟩
  have h1 {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {t : ℝ} {p} :
      (∃ p', (t, p') ∈ U ∧ toQuaternion (Knot.stereoInv p) = toQuaternion (Knot.stereoInv p')) ↔
        (t, p) ∈ U := by
    refine ⟨fun ⟨p', hp', e⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
    rwa [Knot.stereoInv_injective (Subtype.ext
      (Quaternion.linearIsometryEquivTuple.symm.injective e) :
        Knot.stereoInv p = Knot.stereoInv p')]
  have h2 {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {t : ℝ} {x : ℍ[ℝ]} (hx : x.imK = 1) :
      ¬∃ p, (t, p) ∈ U ∧ x = toQuaternion (Knot.stereoInv p) := by
    rintro ⟨p, -, rfl⟩
    exact Knot.stereoInv_apply_three_ne_one p hx
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨t, x⟩ hq <;>
    obtain h3 | ⟨p, rfl⟩ := hx x hq
  · exact fun h4 => (hc t x h3).1 (congrArg Prod.fst h4)
  · exact (hΦ t p).trans_ne (h.ne_zero _)
  · rw [hS]
    exact iff_of_false (h2 h3) (not_or.2 ⟨(hc t x h3).1, (hc t x h3).2.ne⟩)
  · rw [hS, h1, hΦ]
    exact h.mem_surface_iff _
  · rw [hT]
    exact iff_of_false (h2 h3) fun h4 => (hc t x h3).2.not_ge h4.2
  · rw [hT, h1, hΦ]
    exact h.mem_sheet_iff _
  · exact fun h4 => absurd h4 (hc t x h3).1
  · rw [hΦ]
    exact fun h4 => surjective_surfaceDeriv (F := fun t x => (F (t, x)).1) hF.fst
      (fun t p => congrArg Prod.fst (hΦ t p)) (h.surjective_fst _ h4)
  · exact fun h4 => absurd h4 (hc t x h3).2.ne
  · rw [hΦ]
    exact fun h4 => surjective_surfaceDeriv (F := fun t x => (F (t, x)).2) hF.snd
      (fun t p => congrArg Prod.snd (hΦ t p)) (h.surjective_snd _ h4)
  · rw [hT]
    exact fun h4 => absurd h4 (h2 h3)
  · rw [hT, hS, h1, h1]
    exact fun h4 h5 => surjective_surfaceDeriv (F := fun t x => imPair (F (t, x)))
      (imPair.contDiff.comp hF) (fun t p => congrArg imPair (hΦ t p)) (h.surjective_im _ h4 h5)

end FurtherProofs.SingularModel
