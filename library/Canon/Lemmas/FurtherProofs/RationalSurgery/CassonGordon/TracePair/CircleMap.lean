/-
A map to the circle on a knot complement which is the meridian angle near the knot.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurfaceCircleMap

/-!
# The meridian angle of a zero-framed tube

The complement of a knot in the 3-sphere with a zero-framed tube has a map to the circle which on
the punctured tube of radius eight is the direction of the disc coordinate.

## Main results

* `Knot.CassonGordon.exists_meridianAngle`.
-/

open Set Function Topology Metric Bruschlinsky
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

/-- The coordinates `(a, l + i b)` of the punctured open solid torus. -/
def logTorus (p : ℝ × ℂ) : AddCircle (2 * π) × ℂ := ((p.1 : AddCircle (2 * π)), Complex.exp p.2)

/-- The coordinates are open. -/
theorem isOpenMap_logTorus : IsOpenMap logTorus :=
  QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap.prodMap Complex.isOpenMap_exp

/-- They cover the punctured torus. -/
theorem exists_logTorus_eq {x : AddCircle (2 * π) × ℂ} (hx : x.2 ≠ 0) : ∃ p, logTorus p = x := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x.1
  exact ⟨(a, Complex.log x.2), Prod.ext ha (Complex.exp_log hx)⟩

/-- A periodic logarithm descends to the punctured torus. -/
theorem exists_continuousOn_punctured {h : ℝ × ℂ → ℝ} (hc : Continuous h)
    (hper : ∀ (m n : ℤ) (p : ℝ × ℂ),
      h (p + ((m : ℝ) * (2 * π), (n : ℂ) * (2 * π * Complex.I))) = h p) :
    ∃ k : AddCircle (2 * π) × ℂ → ℝ,
      ContinuousOn k {x | x.2 ≠ 0} ∧ ∀ p, k (logTorus p) = h p := by
  have hf : h.FactorsThrough logTorus := fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq
      (s := AddSubgroup.zmultiples (2 * π))).1 e1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2.symm
    rw [← hper m n p]
    congr 1
    refine Prod.ext ?_ hn.symm
    show p.1 + (m : ℝ) * (2 * π) = p'.1
    rw [← zsmul_eq_mul, hm]
    abel
  refine ⟨extend logTorus h 0, ?_, fun p => hf.extend_apply 0 p⟩
  have hopen : IsOpen {x : AddCircle (2 * π) × ℂ | x.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  rw [continuousOn_open_iff hopen]
  intro V hV
  convert isOpenMap_logTorus _ (hV.preimage hc) using 1
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    obtain ⟨p, rfl⟩ := exists_logTorus_eq hx
    rw [mem_preimage, hf.extend_apply] at hxV
    exact ⟨p, hxV, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [mem_preimage, hf.extend_apply]
    exact hp

/-- **The meridian angle.** -/
theorem exists_meridianAngle {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) :
    ∃ φ : C(↥K.complement, Circle), ∀ (a : ℝ) (w : ℂ) (hw : w ≠ 0), ‖w‖ ≤ 8 →
      ((φ ⟨T 0 (a, w), T.mem_complement 0 a hw⟩ : Circle) : ℂ) = w / ‖w‖ := by
  obtain ⟨u, hu⟩ := FloerAnalysis.Surgery.exists_circleMap_degree_tube K T ho hz
  let P : C(ℝ × ℂ, ↥K.complement) :=
    ⟨fun p => ⟨T 0 (p.1, Complex.exp p.2), T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨L, hL⟩ := isNull_of_contractibleSpace (u.comp P)
  -- the degrees on the torus
  have hadd : ∀ (m n : ℤ) (p : ℝ × ℂ),
      L (p + ((m : ℝ) * (2 * π), (n : ℂ) * (2 * π * Complex.I))) = L p + n * (2 * π) := by
    intro m n p
    let γ : ℝ → ℝ × ℂ := fun s => p + (s * m, ((s * n : ℝ) : ℂ) * Complex.I)
    have hγ : ∀ s, P (γ (s + 2 * π)) = P (γ s) := fun s => Subtype.ext (by
      show T 0 ((γ (s + 2 * π)).1, Complex.exp (γ (s + 2 * π)).2) =
        T 0 ((γ s).1, Complex.exp (γ s).2)
      have e1 : (γ (s + 2 * π)).1 = (γ s).1 + (m : ℝ) * (2 * π) := by simp [γ]; ring
      have e2 : (γ (s + 2 * π)).2 = (γ s).2 + (n : ℂ) * (2 * π * Complex.I) := by
        simp [γ]; ring
      rw [e1, e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact T.apply_add_int_mul 0 _ m _)
    let c : C(Circle, ↥K.complement) :=
      ⟨fun v => P (γ (Complex.arg v)), by
        have hq : IsOpenQuotientMap Circle.exp :=
          ⟨Circle.exp_surjective, Circle.exp.continuous,
            Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
        refine hq.isQuotientMap.continuous_iff.2 ?_
        have e : (fun v : Circle => P (γ (Complex.arg v))) ∘ Circle.exp = fun s => P (γ s) :=
          funext fun s => by
            obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
              ((Circle.exp_arg (Circle.exp s)) : Circle.exp (Complex.arg (Circle.exp s : ℂ)) = _)
            have hper : Periodic (fun s => P (γ s)) (2 * π) := hγ
            exact (congrArg (fun x => P (γ x)) hk).trans (hper.int_mul k s)
        rw [e]
        fun_prop⟩
    have hc : ∀ s, c (Circle.exp s) = P (γ s) := fun s => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        ((Circle.exp_arg (Circle.exp s)) : Circle.exp (Complex.arg (Circle.exp s : ℂ)) = _)
      have hper : Periodic (fun s => P (γ s)) (2 * π) := hγ
      exact (congrArg (fun x => P (γ x)) hk).trans (hper.int_mul k s)
    have hd := hu c (fun s => p.1 + s * m) (fun s => p.2.im + s * n) (fun _ => Real.exp p.2.re) n m
      (by fun_prop) (by fun_prop) continuous_const (fun _ => Real.exp_pos _) (fun _ => rfl)
      (fun s => by ring) (fun s => by ring) fun s => by
        rw [hc]
        show T 0 ((γ s).1, Complex.exp (γ s).2) = _
        refine congrArg (T 0) (Prod.ext rfl ?_)
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        refine congrArg Complex.exp ?_
        apply Complex.ext <;> simp [γ]
    have hlift := Circle.lift_add_two_pi (f := u.comp c) (F := fun s => L (γ s)) (by fun_prop)
      (fun s => (hL _).symm.trans (congrArg u (hc s).symm)) 0
    rw [hd] at hlift
    simp [γ] at hlift
    convert hlift using 3
    all_goals simp [Prod.ext_iff]
    all_goals (constructor <;> ring)
  obtain ⟨k, hk, hkh⟩ := exists_continuousOn_punctured (h := fun p => p.2.im - L p) (by fun_prop)
    fun m n p => by simp [hadd]
  -- the correction, cut off outside radius sixteen
  let β : ℝ → ℝ := fun r => max 0 (min 1 (2 - r / 8))
  let δ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    extend (T.circleMap 0) (fun x => β ‖x.2‖ * k x) 0
  have he := T.isOpenEmbedding_circleMap 0
  have hδ : Continuous fun x : ↥K.complement => δ x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T.circleMap 0)
    · obtain ⟨y, hy⟩ := hx
      have hy0 : y.2 ≠ 0 := fun h0 => by
        obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective y.1
        have e : T 0 (a, 0) = x.1 := by
          rw [← hy, show y = ((a : AddCircle (2 * π)), 0) from Prod.ext ha.symm h0]
          rfl
        exact (K.mem_complement x.1).1 x.2 0 a (by rw [← T.core, e])
      refine ContinuousAt.comp (g := δ) ?_ continuous_subtype_val.continuousAt
      rw [← hy]
      refine he.continuousAt_iff.1 ?_
      rw [show δ ∘ T.circleMap 0 = fun x => β ‖x.2‖ * k x from
        funext fun z => (comp_apply (f := δ) (g := T.circleMap 0) (x := z)).trans
          (he.injective.extend_apply (fun x => β ‖x.2‖ * k x) 0 z)]
      exact (by fun_prop : Continuous fun x : AddCircle (2 * π) × ℂ => β ‖x.2‖).continuousAt.mul
        (hk.continuousAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hy0))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hC := (T.isCompact_image_closedBall 0 16).isClosed
      have hxC : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
          T 0 '' (univ ×ˢ closedBall 0 16) := fun h =>
        hx (T.range_circleMap 0 ▸ image_subset_range _ _ h)
      filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxC] with z hz
      by_cases hz' : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T.circleMap 0)
      · obtain ⟨⟨q, w⟩, hq⟩ := hz'
        have hw : 16 < ‖w‖ := not_le.1 fun h => by
          obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
          exact hz ⟨(a, w), ⟨trivial, mem_closedBall_zero_iff.2 h⟩, hq⟩
        show (0 : ℝ) = δ z.1
        rw [← hq, show δ (T.circleMap 0 (q, w)) = _ from he.injective.extend_apply _ _ _]
        simp [β, max_eq_left (le_trans (min_le_right _ _) (by linarith : 2 - ‖w‖ / 8 ≤ 0))]
      · exact (extend_apply' (f := T.circleMap 0) (fun x => β ‖x.2‖ * k x) 0 z.1
          fun ⟨y, hy⟩ => hz' ⟨y, hy⟩).symm
  refine ⟨⟨fun x => u x * Circle.exp (δ x), u.continuous.mul (Circle.exp.continuous.comp hδ)⟩,
    fun a w hw hw8 => ?_⟩
  have hP : (⟨T 0 (a, w), T.mem_complement 0 a hw⟩ : ↥K.complement) = P (a, Complex.log w) :=
    Subtype.ext (congrArg (fun z => T 0 (a, z)) (Complex.exp_log hw).symm)
  have hδw : δ (T 0 (a, w)) = Complex.arg w - L (a, Complex.log w) := by
    rw [show T 0 (a, w) = T.circleMap 0 (logTorus (a, Complex.log w)) by
      rw [logTorus, Complex.exp_log hw]
      rfl, show δ (T.circleMap 0 _) = _ from he.injective.extend_apply _ _ _, hkh]
    simp only [logTorus, Complex.exp_log hw, Complex.log_im]
    rw [show β ‖w‖ = 1 by
      simp only [β]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one], one_mul]
  show ((u _ * Circle.exp (δ (T 0 (a, w))) : Circle) : ℂ) = _
  rw [hP, show u (P (a, Complex.log w)) = Circle.exp (L (a, Complex.log w)) from hL _,
    ← Circle.exp_add, hδw, add_sub_cancel, Circle.coe_exp,
    eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

end FurtherProofs.RationalSurgery.Knot.CassonGordon
