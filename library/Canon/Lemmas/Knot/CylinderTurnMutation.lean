/-
A half turn inside the unit cylinder is a mutation in the 3-sphere.
-/
import Canon.Knot.ConwayMutation
import Canon.Knot.Sphere
import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Canon.Lemmas.Khovanov.Mutation.RadialWall
import Canon.Lemmas.Knot.Sphere

/-!
# A turned cylinder gives a mutant

Let a link of `ℝ³` meet a neighbourhood of the wall of the unit cylinder in four horizontal radial
segments, and let a second link be the first one outside the cylinder and the turned first one
inside, with the directions carried along.  A tall ellipsoid about the origin contains all that
lies inside, so the images of the two links in the 3-sphere differ by a mutation.

## Main definitions and results

* `Knot.Link.IsCylinderTurn L L' a`: the second link is the first, turned inside the cylinder.
* `Knot.Link.IsCylinderTurn.reverse`: this is kept when both links are reversed.
* `Knot.Link.IsCylinderTurn.exists_isMutationAlong`: the images in the 3-sphere differ by a
  mutation.
-/

open Set Metric Diagram
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a : Fin 3}

/-- The link `L'` is the link `L` outside the unit cylinder and the turned link `L` inside, both
times with the velocity carried along, and near the wall `L` is radial and horizontal. -/
structure IsCylinderTurn (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (a : Fin 3) : Prop where
  /-- Near the wall the first link consists of the four radial segments. -/
  wall : ∃ w, 0 < w ∧ w < 1 ∧ ∀ x, |‖vertProj x‖ - 1| ≤ w →
    (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k)
  /-- Inside, the second link is the turned first link. -/
  turned : ∀ j s, ‖vertProj (L' j s)‖ ≤ 1 →
    ∃ i t, L' j s = axisTurn a (L i t) ∧ deriv (L' j) s = axisTurn a (deriv (L i) t)
  /-- Outside, the second link is the first link. -/
  kept : ∀ j s, 1 ≤ ‖vertProj (L' j s)‖ →
    ∃ i t, L' j s = L i t ∧ deriv (L' j) s = deriv (L i) t
  /-- Inside, every turned point of the first link is on the second link. -/
  turned_mem : ∀ i t, ‖vertProj (L i t)‖ ≤ 1 → axisTurn a (L i t) ∈ L'.carrier
  /-- Outside, every point of the first link is on the second link. -/
  kept_mem : ∀ i t, 1 ≤ ‖vertProj (L i t)‖ → L i t ∈ L'.carrier

/-- Two reversed links differ by the same turn as the links. -/
theorem IsCylinderTurn.reverse (h : L.IsCylinderTurn L' a) :
    L.reverse.IsCylinderTurn L'.reverse a := by
  have hd : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ),
      deriv (K.reverse i) t = -deriv (K i) (-t) := fun K i t => deriv_comp_neg (K i) t
  refine ⟨by simpa only [carrier_reverse] using h.wall, fun j s hs => ?_, fun j s hs => ?_,
    fun i t ht => ?_, fun i t ht => ?_⟩
  · obtain ⟨i, t, h1, h2⟩ := h.turned j (-s) hs
    refine ⟨i, -t, ?_, ?_⟩
    · show L' j (-s) = axisTurn a (L i (- -t))
      rwa [neg_neg]
    · rw [hd, hd, neg_neg, h2, map_neg]
  · obtain ⟨i, t, h1, h2⟩ := h.kept j (-s) hs
    refine ⟨i, -t, ?_, ?_⟩
    · show L' j (-s) = L i (- -t)
      rwa [neg_neg]
    · rw [hd, hd, neg_neg, h2]
  · rw [carrier_reverse]
    exact h.turned_mem i (-t) ht
  · rw [carrier_reverse]
    exact h.kept_mem i (-t) ht

/-- The vertical stretch by a nonzero factor. -/
def vertStretch (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, p 1, c * p 2]
      map_add' := fun p q => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun b p => by ext j; fin_cases j <;> simp [mul_left_comm]
      invFun := fun p => !₂[p 0, p 1, c⁻¹ * p 2]
      left_inv := fun p => by ext j; fin_cases j <;> simp [hc]
      right_inv := fun p => by ext j; fin_cases j <;> simp [hc] }

/-- The coordinates of a stretched point. -/
theorem vertStretch_apply (c : ℝ) (hc : c ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    vertStretch c hc p = !₂[p 0, p 1, c * p 2] :=
  rfl

/-- A stretch keeps the vertical projection. -/
theorem vertProj_vertStretch (c : ℝ) (hc : c ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    vertProj (vertStretch c hc p) = vertProj p := by
  ext j; fin_cases j <;> simp [vertProj, vertStretch_apply]

/-- A stretch commutes with the half turns. -/
theorem vertStretch_axisTurn (c : ℝ) (hc : c ≠ 0) (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    vertStretch c hc (axisTurn a p) = axisTurn a (vertStretch c hc p) := by
  ext j
  fin_cases a <;> fin_cases j <;> simp [vertStretch_apply, axisTurn_apply]

/-- A half turn changes at most the sign of the height. -/
theorem abs_axisTurn_two (a : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    |axisTurn a p 2| = |p 2| := by
  simp only [axisTurn_apply]
  split <;> simp

/-- The square of the norm is the horizontal part plus the vertical one. -/
theorem norm_sq_eq_vertProj_add (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ‖vertProj p‖ ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, vertProj, sq_abs]

/-- The points of a link have bounded height. -/
theorem exists_abs_apply_two_le (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ H, ∀ i t, |L i t 2| ≤ H := by
  have h : ∀ i, ∃ H, ∀ t, |L i t 2| ≤ H := fun i => by
    have hc : Continuous fun t => |L i t 2| :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L.contDiff i).continuous).abs
    have hp : Function.Periodic (fun t => |L i t 2|) (2 * Real.pi) :=
      (L.periodic i).comp fun p : EuclideanSpace ℝ (Fin 3) => |p 2|
    obtain ⟨H, hH⟩ := (hp.compact_of_continuous Real.two_pi_pos.ne' hc).bddAbove
    exact ⟨H, fun t => hH ⟨t, rfl⟩⟩
  choose H hH using h
  obtain ⟨B, hB⟩ := (finite_range H).bddAbove
  exact ⟨B, fun i t => (hH i t).trans (hB ⟨i, rfl⟩)⟩

/-- The four-dimensional Euclidean space has dimension `3 + 1`. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The velocity in the sphere is the image of the velocity in space. -/
theorem velocity_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    L.toSphere.velocity i t = mfderiv (𝓡 3) (𝓡 3) stereoInv (L i t) (deriv (L i) t) := by
  have h := mfderiv_comp t (g := stereoInv) (contMDiff_stereoInv.mdifferentiableAt (by simp))
    (((L.contMDiff i).mdifferentiable (by simp)) t)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun f => f (1 : ℝ)) h).trans
    (congrArg (mfderiv (𝓡 3) (𝓡 3) stereoInv (L i t)) (fderiv_apply_one_eq_deriv (f := L i)))

/-- **A turned cylinder is a mutation.**  The images in the 3-sphere of the two links of a
cylinder turn differ by a mutation. -/
theorem IsCylinderTurn.exists_isMutationAlong (h : L.IsCylinderTurn L' a) :
    ∃ φ, L.toSphere.IsMutationAlong L'.toSphere φ a := by
  obtain ⟨w, hw, hw1, hwall⟩ := h.wall
  obtain ⟨H₀, hH₀⟩ := L.exists_abs_apply_two_le
  set H := max H₀ 1 with hHdef
  have hH : ∀ i t, |L i t 2| ≤ H := fun i t => (hH₀ i t).trans (le_max_left _ _)
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH' : ∀ j s, |L' j s 2| ≤ H := fun j s => by
    rcases le_total ‖vertProj (L' j s)‖ 1 with h1 | h1
    · obtain ⟨i, t, e, -⟩ := h.turned j s h1
      rw [e, abs_axisTurn_two]
      exact hH i t
    · obtain ⟨i, t, e, -⟩ := h.kept j s h1
      rw [e]
      exact hH i t
  set g := (1 - w / 2) ^ 2 - (1 - w) ^ 2 with hg
  have hg0 : 0 < g := by nlinarith
  set c := H / Real.sqrt g + 1 with hcdef
  have hc : 0 < c := by positivity
  have hHc : H ^ 2 < c ^ 2 * g := by
    have h2 : Real.sqrt g ^ 2 = g := Real.sq_sqrt hg0.le
    have h3 : H < c * Real.sqrt g := by
      rw [hcdef, add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hg0).ne']
      nlinarith [Real.sqrt_pos.2 hg0]
    calc H ^ 2 < (c * Real.sqrt g) ^ 2 := pow_lt_pow_left₀ h3 (by linarith) two_ne_zero
      _ = c ^ 2 * g := by rw [mul_pow, h2]
  set A := vertStretch c hc.ne' with hA
  have hAp : ∀ x, vertProj (A x) = vertProj x := vertProj_vertStretch c hc.ne'
  have hle : ∀ x : EuclideanSpace ℝ (Fin 3), ‖vertProj x‖ ≤ ‖x‖ := fun x => by
    nlinarith [norm_sq_eq_vertProj_add x, sq_nonneg (x 2), norm_nonneg x,
      norm_nonneg (vertProj x)]
  -- the points inside the cylinder of the two links are in the open ellipsoid
  have hball : ∀ x, (A x ∈ L.carrier ∨ A x ∈ L'.carrier) → ‖vertProj x‖ < 1 → ‖x‖ < 1 := by
    intro x hx hr
    by_cases hnear : 1 - w ≤ ‖vertProj x‖
    · have hx2 : x 2 = 0 := by
        have hk : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ L.carrier → |‖vertProj y‖ - 1| ≤ w →
            y 2 = 0 := fun y hy hyw => by
          obtain ⟨k, hk⟩ := (hwall y hyw).1 hy
          rw [hk]
          simp [wallPoint]
        have hxw : |‖vertProj (A x)‖ - 1| ≤ w := by
          rw [hAp, abs_le]
          constructor <;> linarith
        have hA2 : A x 2 = 0 := by
          rcases hx with hx | hx
          · exact hk _ hx hxw
          · obtain ⟨j, s, e⟩ : ∃ j s, L' j s = A x := by simpa [carrier] using hx
            obtain ⟨i, t, e', -⟩ := h.turned j s (by rw [e, hAp]; linarith)
            have h2 := hk (L i t) (by simp [carrier]) (by
              rw [← norm_vertProj_axisTurn a, ← e', e]; exact hxw)
            have h3 := abs_axisTurn_two a (L i t)
            rw [← e', e, h2, abs_zero] at h3
            exact abs_eq_zero.1 h3
        simpa [hA, vertStretch_apply, hc.ne'] using hA2
      rw [← pow_lt_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, norm_sq_eq_vertProj_add, hx2]
      nlinarith [norm_nonneg (vertProj x)]
    · have h2 : |A x 2| ≤ H := by
        rcases hx with hx | hx <;> obtain ⟨i, t, e⟩ := mem_iUnion.1 hx |>.imp fun _ h => h
        · rw [← e]; exact hH i t
        · rw [← e]; exact hH' i t
      have h3 : c ^ 2 * x 2 ^ 2 < c ^ 2 * g := by
        have : A x 2 = c * x 2 := by simp [hA, vertStretch_apply]
        rw [this] at h2
        calc c ^ 2 * x 2 ^ 2 = |c * x 2| ^ 2 := by rw [sq_abs, mul_pow]
          _ ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ < _ := hHc
      have h4 : x 2 ^ 2 < g := lt_of_mul_lt_mul_left h3 (by positivity)
      rw [← pow_lt_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, norm_sq_eq_vertProj_add]
      nlinarith [norm_nonneg (vertProj x)]
  refine ⟨fun x => stereoInv (A x), contMDiff_stereoInv.comp A.contDiff.contMDiff,
    stereoInv_injective.comp A.injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hd := mfderiv_comp x (g := stereoInv) (contMDiff_stereoInv.mdifferentiableAt (by simp))
      (A.contDiff.contMDiff.mdifferentiableAt (n := 1) (by simp))
    rw [mfderiv_eq_fderiv, A.fderiv] at hd
    show Function.Injective (mfderiv (𝓡 3) (𝓡 3) (stereoInv ∘ A) x)
    rw [hd]
    exact (mfderiv_stereoInv_injective (A x)).comp A.injective
  · refine ⟨w / 2, half_pos hw, fun x hx => ?_⟩
    rw [carrier_toSphere, stereoInv_injective.mem_set_image, ← range_wallPoint, exists_range_iff]
    rw [abs_lt] at hx
    by_cases hnear : 1 - w ≤ ‖vertProj x‖
    · rw [hwall (A x) (by rw [hAp, abs_le]; constructor <;> linarith [hle x]), hAp]
      have hz : ∀ (r : ℝ) k, A (r • wallPoint k) = r • wallPoint k := fun r k => by
        ext j; fin_cases j <;> simp [hA, vertStretch_apply, wallPoint]
      constructor
      · rintro ⟨k, hk⟩
        rw [← hz, A.injective.eq_iff] at hk
        refine ⟨k, ?_⟩
        have : ‖x‖ = ‖vertProj x‖ := by
          rw [← pow_left_inj₀ (norm_nonneg x) (norm_nonneg _) two_ne_zero,
            norm_sq_eq_vertProj_add, show x 2 = 0 by rw [hk]; simp [wallPoint]]
          ring
        rwa [this]
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : ‖vertProj x‖ = ‖x‖ := by
          conv_lhs => rw [hk]
          rw [vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs,
            abs_norm]
        rw [this, ← hz, ← hk]
    · push Not at hnear
      refine iff_of_false (fun hx' => ?_) ?_
      · obtain ⟨i, t, e⟩ : ∃ i t, L i t = A x := by simpa [carrier] using hx'
        have h2 : |c * x 2| ≤ H := by
          have := hH i t
          rwa [e, show A x 2 = c * x 2 by simp [hA, vertStretch_apply]] at this
        have h4 : g < x 2 ^ 2 := by
          nlinarith [norm_sq_eq_vertProj_add x, norm_nonneg (vertProj x), norm_nonneg x]
        have h3 : c ^ 2 * x 2 ^ 2 ≤ H ^ 2 := by
          calc c ^ 2 * x 2 ^ 2 = |c * x 2| ^ 2 := by rw [sq_abs, mul_pow]
            _ ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith
      · rintro ⟨k, hk⟩
        rw [hk, vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs,
          abs_norm] at hnear
        linarith
  · intro q hq
    rw [carrier_toSphere, carrier_toSphere]
    by_cases hq' : q ∈ range stereoInv
    · obtain ⟨y, rfl⟩ := hq'
      obtain ⟨x, rfl⟩ := A.surjective y
      have hx : ¬ ‖x‖ < 1 := fun hb => hq ⟨x, mem_ball_zero_iff.2 hb, rfl⟩
      rw [stereoInv_injective.mem_set_image, stereoInv_injective.mem_set_image]
      constructor <;> intro hm
      · obtain ⟨j, s, e⟩ : ∃ j s, L' j s = A x := by simpa [carrier] using hm
        have h1 : 1 ≤ ‖vertProj x‖ := not_lt.1 fun hr => hx (hball x (Or.inr hm) hr)
        obtain ⟨i, t, e', -⟩ := h.kept j s (by rwa [e, hAp])
        rw [← e, e']
        simp [carrier]
      · obtain ⟨i, t, e⟩ : ∃ i t, L i t = A x := by simpa [carrier] using hm
        have h1 : 1 ≤ ‖vertProj x‖ := not_lt.1 fun hr => hx (hball x (Or.inl hm) hr)
        rw [← e]
        exact h.kept_mem i t (by rwa [e, hAp])
    · constructor <;> rintro ⟨y, -, rfl⟩ <;> exact absurd (mem_range_self y) hq'
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [halfTurn_eq_axisTurn, carrier_toSphere, carrier_toSphere,
      stereoInv_injective.mem_set_image, stereoInv_injective.mem_set_image, hA,
      vertStretch_axisTurn, ← hA]
    constructor <;> intro hm
    · obtain ⟨j, s, e⟩ : ∃ j s, L' j s = axisTurn a (A x) := by simpa [carrier] using hm
      obtain ⟨i, t, e', -⟩ := h.turned j s
        (by rw [e, norm_vertProj_axisTurn, hAp]; exact (hle x).trans hx)
      rw [← (axisTurn a).injective (e'.symm.trans e)]
      simp [carrier]
    · obtain ⟨i, t, e⟩ : ∃ i t, L i t = A x := by simpa [carrier] using hm
      rw [← e]
      exact h.turned_mem i t (by rw [e, hAp]; exact (hle x).trans hx)
  · intro i t j s heq hout
    have e : L' j s = L i t := stereoInv_injective heq
    obtain ⟨x, hx⟩ := A.surjective (L i t)
    have h1 : 1 ≤ ‖vertProj (L' j s)‖ := by
      rw [e, ← hx, hAp]
      refine not_lt.1 fun hr => hout ⟨x, mem_ball_zero_iff.2 (hball x ?_ hr), ?_⟩
      · exact Or.inl (by rw [hx]; simp [carrier])
      · show stereoInv (A x) = stereoInv (L i t)
        rw [hx]
    obtain ⟨i', t', e', hd⟩ := h.kept j s h1
    refine ⟨1, one_pos, ?_⟩
    have hdd : deriv (L' j) s = deriv (L i) t :=
      hd.trans (deriv_eq_of_apply_eq L (e'.symm.trans e))
    rw [one_smul, velocity_toSphere, velocity_toSphere]
    generalize L' j s = y at e ⊢
    subst e
    exact congrArg _ hdd
  · refine ⟨1, fun x hx i t j s v hi hj hv => ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    simp only [halfTurn_eq_axisTurn] at hj ⊢
    have ei : L i t = A x := stereoInv_injective hi
    have ej : L' j s = axisTurn a (A x) := by
      rw [hA, ← vertStretch_axisTurn, ← hA]
      exact stereoInv_injective hj
    obtain ⟨i', t', e', hd⟩ := h.turned j s
      (by rw [ej, norm_vertProj_axisTurn, hAp]; exact (hle x).trans hx)
    have hdd : deriv (L' j) s = axisTurn a (deriv (L i) t) :=
      hd.trans (congrArg (axisTurn a) (deriv_eq_of_apply_eq L
        ((axisTurn a).injective (e'.symm.trans ej) |>.trans ei.symm)))
    have hphi : ∀ (y u : EuclideanSpace ℝ (Fin 3)),
        mfderiv (𝓡 3) (𝓡 3) (fun p => stereoInv (A p)) y u =
          mfderiv (𝓡 3) (𝓡 3) stereoInv (A y) (A u) := by
      intro y u
      have hd := mfderiv_comp y (g := stereoInv)
        (contMDiff_stereoInv.mdifferentiableAt (by simp))
        (A.contDiff.contMDiff.mdifferentiableAt (n := 1) (by simp))
      rw [mfderiv_eq_fderiv, A.fderiv] at hd
      exact congrArg (fun f => f u) hd
    have hv' : mfderiv (𝓡 3) (𝓡 3) stereoInv (A x) (A v) =
        mfderiv (𝓡 3) (𝓡 3) stereoInv (A x) (deriv (L i) t) := by
      refine (hphi x v).symm.trans (hv.trans ?_)
      rw [velocity_toSphere]
      exact congrArg (fun z => mfderiv (𝓡 3) (𝓡 3) stereoInv z (deriv (L i) t)) ei
    have hAv : A v = deriv (L i) t := mfderiv_stereoInv_injective (A x) hv'
    refine ⟨1, one_pos, ?_⟩
    rw [Units.val_one, Int.cast_one, one_mul, one_smul]
    refine (velocity_toSphere L' j s).trans (Eq.trans ?_ (hphi (axisTurn a x) (axisTurn a v)).symm)
    rw [hA, vertStretch_axisTurn, vertStretch_axisTurn, ← hA, hAv, ← hdd]
    exact congrArg (fun z => mfderiv (𝓡 3) (𝓡 3) stereoInv z (deriv (L' j) s)) ej

end Link

end Knot
