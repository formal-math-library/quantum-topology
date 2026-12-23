/-
Seifert matrices of the two links of a crossing change.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Knot.CrossingTwist.Linking
import Canon.Lemmas.Knot.SeifertOpenTransport
import Canon.Lemmas.Surface.PlaneMaps

/-!
# Seifert matrices at a crossing change

Let `L₊` and `L₋` differ by the crossing in the ball `φ`.  The twist in the ball carries `L₊` to
`L₋`.  So a Seifert surface of `L₊` that misses the circle `φ '' coreSet`, with matrix `S`, gives
a Seifert matrix `S + u uᵀ` of `L₋`, and one of `L₋` a Seifert matrix `S - u uᵀ` of `L₊`.

## Main results

* `Knot.CrossingTwist.ballTwist_strands`: the twist carries `L₊` to `L₋`.
* `Knot.CrossingTwist.exists_isSeifertMatrix_add_vecMulVec`,
  `Knot.CrossingTwist.exists_isSeifertMatrix_sub_vecMulVec`.
-/

open Set Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot.CrossingTwist

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

include hinj in
/-- The inverse twist in the ball keeps the complement of the circle. -/
theorem ballUntwist_notMem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ballUntwist φ p ∉ φ '' coreSet :=
  inBall_notMem hinj (fun _ => untwistMap_eq_self) (fun _ => untwistMap_notMem_coreSet)
    (fun _ => untwistMap_mem_standardBall) hp

include hφ hinj hdet in
/-- The inverse twist in the ball preserves the orientation. -/
theorem det_fderiv_ballUntwist_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    0 < (fderiv ℝ (ballUntwist φ) p).det := by
  have hU : IsOpen (φ '' coreSet)ᶜ := by
    rw [← range_coreKnot hφ hinj hdet]
    exact ((coreKnot hφ hinj hdet).isCompact_range_component 0).isClosed.isOpen_compl
  have hg : ∀ x, fderiv ℝ (ballTwist φ) (ballUntwist φ p) (fderiv ℝ (ballUntwist φ) p x) = x :=
    fderiv_apply_fderiv_of_leftInvOn hU (fun _ => ballTwist_ballUntwist hinj)
      (fun _ => ballUntwist_notMem hinj)
      (fun q hq => (contDiffAt_ballUntwist hφ hinj hdet hq).contDiffWithinAt)
      (fun q hq => (contDiffAt_ballTwist hφ hinj hdet hq).contDiffWithinAt) hp
  have h2 := det_fderiv_ballTwist_pos hφ hinj hdet (ballUntwist_notMem hinj hp)
  have h3 : (fderiv ℝ (ballTwist φ) (ballUntwist φ p)).det *
      (fderiv ℝ (ballUntwist φ) p).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      show (fderiv ℝ (ballTwist φ) (ballUntwist φ p) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (fderiv ℝ (ballUntwist φ) p :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id from
        LinearMap.ext hg, LinearMap.det_id]
  exact pos_of_mul_pos_right (h3.symm ▸ one_pos) h2.le

/-- **The twist keeps the linking number of a closed curve with its circle.** -/
theorem curveLinkingNumber_core_ballTwist {α : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hp : Function.Periodic α (2 * Real.pi))
    (hαc : ∀ t, α t ∉ φ '' coreSet) :
    curveLinkingNumber (coreKnot hφ hinj hdet 0) (fun t => ballTwist φ (α t)) =
      curveLinkingNumber (coreKnot hφ hinj hdet 0) α := by
  have hℓ : ∀ z, curveLoop α hα.continuous hp z ∉ φ '' coreSet := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [curveLoop_exp]
    exact hαc t
  have hc : ContDiff ℝ 1 (coreKnot hφ hinj hdet 0) :=
    ((coreKnot hφ hinj hdet).contDiff 0).of_le ENat.LEInfty.out
  have hhα : ContDiff ℝ ∞ fun t => ballTwist φ (α t) := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_ballTwist hφ hinj hdet (hαc t)).comp t hα.contDiffAt
  rw [curveLinkingNumber_eq_linkingWith hc ((coreKnot hφ hinj hdet).periodic 0)
      (hhα.of_le ENat.LEInfty.out) (twistLoop hφ hinj hdet _ hℓ)
      (fun z => notMem_range_coreKnot hφ hinj hdet (ballTwist_notMem hinj (hℓ z)))
      (fun t => by simp [curveLoop_exp]),
    curveLinkingNumber_eq_linkingWith hc ((coreKnot hφ hinj hdet).periodic 0)
      (hα.of_le ENat.LEInfty.out) _ (fun z => notMem_range_coreKnot hφ hinj hdet (hℓ z))
      (fun t => curveLoop_exp _ _ _ t)]
  exact linkingWith_core_twistLoop hφ hinj hdet _ hℓ fun z => ballTwist_notMem hinj (hℓ z)

/-- **The linking number of two smooth closed curves under the inverse twist.** -/
theorem curveLinkingNumber_ballUntwist {α β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hpα : Function.Periodic α (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hne : ∀ s t, α s ≠ β t)
    (hαc : ∀ t, α t ∉ φ '' coreSet) (hβc : ∀ t, β t ∉ φ '' coreSet) :
    curveLinkingNumber (fun t => ballUntwist φ (α t)) (fun t => ballUntwist φ (β t)) =
      curveLinkingNumber α β -
        curveLinkingNumber (coreKnot hφ hinj hdet 0) α *
          curveLinkingNumber (coreKnot hφ hinj hdet 0) β := by
  have hs : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ γ → (∀ t, γ t ∉ φ '' coreSet) →
      ContDiff ℝ ∞ fun t => ballUntwist φ (γ t) := fun hγ hγc =>
    contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_ballUntwist hφ hinj hdet (hγc t)).comp t hγ.contDiffAt
  have hpa : Function.Periodic (fun t => ballUntwist φ (α t)) (2 * Real.pi) := fun t => by
    simp only [hpα t]
  have hpb : Function.Periodic (fun t => ballUntwist φ (β t)) (2 * Real.pi) := fun t => by
    simp only [hpβ t]
  have hca : ∀ t, ballUntwist φ (α t) ∉ φ '' coreSet := fun t => ballUntwist_notMem hinj (hαc t)
  have hcb : ∀ t, ballUntwist φ (β t) ∉ φ '' coreSet := fun t => ballUntwist_notMem hinj (hβc t)
  have h := curveLinkingNumber_ballTwist hφ hinj hdet (hs hα hαc) (hs hβ hβc) hpa hpb
    (fun s t e => hne s t (by
      rw [← ballTwist_ballUntwist hinj (hαc s), e, ballTwist_ballUntwist hinj (hβc t)])) hca hcb
  have e1 := curveLinkingNumber_core_ballTwist hφ hinj hdet (hs hα hαc) hpa hca
  have e2 := curveLinkingNumber_core_ballTwist hφ hinj hdet (hs hβ hβc) hpb hcb
  simp only [ballTwist_ballUntwist hinj (hαc _), ballTwist_ballUntwist hinj (hβc _)] at h e1 e2
  rw [← e1, ← e2] at h
  linarith

/-- The strands of the standard crossing miss the circle, and the twist mirrors them. -/
theorem twistMap_of_mem_crossingArcs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingArcs) :
    (p = overArc (p 0) ∨ p = underArc (p 1)) ∧ p ∉ coreSet := by
  rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · have e : p = overArc (p 0) := by
      ext k
      fin_cases k <;> simp [overArc, h1, h2]
    exact ⟨Or.inl e, e ▸ (twistMap_overArc _).1⟩
  · have e : p = underArc (p 1) := by
      ext k
      fin_cases k <;> simp [underArc, h0, h2]
    exact ⟨Or.inr e, e ▸ (twistMap_underArc _).1⟩

variable {n : ℕ} {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

include hinj in
/-- **The twist in the ball carries the positive link to the negative one.** -/
theorem ballTwist_strands
    (hcross : ∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
        Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
        Lm j (b + d * t) = φ (mirrorMap (underArc t)))
    (hcar : Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    (hout : ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) (k : Fin n) (s : ℝ) :
    Lp k s ∉ φ '' coreSet ∧ Lm k s = ballTwist φ (Lp k s) := by
  obtain ⟨i, j, a, b, c, d, -, -, hover, hunder⟩ := hcross
  have hcore : coreSet ⊆ Skein.standardBall :=
    coreSet_subset_supportSet.trans supportSet_subset_standardBall
  by_cases hb : Lp k s ∈ φ '' Skein.standardBall
  · obtain ⟨q, ⟨hq, hqb⟩, hqe⟩ : Lp k s ∈ φ '' (crossingArcs ∩ Skein.standardBall) :=
      hcar ▸ ⟨Link.mem_carrier.2 ⟨k, s, rfl⟩, hb⟩
    obtain ⟨hq', hqc⟩ := twistMap_of_mem_crossingArcs hq
    refine ⟨fun ⟨x, hx, hxe⟩ => hqc (hinj (hcore hx) hqb (hxe.trans hqe.symm) ▸ hx), ?_⟩
    rw [← hqe, ballTwist_apply hinj hqb]
    have key : ∀ (l : Fin n) (u : ℝ), Lp l u = Lp k s → Lm k s = Lm l u := fun l u h => by
      obtain ⟨rfl, m, hm⟩ := Lp.injective h
      rw [show s = u - m * (2 * Real.pi) by linarith]
      exact (Lm.periodic l).sub_int_mul_eq m
    rcases hq' with e | e
    · have ht : q 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hqb 0)
      rw [e, (twistMap_overArc _).2,
        key i _ ((hover _ ht).1.trans (by rw [← e, hqe])), (hover _ ht).2]
    · have ht : q 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hqb 1)
      rw [e, (twistMap_underArc _).2,
        key j _ ((hunder _ ht).1.trans (by rw [← e, hqe])), (hunder _ ht).2]
  · refine ⟨fun h => hb (image_mono hcore h), ?_⟩
    rw [ballTwist_eq_self hinj fun h => hb (image_mono supportSet_subset_standardBall h),
      hout k s hb]

/-- **Seifert matrices from the positive to the negative crossing.**  A Seifert surface of `L₊`
that misses the circle of the crossing, with matrix `S`, gives the Seifert matrix `S + u uᵀ` of
`L₋`. -/
theorem exists_isSeifertMatrix_add_vecMulVec
    (hball : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hcross : ∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
        Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
        Lm j (b + d * t) = φ (mirrorMap (underArc t)))
    (hcar : Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    (hout : ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s)
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface Lp F ν) (hdisj : Disjoint F (φ '' coreSet)) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ u : Fin r → ℤ, IsSeifertMatrix Lm (S + Matrix.vecMulVec u u) := by
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hball.1
  have hdet : ∀ x, 0 < (fderiv ℝ φ x).det :=
    (Manifold.Orientation.preserves_ofModel_iff _ hφ.continuous (hφ.differentiable (by simp))
      fun _ _ => rfl).1 hball.2.1
  have hinj := hball.2.2
  set c := coreKnot hφ hinj hdet with hc
  have hU : IsOpen (φ '' coreSet)ᶜ := by
    rw [← range_coreKnot hφ hinj hdet]
    exact (c.isCompact_range_component 0).isClosed.isOpen_compl
  obtain ⟨u, hu⟩ := IsSeifertMatrix.exists_of_openDiffeo (h := ballTwist φ) (g := ballUntwist φ)
    hU (fun _ => ballTwist_notMem hinj) (fun _ => ballUntwist_notMem hinj)
    (fun _ => ballUntwist_ballTwist hinj) (fun _ => ballTwist_ballUntwist hinj)
    (fun q hq => (contDiffAt_ballTwist hφ hinj hdet hq).contDiffWithinAt)
    (fun q hq => (contDiffAt_ballUntwist hφ hinj hdet hq).contDiffWithinAt)
    (fun _ => det_fderiv_ballTwist_pos hφ hinj hdet) ((c.contDiff 0).of_le ENat.LEInfty.out)
    (c.periodic 0) (range_coreKnot hφ hinj hdet ▸ disjoint_compl_right) 1
    (fun α β hα hβ hpα hpβ hαc hβc hne => by
      rw [one_mul]
      exact curveLinkingNumber_ballTwist hφ hinj hdet hα hβ hpα hpβ hne hαc hβc)
    (fun k s => (ballTwist_strands hinj hcross hcar hout k s).2) hF
    (subset_compl_iff_disjoint_right.2 hdisj) hS
  exact ⟨u, by simpa using hu⟩

/-- **Seifert matrices from the negative to the positive crossing.**  A Seifert surface of `L₋`
that misses the circle of the crossing, with matrix `S`, gives the Seifert matrix `S - u uᵀ` of
`L₊`. -/
theorem exists_isSeifertMatrix_sub_vecMulVec
    (hball : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hcross : ∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
        Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
        Lm j (b + d * t) = φ (mirrorMap (underArc t)))
    (hcar : Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    (hout : ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s)
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface Lm F ν) (hdisj : Disjoint F (φ '' coreSet)) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ u : Fin r → ℤ, IsSeifertMatrix Lp (S - Matrix.vecMulVec u u) := by
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hball.1
  have hdet : ∀ x, 0 < (fderiv ℝ φ x).det :=
    (Manifold.Orientation.preserves_ofModel_iff _ hφ.continuous (hφ.differentiable (by simp))
      fun _ _ => rfl).1 hball.2.1
  have hinj := hball.2.2
  set c := coreKnot hφ hinj hdet with hc
  have hU : IsOpen (φ '' coreSet)ᶜ := by
    rw [← range_coreKnot hφ hinj hdet]
    exact (c.isCompact_range_component 0).isClosed.isOpen_compl
  obtain ⟨u, hu⟩ := IsSeifertMatrix.exists_of_openDiffeo (h := ballUntwist φ) (g := ballTwist φ)
    (L := Lm) (L' := Lp)
    hU (fun _ => ballUntwist_notMem hinj) (fun _ => ballTwist_notMem hinj)
    (fun _ => ballTwist_ballUntwist hinj) (fun _ => ballUntwist_ballTwist hinj)
    (fun q hq => (contDiffAt_ballUntwist hφ hinj hdet hq).contDiffWithinAt)
    (fun q hq => (contDiffAt_ballTwist hφ hinj hdet hq).contDiffWithinAt)
    (fun _ => det_fderiv_ballUntwist_pos hφ hinj hdet) ((c.contDiff 0).of_le ENat.LEInfty.out)
    (c.periodic 0) (range_coreKnot hφ hinj hdet ▸ disjoint_compl_right) (-1)
    (fun α β hα hβ hpα hpβ hαc hβc hne => by
      rw [curveLinkingNumber_ballUntwist hφ hinj hdet hα hβ hpα hpβ hne hαc hβc]
      ring)
    (fun k s => by
      obtain ⟨hc', e⟩ := ballTwist_strands hinj hcross hcar hout k s
      rw [e, ballUntwist_ballTwist hinj hc']) hF
    (subset_compl_iff_disjoint_right.2 hdisj) hS
  exact ⟨u, by simpa [sub_eq_add_neg] using hu⟩

end Knot.CrossingTwist
