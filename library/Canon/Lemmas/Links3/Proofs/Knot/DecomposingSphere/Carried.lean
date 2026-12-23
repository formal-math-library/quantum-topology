import Canon.Lemmas.Knot.ConePunctured
import Canon.Lemmas.Knot.Solvable.CappedTube
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.SumPrinciple.BoxClamp
import Canon.Lemmas.Knot.SumPrinciple.SmoothSphereSum
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# The standard picture of a connected sum, carried along

Three knots in sum position show a connected sum, cut by the plane into its summands. A
diffeomorphism of the 3-sphere that takes the plane to a set `S` and the sum to a knot makes of this
a cut of the knot along `S` into the summands.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace Published3.Links.DecomposingSphere

open Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The picture of a connected sum, carried along by an embedding `g` of the space without a point
off the plane: the image `S` of the plane splits the image of the sum into the summands. -/
theorem splitsAlong_of_isSumPosition {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffOn ℝ ∞ g {q}ᶜ) (hgi : InjOn g {q}ᶜ)
    (hgd : ∀ x, x ≠ q → 0 < (fderiv ℝ g x).det) (hgS : ∀ x, x ≠ q → (g x ∈ S ↔ x 0 = 0))
    (hq : q 0 ≠ 0) {k₁ k₂ k j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (hk : ∀ t, k 0 t ≠ q) {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : IsCrossingReparam φ a b) (hj : ∀ t, j 0 (φ t) = g (k 0 t)) :
    SplitsAlong S j a b k₁ k₂ := by
  obtain ⟨⟨c₁, hc₁, hcap₁, hneg⟩, ⟨c₂, hc₂, hcap₂, hpos⟩, hkk₂, hkk₁⟩ := hs
  have hq0 : 0 < |q 0| := abs_pos.2 hq
  -- the space pressed into a slab that misses the point
  obtain ⟨Φ, hΦs, hΦi, hΦd, hΦb, hΦe, hΦ0, hΦp⟩ := exists_boxClamp
    (a := ![|q 0| / 2, 1, 1]) (b := ![|q 0|, 2, 2])
    (fun i => by fin_cases i <;> simp [hq0]) (fun i => by fin_cases i <;> simp [hq0])
  have hΦq : ∀ x, Φ x ≠ q := fun x h => (hΦb x 0).ne (by rw [h]; rfl)
  set η : ℝ := min (min (-c₁) c₂) (|q 0| / 2)
  have hη : 0 < η := lt_min (lt_min (neg_pos.2 hc₁) hc₂) (half_pos hq0)
  have hcirc : ∀ t, |Real.cos t| < η → Φ (unknotCurve t) = unknotCurve t := fun t ht => by
    ext i
    refine hΦe _ i ?_
    fin_cases i
    · exact (lt_of_lt_of_le ht (min_le_right _ _)).le
    · exact Real.abs_sin_le_one t
    · simp [unknotCurve]
  have hkc : ∀ t, |Real.cos t| < η → k 0 t = unknotCurve t := fun t ht => by
    have h := abs_lt.1 (lt_of_lt_of_le ht (min_le_left _ _))
    rcases le_total (Real.cos t) 0 with h0 | h0
    · rw [hkk₁ t h0]
      exact hcap₁ t (by linarith [min_le_left (-c₁) c₂])
    · rw [hkk₂ t h0]
      exact hcap₂ t (by linarith [min_le_right (-c₁) c₂])
  have hkneg : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0 := fun t ht => by
    rw [hkk₁ t ht.le]
    exact hneg t ht
  have hkpos : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0 := fun t ht => by
    rw [hkk₂ t ht.le]
    exact hpos t ht
  -- the pressed circle and the two closures by it
  obtain ⟨w, hw, hwu⟩ := Link.exists_comp_isotopic_of_det_pos hΦs hΦi hΦd unknot
  have hw0 : ∀ t, w 0 t = Φ (unknotCurve t) := fun t => hw 0 t
  have hwc : ∀ t, |Real.cos t| < η → w 0 t = unknotCurve t := fun t ht => by rw [hw0, hcirc t ht]
  have hwpos : ∀ t, 0 < Real.cos t → 0 < (w 0 t) 0 := fun t ht => by
    rw [hw0]
    exact (hΦp _ 0).2 ht
  have hwneg : ∀ t, Real.cos t < 0 → (w 0 t) 0 < 0 := fun t ht => by
    rw [hw0]
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
    · exact ht.not_gt ((hΦp _ 0).1 h)
    · exact ht.ne ((hΦ0 _ 0).1 h)
  have hkw : ∀ t, |Real.cos t| < η → k 0 t = w 0 t := fun t ht => by rw [hkc t ht, hwc t ht]
  obtain ⟨m₁, hm₁⟩ := exists_link_of_halves_of_sides k w hη hkw
    (apply_zero_nonpos_of_circle_germ hη hkc hkneg) hwpos
  obtain ⟨m₂, hm₂⟩ := exists_link_of_halves_of_sides w k hη (fun t ht => (hkw t ht).symm)
    (apply_zero_nonpos_of_circle_germ hη hwc hwneg) hkpos
  have hi₁ : m₁.IsotopicB k₁ := isotopic_left_closure_of_circle_germ hη hkc hwc hkneg hwneg hwpos
    hwu hm₁ fun t => by
      split_ifs with h
      · exact (hkk₁ t h).symm
      · exact hcap₁ t (hc₁.trans (not_le.1 h))
  have hi₂ : m₂.IsotopicB k₂ := isotopic_right_closure_of_circle_germ hη hkc hwc hkpos hwneg hwpos
    hwu hm₂ fun t => by
      split_ifs with h
      · exact hcap₂ t (h.trans_lt hc₂)
      · exact (hkk₂ t (not_le.1 h).le).symm
  have hq₁ : ∀ i t, m₁ i t ≠ q := fun i t => by
    rw [Subsingleton.elim i 0, hm₁]
    split_ifs
    · exact hk t
    · exact hw0 t ▸ hΦq _
  have hq₂ : ∀ i t, m₂ i t ≠ q := fun i t => by
    rw [Subsingleton.elim i 0, hm₂]
    split_ifs
    · exact hw0 t ▸ hΦq _
    · exact hk t
  -- their images
  obtain ⟨κ₁, hκ₁⟩ := Link.exists_eq_comp_of_injOn isOpen_compl_singleton hg hgi
    (fun x hx => (hgd x hx).ne') m₁ hq₁
  obtain ⟨κ₂, hκ₂⟩ := Link.exists_eq_comp_of_injOn isOpen_compl_singleton hg hgi
    (fun x hx => (hgd x hx).ne') m₂ hq₂
  have hgat : ∀ x, ContDiffAt ℝ ∞ g (Φ x) := fun x =>
    hg.contDiffAt (isOpen_compl_singleton.mem_nhds (hΦq x))
  refine ⟨φ, j.reparam (fun _ => φ) (fun _ => hφ.contDiff) (fun _ => hφ.deriv_pos)
      (fun _ => hφ.add_two_pi), κ₁, κ₂, fun x => g (Φ x), hφ, fun t => rfl,
    ⟨contDiff_iff_contDiffAt.2 fun x => (hgat x).comp x hΦs.contDiffAt,
      fun x y h => hΦi (hgi (hΦq x) (hΦq y) h), fun x => ?_,
      fun x => (hgS _ (hΦq x)).trans (hΦ0 x 0), ⟨η, hη, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun t => ?_, fun t => ?_,
    (Link.isotopic_of_injOn_compl_singleton q hg hgi hgd m₁ κ₁ hq₁ hκ₁).trans hi₁,
    (Link.isotopic_of_injOn_compl_singleton q hg hgi hgd m₂ κ₂ hq₂ hκ₂).trans hi₂⟩
  · rw [show fderiv ℝ (fun x => g (Φ x)) x = (fderiv ℝ g (Φ x)).comp (fderiv ℝ Φ x) from
      fderiv_comp x ((hgat x).differentiableAt (by simp)) (hΦs.differentiable (by simp) x)]
    exact (mul_pos (hgd _ (hΦq x)) (hΦd x)).trans_eq (LinearMap.det_comp _ _).symm
  · exact (hj t).trans (by rw [hkc t ht]; exact congrArg g (hcirc t ht).symm)
  · rw [Link.reparam_apply, hj, hgS _ (hk t)] at ht
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    exacts [(hkneg t h).ne ht, (hkpos t h).ne' ht]
  · rw [hκ₁, hm₁, Link.reparam_apply, hj, hw0]
    split_ifs <;> rfl
  · rw [hκ₂, hm₂, Link.reparam_apply, hj, hw0]
    split_ifs <;> rfl

/-- A point of the space lies on the plane if its copy in the 3-sphere does. -/
theorem stereoInv_apply_zero_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ↔ x 0 = 0 := by
  rw [SumTubes.stereoInv_apply_zero, mul_eq_zero, or_iff_right (by positivity)]

/-- A diffeomorphism of the 3-sphere, read in the space, where it is defined off a point. -/
theorem exists_reading (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hψ : Manifold.IsSmoothlyIsotopicRefl ψ)
    (hψS : ψ '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = stereoInv '' S) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)),
      q 0 ≠ 0 ∧ (∀ x, x ≠ q → stereoInv (g x) = ψ (stereoInv x)) ∧ ψ (stereoInv q) = spherePole ∧
        ContDiffOn ℝ ∞ g {q}ᶜ ∧ InjOn g {q}ᶜ ∧ (∀ x, x ≠ q → 0 < (fderiv ℝ g x).det) ∧
          ∀ x, x ≠ q → (g x ∈ S ↔ x 0 = 0) := by
  have ho : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ := by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hψ.exists_family
    rw [← show ⇑(Ψ 1) = ψ from funext h1]
    exact Manifold.Orientation.preserves_of_diffeomorph_family _ Ψ hΨ (Diffeomorph.ext h0) 1
  have hP : (ψ.symm spherePole : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0 := fun h => by
    obtain ⟨x, -, hx⟩ := hψS.subset ⟨_, h, ψ.apply_symm_apply _⟩
    exact stereoInv_ne_spherePole x hx
  have hne : ψ.symm spherePole ≠ spherePole := fun h => hP (by
    rw [h]
    simp [spherePole])
  set q := stereoProj (ψ.symm spherePole)
  have hq : ψ (stereoInv q) = spherePole := by
    rw [stereoInv_stereoProj_of_ne_spherePole hne, ψ.apply_symm_apply]
  have hpole : ∀ x, x ≠ q → ψ (stereoInv x) ≠ spherePole := fun x hx h =>
    hx (stereoInv_injective (ψ.injective (h.trans hq.symm)))
  have hg : ∀ x, x ≠ q → stereoInv (stereoProj (ψ (stereoInv x))) = ψ (stereoInv x) := fun x hx =>
    stereoInv_stereoProj_of_ne_spherePole (hpole x hx)
  have hsm : ContDiffOn ℝ ∞ (fun x => stereoProj (ψ (stereoInv x))) {q}ᶜ :=
    (contMDiffOn_stereoProj_coe.comp (ψ.contMDiff.comp contMDiff_stereoInv).contMDiffOn
      hpole).contDiffOn
  refine ⟨fun x => stereoProj (ψ (stereoInv x)), q, fun h => hP ?_, hg, hq, hsm,
    fun x hx y hy h => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← stereoInv_stereoProj_of_ne_spherePole hne]
    exact (stereoInv_apply_zero_eq_zero_iff q).2 h
  · have h1 : ψ (stereoInv x) = ψ (stereoInv y) := by
      rw [← hg x hx, ← hg y hy]
      exact congrArg stereoInv h
    exact stereoInv_injective (ψ.injective h1)
  · refine Manifold.Orientation.det_pos_of_preservesAt_euclidean
      (Manifold.Orientation.PreservesAt.of_comp_left (preserves_stereoInv _) ?_
        (contMDiff_stereoInv.mdifferentiable (by simp) _)
        ((hsm.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt
          (by simp)).mdifferentiableAt)
    refine ((ho (stereoInv x)).comp (preserves_stereoInv x)
      (ψ.contMDiff.mdifferentiable (by simp) _)
      (contMDiff_stereoInv.mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using (hg y hy).symm
  · rw [← stereoInv_injective.mem_set_image, hg x hx, ← hψS,
      (show Function.Injective ψ from ψ.injective).mem_set_image]
    exact stereoInv_apply_zero_eq_zero_iff x

/-- The picture of a connected sum, carried along by a diffeomorphism of the 3-sphere. -/
theorem splitsAlong_of_diffeomorph {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hψ : Manifold.IsSmoothlyIsotopicRefl ψ)
    (hψS : ψ '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = stereoInv '' S)
    {k₁ k₂ k j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hs : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : IsCrossingReparam φ a b) (hj : ∀ t, ψ (stereoInv (k 0 t)) = stereoInv (j 0 (φ t))) :
    SplitsAlong S j a b k₁ k₂ := by
  obtain ⟨g, q, hq, hgψ, hqP, hg, hgi, hgd, hgS⟩ := exists_reading ψ hψ hψS
  have hk : ∀ t, k 0 t ≠ q := fun t h =>
    stereoInv_ne_spherePole (j 0 (φ t)) (by rw [← hj, h, hqP])
  exact splitsAlong_of_isSumPosition hg hgi hgd hgS hq hs hk hφ fun t =>
    stereoInv_injective (by rw [hgψ _ (hk t), hj])

end Published3.Links.DecomposingSphere
