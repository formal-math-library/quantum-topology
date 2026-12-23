/-
The product structure next to a fibre of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Double.FramePath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# Product structures next to a fibre

Let `J` be a collar of a fibre of a map to the circle in a closed framed three-manifold.  The frame,
a complex structure for which the fibre is a complex curve, and two more maps to the circle can be
changed in the collar so that next to the fibre they are those of a product of the surface and a
line.  The cylinders with a hole along the fibre do not change.

## Main definitions

* `FurtherProofs.PropertyP.IsProductCollar`: the collars in which everything is a product.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_map`: coverings of one open set are identified.
* `FurtherProofs.PropertyP.IsCollar.exists_frame`: the change of the frame.
* `FurtherProofs.PropertyP.IsCollar.exists_turn`: the change of the complex structure.
* `FurtherProofs.PropertyP.IsCollar.exists_root`: the change of a map to the circle.
* `FurtherProofs.PropertyP.IsCollar.exists_isProductCollar`: all together.
* `FurtherProofs.PropertyP.IsStack.exists_map_of_sq`: cylinders with holes do not change.
* `FurtherProofs.PropertyP.IsStack.exists_isProductCollar`: the cylinders with holes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e e' : Fin 4 → (w : W) → TangentSpace I w}
  {A A' : Fin 2 → W → ℂ} {U : Opens W}

/-- **Coverings of one open set** are identified, if the functions which define them differ by
squares, the frames are joined by a path, and the complex structures differ by a unit function which
is homotopic to `1`. -/
theorem IsLabelling.exists_map (hA : IsLabelling I A U) (hA' : IsLabelling I A' U)
    (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hee : CarriesFrame id e e') {Q : ℝ × W → ℍ[ℝ]}
    (hQ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ Q) (hQ1 : ∀ p, ‖Q p‖ = 1) (hQ0 : ∀ w, Q (0, w) = 1)
    {r : Fin 2 → W → ℂ} (hr : ∀ i, ContinuousOn (r i) U)
    (hr' : ∀ i, ∀ w ∈ U, A' i w = r i w ^ 2 * A i w) {s s' : W → ℍ[ℝ]}
    (hs : ∀ w, s' w = star (Q (1, w)) * s w * Q (1, w)) :
    ∃ m : hA.piece hE he → hA'.piece hE he', Function.Surjective m ∧ Piece.IsPart m ∧
      Piece.CarriesField m (fun x => s (hA.base hE he x)) (fun x => s' (hA'.base hE he' x)) ∧
      ∀ x, hA'.base hE he' (m x) = hA.base hE he x := by
  obtain ⟨B, hB, hB', hB0, hB1⟩ := hee
  have hU : MapsTo id (U : Set W) U := fun _ h => h
  have hpos : ∀ w, 0 < (B (1, w)).det := fun w => by
    have hc : Continuous fun t : ℝ => (B (t, w)).det := Continuous.matrix_det
      (continuous_matrix fun i j => (hB i j).continuous.comp (Continuous.prodMk_left w))
    by_contra! h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) ⟨1, h⟩ ⟨0, by simp [hB0]⟩
    exact hB' (t, w) ht
  refine ⟨IsLabelling.map hA hE he hA' hE he' hU hr', fun y => ?_,
    IsLabelling.isPart_map hU hr' contMDiffOn_id hr (injOn_id _) fun w _ =>
      ⟨B (1, w), hpos w, fun i => hB1 i w⟩, ?_, IsLabelling.base_map hU hr'⟩
  · exact (IsLabelling.range_map hU hr').symm.subset ⟨_, IsLabelling.base_mem y, rfl⟩
  · have hQs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => star (Q p) :=
      conjugation.contDiff.comp_contMDiff hQ
    refine IsLabelling.carriesField_map hU hr' contMDiffOn_id hr
      (u := fun w => Q (1, w)) (v := fun _ => 1) (P := fun p => B p * pairTurn (star (Q p)) 1)
      (hQ.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn contMDiffOn_const
      (fun i j p _ => (contMDiffAt_mul_apply (fun i j => hB i j p) (fun i j =>
        contMDiffAt_pairTurn (hQs p) contMDiffAt_const i j) i j).contMDiffWithinAt)
      (fun w _ => hQ1 _) (fun _ _ => norm_one) (fun t w _ => ?_) (fun w _ => ?_) (fun i w _ => ?_)
      fun w _ => hs w
    · rw [Matrix.det_mul, det_pairTurn, norm_star, hQ1, norm_one]
      simpa using hB' (t, w)
    · simp only [hB0, hQ0, star_one, pairTurn_one, one_mul]
    · have h := pairTurn_star_mul (hQ1 (1, w)) (norm_one (α := ℍ[ℝ]))
      rw [star_one] at h
      rw [mul_assoc, h, mul_one]
      exact hB1 i w

end Identity

section Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}

/-- A map to the circle has no zeros. -/
theorem IsCircleMap.ne_zero (hE : IsCircleMap E) (x : N) : E x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hE.norm_eq_one]; exact one_ne_zero)

/-- Conjugates of complex structures. -/
theorem conjugate_mul_self {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hv : v * v = -1) :
    star u * v * u * (star u * v * u) = -1 := by
  rw [mul_assoc (star u * v), ← mul_assoc u, ← mul_assoc u, self_mul_star_of_norm_eq_one hu,
    one_mul, ← mul_assoc, mul_assoc (star u), hv, mul_neg_one, neg_mul,
    star_mul_self_of_norm_eq_one hu]

/-- The normal of a stable frame is a complex structure. -/
theorem IsStableFrame.normal_mul_self [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ}
    {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s} (hn : IsStableFrame (𝓡 2) n u) (s : S) :
    normalField n s * normalField n s = -1 := by
  have h := hn.sum_mul_self s
  rw [Fin.sum_univ_three] at h
  refine Quaternion.ext _ _ ((Quaternion.re_mul _ _).trans ?_) ((Quaternion.imI_mul _ _).trans ?_)
    ((Quaternion.imJ_mul _ _).trans ?_) ((Quaternion.imK_mul _ _).trans ?_) <;>
      simp [normalField] <;> linarith

namespace IsCollar

variable (hJ : IsCollar E J ρ)
include hJ

/-- What holds next to the points of a compact fibre holds in a smaller collar. -/
theorem exists_forall [CompactSpace S] {P : N → Prop} (h : ∀ s, ∀ᶠ x in 𝓝 (J (s, 0)), P x) :
    ∃ r ∈ Ioc 0 ρ, ∀ s, ∀ t ∈ Ioo (-r) r, P (J (s, t)) := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ univ, P (J (s, t)) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      (hJ.contMDiff.continuous.comp continuous_swap).continuousAt.eventually (h s)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min r ρ, ⟨lt_min hr hJ.pos, min_le_right _ _⟩, fun s t ht => h2 ?_ s trivial⟩
  rw [Real.dist_eq, sub_zero]
  exact (abs_lt.2 ht).trans_le (min_le_left _ _)

/-- A function which is `1` next to the fibre and vanishes off the collar. -/
theorem exists_cutoff (hE : IsCircleMap E) :
    ∃ χ : N → ℝ, ∃ r ∈ Ioc 0 ρ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, ∀ t ∈ Ioo (-r) r, χ (J (s, t)) = 1) ∧ tsupport χ ⊆ J '' {p | p.2 ∈ Ioo (-ρ) ρ} := by
  have h1 : {z : ℂ | |z.arg| < ρ} ∈ 𝓝 1 :=
    (Complex.continuousAt_arg Complex.one_mem_slitPlane).abs.eventually_lt_const (by
      simpa using hJ.pos)
  obtain ⟨R, hR, hR1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  let b : ContDiffBump (1 : ℂ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, b (Complex.exp (t * Complex.I)) = 1 := by
    have h3 : Tendsto (fun t : ℝ => Complex.exp (t * Complex.I)) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h3.eventually b.eventuallyEq_one
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨fun x => b (E x), min r ρ, ⟨lt_min hr hJ.pos, min_le_right _ _⟩,
    b.contDiff.comp_contMDiff hE.contMDiff, fun x => ⟨b.nonneg, b.le_one⟩, fun s t ht => ?_,
    fun x hx => ?_⟩
  · have h4 : |t| < min r ρ := abs_lt.2 ht
    simp only [hJ.apply_eq s t (abs_lt.1 (h4.trans_le (min_le_right _ _)))]
    exact h3 (by rw [Real.dist_eq, sub_zero]; exact h4.trans_le (min_le_left _ _))
  · have h4 : E x ∈ tsupport b := tsupport_comp_subset_preimage b hE.contMDiff.continuous hx
    rw [b.tsupport_eq] at h4
    obtain ⟨s, hs⟩ := hJ.exists_eq x (hR1 h4)
    exact ⟨(s, (E x).arg), abs_lt.1 (show |(E x).arg| < ρ from hR1 h4), hs⟩

/-- The derivative of the angle along the fibre. -/
theorem im_mfderiv (hE : IsCircleMap E) (s : S) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0) w)).im =
      w.2 := by
  have h1 := (hE.contMDiff.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt.comp
    (s, (0 : ℝ)) (hJ.contMDiff.mdifferentiableAt (x := (s, (0 : ℝ))) (by simp)).hasMFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have h3 := h2.hasFDerivAt.hasMFDerivAt.comp (s, (0 : ℝ)) (hasMFDerivAt_snd (I := 𝓡 2)
    (I' := 𝓘(ℝ)) (s, (0 : ℝ)))
  have h4 : E ∘ J =ᶠ[𝓝 (s, (0 : ℝ))] (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ Prod.snd := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show (s, (0 : ℝ)).2 ∈ Ioo (-ρ) ρ from ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩)] with p hp
    exact hJ.apply_eq p.1 p.2 hp
  have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h1 (h3.congr_of_eventuallyEq h4)) w
  refine (congrArg Complex.im h5).trans ?_
  show (w.2 • Complex.I).im = w.2
  simp

/-- The derivative of the angle in the direction given by an imaginary quaternion. -/
theorem im_mfderiv_frame (hE : IsCircleMap E) {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {s : S}
    {w : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hw : ∀ i, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0) (w i) = f i (J (s, 0))) (q : ℍ[ℝ]) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) (q.imI • f 0 (J (s, 0)) + q.imJ • f 1 (J (s, 0)) +
      q.imK • f 2 (J (s, 0)))).im = q.imI * (w 0).2 + q.imJ * (w 1).2 + q.imK * (w 2).2 := by
  rw [← hw, ← hw, ← hw]
  refine (congrArg (fun v => (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E (J (s, 0)) v).im) ?_).trans
    (hJ.im_mfderiv hE s (q.imI • w 0 + q.imJ • w 1 + q.imK • w 2))
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)
  show q.imI • D (w 0) + q.imJ • D (w 1) + q.imK • D (w 2) = D _
  simp only [map_add, map_smul]

/-- A function on the surface is one on the collar. -/
theorem exists_comp_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S → V}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ F) :
    ∃ w : N → V, ∀ s, ∀ t ∈ Ioo (-ρ) ρ, w (J (s, t)) = F s ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ w (J (s, t)) := by
  obtain ⟨w, hw, -, hws⟩ := exists_descend (isOpen_Ioo.preimage continuous_snd)
    (fun p hp => hJ.isLocalDiffeomorphAt p.1 p.2 hp) (hF.comp contMDiff_fst).contMDiffOn
    (fun p hp p' hp' h => by rw [hJ.injOn ⟨trivial, hp⟩ ⟨trivial, hp'⟩ h]) fun _ => 0
  exact ⟨w, fun s t ht => ⟨hw (s, t) ht, hws (s, t) ht⟩⟩

/-- **The complex structure is turned** to one which does not depend on the distance from the
fibre. -/
theorem exists_turn [CompactSpace S] (hE : IsCircleMap E) {v : N → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ x, v x * v x = -1) {n : S → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ s, n s * n s = -1)
    (h : ∀ s, (v (J (s, 0)) * n s).re < 0) :
    ∃ Q : ℝ × N → ℍ[ℝ], ∃ r ∈ Ioc 0 ρ, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Q ∧
      (∀ p, ‖Q p‖ = 1) ∧ (∀ x, Q (0, x) = 1) ∧ ∀ s, ∀ t ∈ Ioo (-r) r,
        star (Q (1, J (s, t))) * v (J (s, t)) * Q (1, J (s, t)) = n s := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  obtain ⟨w, hw⟩ := hJ.exists_comp_fst hn
  obtain ⟨r, hr, hr1⟩ := hJ.exists_forall (P := fun x => (v x * w x).re < 0) fun s => by
    refine (Quaternion.continuous_re.continuousAt.comp (hv.continuous.continuousAt.mul
      (hw s 0 h0).2.continuousAt)).eventually_lt_const ?_
    show (v (J (s, 0)) * w (J (s, 0))).re < 0
    rw [(hw s 0 h0).1]
    exact h s
  obtain ⟨χ, r', hr', hχ, hχI, hχ1, hχt⟩ := (hJ.mono hr.1 hr.2).exists_cutoff hE
  have hrρ : ∀ {r : ℝ}, r ≤ ρ → Ioo (-r) r ⊆ Ioo (-ρ) ρ := fun h => Ioo_subset_Ioo (neg_le_neg h) h
  let u : N → ℍ[ℝ] := fun x => χ x • (v x * w x)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u := contMDiff_of_tsupport fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hχt (tsupport_smul_subset_left χ _ hx)
    exact (hχ _).smul (contMDiffAt_mul (hv _) (hw p.1 p.2 (hrρ hr.2 hp)).2)
  have hu1 : ∀ x, (u x).re ≤ 0 := fun x => by
    rw [Quaternion.re_smul]
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨p, hp, rfl⟩ := hχt hx
      exact mul_nonpos_of_nonneg_of_nonpos (hχI _).1 (hr1 p.1 p.2 hp).le
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  let R : ℝ × N → ℍ[ℝ] := fun p => 1 - Real.smoothTransition p.1 • u p.2
  have hR : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ R := contMDiff_const.sub
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul (hu.comp contMDiff_snd))
  have hR0 : ∀ p, ‖R p‖ ≠ 0 := fun p => norm_ne_zero_iff.2 fun h => by
    have h1 : 1 - Real.smoothTransition p.1 * (u p.2).re = 0 := congrArg (fun q : ℍ[ℝ] => q.re) h
    nlinarith [mul_nonneg (Real.smoothTransition.nonneg p.1) (neg_nonneg.2 (hu1 p.2))]
  have hQ : ∀ p, ‖‖R p‖⁻¹ • R p‖ = 1 := fun p => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hR0 p)]
  refine ⟨fun p => ‖R p‖⁻¹ • R p, r', ⟨hr'.1, hr'.2.trans hr.2⟩, fun p => ContMDiffAt.smul
    (((contDiffAt_norm ℝ (norm_ne_zero_iff.1 (hR0 p))).comp_contMDiffAt (hR p)).inv₀ (hR0 p))
      (hR p), hQ, fun x => by simp [R], fun s t ht => ?_⟩
  have h1 : R (1, J (s, t)) = 1 - v (J (s, t)) * n s := by
    simp only [R, u, Real.smoothTransition.one, one_smul, hχ1 s t ht,
      (hw s t (hrρ (hr'.2.trans hr.2) ht)).1]
  have h2 : v (J (s, t)) * R (1, J (s, t)) = R (1, J (s, t)) * n s := by
    rw [h1, mul_sub, sub_mul, ← mul_assoc, hv1, mul_assoc, hn1]
    noncomm_ring
  rw [mul_assoc, mul_smul_comm, h2, ← smul_mul_assoc, ← mul_assoc,
    star_mul_self_of_norm_eq_one (hQ _), one_mul]

/-- **A map to the circle is multiplied by a square** so that next to the fibre it does not depend
on the distance from it. -/
theorem exists_root [CompactSpace S] (hE : IsCircleMap E) {a : N → ℂ} (ha : IsCircleMap a) :
    ∃ c : N → ℂ, IsCircleMap c ∧ ∃ r ∈ Ioc 0 ρ, ∀ s, ∀ t ∈ Ioo (-r) r,
      c (J (s, t)) ^ 2 * a (J (s, t)) = a (J (s, 0)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  obtain ⟨w, hw⟩ := hJ.exists_comp_fst (F := fun s => a (J (s, 0)))
    (ha.contMDiff.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
  let z : N → ℂ := fun x => w x / a x
  have hz : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ z (J (s, t)) := fun s t ht =>
    ContDiffAt.comp_contMDiffAt (f := fun x => (w x, a x)) (contDiffAt_fst.mul
      (contDiffAt_snd.inv (ha.ne_zero _))) ((hw s t ht).2.prodMk_space (ha.contMDiff _))
  obtain ⟨r, hr, hr1⟩ := hJ.exists_forall (P := fun x => z x ∈ Complex.slitPlane) fun s => by
    refine (hz s 0 h0).continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp only [z, (hw s 0 h0).1, div_self (ha.ne_zero _), Complex.one_mem_slitPlane]
  obtain ⟨χ, r', hr', hχ, hχI, hχ1, hχt⟩ := (hJ.mono hr.1 hr.2).exists_cutoff hE
  have hrρ : ∀ {r : ℝ}, r ≤ ρ → Ioo (-r) r ⊆ Ioo (-ρ) ρ := fun h => Ioo_subset_Ioo (neg_le_neg h) h
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => χ x • (z x).arg := contMDiff_of_tsupport fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hχt (tsupport_smul_subset_left χ _ hx)
    exact (hχ _).smul ((Manifold.contDiffAt_arg (hr1 p.1 p.2 hp)).comp_contMDiffAt
      (hz p.1 p.2 (hrρ hr.2 hp)))
  refine ⟨_, IsCircleMap.exp (hu.div_const 2), r', ⟨hr'.1, hr'.2.trans hr.2⟩, fun s t ht => ?_⟩
  have h1 := (hw s t (hrρ (hr'.2.trans hr.2) ht)).1
  have h2 : Complex.exp ((z (J (s, t))).arg * Complex.I) = z (J (s, t)) := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (z (J (s, t)))
    rwa [norm_div, h1, ha.norm_eq_one, ha.norm_eq_one, div_one, Complex.ofReal_one, one_mul] at h3
  rw [← Complex.exp_nat_mul, hχ1 s t ht, one_smul, ← h1,
    ← div_mul_cancel₀ (w (J (s, t))) (ha.ne_zero _)]
  refine congrArg (· * a (J (s, t))) (Eq.trans (congrArg _ ?_) h2)
  push_cast
  ring

section Frame

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
include hf

omit [IsManifold (𝓡 2) ∞ S] in
/-- The segments between the frame and the product frame along the fibre consist of frames. -/
theorem linearIndependent_segment {s : S} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (hg : ∀ i, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)
      ((collarTangent J f i s, collarNormal J f i s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        g i (J (s, 0))) :
    LinearIndependent ℝ fun i => f i (J (s, 0)) + t • (g i (J (s, 0)) - f i (J (s, 0))) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (hJ.eq_zero_of_collarField hf s ?_)
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)
  let w : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ := fun i =>
    (collarTangent J f i s, collarNormal J f i s)
  let m : EuclideanSpace ℝ (Fin 2) := ∑ k, collarNormal J f k s • (collarField J f k s).1
  have h1 : ∀ i, D (collarField J f i s) = f i (J (s, 0)) := fun i => hJ.mfderiv_collarField i s
  have h2 : ∀ i, D (w i) = g i (J (s, 0)) := hg
  have h3 : ∑ i, c i • (collarField J f i s + t • (w i - collarField J f i s)) = 0 := by
    refine (hJ.isInvertible_mfderiv s).injective ?_
    show D _ = D 0
    simp only [map_sum, map_smul, map_add, map_sub, map_zero, h1, h2]
    exact hc
  have h4 : ∀ i, collarField J f i s + t • (w i - collarField J f i s) =
      ((collarField J f i s).1 - (t * collarNormal J f i s) • m,
        ((1 - t) * collarLength J f s + t) * collarNormal J f i s) := fun i => by
    refine Prod.ext ?_ ?_
    · show (collarField J f i s).1 + t • ((collarField J f i s).1 - collarNormal J f i s • m -
        (collarField J f i s).1) = _
      module
    · show (collarField J f i s).2 + t * (collarNormal J f i s - (collarField J f i s).2) = _
      rw [hJ.collarField_snd hf]
      ring
  simp only [h4] at h3
  have h5 : ∑ i, c i * collarNormal J f i s = 0 := by
    have h6 := congrArg Prod.snd h3
    have h7 : 0 < (1 - t) * collarLength J f s + t := by
      have h8 := hJ.collarLength_pos hf s
      rcases ht.1.eq_or_lt with rfl | h9
      · simpa using h8
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h8.le) h9
    refine (mul_eq_zero.1 (Eq.trans ?_ h6)).resolve_left h7.ne'
    rw [Prod.snd_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  refine Prod.ext ?_ ?_
  · have h6 := congrArg Prod.fst h3
    have h7 : ∑ i, c i • (t * collarNormal J f i s) • m =
        (t * ∑ i, c i * collarNormal J f i s) • m := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_left_comm]
    rw [Prod.fst_sum] at h6 ⊢
    simpa only [Prod.smul_fst, smul_sub, Finset.sum_sub_distrib, h7, h5, mul_zero, zero_smul,
      sub_zero] using h6
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd, hJ.collarField_snd hf, smul_eq_mul, mul_left_comm (c _),
      ← Finset.mul_sum, h5, mul_zero]
    rfl

/-- **A frame which is a product next to the fibre**, and which is joined to the given one by
segments. -/
theorem exists_frame [CompactSpace S] (hE : IsCircleMap E) :
    ∃ (f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y), ∃ r ∈ Ioc 0 ρ,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ ∧
      (∀ i s, ∀ t ∈ Ioo (-r) r, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, t)
        ((collarTangent J f i s, collarNormal J f i s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
          f' i (J (s, t))) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i => f i x + t • (f' i x - f i x) := by
  have hn := hJ.isStableFrame hf
  have hw : ∀ i, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ fun p : S × ℝ =>
      (⟨p, ((collarTangent J f i p.1, collarNormal J f i p.1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ)) := fun i => by
    have h0 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ)).2 contDiff_const
    have h1 := contMDiff_equivTangentBundleProd_symm.comp (((Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡 2) (M := S))).comp contMDiff_fst).prodMk (h0.comp contMDiff_snd))
    have h2 := contMDiff_equivTangentBundleProd_symm.comp
      (((hn.contMDiff_tangent i).comp contMDiff_fst).prodMk ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace 𝓘(ℝ) (M := ℝ))).comp contMDiff_snd))
    refine (h2.add_section (((hn.contMDiff_normal i).comp contMDiff_fst).smul_section h1)).congr
      fun p => ?_
    refine congrArg (Bundle.TotalSpace.mk p) (Prod.ext ?_ ?_)
    · exact ((congrArg _ (smul_zero (collarNormal J f i p.1))).trans (add_zero _)).symm
    · exact ((zero_add _).trans (mul_one _)).symm
  choose g hg hgs using fun i => exists_descend_field (isOpen_Ioo.preimage continuous_snd)
    (fun p hp => hJ.isLocalDiffeomorphAt p.1 p.2 hp) (hw i) fun p hp p' hp' h => by
      rw [hJ.injOn ⟨trivial, hp⟩ ⟨trivial, hp'⟩ h]
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  -- the segments to the product frame
  obtain ⟨r, hr, hrP⟩ := hJ.exists_forall (P := fun x => ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ fun i => f i x + t • (g i x - f i x)) fun s =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      let L : (x : N) → TangentSpace (𝓡 3) x →ₗ[ℝ] Fin 3 → ℝ := fun x =>
        LinearMap.pi fun j => hf.coeff j x
      have hL : ∀ x, Function.Injective (L x) := fun x v w h => by
        refine (hf.coeff_sum_eq (fun _ => v) (mem_univ x)).trans (Eq.trans ?_
          (hf.coeff_sum_eq (fun _ => w) (mem_univ x)).symm)
        exact Finset.sum_congr rfl fun j _ => congrArg (· • f j x) (congrFun h j)
      have hc : ∀ i, ContinuousAt (fun x => L x (g i x)) (J (s, 0)) := fun i =>
        ((contMDiff_frame_coeff_totalSpace hf _).comp _ (hgs i (s, 0) h0)).continuousAt
      have hc' : ∀ i, Continuous fun x => L x (f i x) := fun i =>
        (contMDiff_frame_coeff hf (contMDiffOn_univ.1 (hf.contMDiffOn i))).continuous
      have h1 : ContinuousAt (fun z : N × ℝ => fun i => L z.1 (f i z.1 + z.2 • (g i z.1 - f i z.1)))
          (J (s, 0), t) := by
        simp only [map_add, map_smul, map_sub]
        refine continuousAt_pi.2 fun i => ?_
        have h2 := ((hc' i).comp continuous_fst).continuousAt (x := (J (s, 0), t))
        exact h2.add (continuousAt_snd.smul ((ContinuousAt.comp (f := Prod.fst) (x := (J (s, 0), t))
          (hc i) continuousAt_fst).sub h2))
      have h2 := (hJ.linearIndependent_segment hf ht fun i => (hg i (s, 0) h0).symm).map' (L _)
        (LinearMap.ker_eq_bot.2 (hL _))
      exact (h1.eventually h2.eventually).mono fun z hz => hz.of_comp (L z.1)
  obtain ⟨χ, r', hr', hχ, hχI, hχ1, hχt⟩ := (hJ.mono hr.1 hr.2).exists_cutoff hE
  have key : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i =>
      f i x + (t * χ x) • (g i x - f i x) := fun x t ht => by
    by_cases hx : x ∈ tsupport χ
    · obtain ⟨p, hp, rfl⟩ := hχt hx
      exact hrP p.1 p.2 hp _ ⟨mul_nonneg ht.1 (hχI _).1, mul_le_one₀ ht.2 (hχI _).1 (hχI _).2⟩
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul, add_zero]
      exact hf.linearIndependent (mem_univ x)
  have hli : ∀ x, LinearIndependent ℝ fun i => f i x + χ x • (g i x - f i x) := fun x => by
    simpa only [one_mul] using key x 1 (right_mem_Icc.2 zero_le_one)
  have hrρ : ∀ {r : ℝ}, r ≤ ρ → Ioo (-r) r ⊆ Ioo (-ρ) ρ := fun h => Ioo_subset_Ioo (neg_le_neg h) h
  refine ⟨fun i x => f i x + χ x • (g i x - f i x), r', ⟨hr'.1, hr'.2.trans hr.2⟩,
    ⟨fun {x} _ => hli x, fun {x} _ => ?_, fun i => ?_⟩, fun i s t ht => ?_, fun x t ht => ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ((hli x).span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).ge
  · have hO : IsOpen (J '' {p : S × ℝ | p.2 ∈ Ioo (-ρ) ρ}) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact image_mem_nhds (isOpen_Ioo.preimage continuous_snd)
        (fun p hp => hJ.isLocalDiffeomorphAt p.1 p.2 hp) hp)
    have hfi := contMDiffOn_univ.1 (hf.contMDiffOn i)
    refine (hfi.add_section (ContMDiffOn.smul_section_of_tsupport hχ.contMDiffOn hO
      (hχt.trans (image_mono fun p hp => hrρ hr.2 hp)) (ContMDiffOn.sub_section ?_
        hfi.contMDiffOn))).contMDiffOn
    rintro _ ⟨p, hp, rfl⟩
    exact (hgs i p hp).contMDiffWithinAt
  · simp only [hχ1 s t ht, one_smul, add_sub_cancel]
    exact (hg i (s, t) (hrρ (hr'.2.trans hr.2) ht)).symm
  · simp only [add_sub_cancel_left, smul_smul]
    exact key x t ht

end Frame

end IsCollar

/-- Frames which are joined by segments give such frames of the cylinder. -/
theorem carriesFrame_cylinderFrame [IsManifold (𝓡 3) ∞ N]
    {f f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i => f i x + t • (f' i x - f i x)) :
    CarriesFrame (id : ℝ × N → ℝ × N) (cylinderFrame f) (cylinderFrame f') := by
  have key : ∀ (x y : Fin 3 → EuclideanSpace ℝ (Fin 3)) (c : Fin 4 → ℝ) (t : ℝ),
      (LinearIndependent ℝ fun i => x i + (1 - t) • (y i - x i)) →
      c 0 • ((1 - t) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + t • ((1 : ℝ), 0)) +
        ∑ i : Fin 3, c i.succ • ((1 - t) • ((0 : ℝ), y i) + t • ((0 : ℝ), x i)) = 0 → c = 0 := by
    intro x y c t hli hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero, zero_add, Finset.sum_const_zero, Prod.fst_zero, Prod.snd_zero,
      smul_eq_mul, mul_one, mul_zero, sub_add_cancel] at h1 h2
    have h3 := Fintype.linearIndependent_iff.1 hli (fun i => c i.succ) (by
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by module)
    exact funext (Fin.cases h1 h3)
  refine .of_segment (isLocalFrameOn_cylinderFrame hf) (isLocalFrameOn_cylinderFrame hf')
    contMDiff_id fun p t ht c hc => key (fun i => f i p.2) (fun i => f' i p.2) c t
      (h p.2 (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) ?_
  rw [Fin.sum_univ_succ, mfderiv_id] at hc
  exact hc

/-- In the collar `J` of a fibre the frame `f` and the complex structure `v` are those of a product
of the surface and a line, and the labels `a` and `b` do not depend on the distance. -/
structure IsProductCollar [IsManifold (𝓡 2) ∞ S] (J : S × ℝ → N) (ρ : ℝ) (n : Fin 3 → S → ℝ)
    (u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s) (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
    (v : N → ℍ[ℝ]) (a b : N → ℂ) : Prop where
  isStableFrame : IsStableFrame (𝓡 2) n u
  mfderiv_eq (i : Fin 3) (s : S) : ∀ t ∈ Ioo (-ρ) ρ, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, t)
    ((u i s, n i s) : EuclideanSpace ℝ (Fin 2) × ℝ) = f i (J (s, t))
  field_eq (s : S) : ∀ t ∈ Ioo (-ρ) ρ, v (J (s, t)) = normalField n s
  left_eq (s : S) : ∀ t ∈ Ioo (-ρ) ρ, a (J (s, t)) = a (J (s, 0))
  right_eq (s : S) : ∀ t ∈ Ioo (-ρ) ρ, b (J (s, t)) = b (J (s, 0))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {a b : N → ℂ} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

omit [T2Space N] [CompactSpace N] in
/-- **The frame, the complex structure and the labels are changed** so that next to a fibre they are
those of a product. -/
theorem IsCollar.exists_isProductCollar (hJ : IsCollar E J ρ) (hE : IsCircleMap E)
    (ha : IsCircleMap a) (hb : IsCircleMap b)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hv : IsNormalField f E v) :
    ∃ (c d : N → ℂ) (Q : ℝ × N → ℍ[ℝ]) (f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y),
      IsCircleMap c ∧ IsCircleMap d ∧ ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Q ∧
      (∀ p, ‖Q p‖ = 1) ∧ (∀ x, Q (0, x) = 1) ∧
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i => f i x + t • (f' i x - f i x)) ∧
      IsNormalField f' E (fun x => star (Q (1, x)) * v x * Q (1, x)) ∧
      (∀ s, c (J (s, 0)) ^ 2 * a (J (s, 0)) = a (J (s, 0)) ∧
        d (J (s, 0)) ^ 2 * b (J (s, 0)) = b (J (s, 0))) ∧
      ∃ r ∈ Ioc 0 ρ, IsProductCollar J r (collarNormal J f) (collarTangent J f) f'
        (fun x => star (Q (1, x)) * v x * Q (1, x)) (fun x => c x ^ 2 * a x)
          fun x => d x ^ 2 * b x := by
  have hn := hJ.isStableFrame hf
  obtain ⟨f', r₁, hr₁, hf', hf'J, hseg⟩ := hJ.exists_frame hf hE
  have hE1 : ∀ s, E (J (s, 0)) = 1 := fun s => by
    simp [hJ.apply_eq s 0 ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩]
  obtain ⟨Q, r₂, hr₂, hQ, hQ1, hQ0, hQv⟩ := hJ.exists_turn hE hv.contMDiff hv.mul_self
    hn.contMDiff_normalField hn.normal_mul_self fun s => by
      have h1 := hv.pos (J (s, 0)) (hE1 s)
      rw [hJ.im_mfderiv_frame hE fun i => hJ.mfderiv_collarField i s] at h1
      simp only [hJ.collarField_snd hf, mul_left_comm _ (collarLength J f s), ← mul_add] at h1
      have h2 := (mul_pos_iff_of_pos_left (hJ.collarLength_pos hf s)).1 h1
      rw [Quaternion.re_mul]
      simp only [normalField]
      linarith
  obtain ⟨c, hc, r₃, hr₃, hca⟩ := hJ.exists_root hE ha
  obtain ⟨d, hd, r₄, hr₄, hdb⟩ := hJ.exists_root hE hb
  obtain ⟨r, hr, h1, h2, h3, h4⟩ : ∃ r ∈ Ioc 0 ρ, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), ⟨lt_min (lt_min hr₁.1 hr₂.1) (lt_min hr₃.1 hr₄.1),
      (min_le_left _ _).trans ((min_le_left _ _).trans hr₁.2)⟩, by simp⟩
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr.1, hr.1⟩
  have hI : ∀ {r' t : ℝ}, r ≤ r' → t ∈ Ioo (-r) r → t ∈ Ioo (-r') r' := fun h ht =>
    ⟨(neg_le_neg h).trans_lt ht.1, ht.2.trans_le h⟩
  have hQs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => Q (1, x) :=
    hQ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨c, d, Q, f', hc, hd, hQ, hQ1, hQ0, hf', hseg,
    ⟨fun x => contMDiffAt_mul (contMDiffAt_mul (conjugation.contDiff.comp_contMDiffAt (hQs x))
      (hv.contMDiff x)) (hQs x), fun x => ?_, fun x hx => ?_⟩,
    fun s => ⟨hca s 0 (hI h3 h0), hdb s 0 (hI h4 h0)⟩, r, hr, hn, fun i s t ht =>
      hf'J i s t (hI h1 ht), fun s t ht => hQv s t (hI h2 ht), fun s t ht =>
      (hca s t (hI h3 ht)).trans (hca s 0 (hI h3 h0)).symm, fun s t ht =>
      (hdb s t (hI h4 ht)).trans (hdb s 0 (hI h4 h0)).symm⟩
  · exact conjugate_mul_self (hQ1 _) (hv.mul_self x)
  · have h5 : Complex.arg (E x) = 0 := by rw [hx, Complex.arg_one]
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h5, abs_zero]; exact hJ.pos)
    rw [h5] at hs
    subst hs
    rw [hJ.im_mfderiv_frame hE fun i => hf'J i s 0 (hI h1 h0), hQv s 0 (hI h2 h0)]
    exact one_pos.trans_eq ((hn.sum_mul_self s).symm.trans (Fin.sum_univ_three _))

/-- **A cylinder with holes does not change** if the frame and the complex structure are changed by
homotopies, and the labels by squares. -/
theorem IsStack.exists_map_of_sq {L : List (ℝ × (N → ℂ))} {a' b' c d : N → ℂ} (H : IsStack a b L)
    (H' : IsStack a' b' L) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
    (hff' : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i => f i x + t • (f' i x - f i x))
    (hc : Continuous c) (hd : Continuous d) (ha : ∀ x, a' x = c x ^ 2 * a x)
    (hb : ∀ x, b' x = d x ^ 2 * b x) {Q : ℝ × N → ℍ[ℝ]}
    (hQ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Q) (hQ1 : ∀ p, ‖Q p‖ = 1)
    (hQ0 : ∀ x, Q (0, x) = 1) {v' : N → ℍ[ℝ]}
    (hv : ∀ x, v' x = star (Q (1, x)) * v x * Q (1, x)) :
    ∃ m : (H.cylinder hf).piece → (H'.cylinder hf').piece, Function.Surjective m ∧
      Piece.IsPart m ∧ Piece.CarriesField m (fun x => v ((H.cylinder hf).base x).2)
        (fun x => v' ((H'.cylinder hf').base x).2) ∧
      ∀ x, (H'.cylinder hf').base (m x) = (H.cylinder hf).base x := by
  let C := H.cylinder hf
  let C' := H'.cylinder hf'
  let R : Fin 2 → ℝ × C → ℂ := ![fun p => c p.2, fun p => d p.2]
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × (ℝ × N) =>
      Q (p.1, p.2.2) := hQ.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  have h2 : ∀ i, ContinuousOn (R i) C.part := Fin.forall_fin_two.2
    ⟨(hc.comp continuous_snd).continuousOn, (hd.comp continuous_snd).continuousOn⟩
  have h3 : ∀ i, ∀ p ∈ C.part, C'.label i p = R i p ^ 2 * C.label i p := Fin.forall_fin_two.2
    ⟨fun p _ => (congrArg (· * _) (ha p.2)).trans (mul_assoc _ _ _), fun p _ => hb p.2⟩
  exact C.isLabelling.exists_map C'.isLabelling HoledCylinder.finrank_cylinder
    (isLocalFrameOn_cylinderFrame hf) (isLocalFrameOn_cylinderFrame hf')
    (carriesFrame_cylinderFrame hf hf' hff') h1 (fun _ => hQ1 _) (fun _ => hQ0 _) h2 h3
    (s := fun p => v p.2) (s' := fun p => v' p.2) fun p => hv p.2

/-- **Everything is a product next to a fibre**, after a change of the frame, the complex structure
and the labels which does not change the cylinders with holes. -/
theorem IsStack.exists_isProductCollar (H : IsStack a b [(0, E)]) (hJ : IsCollar E J ρ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hv : IsNormalField f E v) :
    ∃ (a' b' : N → ℂ) (H' : IsStack a' b' [(0, E)]) (f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
      (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ) (v' : N → ℍ[ℝ])
      (n : Fin 3 → S → ℝ) (u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s) (r : ℝ),
      IsNormalField f' E v' ∧ r ∈ Ioc 0 ρ ∧ IsProductCollar J r n u f' v' a' b' ∧
      (∀ s, a' (J (s, 0)) = a (J (s, 0)) ∧ b' (J (s, 0)) = b (J (s, 0))) ∧
      (∃ m : (H.cylinder hf).piece → (H'.cylinder hf').piece, Function.Surjective m ∧
        Piece.IsPart m ∧ Piece.CarriesField m (fun x => v ((H.cylinder hf).base x).2)
          (fun x => v' ((H'.cylinder hf').base x).2) ∧
        ∀ x, (H'.cylinder hf').base (m x) = (H.cylinder hf).base x) ∧
      ∀ δ : ℝ, ∃ m : (H'.cutCylinder hf' δ).piece → (H.cutCylinder hf' δ).piece,
        Function.Surjective m ∧ Piece.IsPart m ∧ Piece.CarriesField m
          (fun x => v' (CyclicCover.proj ((H'.cutCylinder hf' δ).base x).2))
          (fun x => v' (CyclicCover.proj ((H.cutCylinder hf' δ).base x).2)) ∧
        ∀ x, (H.cutCylinder hf' δ).base (m x) = (H'.cutCylinder hf' δ).base x := by
  obtain ⟨c, d, Q, f', hc, hd, hQ, hQ1, hQ0, hf', hseg, hv', hab, r, hr, hp⟩ :=
    hJ.exists_isProductCollar H.isCircleMap H.left H.right hf hv
  let v' : N → ℍ[ℝ] := fun x => star (Q (1, x)) * v x * Q (1, x)
  have H' : IsStack (fun x => c x ^ 2 * a x) (fun x => d x ^ 2 * b x) [(0, E)] :=
    ⟨(hc.pow 2).mul H.left, (hd.pow 2).mul H.right, H.hole⟩
  refine ⟨_, _, H', f', hf', v', _, _, r, hv', hr, hp, hab, ?_, fun δ => ?_⟩
  · exact H.exists_map_of_sq H' hf hf' hseg hc.contMDiff.continuous hd.contMDiff.continuous
      (fun _ => rfl) (fun _ => rfl) hQ hQ1 hQ0 fun _ => rfl
  · let C := H'.cutCylinder hf' δ
    let C' := H.cutCylinder hf' δ
    let R : Fin 2 → ℝ × C → ℂ := ![fun p => (c (CyclicCover.proj p.2))⁻¹, fun p =>
      (d (CyclicCover.proj p.2))⁻¹]
    have h5 : ∀ i, ContinuousOn (R i) C.part := Fin.forall_fin_two.2
      ⟨((hc.contMDiff.continuous.comp (CyclicCover.continuous_proj.comp continuous_snd)).inv₀
        fun _ => hc.ne_zero _).continuousOn,
        ((hd.contMDiff.continuous.comp (CyclicCover.continuous_proj.comp continuous_snd)).inv₀
          fun _ => hd.ne_zero _).continuousOn⟩
    have h6 : ∀ {z : ℂ} (x : ℂ), z ≠ 0 → x = z⁻¹ ^ 2 * (z ^ 2 * x) := fun x hz => by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
    have h7 : ∀ i, ∀ p ∈ C.part, C'.label i p = R i p ^ 2 * C.label i p := Fin.forall_fin_two.2
      ⟨fun p _ => (h6 _ (hc.ne_zero _)).trans (congrArg _ (mul_assoc _ _ _).symm),
        fun p _ => h6 _ (hd.ne_zero _)⟩
    have h8 : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (CyclicCover.liftFrame _ f') univ :=
      CyclicCover.isLocalFrameOn_liftFrame (E := H.isCircleMap.toCircle) hf'
    have h9 := carriesFrame_cylinderFrame h8 h8 fun x t _ => by
      simpa using h8.linearIndependent (mem_univ x)
    exact C.isLabelling.exists_map C'.isLabelling HoledCylinder.finrank_cylinder
      (isLocalFrameOn_cylinderFrame h8) (isLocalFrameOn_cylinderFrame h8) h9
      (Q := fun _ => 1) contMDiff_const (fun _ => norm_one) (fun _ => rfl) h5 h7
      (s := fun p => v' (CyclicCover.proj p.2)) (s' := fun p => v' (CyclicCover.proj p.2))
      fun _ => by simp

end Collar

end FurtherProofs.PropertyP
