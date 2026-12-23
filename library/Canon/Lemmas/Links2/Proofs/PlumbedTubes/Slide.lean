import Canon.Lemmas.Links2.PlumbedTubes.Germ
import Canon.Other.Proofs.Lemmas.Skein.Slide.Plumbing
import Canon.Published2.PlumbedTubes

/-!
# Two forms of plumbing

`Canon.Skein.Slide.IsPlumbed` is a relation of two smooth maps `ℝ × ℝ² → ℝ³` of period one whose
cores are knots in space. `Published2.PlumbedTubes.IsPlumbed` is a relation of two tubular
neighbourhoods of knots.

## Main results

* `Published2.Links.PlumbedTubes.isPlumbed_iff`: two tubular neighbourhoods are plumbed exactly if,
  with suitable starting points and scales of the coordinates, they are so in the first sense.
* `Published2.Links.PlumbedTubes.exists_tube`: maps that are plumbed in the first sense are, near
  their cores, tubular neighbourhoods that are plumbed.
-/

open Canon.Skein Canon.Skein.Slide Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.PlumbedTubes

variable {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A tubular neighbourhood of a knot as a map of period one: the length is counted from the
parameter `s` of the core, and the normal coordinates are exchanged and have the scales `a`, `b`. -/
noncomputable def unitTube (T : Knot.Tube K) (s a b : ℝ) (p : ℝ × (Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin 3) :=
  T 0 (s + 2 * Real.pi * p.1, ⟨a * p.2 1, b * p.2 0⟩)

/-- The change of coordinates in `unitTube`. -/
noncomputable def unitCoord (a b : ℝ) : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ × ℂ :=
  ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).prod
    (((a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (1 : ℂ) +
      (b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight Complex.I).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))

theorem unitCoord_apply (a b : ℝ) (p : ℝ × (Fin 2 → ℝ)) :
    unitCoord a b p = (2 * Real.pi * p.1, ⟨a * p.2 1, b * p.2 0⟩) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [unitCoord]

theorem unitTube_eq (T : Knot.Tube K) (s a b : ℝ) :
    unitTube T s a b = fun p => T 0 ((s, 0) + unitCoord a b p) :=
  funext fun p => by simp [unitTube, unitCoord_apply]

theorem contDiff_tube (T : Knot.Tube K) : ContDiff ℝ ∞ (T 0) := by
  have h := T.contMDiff 0
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h

theorem contDiff_unitTube (T : Knot.Tube K) (s a b : ℝ) : ContDiff ℝ ∞ (unitTube T s a b) := by
  rw [unitTube_eq]
  exact (contDiff_tube T).comp (contDiff_const.add (unitCoord a b).contDiff)

theorem periodic_unitTube (T : Knot.Tube K) (s a b t : ℝ) (w : Fin 2 → ℝ) :
    unitTube T s a b (t + 1, w) = unitTube T s a b (t, w) := by
  refine Eq.trans ?_ (T.periodic 0 _ _)
  rw [unitTube]
  congr 2
  ring

theorem unitTube_core (T : Knot.Tube K) (s a b t : ℝ) :
    unitTube T s a b (t, 0) = K 0 (s + 2 * Real.pi * t) := by
  rw [← T.core, unitTube]
  congr 2
  exact Complex.ext (by simp) (by simp)

theorem fderiv_unitTube (T : Knot.Tube K) (s a b : ℝ) (p : ℝ × (Fin 2 → ℝ)) :
    fderiv ℝ (unitTube T s a b) p =
      (fderiv ℝ (T 0) ((s, 0) + unitCoord a b p)).comp (unitCoord a b) := by
  rw [unitTube_eq]
  exact (((contDiff_tube T).differentiable (by simp) _).hasFDerivAt.comp p
    ((unitCoord a b).hasFDerivAt.const_add _)).fderiv

/-- An injective map has nonzero frame determinant. -/
theorem tubeDet_ne_zero {D : ℝ × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : Function.Injective D) : tubeDet D ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : D (v 0, ![v 1, v 2]) = 0 := by
    have h2 : ((v 0, ![v 1, v 2]) : ℝ × (Fin 2 → ℝ)) = v 0 • ((1 : ℝ), (0 : Fin 2 → ℝ)) +
        v 1 • ((0 : ℝ), ![1, 0]) + v 2 • ((0 : ℝ), ![0, 1]) := by
      refine Prod.ext (by simp) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [h2, map_add, map_add, map_smul, map_smul, map_smul]
    ext i
    have h3 := congrFun hv0 i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h3 ⊢ <;> linarith
  have h2 := h (h1.trans (map_zero D).symm)
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact congrArg Prod.fst h2
  · exact congrFun (congrArg Prod.snd h2) 0
  · exact congrFun (congrArg Prod.snd h2) 1

/-- The frame determinant is proportional to the second scale. -/
theorem tubeDet_comp_unitCoord (D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    tubeDet (D.comp (unitCoord a b)) = b * tubeDet (D.comp (unitCoord a 1)) := by
  have h : D (0, ⟨0, b⟩) = b • D (0, ⟨0, 1⟩) := by
    rw [← map_smul]
    congr 1
    exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  simp [tubeDet, Matrix.det_fin_three, unitCoord_apply, h]
  ring

/-- The frame determinant of a tubular neighbourhood vanishes nowhere. -/
theorem tubeDet_unitTube_ne_zero (T : Knot.Tube K) (s : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℝ × (Fin 2 → ℝ)) : tubeDet (fderiv ℝ (unitTube T s a b) p) ≠ 0 := by
  refine tubeDet_ne_zero ?_
  rw [fderiv_unitTube]
  refine Function.Injective.comp (g := fderiv ℝ (T 0) _) ?_ fun u v h => ?_
  · have h := T.mfderiv_injective 0 ((s, 0) + unitCoord a b p)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h
  · replace h : unitCoord a b u = unitCoord a b v := h
    rw [unitCoord_apply, unitCoord_apply, Prod.mk.injEq, Complex.mk.injEq] at h
    refine Prod.ext (mul_left_cancel₀ Real.two_pi_pos.ne' h.1) (funext fun i => ?_)
    fin_cases i
    · exact mul_left_cancel₀ hb h.2.2
    · exact mul_left_cancel₀ ha h.2.1

/-- The sign of the frame determinant is constant along the core. -/
theorem tubeDet_unitTube_pos (T : Knot.Tube K) (s : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 0 < tubeDet (fderiv ℝ (unitTube T s a b) 0)) (t : ℝ) :
    0 < tubeDet (fderiv ℝ (unitTube T s a b) (t, 0)) := by
  by_contra h1
  have hc : Continuous fun t : ℝ => tubeDet (fderiv ℝ (unitTube T s a b) (t, 0)) :=
    (continuous_tubeDet (contDiff_unitTube T s a b)).comp (by fun_prop)
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 h1⟩ ⟨0, h.le⟩
  exact tubeDet_unitTube_ne_zero T s ha hb _ hx

/-- Maps that agree near `0` after the exchange of the coordinates have equal frame determinants
there. -/
theorem tubeDet_eq_of_agree {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (h : ψ₁ ∘ armFst 0 =ᶠ[𝓝 0] ψ₂ ∘ armSnd 0) :
    tubeDet (fderiv ℝ ψ₁ 0) = tubeDet (fderiv ℝ ψ₂ 0) := by
  have e₁ : armFst 0 0 = 0 := Prod.ext rfl (funext fun i => by fin_cases i <;> simp [armFst])
  have e₂ : armSnd 0 0 = 0 := Prod.ext rfl (funext fun i => by fin_cases i <;> simp [armSnd])
  rw [← e₁, ← coordDet_comp_armFst h₁, h.fderiv_eq, coordDet_comp_armSnd h₂, e₂, e₁]

/-- The maps agree on a box exactly if they do so near `0`. -/
theorem agree_iff {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} :
    (∃ δ > 0, ∀ a c b : ℝ, |a| < δ → |c| < δ → |b| < δ → ψ₁ (a, ![b, -c]) = ψ₂ (c, ![b, a])) ↔
      ψ₁ ∘ armFst 0 =ᶠ[𝓝 0] ψ₂ ∘ armSnd 0 := by
  simp only [EventuallyEq, Metric.eventually_nhds_iff, Prod.forall, dist_zero_right, Prod.norm_mk,
    Real.norm_eq_abs, max_lt_iff, and_imp, Function.comp_apply, armFst, armSnd, sub_zero]

/-- The relation between the coordinates of two tubular neighbourhoods, in both forms. -/
theorem eventuallyEq_iff (T : Knot.Tube K) (T' : Knot.Tube K') (s s' : ℝ) (a b a' b' : ℝˣ) :
    unitTube T s a b ∘ armFst 0 =ᶠ[𝓝 0] unitTube T' s' a' b' ∘ armSnd 0 ↔
      ∀ᶠ p : ℝ × ℂ in 𝓝 0, T 0 (s + p.1, p.2) = T' 0 (s' + -(2 * Real.pi) / a * p.2.re,
        ⟨a' / (2 * Real.pi) * p.1, b' / b * p.2.im⟩) := by
  have ha : (a : ℝ) ≠ 0 := a.ne_zero
  have hb : (b : ℝ) ≠ 0 := b.ne_zero
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hG : Tendsto (fun p : ℝ × ℂ => ((p.1 / (2 * Real.pi), -(p.2.re / a)), p.2.im / b)) (𝓝 0)
        (𝓝 0) := Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    filter_upwards [hG.eventually h] with p hp
    simp only [Function.comp_apply, unitTube, armFst, armSnd, sub_zero, neg_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    convert hp using 2
    · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> field_simp
    · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> field_simp
  · intro h
    have hF : Tendsto (fun q : (ℝ × ℝ) × ℝ => ((2 * Real.pi * q.1.1,
        ⟨a * -q.1.2, b * q.2⟩) : ℝ × ℂ)) (𝓝 0) (𝓝 0) := by
      simp_rw [Complex.mk_eq_add_mul_I]
      exact Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    filter_upwards [hF.eventually h] with q hq
    simp only [Function.comp_apply, unitTube, armFst, armSnd, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    convert hq using 2
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> field_simp

/-- The points of the core that the first map sends to the same place. -/
theorem exists_int_of_core_eq (T : Knot.Tube K) (s a b x y : ℝ)
    (h : unitTube T s a b (x, 0) = unitTube T s a b (y, 0)) : ∃ k : ℤ, y = x + k := by
  rw [unitTube_core, unitTube_core] at h
  obtain ⟨-, k, hk⟩ := K.injective h
  refine ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linear_combination -hk

/-- Knots with a common point have no other one exactly if the parameters of each common point are
integers in the coordinates that start there. -/
theorem inter_eq_singleton_iff (T : Knot.Tube K) (T' : Knot.Tube K') {s s' : ℝ}
    (h : K 0 s = K' 0 s') (a b a' b' : ℝ) :
    K.carrier ∩ K'.carrier = {K 0 s} ↔ ∀ x y : ℝ, unitTube T s a b (x, 0) =
      unitTube T' s' a' b' (y, 0) → nearInt x = 0 ∧ nearInt y = 0 := by
  have h₁ : K 0 s = unitTube T s a b (0, 0) := by rw [unitTube_core, mul_zero, add_zero]
  have h₂ : K' 0 s' = unitTube T' s' a' b' (0, 0) := by rw [unitTube_core, mul_zero, add_zero]
  constructor
  · intro hs x y hxy
    have hx : unitTube T s a b (x, 0) ∈ K.carrier ∩ K'.carrier := by
      refine ⟨mem_iUnion.2 ⟨0, _, (unitTube_core T s a b x).symm⟩, ?_⟩
      rw [hxy]
      exact mem_iUnion.2 ⟨0, _, (unitTube_core T' s' a' b' y).symm⟩
    rw [hs, mem_singleton_iff] at hx
    obtain ⟨k, hk⟩ := exists_int_of_core_eq T s a b 0 x (h₁.symm.trans hx.symm)
    obtain ⟨l, hl⟩ := exists_int_of_core_eq T' s' a' b' 0 y
      (h₂.symm.trans (h.symm.trans (hx.symm.trans hxy)))
    exact ⟨nearInt_eq_zero_of_sub (hk.trans (zero_add _)),
      nearInt_eq_zero_of_sub (hl.trans (zero_add _))⟩
  · intro hn
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_iUnion.2 ⟨0, s, rfl⟩,
      mem_iUnion.2 ⟨0, s', h.symm⟩⟩)
    rintro z ⟨hz, hz'⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hz'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hu : s + 2 * Real.pi * ((u - s) / (2 * Real.pi)) = u := by
      field_simp
      ring
    have hv' : s' + 2 * Real.pi * ((v - s') / (2 * Real.pi)) = v := by
      field_simp
      ring
    have h0 := (hn ((u - s) / (2 * Real.pi)) ((v - s') / (2 * Real.pi)) (by
      rw [unitTube_core, unitTube_core, hu, hv', hv])).1
    rw [nearInt, sub_eq_zero] at h0
    rw [mem_singleton_iff, ← hu, h0]
    simpa [mul_comm] using (K.periodic 0).int_mul (round ((u - s) / (2 * Real.pi))) s

/-- One of the two signs of the second scale makes the frames positive. -/
theorem exists_unit_tubeDet_pos (T : Knot.Tube K) (s : ℝ) (a : ℝˣ) :
    ∃ ε : ℝˣ, 0 < tubeDet (fderiv ℝ (unitTube T s a ε) 0) := by
  have h : ∀ b : ℝ, tubeDet (fderiv ℝ (unitTube T s a b) 0) =
      b * tubeDet (fderiv ℝ (unitTube T s a 1) 0) := fun b => by
    rw [fderiv_unitTube, fderiv_unitTube, map_zero, map_zero, tubeDet_comp_unitCoord]
  rcases (tubeDet_unitTube_ne_zero T s a.ne_zero one_ne_zero 0).lt_or_gt with h1 | h1
  · exact ⟨-1, by rw [h]; simpa using h1⟩
  · exact ⟨1, by simpa using h1⟩

/-- Two tubular neighbourhoods of knots in space are plumbed in the sense of
`Published2.PlumbedTubes.IsPlumbed` exactly if they are so in the sense of
`Canon.Skein.Slide.IsPlumbed` for suitable starting points on the cores and scales of the normal
coordinates. -/
theorem isPlumbed_iff (T : Knot.Tube K) (T' : Knot.Tube K') :
    Published2.PlumbedTubes.IsPlumbed T T' ↔ ∃ (s s' : ℝ) (a b a' b' : ℝˣ),
      Slide.IsPlumbed (unitTube T s a b) (unitTube T' s' a' b') := by
  have hcommon : ∀ {s s' a b c : ℝ}, (∀ᶠ p : ℝ × ℂ in 𝓝 0, T 0 (s + p.1, p.2) =
      T' 0 (s' + a * p.2.re, ⟨b * p.1, c * p.2.im⟩)) → K 0 s = K' 0 s' := fun {s s' a b c} h => by
    have h1 := h.self_of_nhds
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Complex.zero_re, mul_zero, Complex.zero_im,
      T.core] at h1
    exact h1.trans (T'.core 0 s')
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · rintro ⟨s, s', hs, a, b, c, h⟩
    let α : ℝˣ := -(Units.mk0 _ hπ / a)
    obtain ⟨ε, hε⟩ := exists_unit_tubeDet_pos T s α
    let α' : ℝˣ := b * Units.mk0 _ hπ
    have h1 : unitTube T s α ε ∘ armFst 0 =ᶠ[𝓝 0] unitTube T' s' α' (c * ε : ℝˣ) ∘ armSnd 0 := by
      refine (eventuallyEq_iff T T' s s' α ε α' (c * ε)).2 ?_
      have e₁ : -(2 * Real.pi) / (α : ℝ) = a := by
        simp only [α, Units.val_neg, Units.val_div_eq_div_val, Units.val_mk0]
        field_simp
      have e₂ : (α' : ℝ) / (2 * Real.pi) = b := by
        simp only [α', Units.val_mul, Units.val_mk0]
        field_simp
      have e₃ : ((c * ε : ℝˣ) : ℝ) / ε = c := by
        rw [Units.val_mul]
        field_simp
      rw [e₁, e₂, e₃]
      exact h
    have hp := tubeDet_eq_of_agree (contDiff_unitTube T s α ε)
      (contDiff_unitTube T' s' α' (c * ε : ℝˣ)) h1
    exact ⟨s, s', α, ε, α', c * ε,
      { smooth₁ := contDiff_unitTube _ _ _ _
        smooth₂ := contDiff_unitTube _ _ _ _
        periodic₁ := periodic_unitTube _ _ _ _
        periodic₂ := periodic_unitTube _ _ _ _
        pos₁ := tubeDet_unitTube_pos T s α.ne_zero ε.ne_zero hε
        pos₂ := tubeDet_unitTube_pos T' s' α'.ne_zero (c * ε).ne_zero (hp ▸ hε)
        injective₁ := exists_int_of_core_eq _ _ _ _
        injective₂ := exists_int_of_core_eq _ _ _ _
        meet := (inter_eq_singleton_iff T T' (hcommon h) _ _ _ _).1 hs
        agree := agree_iff.2 h1 }⟩
  · rintro ⟨s, s', a, b, a', b', h⟩
    have h1 := (eventuallyEq_iff T T' s s' a b a' b').1 (agree_iff.1 h.agree)
    exact ⟨s, s', (inter_eq_singleton_iff T T' (hcommon h1) a b a' b').2 h.meet,
      Units.mk0 _ (div_ne_zero (neg_ne_zero.2 hπ) a.ne_zero),
      Units.mk0 _ (div_ne_zero a'.ne_zero hπ), Units.mk0 _ (div_ne_zero b'.ne_zero b.ne_zero), h1⟩

/-- A smooth map of period one with positive frames along its core, which is a knot, is a tubular
neighbourhood of this knot near the core. -/
theorem exists_unitTube_eq {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} (hψ : ContDiff ℝ ∞ ψ)
    (hp : ∀ t w, ψ (t + 1, w) = ψ (t, w)) (hd : ∀ t, 0 < tubeDet (fderiv ℝ ψ (t, 0)))
    (hi : ∀ s t, ψ (s, 0) = ψ (t, 0) → ∃ k : ℤ, t = s + k) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K) (r : ℝ), 0 < r ∧
      ∀ t w, ‖w‖ ≤ r → unitTube T 0 1 1 (t, w) = ψ (t, w) := by
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  let L : ℝ × ℂ →L[ℝ] ℝ × (Fin 2 → ℝ) := ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (ContinuousLinearMap.pi ![Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ),
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)])
  have hL : ∀ p : ℝ × ℂ, L p = ((2 * Real.pi)⁻¹ * p.1, ![p.2.im, p.2.re]) := fun p =>
    Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  have hL0 : ∀ t, L (t, 0) = ((2 * Real.pi)⁻¹ * t, 0) := fun t => by
    rw [hL]
    exact Prod.ext rfl (funext fun i => by fin_cases i <;> rfl)
  have hLi : Function.Injective L := fun p q h => by
    rw [hL, hL, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hπ) h.1)
      (Complex.ext (congrFun h.2 1) (congrFun h.2 0))
  have hper : ∀ t w, (ψ ∘ L) (t + 2 * Real.pi, w) = (ψ ∘ L) (t, w) := fun t w => by
    simp only [Function.comp_apply, hL]
    refine Eq.trans ?_ (hp _ _)
    congr 2
    field_simp
  have hcore : ∀ s t, (ψ ∘ L) (s, 0) = (ψ ∘ L) (t, 0) → ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun s t h => by
      simp only [Function.comp_apply, hL0] at h
      obtain ⟨k, hk⟩ := hi _ _ h
      refine ⟨-k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk
  have hinj : ∀ t, Function.Injective (fderiv ℝ (ψ ∘ L) (t, 0)) := fun t => by
    rw [((hψ.differentiable (by simp) _).hasFDerivAt.comp (t, 0) L.hasFDerivAt).fderiv, hL0]
    exact (injective_of_tubeDet (hd _).ne').comp hLi
  obtain ⟨K, T, r, hr, h⟩ :=
    Published2.PlumbedTubes.exists_tube_eq_near_core (hψ.comp L.contDiff) hper hcore hinj
  refine ⟨K, T, r / 2, half_pos hr, fun t w hw => ?_⟩
  rw [unitTube, h, Function.comp_apply, hL]
  · congr 1
    refine Prod.ext ?_ (funext fun i => ?_)
    · field_simp
      simp
    · fin_cases i <;> simp
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [one_mul]
    linarith [norm_le_pi_norm w 0, norm_le_pi_norm w 1, Real.norm_eq_abs (w 0),
      Real.norm_eq_abs (w 1)]

/-- Two maps that are plumbed in the sense of `Canon.Skein.Slide.IsPlumbed` are, near their cores,
tubular neighbourhoods of knots that are plumbed in the sense of
`Published2.PlumbedTubes.IsPlumbed`. -/
theorem exists_tube {ψ₁ ψ₂ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (h : Slide.IsPlumbed ψ₁ ψ₂) :
    ∃ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K)
      (T' : Knot.Tube K') (r : ℝ), 0 < r ∧
      (∀ t w, ‖w‖ ≤ r → unitTube T 0 1 1 (t, w) = ψ₁ (t, w)) ∧
      (∀ t w, ‖w‖ ≤ r → unitTube T' 0 1 1 (t, w) = ψ₂ (t, w)) ∧
      Published2.PlumbedTubes.IsPlumbed T T' := by
  obtain ⟨K, T, r, hr, hT⟩ := exists_unitTube_eq h.smooth₁ h.periodic₁ h.pos₁ h.injective₁
  obtain ⟨K', T', r', hr', hT'⟩ := exists_unitTube_eq h.smooth₂ h.periodic₂ h.pos₂ h.injective₂
  obtain ⟨δ, hδ, ha⟩ := h.agree
  refine ⟨K, K', T, T', min r r', lt_min hr hr', fun t w hw => hT t w (hw.trans (min_le_left _ _)),
    fun t w hw => hT' t w (hw.trans (min_le_right _ _)),
    (isPlumbed_iff T T').2 ⟨0, 0, 1, 1, 1, 1, ?_⟩⟩
  rw [Units.val_one]
  have core : ∀ {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Knot.Tube K}
      {ψ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)} {r : ℝ}, 0 < r →
        (∀ t w, ‖w‖ ≤ r → unitTube T 0 1 1 (t, w) = ψ (t, w)) →
        ∀ t, unitTube T 0 1 1 =ᶠ[𝓝 (t, 0)] ψ := fun hr h t =>
    (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hr)).mono fun p hp => h p.1 p.2 hp.le
  exact
    { smooth₁ := contDiff_unitTube _ _ _ _
      smooth₂ := contDiff_unitTube _ _ _ _
      periodic₁ := periodic_unitTube _ _ _ _
      periodic₂ := periodic_unitTube _ _ _ _
      pos₁ t := by rw [(core hr hT t).fderiv_eq]; exact h.pos₁ t
      pos₂ t := by rw [(core hr' hT' t).fderiv_eq]; exact h.pos₂ t
      injective₁ := exists_int_of_core_eq _ _ _ _
      injective₂ := exists_int_of_core_eq _ _ _ _
      meet s t e := h.meet s t (((core hr hT s).self_of_nhds.symm.trans e).trans
        (core hr' hT' t).self_of_nhds)
      agree := by
        refine ⟨min δ (min r r'), lt_min hδ (lt_min hr hr'), fun a c b h₁ h₂ h₃ => ?_⟩
        simp only [lt_min_iff] at h₁ h₂ h₃
        rw [hT _ _ (norm_pair_le h₃.2.1.le (by rw [abs_neg]; exact h₂.2.1.le)),
          hT' _ _ (norm_pair_le h₃.2.2.le h₁.2.2.le)]
        exact ha a c b h₁.1 h₂.1 h₃.1 }

end Published2.Links.PlumbedTubes
