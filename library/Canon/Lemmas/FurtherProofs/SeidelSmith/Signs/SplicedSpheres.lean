/-
Spheres along which a complex frame extends keep the ratio of two systems of orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Transports

/-!
# Spheres along which a frame extends

Let a disc be another one with a sphere spliced in, and let complex frames of the two agree
outside the sphere.  For a tamed path the second frame can be changed to one in which the path reads
as in the first, and then the two discs have one operator.  So two systems of orientations have one
ratio over the two classes.

## Main results

* `SeidelSmith.IsStraightPair.ratio_eq_of_isSpliced`: the ratios agree.
-/

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A tamed structure and multiplication by `i` are intertwined by their sum. -/
theorem tamed_sum {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTamedBy β A) :
    IsUnit (A + Gauge.mulI d) ∧ A * (A + Gauge.mulI d) = (A + Gauge.mulI d) * Gauge.mulI d := by
  have hI : Gauge.mulI d * Gauge.mulI d = -1 := Scaling.mulI_mul_mulI (E := Fin d → ℂ)
  refine ⟨(h.isUnit (left_mem_Icc.2 zero_le_one)).1, ?_⟩
  rw [mul_add, h.sq, add_mul, hI, add_comm]

/-- In a complex frame a tamed path is a tamed field. -/
theorem exists_isTamedBy_lead (hJ : IsTamedPath Tα Tβ J) {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} (hr : r.IsOver φ) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hc : Commute (r.frame q) (Gauge.mulI d)) : ∃ β, IsTamedBy β (lead r J q) := by
  obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map q)
  have hu := isUnit_frame hr hq
  have e : lead r J q = Ring.inverse (r.frame q) * GLUB.flatPath J q.1 (r.map q) * r.frame q := by
    rw [show Ring.inverse (r.frame q) = r.coframe q from
      left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hu) (hr.2.1 q hq).1, mul_assoc]
    rfl
  exact ⟨_, e ▸ (hβ q.1 hq.1).conj hu fun v => DFunLike.congr_fun hc.eq v⟩

/-- **Spheres along which a complex frame extends** keep the ratio of two systems. -/
theorem IsStraightPair.ratio_eq_of_isSpliced (h : IsStraightPair (d := d) Tα Tβ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J)
    {o o' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}
    {x y : ↥(Tα ∩ Tβ)} {φ φ' : WhitneyClass Tα Tβ (x : X) y} {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hc : ∀ q ∈ HeegaardFloer.strip, Commute (r.frame q) (Gauge.mulI d))
    (hc' : ∀ q ∈ HeegaardFloer.strip, Commute (r'.frame q) (Gauge.mulI d))
    {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ} (hS : StripRep.IsSpliced r.map r'.map S c ρ)
    (hout : ∀ q ∈ HeegaardFloer.strip, ρ ≤ StripRep.distFrom c q →
      r'.map q = r.map q ∧ r'.frame q = r.frame q) {ε ε' : ℤˣ}
    (hε : HasSignRatio o o' φ ε) (hε' : HasSignRatio o o' φ' ε') : ε = ε' := by
  have hJ' : J ∈ ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) := mem_singleton J
  have hL := ((hasUniformDerivBounds_coefficients hr hJ.1).1.1 ()).of_le le_rfl
  have hL' := ((hasUniformDerivBounds_coefficients hr' hJ.1).1.1 ()).of_le le_rfl
  -- the intertwiner of the two fields of complex structures
  set A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (lead r' J q + Gauge.mulI d) * Ring.inverse (lead r J q + Gauge.mulI d)
  have hu : ∀ q ∈ HeegaardFloer.strip, IsUnit (lead r J q + Gauge.mulI d) ∧
      lead r J q * (lead r J q + Gauge.mulI d) = (lead r J q + Gauge.mulI d) * Gauge.mulI d :=
    fun q hq => tamed_sum (exists_isTamedBy_lead hJ hr hq (hc q hq)).choose_spec
  have hu' : ∀ q ∈ HeegaardFloer.strip, IsUnit (lead r' J q + Gauge.mulI d) ∧
      lead r' J q * (lead r' J q + Gauge.mulI d) = (lead r' J q + Gauge.mulI d) * Gauge.mulI d :=
    fun q hq => tamed_sum (exists_isTamedBy_lead hJ hr' hq (hc' q hq)).choose_spec
  have hAu : ∀ q ∈ HeegaardFloer.strip, IsUnit (A q) := fun q hq =>
    (hu' q hq).1.mul (hu q hq).1.ringInverse
  have hAs : ContDiffOn ℝ ∞ A HeegaardFloer.strip := (hL'.add contDiffOn_const).mul
    (IndexBridge.contDiffOn_ringInverse (hL.add contDiffOn_const) fun q hq => (hu q hq).1)
  have hAJ : ∀ q ∈ HeegaardFloer.strip, lead r' J q * A q = A q * lead r J q := fun q hq => by
    obtain ⟨v, hv⟩ := (hu q hq).1
    have e : Gauge.mulI d * Ring.inverse (lead r J q + Gauge.mulI d) =
        Ring.inverse (lead r J q + Gauge.mulI d) * lead r J q := by
      have e1 := (hu q hq).2
      rw [← hv] at e1 ⊢
      rw [Ring.inverse_unit, Units.mul_inv_eq_iff_eq_mul, mul_assoc, e1, Units.inv_mul_cancel_left]
    show lead r' J q * ((lead r' J q + Gauge.mulI d) * _) = _
    rw [← mul_assoc, (hu' q hq).2, mul_assoc, e, ← mul_assoc]
  have hA1 : ∀ q ∈ HeegaardFloer.strip, ρ ≤ StripRep.distFrom c q → A q = 1 := fun q hq hqc => by
    obtain ⟨e1, e2⟩ := hout q hq hqc
    have e3 : r'.coframe q = r.coframe q :=
      left_inv_eq_right_inv (a := r.frame q) (e2 ▸ (hr'.2.1 q hq).2) (hr.2.1 q hq).1
    have e4 : lead r' J q = lead r J q := by simp only [lead, e1, e2, e3]
    show (lead r' J q + _) * _ = 1
    rw [e4, Ring.mul_inverse_cancel _ (hu q hq).1]
  -- the changed frame
  set r₁ : StripRep d X := (r'.map, fun q => r'.frame q * A q,
    fun q => Ring.inverse (A q) * r'.coframe q, r.potential)
  have hlate : ∀ σ : ℤˣ, ∀ q ∈ HeegaardFloer.strip, ρ + |c.2| ≤ ((σ : ℤ) : ℝ) * q.2 →
      ρ ≤ StripRep.distFrom c q := fun σ q _ hq => by
    have e1 : ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have e2 : |q.2 - c.2| ≤ StripRep.distFrom c q := by
      have h1 := Complex.abs_im_le_norm (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
      rwa [show (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c).im = q.2 - c.2 by
        simp] at h1
    have e3 := abs_sub_abs_le_abs_sub q.2 c.2
    linarith
  have hedge : ∀ s t : ℝ, s = 0 ∨ s = 1 → ρ ≤ StripRep.distFrom c (s, t) := fun s t hs => by
    by_contra! hlt
    have := (hS.2.1 (s, t) hlt.le).1
    rcases hs with rfl | rfl <;> simp at this
  have hr₁ : r₁.IsOver φ' := by
    refine ⟨hr'.1, fun q hq => ⟨?_, ?_⟩, ?_, hr.2.2.2.1, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
    · show r'.frame q * A q * (Ring.inverse (A q) * r'.coframe q) = 1
      rw [mul_assoc, ← mul_assoc (A q), Ring.mul_inverse_cancel _ (hAu q hq), one_mul]
      exact (hr'.2.1 q hq).1
    · show Ring.inverse (A q) * r'.coframe q * (r'.frame q * A q) = 1
      rw [mul_assoc, ← mul_assoc (r'.coframe q), show r'.coframe q * r'.frame q = 1 from
        (hr'.2.1 q hq).2, one_mul, Ring.inverse_mul_cancel _ (hAu q hq)]
    · refine contMDiffOn_tangent_of_chart (v := r'.map) (G := fun q => r'.frame q * A q)
        (contMDiffOn_map hr') fun p hp w hw => ?_
      exact ((contDiffWithinAt_frameInChart hr' hp hw).1.mul (hAs p hp)).congr
        (fun q _ => (mul_assoc _ _ _).symm) (mul_assoc _ _ _).symm
    · show (r'.frame (1, t) * A (1, t)) '' _ = _
      rw [hA1 _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (hedge 1 t (Or.inr rfl)), mul_one]
      exact (hr'.2.2.2.2.1 t).1
    · show (r'.frame (0, t) * A (0, t)) '' _ = _
      rw [hA1 _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (hedge 0 t (Or.inl rfl)), mul_one]
      exact (hr'.2.2.2.2.1 t).2
    · refine hasEnd_of_eq_late hr hr.2.2.2.2.2.1 (R := ρ + |c.2|) fun q hq hqR => ?_
      obtain ⟨e1, e2⟩ := hout q hq (hlate _ q hq hqR)
      exact ⟨e1, by
        show r'.frame q * A q = _
        rw [hA1 q hq (hlate _ q hq hqR), mul_one, e2], rfl⟩
    · refine hasEnd_of_eq_late hr hr.2.2.2.2.2.2 (R := ρ + |c.2|) fun q hq hqR => ?_
      obtain ⟨e1, e2⟩ := hout q hq (hlate _ q hq hqR)
      exact ⟨e1, by
        show r'.frame q * A q = _
        rw [hA1 q hq (hlate _ q hq hqR), mul_one, e2], rfl⟩
  have hlead : ∀ q ∈ HeegaardFloer.strip, lead r₁ J q = lead r J q := fun q hq => by
    show Ring.inverse (A q) * r'.coframe q * (GLUB.flatPath J q.1 (r'.map q) *
      (r'.frame q * A q)) = _
    rw [mul_assoc, ← mul_assoc (GLUB.flatPath J q.1 (r'.map q)), ← mul_assoc (r'.coframe q),
      show r'.coframe q * (GLUB.flatPath J q.1 (r'.map q) * r'.frame q) = lead r' J q from rfl,
      hAJ q hq, ← mul_assoc, Ring.inverse_mul_cancel _ (hAu q hq), one_mul]
  have hop : r₁.operator J = r.operator J := by
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    funext ξ q
    simp only [fieldOperator]
    split_ifs with hq
    · rw [hlead q hq]
      rfl
    · rfl
  obtain ⟨b, hb⟩ := h.exists_framing hI hJ hr
  obtain ⟨hR, hF⟩ := h.realises_operator hI hJ hr
  have hz : IsZeroMap (r.operator J) (r₁.operator J)
      (fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) (Fin.elim0 : Fin 0 → ℝ × ℝ)
      (Fin.elim0 : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ) :=
    ⟨contDiffOn_const, fun f hf => hf, fun f hf => hf, fun i => i.elim0, fun i => i.elim0,
      fun _ _ _ => Function.bijective_id, fun i => i.elim0, fun i => i.elim0, fun ξ _ => by
        rw [hop]
        rfl⟩
  have hb₁ := hz.isFraming_sphereSumBorder hR hF (hop ▸ hR) hF (by simp) hb (Q := b.Q) hb.2.1
    fun _ _ => rfl
  have hs : r.IsSphereSum J r₁ (fun _ => (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
      (Fin.elim0 : Fin 0 → ℝ × ℝ) (Fin.elim0 : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ) := by
    refine ⟨fun s hs z v => hJ.1.1 s hs z v, ⟨⟨hr.2.1, hr.2.2.1⟩, hr₁.2.1, hr₁.2.2.1⟩,
      ⟨S, c, ρ, hS, fun i => i.elim0, fun q hq hqc => ?_⟩, fun i => i.elim0, contDiffOn_const,
      fun q hq w => ?_, fun _ _ _ => Function.bijective_id, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun ξ _ => by rw [hop]; rfl⟩
    · obtain ⟨e1, e2⟩ := hout q hq hqc
      refine ⟨e1, ?_⟩
      have e3 : r₁.frame q = r.frame q := by
        show r'.frame q * A q = _
        rw [hA1 q hq hqc, mul_one, e2]
      rw [← e3]
      exact (hr₁.2.1 q hq).2.symm
    · exact (DFunLike.congr_fun (hlead q hq) w).symm
  exact ((hε J r hJ' hr).sphereSum hJ' hr hr₁ hs (fun _ _ => rfl) hb hb₁).unique
    (hε' J r₁ hJ' hr₁) hJ' hr₁ hb₁

end SeidelSmith
