/-
The growth of sections of eigenlines over the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverSection
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineSection

/-!
# The growth of sections over the covering

The endomorphism over a line of the covering has two eigenlines.  A change of the signs of the roots
exchanges them, and it carries the sections over one line to those over another one.  The
determinant of sections of the two eigenlines is constant.  So their degrees are opposite, and the
products of the norms of their limits agree.  If the degrees are zero, the limit on the right is
bounded by the endomorphism on the middle circle.

## Main results

* `FurtherProofs.PropertyP.IsLineField.eq_neg_of_isLineSection`: sections of the two eigenlines.
* `FurtherProofs.PropertyP.IsCoverLineField.eq_neg_of_isCoverSection`: sections over a line and
  over its translate.
* `FurtherProofs.PropertyP.IsCoverLineField.exists_norm_mul_le`: the growth near a point of the
  covering.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A holomorphic function without zeros on the cylinder with a limit on the left and, up to an
exponential factor, a limit on the right is constant. -/
theorem eq_of_tendsto_mul_exp {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0)
    (hp : ∀ z, f (z + 2 * I) = f z) {n : ℤ} {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hl : Tendsto f (comap Complex.re atBot) (𝓝 A))
    (hr : Tendsto (fun z => f z * Complex.exp (Real.pi * n * z)) (comap Complex.re atTop) (𝓝 B)) :
    n = 0 ∧ ∀ z, f z = A := by
  have h1 : IsLineField 0 0 (fun _ => ((I : ℂ) : ℍ[ℝ])) 0 :=
    ⟨⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩, fun z => by simp,
      fun z => by simp, fun z => by simp [coeComplex_I_mul_self], fun z => by simp,
      fun z => by simp [Pi.zero_def, Ring.lie_def], fun z => by simp [Pi.zero_def, Ring.lie_def]⟩
  have h2 : ∀ {f : ℂ → ℂ} {n : ℤ} {B : ℂ}, Differentiable ℂ f → (∀ z, f z ≠ 0) →
      (∀ z, f (z + 2 * I) = f z) → Tendsto f (comap Complex.re atBot) (𝓝 A) →
      Tendsto (fun z => f z * Complex.exp (Real.pi * n * z)) (comap Complex.re atTop) (𝓝 B) →
      IsLineSection 0 0 (fun _ => ((I : ℂ) : ℍ[ℝ])) 0 n (fun z => (f z : ℍ[ℝ])) A B :=
    fun {f n B} hf h0 hp hl hr => by
      have h3 := coeCLM.continuous.tendsto
      refine ⟨coeCLM.contDiff.comp (hf.contDiff.restrict_scalars ℝ), fun z => by rw [hp],
        fun z => coeComplex_ne_zero (h0 z), fun z => ?_, fun z => ?_, (h3 A).comp hl,
        ((h3 B).comp hr).congr fun z => ?_⟩
      · simp [lineEnd, coe_mul_comm]
      · have h4 := lineDbar_mul (a := 0) (b := 0) (s := fun _ => 1) (z := z)
          (differentiableAt_const _) ((hf z).restrictScalars ℝ)
        rw [dbar_eq_zero (hf z)] at h4
        simpa [lineDbar] using h4
      · exact Quaternion.coeComplex_mul _ _
  obtain ⟨h3, h4⟩ := h1.eq_of_isLineSection (coeComplex_ne_zero hA) (coeComplex_ne_zero hB)
    (coeComplex_ne_zero hA) (h2 hf h0 hp hl hr) (h2 (n := 0) (B := A) (differentiable_const A)
      (fun _ => hA) (fun _ => rfl) tendsto_const_nhds (by simpa using tendsto_const_nhds))
  exact ⟨h3, fun z => by simpa [planePart_coe] using congrArg planePart (congrFun h4 z)⟩

theorem lineDet_mul_mul (p q : ℍ[ℝ]) (c d : ℂ) :
    lineDet (p * c) (q * d) = lineDet p q * (c * d) := by
  apply Complex.ext <;> simp [lineDet, secondPart_apply] <;> ring

/-- The absolute value of the determinant of two eigenvectors, for unit quaternions. -/
theorem norm_lineDet_eq {x p q : ℍ[ℝ]} (hx : ‖x‖ = 1) (hp : lineEnd x 0 p = p * (I : ℂ))
    (hq : lineEnd (-x) 0 q = q * (I : ℂ)) : ‖lineDet q p‖ = ‖p‖ * ‖q‖ := by
  have h1 := norm_mul_norm_le_of_lineEnd (y := 0) hp (by rwa [neg_zero])
  have h2 := norm_lineDet_le q p
  rw [hx, norm_zero] at h1
  rw [mul_comm] at h2
  linarith

variable {a b x y s t : ℂ → ℍ[ℝ]} {x₀ x₁ v w v' w' : ℍ[ℝ]} {d d' : ℤ}

/-- The limits of a section are eigenvectors. -/
theorem IsLineSection.lineEnd_left (h : IsLineSection a b x y d s v w)
    (hx : Tendsto x (comap Complex.re atBot) (𝓝 x₀))
    (hy : Tendsto y (comap Complex.re atBot) (𝓝 0)) : lineEnd x₀ 0 v = v * (I : ℂ) := by
  have : (comap Complex.re atBot).NeBot := Filter.atBot_neBot.comap_of_surj Complex.re_surjective
  refine tendsto_nhds_unique ((hx.mul h.tendsto_left).add ((hy.mul h.tendsto_left).mul_const _))
    ((h.tendsto_left.mul_const _).congr fun z => (h.lineEnd_eq z).symm)

theorem IsLineSection.lineEnd_right (h : IsLineSection a b x y d s v w)
    (hx : Tendsto x (comap Complex.re atTop) (𝓝 x₁))
    (hy : Tendsto y (comap Complex.re atTop) (𝓝 0)) : lineEnd x₁ 0 w = w * (I : ℂ) := by
  have : (comap Complex.re atTop).NeBot := Filter.atTop_neBot.comap_of_surj Complex.re_surjective
  refine tendsto_nhds_unique ((hx.mul h.tendsto_right).add ((hy.mul h.tendsto_right).mul_const _))
    ((h.tendsto_right.mul_const _).congr fun z => ?_)
  have h1 := h.lineEnd_eq z
  rw [lineEnd] at h1
  linear_combination (norm := noncomm_ring) -h1 * (Complex.exp (Real.pi * d * z) : ℍ[ℝ]) +
    (s z - y z * s z) * coe_mul_comm (Complex.exp (Real.pi * d * z)) I

/-- **Sections of the two eigenlines** have opposite degrees, and the products of the norms of their
limits agree. -/
theorem IsLineField.eq_neg_of_isLineSection (hf : IsLineField a b x y)
    (hx₀ : Tendsto x (comap Complex.re atBot) (𝓝 x₀))
    (hy₀ : Tendsto y (comap Complex.re atBot) (𝓝 0))
    (hx₁ : Tendsto x (comap Complex.re atTop) (𝓝 x₁))
    (hy₁ : Tendsto y (comap Complex.re atTop) (𝓝 0))
    (h0 : ‖x₀‖ = 1) (h1 : ‖x₁‖ = 1) (hv : v ≠ 0) (hw : w ≠ 0) (hv' : v' ≠ 0) (hw' : w' ≠ 0)
    (h : IsLineSection a b x y d s v w) (h' : IsLineSection a b (-x) (-y) d' t v' w') :
    d' = -d ∧ ‖w‖ * ‖w'‖ = ‖v‖ * ‖v'‖ := by
  have e1 := norm_lineDet_eq h0 (h.lineEnd_left hx₀ hy₀)
    (h'.lineEnd_left hx₀.neg (by rw [← neg_zero]; exact hy₀.neg))
  have e2 := norm_lineDet_eq h1 (h.lineEnd_right hx₁ hy₁)
    (h'.lineEnd_right hx₁.neg (by rw [← neg_zero]; exact hy₁.neg))
  have hc : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => lineDet p.1 p.2 :=
    secondPart.continuous.comp (continuous_fst.star.mul continuous_snd)
  have e3 := differentiable_lineDet (h'.contDiff.differentiable (by simp))
    (h.contDiff.differentiable (by simp)) (fun z => (hf.re_eq z).1) (fun z => (hf.re_eq z).2.1)
    h'.lineDbar_eq h.lineDbar_eq
  have e4 : ∀ z, lineDet (t z) (s z) ≠ 0 := fun z h0 => by
    have h1 := norm_mul_norm_le_of_lineEnd (h.lineEnd_eq z) (h'.lineEnd_eq z)
    rw [h0, norm_zero, mul_zero] at h1
    exact (mul_pos (norm_pos_iff.2 (h.ne_zero z)) (norm_pos_iff.2 (h'.ne_zero z))).not_ge h1
  have e5 := (hc.tendsto (v', v)).comp (h'.tendsto_left.prodMk_nhds h.tendsto_left)
  have e6 := (hc.tendsto (w', w)).comp (h'.tendsto_right.prodMk_nhds h.tendsto_right)
  have e7 : lineDet v' v ≠ 0 := norm_ne_zero_iff.1 (by rw [e1]; positivity)
  have e8 : lineDet w' w ≠ 0 := norm_ne_zero_iff.1 (by rw [e2]; positivity)
  have e9 : Tendsto (fun z => lineDet (t z) (s z) * Complex.exp (Real.pi * (d' + d : ℤ) * z))
      (comap Complex.re atTop) (𝓝 (lineDet w' w)) := e6.congr fun z => by
    simp only [Function.comp_apply]
    rw [lineDet_mul_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  obtain ⟨h2, h3⟩ := eq_of_tendsto_mul_exp e3 e4 (fun z => by rw [h.add, h'.add]) e7 e8 e5 e9
  refine ⟨eq_neg_of_add_eq_zero_left h2, ?_⟩
  have : (comap Complex.re atTop).NeBot := Filter.atTop_neBot.comap_of_surj Complex.re_surjective
  have h4 : lineDet v' v = lineDet w' w := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun z => ?_) e9
    rw [h2, h3]
    simp
  rw [← e2, ← e1, h4]

/-! ### The lines of the covering -/

namespace IsCoverLineField

variable {a b : Fin 2 → ℤˣ} {l : Fin 3} {σ : ℤˣ} {α β x y : ℂ × curveRoots.Cover → ℍ[ℝ]}
  {p : curveRoots.Cover} {d d' : ℤ} {s s' : ℂ → ℍ[ℝ]} {v w w' k : ℍ[ℝ]}
  {g : ℂ × curveRoots.Cover → ℍ[ℝ]} {U : Set curveRoots.Cover}

/-- The endomorphism over a line after a gauge transformation. -/
theorem isLineField (h : IsCoverLineField a l σ α β x y) (hp : curveRoots.proj p ∈ ordinary 2)
    (hg : IsLineGauge a k g U) (hU : p ∈ U) :
    IsLineField (gaugedPart (fun z => g (z, p)) (fun z => α (z, p)) 1)
        (gaugedPart (fun z => g (z, p)) (fun z => β (z, p)) I)
        (fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹)
        (fun z => g (z, p) * y (z, p) * (g (z, p))⁻¹) ∧
      Tendsto (fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹) (comap Complex.re atBot)
        (𝓝 (partUnit l)) ∧
      Tendsto (fun z => g (z, p) * y (z, p) * (g (z, p))⁻¹) (comap Complex.re atBot) (𝓝 0) ∧
      Tendsto (fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹) (comap Complex.re atTop)
        (𝓝 (k * ((σ : ℤ) • partUnit l) * k⁻¹)) ∧
      Tendsto (fun z => g (z, p) * y (z, p) * (g (z, p))⁻¹) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨D, ψ, C, δ, c, e, hD, hψ, F⟩ := h.exists_isLineFamily hp hg hU
  have h1 := F.isLineField hD
  have h2 := F.hasEnds_left hD
  have h3 := F.hasEnds_right hD
  simp only [hψ.self_of_nhds] at h1 h2 h3
  exact ⟨h1, h2.tendsto_left F.pos, h3.tendsto_left F.pos, h2.tendsto_right F.pos,
    h3.tendsto_right F.pos⟩

/-- A section over a translated line gives a section of the other eigenline. -/
theorem isCoverSection_neg (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hb : quaternionSign b l = -1)
    (hs : IsCoverSection a α β x y (b • p) d s v w) :
    IsCoverSection a α β (-x) (-y) p d (fun z => (pairTwist b)⁻¹ * s z) ((pairTwist b)⁻¹ * v)
      ((pairTwist b)⁻¹ * w) := by
  set P := pairTwist b with hP
  have h0 : P ≠ 0 := norm_ne_zero_iff.1 (by rw [hP, norm_pairTwist]; exact one_ne_zero)
  refine ⟨contDiff_const.mul hs.contDiff, fun z => by rw [hs.add],
    fun z => mul_ne_zero (inv_ne_zero h0) (hs.ne_zero z), fun z => ?_, fun z => ?_,
    hs.tendsto_left.const_mul _, (hs.tendsto_right.const_mul P⁻¹).congr fun z => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := h.smul b hp z
    have h3 := lineEnd_conj h0 (-x (z, p)) (-y (z, p)) (P⁻¹ * s z)
    have h4 := hs.lineEnd_eq z
    rw [h1, h2, hb] at h4
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h4
    rw [mul_inv_cancel_left₀ h0, mul_neg, neg_mul, mul_neg, neg_mul, h4] at h3
    rw [mul_assoc, h3, inv_mul_cancel_left₀ h0]
    rfl
  · obtain ⟨h1, h2⟩ : (∀ z, α (z, b • p) = P * α (z, p) * P⁻¹) ∧
        ∀ z, β (z, b • p) = P * β (z, p) * P⁻¹ :=
      ⟨fun z => (h.smul b hp z).1, fun z => (h.smul b hp z).2.1⟩
    have h3 := lineDbar_gaugedPart (g := fun _ => P) (a := fun z => α (z, p))
      (b := fun z => β (z, p)) (s := fun z => P⁻¹ * s z) (z := z) (differentiableAt_const _) h0
      ((contDiff_const.mul hs.contDiff).differentiable (by simp) z)
    have h4 := hs.lineDbar_eq z
    simp only [h1, h2] at h4
    simp only [mul_inv_cancel_left₀ h0] at h3
    refine (mul_eq_zero.1 (h3.symm.trans (Eq.trans ?_ h4))).resolve_left h0
    have h5 : ∀ (c : ℂ → ℍ[ℝ]) e, gaugedPart (fun _ => P) c e = fun z => P * c z * P⁻¹ :=
      fun c e => funext fun z => by rw [gaugedPart, fderiv_const_apply]; simp
    rw [h5, h5]
  · rw [rightGauge_smul, ← hP]
    simp only [mul_assoc, inv_mul_cancel_left₀ h0]

theorem isLineSection_neg (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hb : quaternionSign b l = -1)
    (hg : IsLineGauge a k g U) (hU : p ∈ U) (hs : IsCoverSection a α β x y (b • p) d s v w) :
    IsLineSection (gaugedPart (fun z => g (z, p)) (fun z => α (z, p)) 1)
      (gaugedPart (fun z => g (z, p)) (fun z => β (z, p)) I)
      (-fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹) (-fun z => g (z, p) * y (z, p) * (g (z, p))⁻¹)
      d (fun z => g (z, p) * ((pairTwist b)⁻¹ * s z)) ((pairTwist b)⁻¹ * v)
      (k * ((pairTwist b)⁻¹ * w)) := by
  have h1 := (isCoverSection_iff hg hU).1 (h.isCoverSection_neg hp hb hs)
  have h2 : ∀ x : ℂ × curveRoots.Cover → ℍ[ℝ],
      (fun z => g (z, p) * (-x) (z, p) * (g (z, p))⁻¹) =
        -fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹ := fun x => funext fun z => by simp
  rwa [h2, h2] at h1

/-- **The sections over a line and over its translate** have opposite degrees. -/
theorem eq_neg_of_isCoverSection (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hb : quaternionSign b l = -1) (hv : v ≠ 0) (hw : w ≠ 0)
    (hw' : w' ≠ 0) (hs : IsCoverSection a α β x y p d s v w)
    (hs' : IsCoverSection a α β x y (b • p) d' s' v w') :
    d' = -d ∧ ‖w‖ * ‖w'‖ = ‖v‖ ^ 2 := by
  obtain ⟨k, g, U, hg, hU⟩ := exists_isLineGauge a p
  obtain ⟨hf, hx₀, hy₀, hx₁, hy₁⟩ := h.isLineField hp hg hU
  have hP : pairTwist b ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
  have hk : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_const]; exact one_ne_zero)
  have h2 : ‖k * ((σ : ℤ) • partUnit l) * k⁻¹‖ = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hg.norm_const, norm_partUnit]
  have h3 := hf.eq_neg_of_isLineSection (d' := d') hx₀ hy₀ hx₁ hy₁ (norm_partUnit l) h2 hv
    (mul_ne_zero hk hw) (mul_ne_zero (inv_ne_zero hP) hv)
    (mul_ne_zero hk (mul_ne_zero (inv_ne_zero hP) hw')) ((isCoverSection_iff hg hU).1 hs)
    (h.isLineSection_neg hp hb hg hU hs')
  simpa [norm_mul, norm_inv, norm_pairTwist, hg.norm_const, sq] using h3

/-- **The growth of the limits** near the points where two of the roots are small. -/
theorem exists_norm_mul_le (h : IsCoverLineField a l σ α β x y) (hv : v ≠ 0)
    (hX : ∀ {q : curveRoots.Cover}, curveRoots.proj q ∈ ordinary 2 →
      ∃ d s w, w ≠ 0 ∧ IsCoverSection a α β x y q d s v w) (p₀ : curveRoots.Cover) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ r, IsCoverLift p r → ∀ s w,
      IsCoverSection a α β x y p 0 s v w → w ≠ 0 →
        ‖r (l + 1).castSucc * r (l + 2).castSucc‖ * ‖w‖ ≤ C * liftSize r := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ℤˣ, quaternionSign b l = -1 := by
    fin_cases l
    exacts [⟨![1, -1], rfl⟩, ⟨![-1, 1], rfl⟩, ⟨![1, -1], rfl⟩]
  obtain ⟨k, g, U, hg, hU⟩ := exists_isLineGauge a p₀
  obtain ⟨C₁, δ, hδ, h1⟩ := h.exists_hasEnds p₀ hg hU
  obtain ⟨C₂, h2⟩ := h.exists_norm_le p₀
  set E := Real.exp (C₁ ^ 2 / δ ^ 2 + 2 * C₁ / δ)
  refine ⟨(1 + |C₂|) / 2 * E * ‖v‖, ?_⟩
  filter_upwards [h1, h2, hg.isOpen.mem_nhds hU] with p h3 h4 hpU hp r hr s w hs hw
  have hL := hr.1.liftSize_pos
  set m := ‖r (l + 1).castSucc * r (l + 2).castSucc‖ with hm
  have hmL : m ≤ liftSize r := by
    have h5 := sq_nonneg (‖r 0‖ - ‖r 1‖)
    have h6 := sq_nonneg (‖r 1‖ - ‖r 2‖)
    have h7 := sq_nonneg (‖r 2‖ - ‖r 0‖)
    have h8 : ∀ l : Fin 3, ‖r (l + 1).castSucc‖ * ‖r (l + 2).castSucc‖ ≤ liftSize r := fun l => by
      rw [liftSize]
      fin_cases l <;> simp <;> nlinarith [sq_nonneg ‖r 0‖, sq_nonneg ‖r 1‖, sq_nonneg ‖r 2‖]
    exact (norm_mul _ _).trans_le (h8 l)
  rcases (norm_nonneg (r (l + 1).castSucc * r (l + 2).castSucc)).eq_or_lt with hm0 | hm0
  · rw [← hm] at hm0
    rw [← hm0, zero_mul]
    positivity
  obtain ⟨d', s', w', hw', hs'⟩ := hX (q := b • p) hp
  obtain ⟨rfl, -⟩ : d' = 0 ∧ _ := by
    simpa using h.eq_neg_of_isCoverSection hp hb hv hw hw' hs hs'
  have h5 := ((isCoverSection_iff hg hpU).1 hs).norm_le (h.isLineField hp hg hpU).1
    (h.isLineSection_neg hp hb hg hpU hs') hδ h3.1 h3.2 (X := C₂ * liftSize r / m) fun t => by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, hg.norm_eq hpU, inv_one, one_mul,
        mul_one, mul_one, one_mul, le_div_iff₀' hm0]
      exact h4 hp r hr t
  rw [norm_mul, hg.norm_const, one_mul] at h5
  have hm1 := hm0.ne'
  calc m * ‖w‖ ≤ m * ((1 + C₂ * liftSize r / m) / 2 * E * ‖v‖) := by gcongr
    _ = (m + C₂ * liftSize r) / 2 * E * ‖v‖ := by
      rw [← hm] at hm1
      field_simp
    _ ≤ (liftSize r + |C₂| * liftSize r) / 2 * E * ‖v‖ := by
      gcongr
      exact le_abs_self C₂
    _ = _ := by ring

end IsCoverLineField

end FurtherProofs.PropertyP
