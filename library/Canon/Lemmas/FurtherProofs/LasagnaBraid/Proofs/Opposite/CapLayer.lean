/-
The cap after moving strands as one layer.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Cap
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.CapCurves

/-!
# The cap after moving strands

Beside strands other than `P` that move without meeting the two curves of a cap with feet, the
curves make a layer from the cable with the further pair to the cable.  If the strands stand still
over the radii from `9/20`, the layer is the braid of the strands with the two tails, followed by
the cap.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.capLayerComp`, `…capLayerCurves`: the curves of the layer.
* `FurtherProofs.LasagnaBraid.Opposite.isProfile_capLayer`: they are a profile.
* `FurtherProofs.LasagnaBraid.Opposite.totalMap_capLayer_eq`: the layer is a composite.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k)

/-- The affine parameter of a curve of the cap, from `u` in the unit interval. -/
def capParam (β : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  (capLo b + capHi β b) / 2 + P.direction * (capHi β b - capLo b) * (u - 1 / 2)

/-- The components of the curves of the layer. -/
def capLayerComp : {a : Strand k // a ≠ P} ⊕ Bool → Fin m :=
  Sum.elim (fun a => a.1.1) fun _ => P.1

/-- The curves of the layer: the moving strands and the cap with its feet. -/
def capLayerCurves (β δ : ℝ) (w : Strand k → ℝ → ℂ) :
    {a : Strand k // a ≠ P} ⊕ Bool → ℝ → ℝ × ℂ :=
  Sum.elim (fun a u => (Shape.strandRadius (1 / 4) a.1 u, w a.1 (Shape.strandRadius (1 / 4) a.1 u)))
    fun b u => capPath P β δ b (capParam P β b u)

/-- The strands that the layer takes: they move off the two curves and off each other. -/
structure IsCapStrands (β δ : ℝ) (w : Strand k → ℝ → ℂ) : Prop where
  /-- The paths are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (w a)
  /-- They start at the places of the strands. -/
  source : ∀ a, w a (1 / 4) = a.point
  /-- They stop at the places of the strands. -/
  target : ∀ a, w a 1 = a.point
  /-- They do not meet each other. -/
  injective : ∀ a b, a ≠ P → b ≠ P → ∀ ρ ∈ Icc (1 / 4 : ℝ) 1, a.1 = b.1 → w a ρ = w b ρ → a = b
  /-- They do not meet the curves of the cap. -/
  avoid : ∀ a, a ≠ P → a.1 = P.1 → ∀ b, ∀ t ∈ Icc (capLo b) (capHi β b),
    w a (capPath P β δ b t).1 ≠ (capPath P β δ b t).2

variable {δ : ℝ} (hδ : 0 < δ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (hδβ : δ ≤ β / 4)
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)
  (hinj : InjOn (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (2 * Real.pi)))

/-- The parameter is affine. -/
theorem hasDerivAt_capParam (β : ℝ) (b : Bool) (u : ℝ) :
    HasDerivAt (capParam P β b) (P.direction * (capHi β b - capLo b)) u := by
  have := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul
    (P.direction * (capHi β b - capLo b))).const_add ((capLo b + capHi β b) / 2)
  exact this.congr_deriv (by ring)

include hβ in
/-- The parameter maps the unit interval onto that of the curve. -/
theorem capParam_mem (b : Bool) :
    (∀ u ∈ Icc (0 : ℝ) 1, capParam P β b u ∈ Icc (capLo b) (capHi β b)) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, capParam P β b u ∈ Ioo (capLo b) (capHi β b)) ∧
    (∀ t, t = capLo b ∨ t = capHi β b → ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ capParam P β b u = t) ∧
    ∀ u : ℝ, u = 0 ∨ u = 1 → capParam P β b u = capLo b ∨ capParam P β b u = capHi β b := by
  have h := capLo_lt_capHi hβ b
  rcases P.direction_eq with hd | hd <;> simp only [capParam, hd] <;>
    refine ⟨fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩,
      fun u hu => ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩, ?_, ?_⟩
  · rintro t (rfl | rfl)
    exacts [⟨0, .inl rfl, by ring⟩, ⟨1, .inr rfl, by ring⟩]
  · rintro u (rfl | rfl)
    exacts [.inl (by ring), .inr (by ring)]
  · rintro t (rfl | rfl)
    exacts [⟨1, .inr rfl, by ring⟩, ⟨0, .inl rfl, by ring⟩]
  · rintro u (rfl | rfl)
    exacts [.inr (by ring), .inl (by ring)]

include hδ hβ hδβ hre in
/-- The slope of the radius and the vector `I`. -/
theorem deriv_capPath (b : Bool) {t : ℝ} :
    ((deriv (capPath P β δ b) t).1 = 0 → (deriv (capPath P β δ b) t).2.re ≠ 0) ∧
    (b = false → -δ < t → (deriv (capPath P β δ b) t).1 = startSlope β / (6 * Real.pi)) ∧
    (b = false → t < -β → (deriv (capPath P β δ b) t).1 = 1 / (6 * Real.pi)) ∧
    (b = true → t < Real.pi + δ → (deriv (capPath P β δ b) t).1 = 1 / (6 * Real.pi)) ∧
    (b = true → Real.pi + 2 * β < t → (deriv (capPath P β δ b) t).1 = 1 / (6 * Real.pi)) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  have hd : HasDerivAt (capPath P β δ b) (deriv (capPath P β δ b) t) t :=
    ((contDiff_capPath P hδ hβ hδβ b).differentiable (by simp) t).hasDerivAt
  have hfst : ∀ {f : ℝ → ℝ} {f' : ℝ}, (fun x => (capPath P β δ b x).1) =ᶠ[𝓝 t] f →
      HasDerivAt f f' t → (deriv (capPath P β δ b) t).1 = f' := fun e hf =>
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hd).unique
      (hf.congr_of_eventuallyEq e)
  have hlin : ∀ a c : ℝ, HasDerivAt (fun x : ℝ => 1 / 2 + a * (x - c) / (6 * Real.pi))
      (a / (6 * Real.pi)) t := fun a c => by
    have := ((((hasDerivAt_id t).sub_const c).const_mul a).div_const (6 * Real.pi)).const_add
      (1 / 2 : ℝ)
    exact this.congr_deriv (by ring)
  have hone : ∀ c : ℝ, (∀ᶠ x in 𝓝 t, (capPath P β δ b x).1 = 1 / 2 + (x + c) / (6 * Real.pi)) →
      (deriv (capPath P β δ b) t).1 = 1 / (6 * Real.pi) := fun c h =>
    hfst h (by simpa using hlin 1 (-c))
  have hfoot : b = false → -δ < t →
      (deriv (capPath P β δ b) t).1 = startSlope β / (6 * Real.pi) := by
    rintro rfl h
    refine hfst (f := fun x => 1 / 2 + startSlope β * x / (6 * Real.pi)) ?_
      (by simpa using hlin (startSlope β) 0)
    filter_upwards [(capPath_eventuallyEq P hδ hβ hδβ).2.1 h] with x hx
    rw [hx]
  have hfoot' : b = true → t < Real.pi + δ →
      (deriv (capPath P β δ b) t).1 = 1 / (6 * Real.pi) := by
    rintro rfl h
    refine hone (-Real.pi) ?_
    filter_upwards [(capPath_eventuallyEq P hδ hβ hδβ).2.2.2 h] with x hx
    rw [hx]
    rfl
  refine ⟨fun h0 => ?_, hfoot, ?_, hfoot', ?_⟩
  · have key : capPath P β δ b =ᶠ[𝓝 t] zigPath P β := by
      cases b
      · refine (capPath_eventuallyEq P hδ hβ hδβ).1 (lt_of_not_ge fun h => ?_)
        rw [hfoot rfl (by linarith), div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · linarith
        · linarith
      · refine (capPath_eventuallyEq P hδ hβ hδβ).2.2.1 (lt_of_not_ge fun h => ?_)
        rw [hfoot' rfl (by linarith)] at h0
        exact absurd h0 (by positivity)
    have hz : HasDerivAt (zigPath P β)
        (deriv (height β) t / (6 * Real.pi), deriv (strandPlace P) t) t :=
      (((((contDiff_height β).differentiable (by simp)) t).hasDerivAt.div_const
        (6 * Real.pi)).const_add (1 / 2)).prodMk
        (((contDiff_strandPlace P).differentiable (by simp)) t).hasDerivAt
    rw [hd.unique (hz.congr_of_eventuallyEq key)] at h0 ⊢
    simp only [div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self,
      or_false] at h0
    have ht := abs_le_of_deriv_height_nonpos hβ0 h0.le
    simp only [deriv_strandPlace_of_abs_le P (ht.trans hβ')]
    exact hre _ ht
  · rintro rfl h
    refine hone Real.pi ?_
    filter_upwards [(capPath_eventuallyEq P hδ hβ hδβ).1 (show t < 0 by linarith),
      Iio_mem_nhds h] with x hx hx'
    rw [hx, zigPath, height, step_of_le hβ0 (le_of_lt hx')]
    simp
  · rintro rfl h
    refine hone Real.pi ?_
    filter_upwards [(capPath_eventuallyEq P hδ hβ hδβ).2.2.1 (show Real.pi < t by linarith),
      Ioi_mem_nhds h] with x hx hx'
    rw [hx, zigPath, height, step_of_ge hβ0 (le_of_lt hx')]
    simp

include hδ hβ hδβ hre in
/-- The ends of the curves: on the inner strands and on the returned strand. -/
theorem capPath_ends (b : Bool) {t : ℝ} (ht : t = capLo b ∨ t = capHi β b) :
    ((b = false ∧ t = capLo b ∧ capPath P β δ b t = (1 / 4, P.point)) ∨
      (b = false ∧ t = capHi β b ∧ capPath P β δ b t = (1 / 4, (startEnd P).point)) ∨
      (b = true ∧ t = capLo b ∧ capPath P β δ b t = (1 / 4, (lastEnd P).point)) ∨
      (b = true ∧ t = capHi β b ∧ capPath P β δ b t = (1, P.point))) ∧
    0 < (if b = false ∧ t = capHi β b then (-1 : ℝ) else 1) * (deriv (capPath P β δ b) t).1 := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  obtain ⟨hK, hK'⟩ := startSlope_neg hβ
  have hπ := Real.pi_gt_three
  have hne := (capLo_lt_capHi hβ b).ne
  obtain ⟨e1, e2⟩ := strandPoint_ends P
  obtain ⟨-, d1, d2, d3, d4⟩ := deriv_capPath P hδ hβ hδβ hre b (t := t)
  have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
  cases b <;> rcases ht with rfl | rfl
  · refine ⟨.inl ⟨rfl, rfl, ?_⟩, ?_⟩
    · simp only [capLo, capPath, if_pos (show -(5 * Real.pi / 2) ≤ (0 : ℝ) by linarith), zigPath,
        height, step_of_le hβ0 (show -(5 * Real.pi / 2) ≤ -β by linarith),
        strandPlace_of_outside P (t := -(5 * Real.pi / 2)) (.inl (by linarith))]
      refine Prod.ext ?_ rfl
      field_simp
      ring
    · rw [if_neg (by simp [hne]), d2 rfl (by simp only [capLo]; linarith), one_mul]
      positivity
  · obtain ⟨g0, g1⟩ := capHi_start hβ
    refine ⟨.inr (.inl ⟨rfl, rfl, ?_⟩), ?_⟩
    · rw [(capPath_near P hδ hβ hδβ).1 (by linarith), g1]
      refine Prod.ext (by field_simp; ring) ?_
      simp only [tail]
      rw [excursion_of_le_abs hδ, add_zero, e1]
      rw [show (6 : ℝ) * Real.pi * (1 / 2 + -(3 * Real.pi / 2) / (6 * Real.pi) - 1 / 2) /
        startSlope β = capHi β false by simp only [capHi]; field_simp; ring, abs_of_pos g0,
        capHi, le_div_iff_of_neg hK]
      have : δ * -startSlope β ≤ β / 4 * (Real.pi / β) :=
        mul_le_mul hδβ (by linarith) (by linarith) (by linarith)
      rw [show β / 4 * (Real.pi / β) = Real.pi / 4 by field_simp] at this
      linarith
    · rw [if_pos ⟨rfl, rfl⟩, d1 rfl (by linarith), neg_one_mul, neg_pos]
      exact div_neg_of_neg_of_pos hK h6
  · refine ⟨.inr (.inr (.inl ⟨rfl, rfl, ?_⟩)), ?_⟩
    · rw [(capPath_near P hδ hβ hδβ).2 (by simp only [capLo]; linarith)]
      simp only [capLo]
      refine Prod.ext (by field_simp; ring) ?_
      simp only [tail]
      rw [excursion_of_le_abs hδ, add_zero, e2]
      rw [show (6 : ℝ) * Real.pi * (1 / 2 + (-(Real.pi / 2) - Real.pi) / (6 * Real.pi) - 1 / 2) / 1
        = -(3 * Real.pi / 2) by field_simp; ring, abs_neg, abs_of_pos (by positivity)]
      linarith
    · rw [if_neg (by simp), d3 rfl (by simp only [capLo]; linarith), one_mul]
      positivity
  · refine ⟨.inr (.inr (.inr ⟨rfl, rfl, ?_⟩)), ?_⟩
    · simp only [capHi, capPath, if_pos (show Real.pi ≤ 2 * Real.pi by linarith), zigPath,
        height, step_of_ge hβ0 (show Real.pi + 2 * β ≤ 2 * Real.pi by linarith),
        strandPlace_of_outside P (t := 2 * Real.pi) (.inr (by linarith))]
      refine Prod.ext ?_ rfl
      field_simp
      ring
    · rw [if_neg (by simp), d4 rfl (by simp only [capHi]; linarith), one_mul]
      positivity

include hδ hβ hδβ hre hinj in
/-- **The layer is a profile.** -/
theorem isProfile_capLayer {w : Strand k → ℝ → ℂ} (h : IsCapStrands P β δ w) :
    Shape.IsProfile (1 / 4) (addPair k P.1) k (capLayerComp P) (capLayerCurves P β δ w) := by
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  have hsr : ∀ (a : Strand k) u, u ∈ Icc (0 : ℝ) 1 →
      Shape.strandRadius (1 / 4) a u ∈ Icc (1 / 4 : ℝ) 1 ∧
      (u ∈ Ioo (0 : ℝ) 1 → Shape.strandRadius (1 / 4) a u ∈ Ioo (1 / 4 : ℝ) 1) := fun a u hu => by
    rcases a.direction_eq with h | h <;> simp only [Shape.strandRadius, h] <;>
      refine ⟨⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩, fun h' => ?_⟩ <;>
        constructor <;> linarith [h'.1, h'.2]
  have hrd : ∀ (a : Strand k) u, HasDerivAt (Shape.strandRadius (1 / 4) a)
      (a.direction * (3 / 4)) u := fun a u => by
    have := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul
      (a.direction * (1 - 1 / 4))).const_add ((1 / 4 + 1) / 2)
    exact this.congr_deriv (by norm_num)
  have hda : ∀ (a : {a : Strand k // a ≠ P}) u, (deriv (capLayerCurves P β δ w (.inl a)) u).1 =
      a.1.direction * (3 / 4) := fun a u => by
    exact congrArg Prod.fst ((hrd a.1 u).prodMk ((((h.contDiff a.1).differentiable (by simp))
      _).hasDerivAt.scomp u (hrd a.1 u))).deriv
  have hdb : ∀ b u, deriv (capLayerCurves P β δ w (.inr b)) u =
      (P.direction * (capHi β b - capLo b)) • deriv (capPath P β δ b) (capParam P β b u) :=
    fun b u => (((contDiff_capPath P hδ hβ hδβ b).differentiable (by simp) _).hasDerivAt.scomp u
      (hasDerivAt_capParam P β b u)).deriv
  have hrad : ∀ b, ∀ t ∈ Icc (capLo b) (capHi β b),
      (capPath P β δ b t).1 ∈ Icc (1 / 4 : ℝ) 1 ∧
      (t ∈ Ioo (capLo b) (capHi β b) → (capPath P β δ b t).1 ∈ Ioo (1 / 4 : ℝ) 1) := by
    intro b t ht
    rcases capPath_cases P hδ hβ hδβ b ht with ⟨e, g, gh, gf, gt⟩ | ⟨gl, gc⟩
    · have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
      simp only [e, zigPath]
      have := div_nonneg gh.1 h6.le
      have := (div_le_iff₀ h6).2 (show height β t ≤ 1 / 2 * (6 * Real.pi) by linarith [gh.2])
      refine ⟨⟨by linarith, by linarith⟩, fun ht' => ⟨by linarith, ?_⟩⟩
      have h2 : t < 2 * Real.pi := by
        cases b
        · linarith [(gf rfl).1]
        · exact ht'.2
      have := (div_lt_iff₀ h6).2 (show height β t < 1 / 2 * (6 * Real.pi) by
        linarith [height_le β t])
      linarith
    · refine ⟨⟨gl.1, by linarith [gl.2]⟩, fun ht' => ⟨lt_of_le_of_ne gl.1 ?_, by linarith [gl.2]⟩⟩
      intro e
      rcases gc with ⟨rfl, -, -, er⟩ | ⟨rfl, -, er, -⟩ | ⟨rfl, -, er, -⟩
      · rw [er] at e
        field_simp at e
        linarith [show capLo false = -(5 * Real.pi / 2) from rfl, ht'.1]
      · rw [er] at e
        field_simp at e
        have := mul_lt_mul_of_neg_left ht'.2 (startSlope_neg hβ).1
        rw [(capHi_start hβ).2] at this
        linarith
      · rw [er] at e
        field_simp at e
        linarith [show capLo true = -(Real.pi / 2) from rfl, ht'.1]
  obtain ⟨s1, s2⟩ := startEnd_spec P
  obtain ⟨l1, l2⟩ := lastEnd_spec P
  have hsq : P.direction * P.direction = 1 := by
    rcases P.direction_eq with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | b)
    · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).prodMk
        ((h.contDiff a.1).comp
          (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    · exact (contDiff_capPath P hδ hβ hδβ b).comp
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · rintro (a | b) u hu
    · exact (hsr a.1 u hu).1
    · exact (hrad b _ ((capParam_mem P hβ b).1 u hu)).1
  · rintro (a | b) u hu
    · exact (hsr a.1 u (Ioo_subset_Icc_self hu)).2 hu
    · exact (hrad b _ ((capParam_mem P hβ b).1 u (Ioo_subset_Icc_self hu))).2
        ((capParam_mem P hβ b).2.1 u hu)
  · rintro (a | b) u hu h0
    · rw [hda] at h0
      simp [a.1.direction_ne_zero] at h0
    · rw [hdb] at h0 ⊢
      have hc : P.direction * (capHi β b - capLo b) ≠ 0 :=
        mul_ne_zero P.direction_ne_zero (sub_pos.2 (capLo_lt_capHi hβ b)).ne'
      simp only [Prod.smul_fst, smul_eq_mul] at h0
      simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
      exact mul_ne_zero hc ((deriv_capPath P hδ hβ hδβ hre b).1 ((mul_eq_zero.1 h0).resolve_left hc))
  · rintro (a | b) (a' | b') u hu v hv hc e
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [capLayerCurves, Sum.elim_inl] at e1 e2
      rw [← e1] at e2
      obtain rfl := Subtype.ext (h.injective _ _ a.2 a'.2 _ (hsr a.1 u hu).1 hc e2)
      refine ⟨rfl, ?_⟩
      simp only [Shape.strandRadius, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at e1
      exact e1.resolve_right (mul_ne_zero a.1.direction_ne_zero (by norm_num))
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [capLayerCurves, Sum.elim_inl, Sum.elim_inr] at e1 e2
      rw [e1] at e2
      exact absurd e2 (h.avoid _ a.2 hc b' _ ((capParam_mem P hβ b').1 v hv))
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only [capLayerCurves, Sum.elim_inl, Sum.elim_inr] at e1 e2
      rw [← e1] at e2
      exact absurd e2.symm (h.avoid _ a'.2 hc.symm b _ ((capParam_mem P hβ b).1 u hu))
    · obtain ⟨rfl, e'⟩ := capPath_injective P hδ hβ hδβ hinj ((capParam_mem P hβ b).1 u hu)
        ((capParam_mem P hβ b').1 v hv) e
      refine ⟨rfl, ?_⟩
      simp only [capParam, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at e'
      exact e'.resolve_right (mul_ne_zero P.direction_ne_zero
        (sub_pos.2 (capLo_lt_capHi hβ b)).ne')
  · rintro (a | b) u hu
    · have hs : Shape.strandRadius (1 / 4) a.1 u = 1 / 4 ∨
          Shape.strandRadius (1 / 4) a.1 u = 1 := by
        rcases hu with rfl | rfl <;> rcases a.1.direction_eq with h | h <;>
          simp only [Shape.strandRadius, h] <;>
          solve | (left; norm_num) | (right; norm_num)
      have hd : 0 < a.1.direction * (deriv (capLayerCurves P β δ w (.inl a)) u).1 := by
        rw [hda]
        rcases a.1.direction_eq with h | h <;> simp [h]
      obtain ⟨o1, o2, o3⟩ := Strand.old_spec k P.1 a.1
      rcases hs with hs | hs
      · exact .inl ⟨Strand.old P.1 a.1, o1.symm,
          Prod.ext hs (by show w a.1 _ = _; rw [hs, h.source, o2]), by rw [o3]; exact hd⟩
      · exact .inr ⟨a.1, rfl, Prod.ext hs (by show w a.1 _ = _; rw [hs, h.target]), hd⟩
    · obtain ⟨he, hd⟩ := capPath_ends P hδ hβ hδβ hre b ((capParam_mem P hβ b).2.2.2 u hu)
      have hd' : ∀ σ : ℝ, σ = P.direction *
          (if b = false ∧ capParam P β b u = capHi β b then (-1 : ℝ) else 1) →
          0 < σ * (deriv (capLayerCurves P β δ w (.inr b)) u).1 := by
        rintro σ rfl
        rw [hdb, Prod.smul_fst, smul_eq_mul]
        have := mul_pos (sub_pos.2 (capLo_lt_capHi hβ b)) hd
        nlinarith [hsq]
      have hcur : capLayerCurves P β δ w (.inr b) u = capPath P β δ b (capParam P β b u) := rfl
      obtain ⟨o1, o2, o3⟩ := Strand.old_spec k P.1 P
      have hne := (capLo_lt_capHi hβ b).ne
      rcases he with ⟨rfl, et, e⟩ | ⟨rfl, et, e⟩ | ⟨rfl, et, e⟩ | ⟨rfl, et, e⟩
      · exact .inl ⟨Strand.old P.1 P, o1.symm, by rw [hcur, e, o2],
          hd' _ (by rw [o3, et, if_neg (by simp [hne]), mul_one])⟩
      · exact .inl ⟨startEnd P, s1.symm, hcur.trans e, hd' _ (by rw [s2, et]; simp)⟩
      · exact .inl ⟨lastEnd P, l1.symm, hcur.trans e, hd' _ (by rw [l2]; simp)⟩
      · exact .inr ⟨P, rfl, hcur.trans e, hd' _ (by simp)⟩
  all_goals intro a
  · have key : ∀ b t, t = capLo b ∨ t = capHi β b →
        ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ capLayerCurves P β δ w (.inr b) u = capPath P β δ b t :=
      fun b t ht => by
        obtain ⟨u, hu, e⟩ := (capParam_mem P hβ b).2.2.1 t ht
        exact ⟨u, hu, congrArg (capPath P β δ b) e⟩
    rcases Strand.old_or_new k P.1 a with ⟨a', rfl⟩ | hn
    · obtain ⟨o1, o2, -⟩ := Strand.old_spec k P.1 a'
      rcases eq_or_ne a' P with rfl | hne
      · obtain ⟨u, hu, e⟩ := key false _ (.inl rfl)
        obtain ⟨he, -⟩ := capPath_ends a' hδ hβ hδβ hre false (.inl rfl)
        rcases he with ⟨-, -, g⟩ | ⟨-, g', -⟩ | ⟨g', -⟩ | ⟨g', -⟩
        · exact ⟨.inr false, u, hu, o1.symm, by rw [o2, e, g]⟩
        · exact absurd g' (capLo_lt_capHi hβ _).ne
        all_goals exact absurd g' (by simp)
      · obtain ⟨u, hu, e⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧
            Shape.strandRadius (1 / 4) a' u = 1 / 4 := by
          rcases a'.direction_eq with h | h
          · exact ⟨0, .inl rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
          · exact ⟨1, .inr rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
        exact ⟨.inl ⟨a', hne⟩, u, hu, o1.symm,
          Prod.ext e (by show w a' _ = _; rw [e, h.source, o2])⟩
    · rcases (ends_new P a).2 hn with rfl | rfl
      · obtain ⟨u, hu, e⟩ := key false _ (.inr rfl)
        obtain ⟨he, -⟩ := capPath_ends P hδ hβ hδβ hre false (.inr rfl)
        rcases he with ⟨-, g', -⟩ | ⟨-, -, g⟩ | ⟨g', -⟩ | ⟨g', -⟩
        · exact absurd g' (capLo_lt_capHi hβ _).ne'
        · exact ⟨.inr false, u, hu, s1.symm, e.trans g⟩
        all_goals exact absurd g' (by simp)
      · obtain ⟨u, hu, e⟩ := key true _ (.inl rfl)
        obtain ⟨he, -⟩ := capPath_ends P hδ hβ hδβ hre true (.inl rfl)
        rcases he with ⟨g', -⟩ | ⟨g', -⟩ | ⟨-, -, g⟩ | ⟨-, g', -⟩
        iterate 2 exact absurd g' (by simp)
        · exact ⟨.inr true, u, hu, l1.symm, e.trans g⟩
        · exact absurd g' (capLo_lt_capHi hβ _).ne
  · rcases eq_or_ne a P with rfl | hne
    · obtain ⟨u, hu, e⟩ := (capParam_mem a hβ true).2.2.1 _ (.inr rfl)
      obtain ⟨he, -⟩ := capPath_ends a hδ hβ hδβ hre true (.inr rfl)
      rcases he with ⟨g', -⟩ | ⟨g', -⟩ | ⟨-, g', -⟩ | ⟨-, -, g⟩
      iterate 2 exact absurd g' (by simp)
      · exact absurd g' (capLo_lt_capHi hβ _).ne'
      · exact ⟨.inr true, u, hu, rfl, (congrArg _ e).trans g⟩
    · obtain ⟨u, hu, e⟩ : ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ Shape.strandRadius (1 / 4) a u = 1 := by
        rcases a.direction_eq with h | h
        · exact ⟨1, .inr rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
        · exact ⟨0, .inl rfl, by simp only [Shape.strandRadius, h]; norm_num⟩
      exact ⟨.inl ⟨a, hne⟩, u, hu, rfl, Prod.ext e (by show w a _ = _; rw [e, h.target])⟩

/-- The strands other than `P`. -/
def otherPaths (w : Strand k → ℝ → ℂ) (J : Set ℝ) : Shape m :=
  ⋃ a : Strand k, ⋃ _ : a ≠ P, Shape.graph a.1 (w a) a.direction J

include hδ hβ hδβ in
/-- A foot of the layer, or a leg of the cap, is a graph. -/
theorem arc_capPath_eq_graph (b : Bool) {μ : ℝ → ℂ} (hμ : Differentiable ℝ μ) {σ lo hi c K : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hlt : lo < hi)
    (heq : ∀ t ∈ Icc lo hi, capPath P β δ b t = (1 / 2 + K * (t - c) / (6 * Real.pi),
      μ (1 / 2 + K * (t - c) / (6 * Real.pi))))
    (hsign : 0 < σ * P.direction * K)
    (himg : uIcc (1 / 2 + K * (lo - c) / (6 * Real.pi)) (1 / 2 + K * (hi - c) / (6 * Real.pi)) =
      Icc (1 / 4 : ℝ) (1 / 2)) :
    Shape.arc P.1 (fun v => capPath P β δ b (P.direction * v)) (signedIcc P.direction lo hi) =
      Shape.graph P.1 μ σ (Icc (1 / 4) (1 / 2)) := by
  obtain ⟨x, y, hxy, e, hends⟩ := exists_signedIcc_eq P.direction_eq hlt
  set H : ℝ → ℝ := fun u => 1 / 2 + K * (P.direction * u - c) / (6 * Real.pi)
  have hH : ∀ u, HasDerivAt H (K * P.direction / (6 * Real.pi)) u := fun u => by
    have := ((((hasDerivAt_id' u).const_mul P.direction).sub_const c).const_mul K).div_const
      (6 * Real.pi) |>.const_add (1 / 2)
    exact this.congr_deriv (by ring)
  have hM : Differentiable ℝ fun v => capPath P β δ b (P.direction * v) :=
    ((contDiff_capPath P hδ hβ hδβ b).comp (contDiff_const.mul contDiff_id)).differentiable
      (by simp)
  rw [e, Shape.arc_eq_graph P.1 hM (H := H) (fun u => (hH u).differentiableAt) hμ hxy
    (fun u hu => heq _ ((mem_signedIcc P.direction_eq).1 (e ▸ hu))) hσ fun u _ => by
      rw [(hH u).deriv, ← mul_div_assoc]
      exact div_pos (by linarith) (by positivity)]
  congr 1
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [H, direction_mul_cancel]
  · exact himg
  · rw [uIcc_comm]; exact himg

include hδ hβ hδβ hre in
/-- **The layer is the strands with the tails, followed by the cap.** -/
theorem totalMap_capLayer_eq (A : Theory.{v} R N) {w : Strand k → ℝ → ℂ}
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (hP : w P = Shape.constPath k P)
    (hhigh : ∀ a, ∀ ρ : ℝ, 9 / 20 ≤ ρ → w a ρ = a.point)
    {C : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T k)}
    (hCb : ∀ x, (C.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hC : C.surface.HasShape T (otherShape P (Icc (1 / 2) 1) ∪
      (Shape.arc P.1 (zigCurve P β) (signedIcc P.direction (-Real.pi) 0) ∪
        Shape.arc P.1 (zigCurve P β) (signedIcc P.direction Real.pi (2 * Real.pi)))))
    {E : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T (addPair k P.1))}
    (hEb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.HasShape T (Shape.strands (addPair k P.1)
      (extendPaths P (fun a ρ => w a (ρ / 2)) (fun ρ => tail P δ (startSlope β) 0 (ρ / 2))
        fun ρ => tail P δ 1 Real.pi (ρ / 2)) (Icc (1 / 2) 1)))
    {X : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T k)}
    (hXb : ∀ x, (X.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (hX : X.surface.HasShape T (Shape.ofCurves (capLayerComp P) (capLayerCurves P β δ w))) :
    A.totalMap X = A.totalMap C ∘ₗ A.totalMap E := by
  refine A.totalMap_comp E C X hEb hCb (fun x => by rw [hXb]; norm_num) hE hC hX ?_
  obtain ⟨hβ0, hβ'⟩ := id hβ
  obtain ⟨hK, -⟩ := startSlope_neg hβ
  obtain ⟨hHi, hHi'⟩ := capHi_start hβ
  have hπ := Real.pi_gt_three
  obtain ⟨x0, x1, x2⟩ := extendPaths_spec P (fun a ρ => w a (ρ / 2))
    (fun ρ => tail P δ (startSlope β) 0 (ρ / 2)) fun ρ => tail P δ 1 Real.pi (ρ / 2)
  obtain ⟨y0, y1, y2⟩ := extendPaths_spec P w (tail P δ (startSlope β) 0) (tail P δ 1 Real.pi)
  have hpath : (fun (e : Strand (addPair k P.1)) (ρ : ℝ) =>
      extendPaths P (fun a ρ => w a (ρ / 2)) (fun ρ => tail P δ (startSlope β) 0 (ρ / 2))
        (fun ρ => tail P δ 1 Real.pi (ρ / 2)) e (ρ / (1 / 2))) =
      extendPaths P w (tail P δ (startSlope β) 0) (tail P δ 1 Real.pi) := by
    funext e ρ
    have : ρ / (1 / 2) / 2 = ρ := by field_simp
    rcases Strand.old_or_new k P.1 e with ⟨a, rfl⟩ | h
    · simp only [x0, y0, this]
    · rcases (ends_new P e).2 h with rfl | rfl
      · simp only [x1, y1, this]
      · simp only [x2, y2, this]
  have hd : ∀ e, Differentiable ℝ (extendPaths P (fun a ρ => w a (ρ / 2))
      (fun ρ => tail P δ (startSlope β) 0 (ρ / 2)) (fun ρ => tail P δ 1 Real.pi (ρ / 2)) e) := by
    intro e
    rcases Strand.old_or_new k P.1 e with ⟨a, rfl⟩ | h
    · rw [x0]
      exact ((hw a).comp (contDiff_id.div_const 2)).differentiable (by simp)
    · rcases (ends_new P e).2 h with rfl | rfl
      · rw [x1]
        exact ((contDiff_tail P _ _ _).comp (contDiff_id.div_const 2)).differentiable (by simp)
      · rw [x2]
        exact ((contDiff_tail P _ _ _).comp (contDiff_id.div_const 2)).differentiable (by simp)
  have hscale : Shape.scale (1 / 2) (Shape.strands (addPair k P.1)
      (extendPaths P (fun a ρ => w a (ρ / 2)) (fun ρ => tail P δ (startSlope β) 0 (ρ / 2))
        fun ρ => tail P δ 1 Real.pi (ρ / 2)) (Icc (1 / 2) 1)) =
      otherPaths P w (Icc (1 / 4) (1 / 2)) ∪
        Shape.graph P.1 (fun _ => P.point) P.direction (Icc (1 / 4) (1 / 2)) ∪
        Shape.graph P.1 (tail P δ (startSlope β) 0) (-P.direction) (Icc (1 / 4) (1 / 2)) ∪
        Shape.graph P.1 (tail P δ 1 Real.pi) P.direction (Icc (1 / 4) (1 / 2)) := by
    rw [Shape.scale_strands (by norm_num) _ _ hd, hpath, image_mul_left_Icc' (by norm_num), mul_one,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, strands_extendPaths, Shape.strands_eq_iUnion]
    congr 2
    ext q
    simp only [otherPaths, mem_iUnion, mem_union]
    constructor
    · rintro ⟨a, ha⟩
      rcases eq_or_ne a P with rfl | hne
      · exact .inr (by rwa [hP] at ha)
      · exact .inl ⟨a, hne, ha⟩
    · rintro (⟨a, -, ha⟩ | h)
      · exact ⟨a, ha⟩
      · exact ⟨P, by rw [hP]; exact h⟩
  have htop : otherPaths P w (Icc (1 / 2) 1) = otherShape P (Icc (1 / 2) 1) := by
    simp only [otherPaths, otherShape]
    refine iUnion_congr fun a => iUnion_congr fun _ => ?_
    have hev : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, w a =ᶠ[𝓝 ρ] Shape.constPath k a := fun ρ hρ => by
      filter_upwards [Ioi_mem_nhds (show 9 / 20 < ρ by linarith [hρ.1])] with x hx
      exact hhigh a x (le_of_lt hx)
    ext q
    constructor <;> rintro ⟨ρ, hρ, c, hc, rfl⟩ <;>
      exact ⟨ρ, hρ, c, hc, by rw [(hev ρ hρ).eq_of_nhds, (hev ρ hρ).deriv_eq]⟩
  have hline : ∀ a : {a : Strand k // a ≠ P},
      Shape.arc a.1.1 (capLayerCurves P β δ w (.inl a)) (Icc 0 1) =
        Shape.graph a.1.1 (w a.1) a.1.direction (Icc (1 / 4) 1) := fun a => by
    have hd : ∀ u, HasDerivAt (Shape.strandRadius (1 / 4) a.1) (a.1.direction * (3 / 4)) u :=
      fun u => by
        have := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul
          (a.1.direction * (1 - 1 / 4))).const_add ((1 / 4 + 1) / 2)
        exact this.congr_deriv (by norm_num)
    have hwd := (hw a.1).differentiable (by simp)
    rw [Shape.arc_eq_graph a.1.1 (M := capLayerCurves P β δ w (.inl a))
      (fun u => ((hd u).prodMk ((hwd _).hasDerivAt.scomp u (hd u))).differentiableAt)
      (H := Shape.strandRadius (1 / 4) a.1) (fun u => (hd u).differentiableAt) hwd zero_lt_one
      (fun u _ => rfl) a.1.direction_eq fun u _ => by
        rw [(hd u).deriv]
        rcases a.1.direction_eq with h | h <;> simp [h]]
    congr 1
    rcases a.1.direction_eq with h | h <;> simp [Shape.strandRadius, h] <;> norm_num
  have hcurve : ∀ b, Shape.arc P.1 (capLayerCurves P β δ w (.inr b)) (Icc 0 1) =
      Shape.arc P.1 (fun v => capPath P β δ b (P.direction * v))
        (signedIcc P.direction (capLo b) (capHi β b)) := fun b => by
    obtain ⟨x, y, hxy, e, hends⟩ := exists_signedIcc_eq P.direction_eq (capLo_lt_capHi hβ b)
    rw [e, ← arc_comp_affine P.1 (M := fun v => capPath P β δ b (P.direction * v))
      (((contDiff_capPath P hδ hβ hδβ b).comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp)) hxy]
    refine congrArg (fun M => Shape.arc P.1 M _) (funext fun u => ?_)
    show capPath P β δ b (capParam P β b u) = capPath P β δ b _
    congr 1
    rcases P.direction_eq with h | h <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [capParam, h] at hxy ⊢ <;> first | ring1 | (exfalso; linarith [capLo_lt_capHi hβ b])
  have hzig : ∀ b lo hi, lo < hi → (∀ t ∈ Icc lo hi, capPath P β δ b t = zigPath P β t) →
      Shape.arc P.1 (fun v => capPath P β δ b (P.direction * v)) (signedIcc P.direction lo hi) =
        Shape.arc P.1 (zigCurve P β) (signedIcc P.direction lo hi) := fun b lo hi hlt heq => by
    obtain ⟨x, y, hxy, e, -⟩ := exists_signedIcc_eq P.direction_eq hlt
    rw [e]
    exact Shape.arc_congr P.1
      (((contDiff_capPath P hδ hβ hδβ b).comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp)) ((contDiff_zigCurve P β).differentiable (by simp)) hxy
      fun u hu => heq _ ((mem_signedIcc P.direction_eq).1 (e ▸ hu))
  have hsq : P.direction * P.direction = 1 := by
    rcases P.direction_eq with h | h <;> simp [h]
  have hleg := arc_capPath_eq_graph P hδ hβ hδβ false (μ := fun _ => P.point)
    (differentiable_const _) (lo := -(5 * Real.pi / 2)) (hi := -Real.pi) (c := -Real.pi) (K := 1)
    P.direction_eq (by linarith)
    (fun t ht => by
      rw [capPath, if_pos (by linarith [ht.2]), zigPath, height,
        step_of_le hβ0 (by linarith [ht.2]), strandPlace_of_outside P (.inl (by linarith [ht.2]))]
      simp)
    (by rw [hsq]; norm_num)
    (by
      rw [uIcc_of_le (by gcongr; linarith)]
      congr 1 <;> field_simp <;> ring)
  have hfoot := arc_capPath_eq_graph P hδ hβ hδβ false (σ := -P.direction)
    (μ := tail P δ (startSlope β) 0) ((contDiff_tail P _ _ _).differentiable (by simp))
    (lo := 0) (hi := capHi β false) (c := 0) (K := startSlope β)
    (by rcases P.direction_eq with h | h <;> simp [h]) hHi
    (fun t ht => by simp only [sub_zero]; exact (capPath_near P hδ hβ hδβ).1 (by linarith [ht.1]))
    (by rw [neg_mul, hsq]; linarith)
    (by
      rw [sub_zero, sub_zero, hHi', mul_zero, zero_div, add_zero,
        show 1 / 2 + -(3 * Real.pi / 2) / (6 * Real.pi) = (1 / 4 : ℝ) by field_simp; ring,
        uIcc_of_ge (by norm_num)])
  have hfoot' := arc_capPath_eq_graph P hδ hβ hδβ true (σ := P.direction)
    (μ := tail P δ 1 Real.pi) ((contDiff_tail P _ _ _).differentiable (by simp))
    (lo := -(Real.pi / 2)) (hi := Real.pi) (c := Real.pi) (K := 1)
    P.direction_eq (by linarith)
    (fun t ht => by rw [one_mul]; exact (capPath_near P hδ hβ hδβ).2 (by linarith [ht.2]))
    (by rw [hsq]; norm_num)
    (by
      rw [uIcc_of_le (by gcongr; linarith)]
      congr 1 <;> field_simp <;> ring)
  rw [hscale, ← htop, ← hleg, ← hfoot, ← hfoot',
    ← hzig false (-Real.pi) 0 (by linarith) (fun t ht => by rw [capPath, if_pos ht.2]),
    ← hzig true Real.pi (2 * Real.pi) (by linarith) (fun t ht => by rw [capPath, if_pos ht.1])]
  have hsplit : Shape.ofCurves (capLayerComp P) (capLayerCurves P β δ w) =
      (otherPaths P w (Icc (1 / 4) (1 / 2)) ∪ otherPaths P w (Icc (1 / 2) 1)) ∪
      (Shape.arc P.1 (fun v => capPath P β δ false (P.direction * v))
          (signedIcc P.direction (capLo false) (capHi β false)) ∪
        Shape.arc P.1 (fun v => capPath P β δ true (P.direction * v))
          (signedIcc P.direction (capLo true) (capHi β true))) := by
    have hun : otherPaths P w (Icc (1 / 4) (1 / 2)) ∪ otherPaths P w (Icc (1 / 2) 1) =
        otherPaths P w (Icc (1 / 4) 1) := by
      simp only [otherPaths, ← iUnion_union_distrib, ← Shape.graph_union,
        Icc_union_Icc_eq_Icc (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    rw [hun, ← hcurve false, ← hcurve true]
    ext q
    simp only [otherPaths, mem_union, mem_iUnion]
    constructor
    · rintro ⟨α, hq⟩
      rcases α with a | _ | _
      · exact .inl ⟨a.1, a.2, (hline a).le hq⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
    · rintro (⟨a, hne, hq⟩ | h | h)
      · exact ⟨.inl ⟨a, hne⟩, (hline ⟨a, hne⟩).ge hq⟩
      · exact ⟨.inr false, h⟩
      · exact ⟨.inr true, h⟩
  rw [hsplit, show capHi β true = 2 * Real.pi from rfl]
  simp only [capLo,
    ← signedIcc_union (σ := P.direction) (show -(5 * Real.pi / 2) ≤ -Real.pi by linarith)
      (show -Real.pi ≤ capHi β false by linarith),
    ← signedIcc_union (σ := P.direction) (show -Real.pi ≤ (0 : ℝ) by linarith) hHi.le,
    ← signedIcc_union (σ := P.direction) (show -(Real.pi / 2) ≤ Real.pi by linarith)
      (show Real.pi ≤ 2 * Real.pi by linarith), Shape.arc_union]
  ac_rfl

end FurtherProofs.LasagnaBraid.Opposite

end
