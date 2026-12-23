/-
Gauge transformations of families of endomorphisms on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineGauge

/-!
# Gauge transformations of families

A gauge transformation which depends on the point of the cylinder and on the parameter carries a
holomorphic family of endomorphisms to another one.

## Main result

* `FurtherProofs.PropertyP.IsFieldFamily.gauge`
-/

open Set Filter
open scoped ContDiff Quaternion Topology
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℂ × ℂ → W} {z ξ : ℂ}

theorem fderiv_slice_left (hf : DifferentiableAt ℝ f (z, ξ)) (e : ℂ) :
    fderiv ℝ (fun z => f (z, ξ)) z e = fderiv ℝ f (z, ξ) (e, 0) := by
  have h1 : HasFDerivAt (fun z => f (z, ξ)) _ z :=
    hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z ξ)
  rw [h1.fderiv]
  rfl

theorem fderiv_slice_right (hf : DifferentiableAt ℝ f (z, ξ)) (e : ℂ) :
    fderiv ℝ (fun ξ => f (z, ξ)) ξ e = fderiv ℝ f (z, ξ) (0, e) := by
  have h1 : HasFDerivAt (fun ξ => f (z, ξ)) _ ξ :=
    hf.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right z ξ)
  rw [h1.fderiv]
  rfl

theorem differentiableAt_slice_left (hf : DifferentiableAt ℝ f (z, ξ)) :
    DifferentiableAt ℝ (fun z => f (z, ξ)) z :=
  DifferentiableAt.comp z hf (differentiableAt_id.prodMk (differentiableAt_const ξ))

theorem differentiableAt_slice_right (hf : DifferentiableAt ℝ f (z, ξ)) :
    DifferentiableAt ℝ (fun ξ => f (z, ξ)) ξ :=
  DifferentiableAt.comp ξ hf ((differentiableAt_const z).prodMk differentiableAt_id)

end

variable {D : Set ℂ} {a b c e x y g s : ℂ × ℂ → ℍ[ℝ]}

theorem contDiffOn_lineDbar_left (hD : IsOpen D) (ha : ContDiffOn ℝ ∞ a (univ ×ˢ D))
    (hb : ContDiffOn ℝ ∞ b (univ ×ˢ D)) (hs : ContDiffOn ℝ ∞ s (univ ×ˢ D)) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => lineDbar (fun z => a (z, q.2)) (fun z => b (z, q.2))
      (fun z => s (z, q.2)) q.1) (univ ×ˢ D) := by
  have h1 := hs.fderiv_of_isOpen (isOpen_univ.prod hD) (m := ∞) (by simp)
  refine (((h1.clm_apply (contDiffOn_const (c := ((1 : ℂ), (0 : ℂ))))).add (ha.mul hs)).add
    (((h1.clm_apply (contDiffOn_const (c := (I, (0 : ℂ))))).add (hb.mul hs)).mul
      (contDiffOn_const (c := ((I : ℂ) : ℍ[ℝ]))))).congr fun q hq => ?_
  have h2 := (hs.contDiffAt ((isOpen_univ.prod hD).mem_nhds hq)).differentiableAt (by simp)
  rw [lineDbar, fderiv_slice_left h2, fderiv_slice_left h2]

theorem contDiffOn_lineDbar_right (hD : IsOpen D) (ha : ContDiffOn ℝ ∞ a (univ ×ˢ D))
    (hb : ContDiffOn ℝ ∞ b (univ ×ˢ D)) (hs : ContDiffOn ℝ ∞ s (univ ×ˢ D)) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => lineDbar (fun ξ => a (q.1, ξ)) (fun ξ => b (q.1, ξ))
      (fun ξ => s (q.1, ξ)) q.2) (univ ×ˢ D) := by
  have h1 := hs.fderiv_of_isOpen (isOpen_univ.prod hD) (m := ∞) (by simp)
  refine (((h1.clm_apply (contDiffOn_const (c := ((0 : ℂ), (1 : ℂ))))).add (ha.mul hs)).add
    (((h1.clm_apply (contDiffOn_const (c := ((0 : ℂ), I)))).add (hb.mul hs)).mul
      (contDiffOn_const (c := ((I : ℂ) : ℍ[ℝ]))))).congr fun q hq => ?_
  have h2 := (hs.contDiffAt ((isOpen_univ.prod hD).mem_nhds hq)).differentiableAt (by simp)
  rw [lineDbar, fderiv_slice_right h2, fderiv_slice_right h2]

theorem contDiffOn_inv_quaternion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℍ[ℝ]} {U : Set E} (hg : ContDiffOn ℝ ∞ g U) (h0 : ∀ q ∈ U, g q ≠ 0) :
    ContDiffOn ℝ ∞ (fun q => (g q)⁻¹) U := fun q hq => by
  have h2 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => z⁻¹) (g q) := by
    simpa [Ring.inverse_eq_inv'] using
      contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (g q) (h0 q hq))
  exact h2.comp_contDiffWithinAt q (hg q hq)

/-- **Gauge transforms** of families. -/
theorem IsFieldFamily.gauge (F : IsFieldFamily D a b c e x y) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ D))
    (h1 : ∀ z, ∀ ξ ∈ D, ‖g (z, ξ)‖ = 1) (hp : ∀ z, ∀ ξ ∈ D, g (z + 2 * I, ξ) = g (z, ξ)) :
    IsFieldFamily D (fun q => gaugedPart (fun z => g (z, q.2)) (fun z => a (z, q.2)) 1 q.1)
      (fun q => gaugedPart (fun z => g (z, q.2)) (fun z => b (z, q.2)) I q.1)
      (fun q => gaugedPart (fun ξ => g (q.1, ξ)) (fun ξ => c (q.1, ξ)) 1 q.2)
      (fun q => gaugedPart (fun ξ => g (q.1, ξ)) (fun ξ => e (q.1, ξ)) I q.2)
      (fun q => g q * x q * (g q)⁻¹) fun q => g q * y q * (g q)⁻¹ := by
  have hD := F.isOpen
  have hO := isOpen_univ.prod hD (X := ℂ)
  have h0 : ∀ q ∈ (univ : Set ℂ) ×ˢ D, g q ≠ 0 := fun q hq =>
    norm_ne_zero_iff.1 (by rw [h1 q.1 q.2 hq.2]; exact one_ne_zero)
  have hgi := contDiffOn_inv_quaternion hg h0
  have hgd : ∀ z, ∀ ξ ∈ D, DifferentiableAt ℝ g (z, ξ) := fun z ξ hξ =>
    (hg.contDiffAt (hO.mem_nhds ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)
  have hfd : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])), ∀ z, ∀ ξ ∈ D,
      DifferentiableAt ℝ f (z, ξ) := fun f hf z ξ hξ =>
    ((F.contDiffOn f hf).contDiffAt (hO.mem_nhds ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)
  have hg' := hg.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hcl : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])), ∀ v, ContDiffOn ℝ ∞ (fun q : ℂ × ℂ =>
      gaugedPart (fun z => g (z, q.2)) (fun z => f (z, q.2)) v q.1) (univ ×ˢ D) := fun f hf v =>
    (((hg.mul (F.contDiffOn f hf)).sub (hg'.clm_apply (contDiffOn_const (c := (v, (0 : ℂ)))))).mul
      hgi).congr fun q hq => by rw [gaugedPart, fderiv_slice_left (hgd q.1 q.2 hq.2)]
  have hcr : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])), ∀ v, ContDiffOn ℝ ∞ (fun q : ℂ × ℂ =>
      gaugedPart (fun ξ => g (q.1, ξ)) (fun ξ => f (q.1, ξ)) v q.2) (univ ×ˢ D) := fun f hf v =>
    (((hg.mul (F.contDiffOn f hf)).sub (hg'.clm_apply (contDiffOn_const (c := ((0 : ℂ), v))))).mul
      hgi).congr fun q hq => by rw [gaugedPart, fderiv_slice_right (hgd q.1 q.2 hq.2)]
  have hlie : ∀ f ∈ ({a, b, c, e, x, y} : Set (ℂ × ℂ → ℍ[ℝ])), ∀ (k : ℂ × ℂ → ℍ[ℝ]) (v z : ℂ),
      ∀ ξ ∈ D, fderiv ℝ (fun ξ => g (z, ξ) * f (z, ξ) * (g (z, ξ))⁻¹) ξ v +
        ⁅gaugedPart (fun ξ => g (z, ξ)) (fun ξ => k (z, ξ)) v ξ,
          g (z, ξ) * f (z, ξ) * (g (z, ξ))⁻¹⁆ =
      g (z, ξ) * (fderiv ℝ (fun ξ => f (z, ξ)) ξ v + ⁅k (z, ξ), f (z, ξ)⁆) * (g (z, ξ))⁻¹ :=
    fun f hf k v z ξ hξ => fderiv_conj_add_lie (a := fun ξ => k (z, ξ))
      (differentiableAt_slice_right (hgd z ξ hξ)) (h0 (z, ξ) ⟨mem_univ _, hξ⟩)
      (differentiableAt_slice_right (hfd f hf z ξ hξ)) v
  refine ⟨hD, ?_, fun {ξ} hξ => ?_, fun z ξ hξ => ?_, fun z ξ hξ => ?_, fun z ξ hξ => ?_,
    fun {s} hs z {ξ} hξ => ?_⟩
  · rintro f (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hcl a (by simp) 1
    · exact hcl b (by simp) I
    · exact hcr c (by simp) 1
    · exact hcr e (by simp) I
    · exact (hg.mul (F.contDiffOn x (by simp))).mul hgi
    · exact (hg.mul (F.contDiffOn y (by simp))).mul hgi
  · exact (F.isLineField hξ).gauge (contDiffOn_univ.1 (hg.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun z _ => ⟨mem_univ _, hξ⟩))
      (fun z => h1 z ξ hξ) fun z => hp z ξ hξ
  · have h2 : (fun ξ => g (z + 2 * I, ξ)) =ᶠ[𝓝 ξ] fun ξ => g (z, ξ) := by
      filter_upwards [hD.mem_nhds hξ] with η hη using hp z η hη
    simp only [gaugedPart, h2.fderiv_eq, hp z ξ hξ, F.add z hξ, and_self]
  · rw [hlie x (by simp) c 1 z ξ hξ, hlie y (by simp) e I z ξ hξ, F.fderiv_left z hξ]
  · rw [hlie y (by simp) c 1 z ξ hξ, hlie x (by simp) e I z ξ hξ, F.fderiv_right z hξ, mul_neg,
      neg_mul]
  · -- the section before the gauge transformation
    set t : ℂ × ℂ → ℍ[ℝ] := fun q => (g q)⁻¹ * s q with ht
    have htc : ContDiffOn ℝ ∞ t (univ ×ˢ D) := hgi.mul hs
    have hst : ∀ z, ∀ ξ ∈ D, s (z, ξ) = g (z, ξ) * t (z, ξ) := fun z ξ hξ =>
      (mul_inv_cancel_left₀ (h0 (z, ξ) ⟨mem_univ _, hξ⟩) _).symm
    have htd : ∀ z, ∀ ξ ∈ D, DifferentiableAt ℝ t (z, ξ) := fun z ξ hξ =>
      (htc.contDiffAt (hO.mem_nhds ⟨mem_univ _, hξ⟩)).differentiableAt (by simp)
    have h2 : ∀ z, ∀ ξ ∈ D, lineDbar (gaugedPart (fun z => g (z, ξ)) (fun z => a (z, ξ)) 1)
        (gaugedPart (fun z => g (z, ξ)) (fun z => b (z, ξ)) I) (fun z => s (z, ξ)) z =
        g (z, ξ) * lineDbar (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => t (z, ξ)) z :=
      fun z ξ hξ => by
        rw [funext fun z => hst z ξ hξ]
        exact lineDbar_gaugedPart (differentiableAt_slice_left (hgd z ξ hξ))
          (h0 (z, ξ) ⟨mem_univ _, hξ⟩) (differentiableAt_slice_left (htd z ξ hξ))
    have h3 : ∀ z, ∀ ξ ∈ D, lineDbar (gaugedPart (fun ξ => g (z, ξ)) (fun ξ => c (z, ξ)) 1)
        (gaugedPart (fun ξ => g (z, ξ)) (fun ξ => e (z, ξ)) I) (fun ξ => s (z, ξ)) ξ =
        g (z, ξ) * lineDbar (fun ξ => c (z, ξ)) (fun ξ => e (z, ξ)) (fun ξ => t (z, ξ)) ξ :=
      fun z ξ hξ => by
        rw [lineDbar_congr (t := fun ξ => g (z, ξ) * t (z, ξ)) (by
          filter_upwards [hD.mem_nhds hξ] with η hη using hst z η hη)]
        exact lineDbar_gaugedPart (differentiableAt_slice_right (hgd z ξ hξ))
          (h0 (z, ξ) ⟨mem_univ _, hξ⟩) (differentiableAt_slice_right (htd z ξ hξ))
    have hm : (univ : Set ℂ) ×ˢ D ∈ 𝓝 (z, ξ) := hO.mem_nhds ⟨mem_univ _, hξ⟩
    have h4 := ((contDiffOn_lineDbar_left hD (F.contDiffOn a (by simp)) (F.contDiffOn b (by simp))
      htc).contDiffAt hm).differentiableAt (by simp)
    have h5 := ((contDiffOn_lineDbar_right hD (F.contDiffOn c (by simp)) (F.contDiffOn e (by simp))
      htc).contDiffAt hm).differentiableAt (by simp)
    have h6 := lineDbar_gaugedPart (a := fun ξ => c (z, ξ)) (b := fun ξ => e (z, ξ))
      (differentiableAt_slice_right (hgd z ξ hξ)) (h0 (z, ξ) ⟨mem_univ _, hξ⟩)
      (differentiableAt_slice_right h4)
    have h7 := lineDbar_gaugedPart (a := fun z => a (z, ξ)) (b := fun z => b (z, ξ))
      (differentiableAt_slice_left (hgd z ξ hξ)) (h0 (z, ξ) ⟨mem_univ _, hξ⟩)
      (differentiableAt_slice_left h5)
    refine (lineDbar_congr ?_).trans (h6.trans ((congrArg _ (F.comm htc z hξ)).trans
      (h7.symm.trans (lineDbar_congr (Eventually.of_forall fun z => (h3 z ξ hξ).symm)))))
    filter_upwards [hD.mem_nhds hξ] with η hη using h2 z η hη

end FurtherProofs.PropertyP
