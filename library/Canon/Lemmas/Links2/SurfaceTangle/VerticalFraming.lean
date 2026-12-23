/-
Existence and uniqueness of the vertical framing of a tangle with immersed projection.
-/
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBand
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Published2.SurfaceTangle.VerticalFraming

/-!
# The vertical framing of a tangle with immersed projection

If the curves of a tangle of a surface project to immersed curves of the surface, then their
vertical bands of small half-width are disjoint and embedded, so that the curves with the vertical
framing form a tangle.  The isotopy class of this tangle does not depend on the half-width.

## Main results

* `Published2.SurfaceTangle.exists_isPresentation_verticalFraming`: existence.
* `Published2.SurfaceTangle.isotopyStep_ofCurves`: the half-width does not matter.
-/

open scoped Manifold ContDiff
open Set Skein

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*} {n m : ℕ}

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The vertical bands of a smaller half-width are the middle parts of those of a larger one. -/
theorem thinBand_verticalFraming (k : Fin n → ℝ → S × ℝ) (w r : ℝ) :
    thinBand w (verticalFraming k r) = verticalFraming k (w * r) := by
  funext i p
  obtain ⟨t, s⟩ := p
  rw [thinBand_apply]
  exact Prod.ext rfl (by simp [verticalFraming]; ring)

/-- **The vertical framing of a tangle with immersed projection.**  If the middle curves of the
bands of a tangle project to immersed curves of the surface, then these curves with the vertical
framing form a tangle for some half-width. -/
theorem exists_isPresentation_verticalFraming [T2Space S] {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsPresentation I c a)
    (hc : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (fun t => (c i (t, 0)).1) t ≠ 0)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) I (fun t => (a j (t, 0)).1) (Icc 0 1) t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ IsPresentation I (verticalFraming (fun i t => c i (t, 0)) r)
      (verticalFraming (fun j t => a j (t, 0)) r) := by
  have hg : KRel.IsTangleGerm I (I.boundary S) (verticalFraming (fun i t => c i (t, 0)) 1)
      (verticalFraming (fun j t => a j (t, 0)) 1) := by
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, by simp⟩
    have hm01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
      rintro t (rfl | rfl) <;> simp
    have hcore : ∀ {N : ℕ} (b : Fin N → ℝ × ℝ → S × ℝ) (i : Fin N) (t : ℝ),
        verticalFraming (fun i t => b i (t, 0)) 1 i (t, 0) = b i (t, 0) :=
      fun b i t => Prod.ext rfl (by simp [verticalFraming])
    have hline : ContDiff ℝ ∞ fun t : ℝ => ((t, 0) : ℝ × ℝ) := by fun_prop
    have hsc (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun t => c i (t, 0) :=
      (h.1.1.1 i).comp hline.contMDiff
    have hsa (j : Fin m) :
        ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => a j (t, 0)) (Icc 0 1) :=
      (h.1.2.1 j).comp hline.contMDiff.contMDiffOn hm
    have hc1 (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (c i (t, 0)).1 :=
      contMDiff_fst.comp (hsc i)
    have hc2 (i : Fin n) : ContDiff ℝ ∞ fun t => (c i (t, 0)).2 :=
      contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hsc i))
    have ha1 (j : Fin m) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => (a j (t, 0)).1) (Icc 0 1) :=
      contMDiff_fst.comp_contMDiffOn (hsa j)
    have ha2 (j : Fin m) : ContDiffOn ℝ ∞ (fun t => (a j (t, 0)).2) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hsa j))
    have hT : (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) ⊆ Prod.fst ⁻¹' Icc (0 : ℝ) 1 := fun _ hp => hp.1
    refine ⟨⟨fun i => contMDiff_verticalBand (hc1 i) (hc2 i) 1, fun i s t => ?_, fun i s => ?_,
      fun i j s s' e => ?_, fun i s => ?_⟩, fun j => ?_, fun j t ht => ?_,
      fun j j' t ht t' ht' e => ?_,
      fun i s j t ht e => ?_, fun j t ht s => ?_, fun j t ht s => ⟨rfl, ?_⟩, fun j t ht => ?_,
      fun j j' t ht t' ht' e e' => ?_⟩
    · exact congrArg (fun p : S × ℝ => (p.1, p.2 + 1 * t)) (h.1.1.2.1 i s 0)
    · exact mfderiv_verticalBand_injective one_ne_zero ((hc1 i).mdifferentiableAt (by simp))
        ((hc2 i).differentiable (by simp) s) (hc i s)
    · rw [hcore, hcore] at e
      obtain ⟨rfl, -, k, hk⟩ := h.1.1.2.2.2.1 i j s 0 s' 0 h0 h0 e
      exact ⟨rfl, k, hk⟩
    · rw [hcore]
      exact h.1.1.2.2.2.2 i s 0 h0
    · exact contMDiffOn_curve_height (ζ := fun p => (a j (p.1, 0)).2 + 1 * p.2) hT (ha1 j)
        (((ha2 j).comp contDiff_fst.contDiffOn hT).add (contDiff_const.mul contDiff_snd).contDiffOn)
    · have hζ : HasFDerivWithinAt (fun q : ℝ × ℝ => (a j (q.1, 0)).2 + 1 * q.2)
          ((fderivWithin ℝ (fun t => (a j (t, 0)).2) (Icc 0 1) t).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
        (((ha2 j).differentiableOn (by simp) t ht).hasFDerivWithinAt.comp
          (g := fun t => (a j (t, 0)).2) (t, 0) hasFDerivWithinAt_fst hT).add
          (hasFDerivWithinAt_snd.const_mul (1 : ℝ))
      have hd := hasMFDerivWithinAt_curve_height (I := I) (p := (t, 0)) hT
        ((ha1 j).mdifferentiableOn (by simp) t ht).hasMFDerivWithinAt hζ
      have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ univ : Set (ℝ × ℝ)) :=
        ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).uniqueMDiffOn
      have e := hd.mfderivWithin (hu (t, 0) ⟨ht, mem_univ _⟩)
      change Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun q : ℝ × ℝ => ((a j (q.1, 0)).1, (a j (q.1, 0)).2 + 1 * q.2)) _ _)
      rw [e]
      exact injective_prod_comp_fst _ _ (ha j t ht) (by simp)
    · rw [hcore, hcore] at e
      obtain ⟨rfl, e1⟩ := h.1.2.2.2.1 j j' _ (hm t ht) _ (hm t' ht') e
      exact ⟨rfl, congrArg Prod.fst e1⟩
    · rw [hcore, hcore] at e
      exact disjoint_left.1 h.1.2.2.2.2.2 ⟨i, s, 0, h0, e⟩ (mem_iUnion.2 ⟨j, _, hm t ht, rfl⟩)
    · rw [← h.1.2.2.2.2.1 j _ (hm t ht), TangleStack.mem_boundary_prod_real_iff,
        TangleStack.mem_boundary_prod_real_iff]
      rfl
    · exact (h.2.1 j t ht 0 (by simp)).1
    · change 0 < deriv (fun s => (a j (t, 0)).2 + 1 * s) 0
      simp
    · have hb : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
          a j (t, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun j t ht =>
        (h.1.2.2.2.2.1 j _ (hm t (hm01 t ht))).2 ht
      rw [hcore, hcore] at e e'
      have e1 := h.2.2.2 _ (Or.inr (mem_iUnion.2 ⟨j, _, hm t (hm01 t ht), rfl⟩)) _
        (Or.inr (mem_iUnion.2 ⟨j', _, hm t' (hm01 t' ht'), rfl⟩)) (hb j t ht) (hb j' t' ht') e e'
      obtain ⟨rfl, e2⟩ := h.1.2.2.2.1 j j' _ (hm t (hm01 t ht)) _ (hm t' (hm01 t' ht')) e1
      exact ⟨rfl, congrArg Prod.fst e2⟩
  obtain ⟨ε, hε, hT⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have h1 := hT 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl
  rw [thinBand_verticalFraming, thinBand_verticalFraming, mul_one] at h1
  exact ⟨ε, hε, h1⟩

/-- The tangles formed by the same curves with vertical bands of two half-widths are isotopic. -/
theorem isotopyStep_ofCurves {k : Fin n → ℝ → S × ℝ} {l : Fin m → ℝ → S × ℝ} {r r' : ℝ}
    (h : IsPresentation I (verticalFraming k r) (verticalFraming l r))
    (h' : IsPresentation I (verticalFraming k r') (verticalFraming l r')) (hr' : 0 < r')
    (hrr' : r' ≤ r) (σ : Fin m → Bool → L) : IsotopyStep (ofCurves h σ) (ofCurves h' σ) := by
  have hr : 0 < r := hr'.trans_le hrr'
  refine h.isotopicB_thinBand σ (div_pos hr' hr) ((div_le_one hr).2 hrr') rfl ?_
  rw [thinBand_verticalFraming, thinBand_verticalFraming, div_mul_cancel₀ _ hr.ne']
  rfl

end Published2.SurfaceTangle
