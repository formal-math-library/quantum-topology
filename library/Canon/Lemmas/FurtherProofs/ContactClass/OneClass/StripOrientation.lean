/-
The orientation of the strips of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.StripDirection

/-!
# Strips are positive

The strips of an open book run with the binding at their ends `1`, so the two directions of a strip
and a vector that turns the pages forward form a positive triple.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.isPositiveTriple`: the orientation of the strips.

Route: a strip turned with the pages is a local diffeomorphism, so its sign is that at the end.
-/

open Set Function Filter Topology Module FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Strips are positive.**  In an open book with strips that are straight in positive tubes, the
two directions of a strip and a vector that turns the pages forward form a positive triple. -/
theorem IsStripBook.isPositiveTriple {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} (h : IsStripBook o T ρ δ F) (i : Fin d) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) {v : TangentSpace (𝓡 3) (F i p)}
    (hv : 0 < (conj (ρ (F i p)) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (F i p) v)).im) :
    IsPositiveTriple o (F i p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p ((0 : ℝ), (1 : ℝ))) v := by
  have hsm := h.isOpenBook.1
  obtain ⟨H, hHs, -, hH, htube⟩ := exists_pageTurn hsm h.apply_tube
  set O : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hS := h.isStripSystem
  have hπF : ∀ q ∈ O, ρ (F i q) = -1 ∧ F i q ∉ ⋃ j, range (L j) := fun q hq =>
    hS.mem_page i q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
  have hbij : ∀ q ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H (F i))
      (q.2, (q.1 : ℂ))) := fun q hq =>
    bijective_mfderiv_turnedStrip hHs hH hO (hS.contMDiffOn i) hsm (hS.mfderiv_injective i) hπF hq
  let g : ℝ × ℝ → ℝ × ℂ := fun p => (p.2, (p.1 : ℂ))
  -- the turned strip reverses orientation
  have hnot : ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (turnedStrip H (F i)) (g p) := by
    intro hp'
    obtain ⟨j, t, c, k, hc, hk, hk1, h₁⟩ := hS.exists_end_one i
    have hδ := hS.pos
    have hδ' := hS.le_quarter
    set s₁ := 1 - δ / 2 with hs₁
    have hs₁O : ((s₁, 0) : ℝ × ℝ) ∈ O := ⟨⟨by linarith, by linarith⟩, by norm_num⟩
    have hend := turnedStrip_eventuallyEq_end htube hδ hk (by nlinarith) fun s hs u hu =>
      h₁ s (Ioo_subset_Icc_self hs) u (Ioo_subset_Icc_self hu)
    have hneg : c * (k * (-k + k * s₁)) < 0 := by
      rw [hs₁]
      nlinarith [mul_pos hk hδ, mul_pos hc (mul_pos hk (mul_pos hk hδ))]
    have h2 := (preservesAt_iff_of_turnedEnd h.preservesOrientation hend hneg.ne).1
      (Manifold.Orientation.PreservesAt.of_isPreconnected
        (((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (-1 : ℝ) 1)).isPreconnected.image g
          (by fun_prop))
        (by
          rintro _ ⟨q, hq, rfl⟩
          exact (contMDiffAt_turnedStrip hHs hO (hS.contMDiffOn i) (p := g q) hq).of_le (by simp))
        (by
          rintro _ ⟨q, hq, rfl⟩
          exact hbij q hq)
        (mem_image_of_mem g hp) hp' (mem_image_of_mem g hs₁O))
    exact h2.not_gt hneg
  let D : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofBijective
    (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (turnedStrip H (F i)) (g p)).toLinearMap (hbij p hp)
  have hx : turnedStrip H (F i) (g p) = F i p := by
    show H ((p.1 : ℂ)).im (F i (((p.1 : ℂ)).re, p.2)) = F i p
    rw [Complex.ofReal_im, Complex.ofReal_re]
    exact hH.2.1 _
  have hDF : ∀ w : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p w = D (w.2, (w.1 : ℂ)) := fun w =>
    (mfderiv_turnedStrip_ofReal hHs hH hO (hS.contMDiffOn i) hp w).symm
  rw [hDF, hDF]
  obtain ⟨V, rfl⟩ : ∃ V, D V = v := D.surjective v
  have hV : 0 < V.2.im := by
    have h1 := mfderiv_angle_turnedStrip hHs hH hO (hS.contMDiffOn i) hsm hπF hp V
    rw [(hπF p hp).1] at hv
    have h2 : 0 < (conj (-1 : ℂ) * -(Complex.I * (V.2.im : ℂ))).im := lt_of_lt_of_eq hv
      (congrArg (fun w : ℂ => (conj (-1 : ℂ) * w).im) h1)
    simpa using h2
  -- the frame of the turned strip
  have hframe : IsPositiveTriple o (F i p) (D (0, 1)) (D (1, 0)) (D (0, Complex.I)) := by
    obtain ⟨b, hb⟩ := exists_positiveBasis o (F i p)
    let e := Manifold3.realComplexBasis
    have hsw : ![D (0, 1), D (1, 0), D (0, Complex.I)] = (fun k => D (e k)) ∘ Equiv.swap 0 1 := by
      funext k
      fin_cases k
      exacts [congrArg D Manifold3.realComplexBasis_one.symm,
        congrArg D Manifold3.realComplexBasis_zero.symm,
        congrArg D Manifold3.realComplexBasis_two.symm]
    have hne : b.det (fun k => D (e k)) ≠ 0 := (b.isUnit_det (e.map D)).ne_zero
    refine (isPositiveTriple_iff hb).2 (lt_of_lt_of_eq ?_ ((congrArg b.det hsw).trans
      (b.det.map_swap _ (by decide))).symm)
    refine neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun hpos => hnot ⟨D, fun _ => rfl, ?_⟩) hne)
    have ho : ∀ x, x = F i p → (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o.toFun x := by
      rintro _ rfl
      exact hb
    refine (congrArg (fun s : Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ))) =>
      Orientation.reindex ℝ _ (finCongr D.finrank_eq) (Orientation.map _ D s))
      Manifold3.stdOrientationRealComplex_eq).trans ?_
    exact ((Manifold.reindex_map_orientation_eq_iff Manifold3.finrank_real_prod_complex
      finrank_euclideanSpace_fin D.finrank_eq e b D).2 hpos).trans (ho _ hx)
  obtain ⟨l, hl, hl1, hl0⟩ : ∃ l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ,
      (∀ w, IsPositiveTriple o (F i p) (D (0, 1)) (D (1, 0)) w ↔ 0 < l w) ∧ l (D (0, 1)) = 0 ∧
        l (D (1, 0)) = 0 :=
    let ⟨l, hl, h1, h0, _⟩ := exists_isPositiveTriple_iff (x := F i p) o (D (0, 1)) (D (1, 0))
    ⟨l, hl, h1, h0⟩
  have hlV : l (D V) = V.2.im * l (D (0, Complex.I)) := by
    have hV' : V = V.1 • (1, 0) + V.2.re • (0, 1) + V.2.im • (0, Complex.I) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    conv_lhs => rw [hV']
    simp only [map_add, map_smul, hl0, hl1, smul_eq_mul, mul_zero, zero_add]
  simpa using (hl (D V)).2 (hlV ▸ mul_pos hV ((hl _).1 hframe))

end FurtherProofs.ContactClass
