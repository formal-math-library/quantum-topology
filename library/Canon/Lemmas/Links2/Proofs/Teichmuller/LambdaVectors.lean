import Canon.Lemmas.Links2.Penner.PlaneVectors
import Canon.Lemmas.Teichmuller.Penner.LambdaVectors
import Canon.Published2.Penner.LambdaVectors

/-!
# Vectors with prescribed lambda lengths

The proofs reconstruct a decorated hyperbolic surface from its lambda lengths by attaching a vector
of the plane to every cusp of the universal cover.

## Main statements

* `Published2.Links.Teichmuller.isLambdaVectors_iff`: up to signs and an isometry of the hyperbolic
  plane these are the only vectors that realise the lambda lengths in the official sense.
-/

open FareySet FareySet.IdealTriangulation FareySet.Developing Matrix Teichmuller
open scoped MatrixGroups

namespace Published2.Links.Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι} {lam : ι → ℝ}
  {v w : C → Fin 2 → ℝ}

/-- The determinant of two vectors of the plane. -/
theorem det_eq_hdet (u v : Fin 2 → ℝ) : det (of ![u, v]) = hdet (u 0, u 1) (v 0, v 1) := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, hdet]

/-- The vectors of the proofs realise the lambda lengths. -/
theorem isLambdaVectors_pennerVec (hlam : ∀ i, 0 < lam i) (B : BaseFace T)
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) :
    Penner.IsLambdaVectors T lam fun c => ![(pennerVec T lam B c).1, (pennerVec T lam B c).2] := by
  refine ⟨fun a b i h => ?_, fun a b c h hab hbc hca => ?_⟩
  · rw [det_eq_hdet, ← abs_vecDet_pennerVec T hlam B hin h]
    rfl
  · simp only [det_eq_hdet]
    exact vecDet3_pennerVec_pos T hlam B (T.isEdge_comm.1 hca) h

/-- Signs and isometries do not change the lambda lengths. -/
theorem isLambdaVectors_of_mulVec (h : Penner.IsLambdaVectors T lam w) (g : SL(2, ℝ))
    (hv : ∀ c, v c = (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w c ∨
      v c = -((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w c)) : Penner.IsLambdaVectors T lam v := by
  have hs (c : C) : ∃ s : ℝ, |s| = 1 ∧ v c = s • ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w c) := by
    obtain h | h := hv c
    · exact ⟨1, abs_one, by rw [h, one_smul]⟩
    · exact ⟨-1, by simp, by rw [h, neg_smul, one_smul]⟩
  choose s hs hv using hs
  have hs2 (c : C) : s c * s c = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have hdet (a b : C) : det (of ![v a, v b]) = s a * s b * det (of ![w a, w b]) := by
    rw [← Penner.det_mulVec_mulVec g (w a) (w b), hv, hv]
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun a b i hi => ?_, fun a b c h1 h2 h3 h4 => ?_⟩
  · rw [hdet, abs_mul, abs_mul, hs, hs, one_mul, one_mul, h.1 a b i hi]
  · rw [hdet, hdet, hdet]
    refine (h.2 a b c h1 h2 h3 h4).trans_eq ?_
    linear_combination (-(det (of ![w a, w b]) * det (of ![w b, w c]) * det (of ![w c, w a]))) *
      (s b * s b * (s c * s c) * hs2 a + s c * s c * hs2 b + hs2 c)

/-- Vectors that realise positive lambda lengths develop the triangulation. -/
theorem isDeveloping_of_isLambdaVectors (hlam : ∀ i, 0 < lam i)
    (h : Penner.IsLambdaVectors T lam v) :
    IsDeveloping T (pennerShear T lam) fun c => (v c 0, v c 1) := by
  simp only [Penner.IsLambdaVectors, det_eq_hdet] at h
  obtain ⟨h1, h2⟩ := h
  have hlen {a b : C} (hab : T.IsEdge s(a, b)) :
      edgeLength T lam a b = |hdet (v a 0, v a 1) (v b 0, v b 1)| := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
    rw [edgeLength_of_label T lam hi, h1 a b i hi]
  have hne {a b : C} (hab : T.IsEdge s(a, b)) : hdet (v a 0, v a 1) (v b 0, v b 1) ≠ 0 := by
    intro h0
    have := edgeLength_pos T hlam a b
    rw [hlen hab, h0, abs_zero] at this
    exact this.false
  refine ⟨fun a b hab => hne hab, fun v₁ v₂ v₃ v₄ i hsq hi => ?_⟩
  rw [pennerShear_eq T hsq hi]
  obtain ⟨s1, s2, e12, e23, e34, e41, e24⟩ := hsq
  have k1 := h2 v₂ v₃ v₄ (sbtw_trans_right s2 s1.cyclic_right).cyclic_right e23 e34
    (T.isEdge_comm.1 e24)
  have k2 := h2 v₄ v₁ v₂ (sbtw_trans_right s1 s2.cyclic_right).cyclic_right e41 e12 e24
  rw [hlen (T.isEdge_comm.1 e41), hlen e12, hlen e23, hlen e34]
  have n12 := hne e12
  have n34 := hne e34
  have n24 := hne e24
  have k := mul_pos k1 k2
  rw [hdet_swap (v v₂ 0, v v₂ 1) (v v₄ 0, v v₄ 1), hdet_swap (v v₁ 0, v v₁ 1) (v v₄ 0, v v₄ 1)] at k
  rw [hdet_swap (v v₂ 0, v v₂ 1) (v v₃ 0, v v₃ 1)]
  generalize hdet (v v₁ 0, v v₁ 1) (v v₂ 0, v v₂ 1) = d12 at *
  generalize hdet (v v₃ 0, v v₃ 1) (v v₄ 0, v v₄ 1) = d34 at *
  generalize hdet (v v₂ 0, v v₂ 1) (v v₃ 0, v v₃ 1) = d23 at *
  generalize hdet (v v₁ 0, v v₁ 1) (v v₄ 0, v v₄ 1) = d14 at *
  generalize hdet (v v₂ 0, v v₂ 1) (v v₄ 0, v v₄ 1) = d24 at *
  have h24 : 0 < d24 ^ 2 := by positivity
  have hpos : 0 < d14 * d23 * (d12 * d34) := by
    refine (mul_pos_iff_of_pos_right h24).1 (k.trans_eq ?_)
    ring
  have hquot : 0 < d14 * d23 / (d12 * d34) := by
    have : d14 * d23 / (d12 * d34) = d14 * d23 * (d12 * d34) / (d12 * d34) ^ 2 := by
      field_simp
    rw [this]
    positivity
  rw [← abs_mul, ← abs_mul, ← abs_div, abs_of_pos hquot]
  field_simp
  ring

/-- Two families of vectors with the same lambda lengths that are related by a linear map up to
scalars are related by an isometry up to signs. -/
theorem exists_mulVec_eq (hlam : ∀ i, 0 < lam i) (hv : Penner.IsLambdaVectors T lam v)
    (hw : Penner.IsLambdaVectors T lam w) (B : BaseFace T) {m₁ m₂ : ℝ × ℝ}
    (hm : hdet m₁ m₂ ≠ 0) {k : C → ℝ}
    (h0 : ∀ c, w c 0 * m₁.1 + w c 1 * m₂.1 = k c * v c 0)
    (h1 : ∀ c, w c 0 * m₁.2 + w c 1 * m₂.2 = k c * v c 1) : ∃ g : SL(2, ℝ), ∀ c,
      v c = (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w c ∨
      v c = -((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w c) := by
  simp only [Penner.IsLambdaVectors, det_eq_hdet] at hv hw
  have hk (a b : C) : k a * k b * hdet (v a 0, v a 1) (v b 0, v b 1) =
      hdet m₁ m₂ * hdet (w a 0, w a 1) (w b 0, w b 1) := by
    simp only [hdet]
    linear_combination (-(k b * v b 1)) * h0 a - (w a 0 * m₁.1 + w a 1 * m₂.1) * h1 b +
      k b * v b 0 * h1 a + (w a 0 * m₁.2 + w a 1 * m₂.2) * h0 b
  have hedge {a b : C} (hab : T.IsEdge s(a, b)) : |k a| * |k b| = |hdet m₁ m₂| := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hab
    have := congrArg abs (hk a b)
    rw [abs_mul, abs_mul, abs_mul, hv.1 a b i hi, hw.1 a b i hi] at this
    exact mul_right_cancel₀ (hlam i).ne' this
  have hD : 0 < hdet m₁ m₂ := by
    obtain ⟨hb, e1, e2, e3⟩ := B.2
    have k1 := hv.2 _ _ _ hb e1 e2 e3
    have k2 := hw.2 _ _ _ hb e1 e2 e3
    have k3 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hk B.1.1 B.1.2.1) (hk B.1.2.1 B.1.2.2))
      (hk B.1.2.2 B.1.1)
    by_contra hneg
    have k4 : hdet m₁ m₂ ^ 3 < 0 := Odd.pow_neg (by decide) (lt_of_le_of_ne (not_lt.1 hneg) hm)
    have k5 := mul_neg_of_neg_of_pos k4 k2
    have k6 := mul_nonneg (sq_nonneg (k B.1.1 * k B.1.2.1 * k B.1.2.2)) k1.le
    linarith
  have hsq (c : C) : k c ^ 2 = hdet m₁ m₂ := by
    obtain ⟨x, y, -, e1, e2, e3⟩ := exists_isCorner T B c
    have k1 := hedge e1
    have k2 := hedge e2
    have k3 := hedge e3
    rw [abs_of_pos hD] at k1 k2 k3
    rw [← sq_abs]
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination (-|k c| ^ 2) * k2 + |k c| * |k y| * k1 + hdet m₁ m₂ * k3
  have hs : √(hdet m₁ m₂) ^ 2 = hdet m₁ m₂ := Real.sq_sqrt hD.le
  have hs0 : √(hdet m₁ m₂) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  refine ⟨⟨of ![![m₁.1 / √(hdet m₁ m₂), m₂.1 / √(hdet m₁ m₂)],
    ![m₁.2 / √(hdet m₁ m₂), m₂.2 / √(hdet m₁ m₂)]], ?_⟩, fun c => ?_⟩
  · rw [det_fin_two]
    simp only [of_apply, cons_val_zero, cons_val_one]
    field_simp
    rw [hs, hdet]
    ring
  · have e : of ![![m₁.1 / √(hdet m₁ m₂), m₂.1 / √(hdet m₁ m₂)],
        ![m₁.2 / √(hdet m₁ m₂), m₂.2 / √(hdet m₁ m₂)]] *ᵥ w c = (k c / √(hdet m₁ m₂)) • v c := by
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
          cons_val_one, Pi.smul_apply, smul_eq_mul]
        linear_combination h0 c / √(hdet m₁ m₂)
      · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
          cons_val_one, Pi.smul_apply, smul_eq_mul]
        linear_combination h1 c / √(hdet m₁ m₂)
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq c).trans hs.symm)).imp (fun h => ?_) fun h => ?_
    · exact (e.trans (by rw [h, div_self hs0, one_smul])).symm
    · refine (neg_eq_iff_eq_neg.2 (e.trans ?_)).symm
      rw [h, neg_div, div_self hs0, neg_smul, one_smul]

/-- **Vectors with prescribed lambda lengths.** Let the surface have no boundary, so that there are
cusps on both sides of every edge. The vectors of the plane that realise the positive lambda lengths
`lam` in the official sense are exactly the images of the vectors `pennerVec` of the proofs under
the matrices of determinant one, with an arbitrary sign at every cusp. -/
theorem isLambdaVectors_iff (hlam : ∀ i, 0 < lam i) (B : BaseFace T)
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) :
    Penner.IsLambdaVectors T lam v ↔ ∃ g : SL(2, ℝ), ∀ c,
      v c = (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![(pennerVec T lam B c).1, (pennerVec T lam B c).2] ∨
      v c = -((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ![(pennerVec T lam B c).1, (pennerVec T lam B c).2]) := by
  have hP := isLambdaVectors_pennerVec hlam B hin
  refine ⟨fun h => ?_, fun ⟨g, hv⟩ => isLambdaVectors_of_mulVec hP g hv⟩
  obtain ⟨m₁, m₂, hm, H⟩ := exists_linear_eq (B := B) (fun i => (pennerShear_pos T hlam i).ne')
    (isDeveloping_of_isLambdaVectors hlam h)
  choose l _ H using H
  refine exists_mulVec_eq hlam h hP B hm
    (k := fun c => pennerScale T lam B c * l c) (fun c => ?_) fun c => ?_
  · have := congrArg Prod.fst (H c)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
    simp only [pennerVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cons_val_zero, cons_val_one]
    linear_combination pennerScale T lam B c * this
  · have := congrArg Prod.snd (H c)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
    simp only [pennerVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cons_val_zero, cons_val_one]
    linear_combination pennerScale T lam B c * this

end Published2.Links.Teichmuller
