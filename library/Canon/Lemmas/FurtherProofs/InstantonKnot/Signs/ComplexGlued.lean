/-
Complex signs of glued operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Complex signs of glued operators

Let a manifold be cut into two pieces, and let cutting and glueing be complex linear.  As the places
of the cuts move away, an operator which is complex linear up to limits of operators of finite rank
has the complex sign of the operators on the pieces.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.IsComplex`: cutting and glueing are complex linear.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.exists_complexSign_eq`: the complex sign.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {K : E' →L[ℝ] E'} {K' : F' →L[ℝ] F'}

section Split

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

namespace Pieces

variable {P : Pieces E F E' F'} {T : E →L[ℝ] F} {S Q C : E' →L[ℝ] F'} {c ε δ : ℝ}

/-- Cutting and glueing are complex linear. -/
structure IsComplex (P : Pieces E F E' F') (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (K : E' →L[ℝ] E')
    (K' : F' →L[ℝ] F') : Prop where
  cut_comm (u : E) : P.cut (J u) = K (P.cut u)
  cutF_comm (w : F) : P.cutF (J' w) = K' (P.cutF w)
  glue_comm (v : E') : P.glue (K v) = J (P.glue v)
  glueF_comm (w : F') : P.glueF (K' w) = J' (P.glueF w)

private theorem norm_half_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : X) :
    ‖(2⁻¹ : ℝ) • (x - y)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_sub_le x y, norm_nonneg (x - y)]

/-- The complex linear parts almost split. -/
private theorem IsSplit.complexPart (h : P.IsSplit T S ε) (hP : P.IsComplex J J' K K')
    (hb : P.IsBoundedBy c) (hc : 0 ≤ c) (hε : 0 ≤ ε) (hK : ‖K‖ ≤ c) (hK' : ‖K'‖ ≤ c)
    (hC₁ : ∀ v, ‖P.cutF (P.glueF (C v)) - C v‖ ≤ δ * ‖v‖)
    (hC₂ : ∀ v, ‖C (P.cut (P.glue v)) - C v‖ ≤ δ * ‖v‖) (hδ : 0 ≤ δ) :
    P.IsSplit (PropertyP.complexPart J J' T + P.glueF ∘L C ∘L P.cut)
      (PropertyP.complexPart K K' S + C) ((1 + c ^ 4) * ε + c * δ) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have h1 : (PropertyP.complexPart K K' S + C) (P.cut u) -
        P.cutF ((PropertyP.complexPart J J' T + P.glueF ∘L C ∘L P.cut) u) =
          (2⁻¹ : ℝ) • ((S (P.cut u) - P.cutF (T u)) - K' (S (P.cut (J u)) - P.cutF (T (J u)))) -
            (P.cutF (P.glueF (C (P.cut u))) - C (P.cut u)) := by
      simp only [PropertyP.complexPart, add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, map_add, map_smul, map_sub, hP.cut_comm, hP.cutF_comm]
      module
    have h2 : ‖J u‖ ≤ c * (c * (c * ‖u‖)) := by
      rw [← P.glue_cut (J u), hP.cut_comm]
      exact (hb.norm_glue _).trans (mul_le_mul_of_nonneg_left ((K.le_of_opNorm_le hK _).trans
        (mul_le_mul_of_nonneg_left (hb.norm_cut u) hc)) hc)
    rw [h1]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_half_sub_le _ _).trans (add_le_add
      (h.comm_cut u) ((K'.le_of_opNorm_le hK' _).trans (mul_le_mul_of_nonneg_left ((h.comm_cut
        (J u)).trans (mul_le_mul_of_nonneg_left h2 hε)) hc)))) ((hC₁ (P.cut u)).trans
          (mul_le_mul_of_nonneg_left (hb.norm_cut u) hδ))).trans_eq ?_)
    ring
  · have h1 : (PropertyP.complexPart J J' T + P.glueF ∘L C ∘L P.cut) (P.glue v) -
        P.glueF ((PropertyP.complexPart K K' S + C) v) =
          (2⁻¹ : ℝ) • ((T (P.glue v) - P.glueF (S v)) - J' (T (P.glue (K v)) - P.glueF (S (K v)))) +
            P.glueF (C (P.cut (P.glue v)) - C v) := by
      simp only [PropertyP.complexPart, add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, map_add, map_smul, map_sub, hP.glue_comm, hP.glueF_comm]
      module
    have h2 (w : F) : ‖J' w‖ ≤ c * (c * (c * ‖w‖)) := by
      rw [← P.glueF_cutF (J' w), hP.cutF_comm]
      exact (hb.norm_glueF _).trans (mul_le_mul_of_nonneg_left ((K'.le_of_opNorm_le hK' _).trans
        (mul_le_mul_of_nonneg_left (hb.norm_cutF w) hc)) hc)
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_half_sub_le _ _).trans (add_le_add
      (h.comm_glue v) ((h2 _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((h.comm_glue (K v)).trans (mul_le_mul_of_nonneg_left
          (K.le_of_opNorm_le hK v) hε)) hc) hc) hc)))) ((hb.norm_glueF _).trans
            (mul_le_mul_of_nonneg_left (hC₂ v) hc))).trans_eq ?_)
    ring

end Pieces

variable {P : Pieces E F E' F'} {p q : ℕ} {R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
  {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} {ε : ℝ}

omit [NormedSpace ℝ E] in
private theorem norm_le_norm_cons (u : E) (a : Fin p → ℝ) (y : Tail) :
    ‖(u, a)‖ ≤ ‖(u, Tail.cons p (a, y))‖ := by
  refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  have h := (Tail.cons p (a, y)).norm_coe_le_norm i
  rwa [Tail.cons_apply, dif_pos i.2] at h

omit [NormedSpace ℝ F] in
private theorem norm_cons_sub_cons_le (z w : F × (Fin q → ℝ)) (y : Tail) :
    ‖(z.1, Tail.cons q (z.2, y)) - (w.1, Tail.cons q (w.2, y))‖ ≤ ‖z - w‖ := by
  refine max_le_max le_rfl ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_)
  change ‖Tail.cons q (z.2, y) k - Tail.cons q (w.2, y) k‖ ≤ ‖z.2 - w.2‖
  rw [Tail.cons_apply, Tail.cons_apply]
  split_ifs
  · exact norm_le_pi_norm (z.2 - w.2) _
  · simp

/-- The padded operators almost split. -/
theorem Pieces.IsSplit.padded (h : (P.extend (Fin p → ℝ) (Fin q → ℝ)).IsSplit R S ε) (hε : 0 ≤ ε) :
    (P.extend Tail Tail).IsSplit (padded R) (padded S) ε := by
  refine ⟨fun ⟨u, z⟩ => ?_, fun ⟨v, z⟩ => ?_⟩
  · obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p).surjective z
    refine le_trans ?_ ((h.comm_cut (u, a)).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_cons u a y) hε))
    change ‖InstantonKnot.padded S (P.cut u, Tail.cons p (a, y)) -
      (P.cutF (InstantonKnot.padded R (u, Tail.cons p (a, y))).1,
        (InstantonKnot.padded R (u, Tail.cons p (a, y))).2)‖ ≤ _
    rw [padded_cons, padded_cons]
    exact norm_cons_sub_cons_le (S (P.cut u, a)) (P.cutF (R (u, a)).1, (R (u, a)).2) y
  · obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p).surjective z
    refine le_trans ?_ ((h.comm_glue (v, a)).trans
      (mul_le_mul_of_nonneg_left (norm_le_norm_cons v a y) hε))
    change ‖InstantonKnot.padded R (P.glue v, Tail.cons p (a, y)) -
      (P.glueF (InstantonKnot.padded S (v, Tail.cons p (a, y))).1,
        (InstantonKnot.padded S (v, Tail.cons p (a, y))).2)‖ ≤ _
    rw [padded_cons, padded_cons]
    exact norm_cons_sub_cons_le (R (P.glue v, a)) (P.glueF (S (v, a)).1, (S (v, a)).2) y

end Split

variable [CompleteSpace E'] {ι : Type*} {l : Filter ι} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {J : ∀ i, E i →L[ℝ] E i} {J' : ∀ i, F i →L[ℝ] F i} {P : ∀ i, Pieces (E i) (F i) E' F'}
  {S : E' →L[ℝ] F'}

/-- **The complex sign of operators that split in the limit** is that of the operators on the
pieces. -/
theorem IsExhausting.exists_complexSign_eq (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, (P i).IsComplex (J i) (J' i) K K') (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i))
    (hJ' : ∀ i, J' i ∘L J' i = -.id ℝ (F i)) (hK : K ∘L K = -.id ℝ E') (hK' : K' ∘L K' = -.id ℝ F')
    (hS : S.IsInvertible) (h : IsAlmostComplex K K' S) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ T : E i →L[ℝ] F i, (P i).IsSplit T S ε →
      IsAlmostComplex (J i) (J' i) T → complexSign (J i) (J' i) T = complexSign K K' S := by
  obtain ⟨Q, hQ, hSQ⟩ := h.exists_isComplexIso hK hK' hS
  set C : E' →L[ℝ] F' := Q - complexPart K K' S with hCdef
  have hC : C ∈ approximable E' F' := by
    have h1 := sub_mem (sub_complexPart_mem hK' h) hSQ
    rwa [sub_sub_sub_cancel_left] at h1
  obtain ⟨c, hc1, ha, hc⟩ := hP.exists_one_le (max (max ‖S.inverse‖ ‖Q.inverse‖)
    (max ‖S - Q‖ (max ‖K‖ ‖K'‖)))
  simp only [max_le_iff] at ha
  obtain ⟨⟨hSc, hQc⟩, hSQc, hKc, hKc'⟩ := ha
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  set η : ℝ := 1 / (100 * c ^ 12) with hη
  have hη0 : 0 < η := by positivity
  have e1 : (1 + c ^ 4) * (η / (4 * c ^ 4)) + c * (η / (4 * c ^ 4)) ≤ η := by
    have h1 : (1 + c ^ 4) * (η / (4 * c ^ 4)) + c * (η / (4 * c ^ 4)) =
        η * ((1 + c + c ^ 4) / (4 * c ^ 4)) := by
      field_simp
      ring
    rw [h1]
    refine mul_le_of_le_one_right hη0.le ((div_le_one (by positivity)).2 ?_)
    linarith [one_le_pow₀ hc1 (n := 4), le_self_pow₀ hc1 (show 4 ≠ 0 by norm_num)]
  have e2 : η / (4 * c ^ 4) ≤ η := div_le_self hη0.le (by linarith [one_le_pow₀ hc1 (n := 4)])
  refine ⟨η / (4 * c ^ 4), by positivity, ?_⟩
  filter_upwards [hc, hPJ, hP.eventually_norm_cutF_le hC (show 0 < η / (4 * c ^ 4) by positivity),
    hP.eventually_norm_cut_le hC (show 0 < η / (4 * c ^ 4) by positivity),
    hP.eventually_norm_cut_le hSQ hη0] with i hi hiJ h1 h2 h3 T hT hTJ
  have h4 := hT.complexPart hiJ hi hc0 (by positivity) hKc hKc' h1 h2 (by positivity)
  rw [hCdef, add_sub_cancel] at h4
  set T₀ := complexPart (J i) (J' i) T + (P i).glueF ∘L C ∘L (P i).cut with hT₀
  have h5 : (P i).IsSplit T₀ Q η := h4.mono e1
  have h6 : (P i).IsSplit T S η := hT.mono e2
  have hs : 2 * c ^ 2 * η ≤ 1 := by
    rw [hη, mul_one_div, div_le_one (by positivity)]
    have := pow_le_pow_right₀ hc1 (show 2 ≤ 12 by norm_num)
    have := one_le_pow₀ hc1 (n := 12)
    linarith
  have hSc := S.inverse.le_of_opNorm_le hSc
  have hQc := Q.inverse.le_of_opNorm_le hQc
  obtain ⟨D₀, hD₀, -⟩ := h5.exists_equiv hi hQ.isInvertible hc1 hQc hη0.le hs
  obtain ⟨D, hD, -⟩ := h6.exists_equiv hi hS hc1 hSc hη0.le hs
  have h7 : T - T₀ ∈ approximable (E i) (F i) := by
    have h8 := sub_mem (sub_complexPart_mem (hJ' i) hTJ) (comp_mem_approximable (P i).glueF
      (mem_approximable_comp hC (P i).cut))
    rwa [sub_sub] at h8
  have h8 : IsComplexIso (J i) (J' i) T₀ := by
    refine ⟨⟨D₀, hD₀⟩, ContinuousLinearMap.ext fun u => ?_⟩
    have h9 : complexPart (J i) (J' i) T (J i u) = J' i (complexPart (J i) (J' i) T u) :=
      DFunLike.congr_fun (complexPart_comp (hJ i) (hJ' i) T) u
    have h10 (v : E') : C (K v) = K' (C v) := by
      have h11 : Q (K v) = K' (Q v) := DFunLike.congr_fun hQ.comm v
      have h12 : complexPart K K' S (K v) = K' (complexPart K K' S v) :=
        DFunLike.congr_fun (complexPart_comp hK hK' S) v
      rw [hCdef, sub_apply, sub_apply, h11, h12, map_sub]
    show complexPart (J i) (J' i) T (J i u) + (P i).glueF (C ((P i).cut (J i u))) =
      J' i (complexPart (J i) (J' i) T u + (P i).glueF (C ((P i).cut u)))
    rw [h9, hiJ.cut_comm, h10, hiJ.glueF_comm, map_add]
  rw [complexSign_eq_relSign (hJ i) h8 ⟨D, hD⟩ h7, complexSign_eq_relSign hK hQ hS hSQ]
  exact Pieces.relSign_eq h5 h6 hi hQ.isInvertible hS hc1 hQc hSc h7 hSQ
    (ContinuousLinearMap.le_of_opNorm_le _ hSQc) h3 hη0.le (mul_one_div_cancel (by positivity)).le

/-- The same with further unknowns and equations. -/
theorem IsExhausting.exists_complexSign_padded_eq [CompleteSpace F'] (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, (P i).IsComplex (J i) (J' i) K K') (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i))
    (hJ' : ∀ i, J' i ∘L J' i = -.id ℝ (F i)) (hK : K ∘L K = -.id ℝ E') (hK' : K' ∘L K' = -.id ℝ F')
    {p q : ℕ} {S : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)} (hS : S.IsInvertible)
    (h : IsAlmostComplex K K' (corner S)) : ∃ ε > 0, ∀ᶠ i in l, ∀ T : E i →L[ℝ] F i,
      (P i).IsSplit T (corner S) ε → IsAlmostComplex (J i) (J' i) T →
        complexSign ((J i).prodMap Tail.I) ((J' i).prodMap Tail.I) (padded ((P i).glued T S)) =
          complexSign (K.prodMap Tail.I) (K'.prodMap Tail.I) (padded S) := by
  obtain ⟨ε, hε, h1⟩ := (hP.extend (U := Tail) (W := Tail)).exists_complexSign_eq
    (J := fun i => (J i).prodMap Tail.I) (J' := fun i => (J' i).prodMap Tail.I)
    (K := K.prodMap Tail.I) (K' := K'.prodMap Tail.I)
    (hPJ.mono fun i hi => ⟨fun u => Prod.ext (hi.cut_comm u.1) rfl,
      fun w => Prod.ext (hi.cutF_comm w.1) rfl, fun v => Prod.ext (hi.glue_comm v.1) rfl,
        fun w => Prod.ext (hi.glueF_comm w.1) rfl⟩)
    (fun i => prodMap_comp_self (hJ i) Tail.I_comp_I)
    (fun i => prodMap_comp_self (hJ' i) Tail.I_comp_I) (prodMap_comp_self hK Tail.I_comp_I)
    (prodMap_comp_self hK' Tail.I_comp_I) (isInvertible_padded hS)
    (isAlmostComplex_padded hK hK' hS h)
  have hpq := even_add_of_isAlmostComplex hK hK' hS h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [h1, hP.eventually_norm_cutF_le (mem_approximable_of_finiteDimensional
    (.fst ℝ F' (Fin q → ℝ) ∘L S ∘L .inr ℝ E' (Fin p → ℝ)) (.inl inferInstance)) (half_pos hε),
    hP.eventually_norm_cut_le (mem_approximable_of_finiteDimensional
      (.snd ℝ F' (Fin q → ℝ) ∘L S ∘L .inl ℝ E' (Fin p → ℝ)) (.inr inferInstance)) (half_pos hε)]
    with i h2 h3 h4 T hT hTJ
  have h5 := hT.glued h3 h4 (half_pos hε).le (half_pos hε).le
  rw [add_halves] at h5
  refine h2 _ (h5.padded hε.le) ((hTJ.prodMap (Tail.isAlmostComplex_shift hpq)).of_sub_mem ?_)
  have h6 : corner ((P i).glued T S) = T := ContinuousLinearMap.ext fun x => by
    rw [corner_apply, Pieces.glued_apply]
    simp [show S (0, 0) = 0 from map_zero S]
  have h7 := padded_sub_prodMap_mem ((P i).glued T S)
  rwa [h6] at h7

end FurtherProofs.InstantonKnot
