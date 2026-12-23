/-
The operators of framed strips over a rectangle and their continuity along scaling.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.ScaledStrip
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting

/-!
# The operators along the scaling of a framed strip

Two fields `A`, `B` give the operator `∂_s + A ∂_t + B` between the Banach spaces of the strip of a
rectangle when `A - i` and the scale times `B` are bounded.  For a framed strip the operators along
its scaling are Fredholm of the index of the ends and depend continuously on the parameter in the
operator norm.  At the parameter zero this is the operator of a rectangle potential.

## Main definitions

* `FloerTheory.RectangleSigns.rectangleFieldMap`: the operator of two fields.
* `FloerTheory.RectangleSigns.rectangleFramedMap`: the operators along the scaling.

## Main results

* `FloerTheory.RectangleSigns.isRectanglePotential_scaledTerm`: the potential at the parameter zero.
* `FloerTheory.RectangleSigns.isFredholm_index_rectangleFramedMap`: Fredholm, with the index.
* `FloerTheory.RectangleSigns.continuousOn_rectangleFramedMap`: continuity in the parameter.
-/

open Complex Set Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Gauge FloerAnalysis.TR
open ContinuousLinearMap (IsFredholm)
open scoped Real ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Bounds

variable {d : ℕ} {C : Finset ℝ} {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
  (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C)
include hK hC

omit hK in
/-- Each value of the family at a point of the punctured strip is one of a chart family. -/
theorem exists_chart_eq {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    (∀ σ, mainFamily C K (σ, x) = K (σ, x)) ∨
      ∃ c : C, (holoMap (cornerMap c) x).1 ∈ Icc (0 : ℝ) 1 ∧
        ∀ σ, cornerFamily c K (σ, holoMap (cornerMap c) x) = K (σ, x) := by
  by_cases hnear : ∃ c : C, cornerSize c (equivRealProdCLM.symm x) < 1 / 256
  · obtain ⟨c, hc⟩ := hnear
    obtain ⟨hy, -, -, -, hdeep⟩ := cornerMap_near hC c.2 hx
    obtain ⟨hcut, hpt⟩ := hdeep (hc.le.trans (by norm_num))
    exact Or.inr ⟨c, hy, fun σ => by rw [cornerFamily, hcut, mul_one, hpt]⟩
  · push Not at hnear
    exact Or.inl fun σ => by rw [mainFamily, mainCut_core₀ fun c hc => hnear ⟨c, hc⟩, mul_one]

/-- The family is uniformly continuous in the parameter. -/
theorem exists_close_family {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, dist τ τ' < δ →
      ∀ x ∈ puncturedStrip C, ‖K (τ, x) - K (τ', x)‖ ≤ ε := by
  obtain ⟨-, -, Jp, Jm, -, -, hlim, -⟩ := hK.mainFamily_props hC
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hlim.uniform_slices hε
  have hc : ∀ c : C, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, dist τ τ' < δ →
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖cornerFamily c K (τ, y.1, y.2) - cornerFamily c K (τ', y.1, y.2)‖ ≤ ε := fun c => by
    obtain ⟨-, -, Jl, -, hl, -⟩ := hK.cornerFamily_props hC c
    exact hl.uniform_slices hε
  choose δ hδ hδ' using hc
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, m ≤ δ₀ ∧ ∀ c : C, m ≤ δ c := by
    have hne : (insert δ₀ (Finset.univ.image δ)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨(insert δ₀ (Finset.univ.image δ)).min' hne, ?_, Finset.min'_le _ _
      (Finset.mem_insert_self _ _), fun c => Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem δ (Finset.mem_univ c)))⟩
    refine (Finset.lt_min'_iff _ hne).2 fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨c, rfl⟩
    exacts [hδ₀, hδ c]
  refine ⟨m, hm, fun τ hτ τ' hτ' hd x hx => ?_⟩
  rcases exists_chart_eq (K := K) hC hx with h | ⟨c, hy, h⟩
  · have h' := hδ₀' τ hτ τ' hτ' (hd.trans_le hm'.1) x ⟨hx.1.1, trivial⟩
    simpa only [Prod.mk.eta, h] using h'
  · have h' := hδ' c τ hτ τ' hτ' (hd.trans_le (hm'.2 c)) (holoMap (cornerMap c) x) ⟨hy, trivial⟩
    simpa only [Prod.mk.eta, h] using h'

/-- The family is bounded on the punctured strip. -/
theorem exists_bound_family :
    ∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip C, ‖K (τ, x)‖ ≤ M := by
  obtain ⟨-, -, Jp, Jm, -, -, hlim, -⟩ := hK.mainFamily_props hC
  obtain ⟨M₀, hM₀⟩ := hlim.exists_bound
  have hc : ∀ c : C, ∃ M, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖cornerFamily c K q‖ ≤ M := fun c => by
    obtain ⟨-, -, Jl, -, hl, -⟩ := hK.cornerFamily_props hC c
    exact hl.exists_bound
  choose M hM using hc
  refine ⟨|M₀| + ∑ c, |M c|, fun τ hτ x hx => ?_⟩
  rcases exists_chart_eq (K := K) hC hx with h | ⟨c, hy, h⟩
  · rw [← h τ]
    exact ((hM₀ (τ, x) ⟨hτ, hx.1.1, trivial⟩).trans (le_abs_self _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => abs_nonneg _))
  · rw [← h τ]
    exact ((hM c (τ, holoMap (cornerMap c) x) ⟨hτ, hy, trivial⟩).trans (le_abs_self _)).trans (le_add_of_nonneg_of_le
      (abs_nonneg _) (Finset.single_le_sum (f := fun c => |M c|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ c)))

/-- The term along the scaling changes, against the scale, by at most a multiple of the change of
the structure. -/
theorem exists_scaledTerm_sub_le :
    ∃ M, 0 ≤ M ∧ ∀ τ τ' : ℝ, ∀ x ∈ interior strip,
      scale C x * ‖scaledTerm C K B τ x - scaledTerm C K B τ' x‖ ≤
        M * ‖K (τ, x) - K (τ', x)‖ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose M hM using fun c : C => (hK.cornerTerm_props hC c fun _ => 0).exists_bound
  refine ⟨∑ c, |M c|, Finset.sum_nonneg fun c _ => abs_nonneg _, fun τ τ' x hx => ?_⟩
  have hxs : x ∈ puncturedStrip C := interior_strip_subset hx
  have hs0 := (scale_spec C x).1
  by_cases hnear : ∃ c : C, cornerSize c (equivRealProdCLM.symm x) < 1 / 256
  · obtain ⟨c, hc⟩ := hnear
    obtain ⟨hy, hye, -, hinv, hdeep⟩ := cornerMap_near hC c.2 hxs
    obtain ⟨hcut, -⟩ := hdeep (hc.le.trans (by norm_num))
    set y := holoMap (cornerMap c) x
    set k := cornerDeriv c (equivRealProdCLM.symm x)
    have hP : ‖(cornerFactor (K (1, x)) k⁻¹).comp (B x)‖ ≤ |M c| := by
      have h := hM c (1, y) ⟨h1, hy, trivial⟩
      have e : cornerTerm c K B (fun _ => 0) y = (cornerFactor (K (1, x)) k⁻¹).comp (B x) := by
        rw [cornerTerm, hcut, foldHeight_props.2.2 y (by rw [hye]; linarith)]
        simp only [cornerPullTerm, Prod.mk.eta, y, hinv, k]
        ext v : 1
        simp
      rw [← e]
      exact h.trans (le_abs_self _)
    have hdiff : scaledTerm C K B τ x - scaledTerm C K B τ' x =
        punctureCut core₀ c x •
          ((k.im • (K (τ', x) - K (τ, x))).comp ((cornerFactor (K (1, x)) k⁻¹).comp (B x))) := by
      rw [scaledTerm_of_near hC c.2 τ hc, scaledTerm_of_near hC c.2 τ' hc]
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [sub_apply, add_apply, smul_apply, cornerShift, ContinuousLinearMap.comp_apply,
        cornerFactor_apply, map_sub, map_smul]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    calc scale C x * (|punctureCut core₀ c x| *
          ‖(k.im • (K (τ', x) - K (τ, x))).comp ((cornerFactor (K (1, x)) k⁻¹).comp (B x))‖)
        ≤ scale C x * (1 * (‖k‖ * ‖K (τ, x) - K (τ', x)‖ * |M c|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one) hs0.le
          · rw [abs_le]
            obtain ⟨h0, h2⟩ := profile_mem_Icc (1 / 512 : ℝ) (1 / 256)
              (cornerSize c (equivRealProdCLM.symm x))
            exact ⟨le_trans (by norm_num) (show 0 ≤ punctureCut core₀ c x from h0), h2⟩
          · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul ?_ hP (norm_nonneg _) (by positivity))
            rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (abs_im_le_norm k) (norm_nonneg _)
      _ = scale C x * ‖k‖ * (|M c| * ‖K (τ, x) - K (τ', x)‖) := by ring
      _ ≤ (∑ c, |M c|) * ‖K (τ, x) - K (τ', x)‖ := by
          refine (mul_le_of_le_one_left (by positivity)
            (scale_mul_norm_cornerDeriv_le c.2 x)).trans ?_
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun c => |M c|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ c)) (norm_nonneg _)
  · push Not at hnear
    have hfar := fun σ => scaledTerm_of_far (K := K) (B := B) (τ := σ)
      fun c hc => hnear ⟨c, hc⟩
    rw [hfar, hfar, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun c _ => abs_nonneg _) (norm_nonneg _)

end Bounds

variable {d : ℕ} {h : ℝ} {φ : Fin 4 → Fin d → ℝ}
  {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {hh : 1 / 5 ≤ h}

open Classical in
/-- The operator `∂_s + A ∂_t + B` of two fields, zero unless `A - i` is bounded. -/
def rectangleFieldMap (hh : 1 / 5 ≤ h) (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    RectangleW d hh →L[ℝ] RectangleE d h :=
  if hA : IsPuncturedTerm (fun x => A x - mulI d) then
    rectangleModelMap hh B + zeroPart hA ∘L
      (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL 4
        (puncturedMeasure ({0, h} : Finset ℝ))) ∘L
      (PuncturedSections d (isSpaced_pair hh) 4).subtypeL
  else 0

/-- The values of the operator of two fields. -/
theorem coeFn_rectangleFieldMap (hA : IsPuncturedTerm fun x => A x - mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) (ξ : RectangleW d hh) :
    rectangleFieldMap hh A B ξ =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 +
        A x ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 +
        scale ({0, h} : Finset ℝ) x •
          B x ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x).1 := by
  rw [rectangleFieldMap, dif_pos hA, rectangleModelMap, dif_pos hB]
  set g := ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))
  set η := (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)))
  rw [add_apply]
  filter_upwards [Lp.coeFn_add (puncturedOperator hB (isSpaced_pair hh) ξ)
      (zeroPart hA (g.compLpL 4 _ η)), coeFn_puncturedOperator hB (isSpaced_pair hh) ξ,
    coeFn_zeroPart hA (g.compLpL 4 _ η), g.coeFn_compLpL η] with x h₁ h₂ h₃ h₄
  refine h₁.trans ?_
  rw [Pi.add_apply, h₂, h₃, h₄]
  simp only [g, η, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', sub_apply,
    mulI_apply, smul_apply]
  abel

/-- Fields that are close, the second against the scale, have close operators. -/
theorem norm_rectangleFieldMap_sub_le (hA : IsPuncturedTerm fun x => A x - mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x)
    (hB' : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B' x) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x ∈ interior strip,
      ‖A x - A' x‖ ≤ ε ∧ scale ({0, h} : Finset ℝ) x * ‖B x - B' x‖ ≤ ε) :
    ‖rectangleFieldMap hh A B - rectangleFieldMap hh A' B'‖ ≤ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (ξ :
    Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (rectangleFieldMap hh A B ξ) (rectangleFieldMap hh A' B' ξ),
    coeFn_rectangleFieldMap hA hB ξ, coeFn_rectangleFieldMap hA' hB' ξ,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_comm, add_sub_add_left_eq_sub, ← smul_sub,
    ← sub_apply, ← sub_apply]
  set j := ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x)
  obtain ⟨ha, hb⟩ := hclose x hx
  have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  refine (norm_add_le _ _).trans ((add_le_add (b := ε * ‖j‖) (d := ε * ‖j‖) ?_ ?_).trans_eq
    (by ring))
  · exact ((A x - A' x).le_opNorm _).trans (mul_le_mul ha hj₂ (norm_nonneg _) hε)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_spec _ x).1]
    refine (mul_le_mul_of_nonneg_left ((B x - B' x).le_opNorm _) (scale_spec _ x).1.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hb hj₁ (norm_nonneg _) hε

/-- The operators along the scaling of `(K, B)`. -/
def rectangleFramedMap (hh : 1 / 5 ≤ h) (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (τ : ℝ) : RectangleW d hh →L[ℝ] RectangleE d h :=
  rectangleFieldMap hh (fun x => K (τ, x)) (scaledTerm ({0, h} : Finset ℝ) K B τ)

variable (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
include hK

/-- At the parameter zero the term is a rectangle potential. -/
theorem isRectanglePotential_scaledTerm (hh : 1 / 5 ≤ h) :
    IsRectanglePotential h φ (scaledTerm ({0, h} : Finset ℝ) K B 0) := by
  have := isFramedStrip_scaled hK (isSpaced_pair hh) (τ := 0) (left_mem_Icc.2 zero_le_one)
  rwa [show scaledFamily K 0 = fun _ => mulI d from
    funext fun q => by rw [scaledFamily, zero_mul, hK.start]] at this

/-- The fields along the scaling are bounded. -/
theorem isPuncturedTerm_scaled (hh : 1 / 5 ≤ h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsPuncturedTerm (fun x => K (τ, x) - mulI d) ∧
      IsPuncturedTerm fun x =>
        scale ({0, h} : Finset ℝ) x • scaledTerm ({0, h} : Finset ℝ) K B τ x := by
  have hC := isSpaced_pair hh
  obtain ⟨M, hM⟩ := exists_bound_family hK hC
  obtain ⟨M', hM'0, hM'⟩ := exists_scaledTerm_sub_le hK hC
  obtain ⟨B₀, hB₀⟩ := ((isRectanglePotential_scaledTerm hK hh).isPuncturedTerm hh).bounded
  refine ⟨⟨((continuousOn_slice hK hτ).sub continuousOn_const).mono fun x hx =>
    interior_strip_subset hx, M + ‖mulI d‖, fun x hx => (norm_sub_le _ _).trans
      (add_le_add (hM τ hτ x (interior_strip_subset hx)) le_rfl)⟩, ?_, B₀ + M' * (M + M),
      fun x hx => ?_⟩
  · rw [interior_strip_eq_openStrip]
    exact continuousOn_scale.smul ((continuousOn_scaledTerm hK hτ).mono fun x hx =>
      interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx))
  · have h0 := hB₀ x hx
    have hs := (scale_spec ({0, h} : Finset ℝ) x).1
    have hd := hM' τ 0 x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at h0 ⊢
    have hxs : x ∈ puncturedStrip ({0, h} : Finset ℝ) := interior_strip_subset hx
    have hKd : ‖K (τ, x) - K (0, x)‖ ≤ M + M := (norm_sub_le _ _).trans
      (add_le_add (hM τ hτ x hxs) (hM 0 (left_mem_Icc.2 zero_le_one) x hxs))
    calc scale _ x * ‖scaledTerm _ K B τ x‖
        ≤ scale _ x * ‖scaledTerm _ K B 0 x‖ +
          scale _ x * ‖scaledTerm _ K B τ x - scaledTerm _ K B 0 x‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' _ _) hs.le
      _ ≤ B₀ + M' * (M + M) := add_le_add h0 (hd.trans (mul_le_mul_of_nonneg_left hKd hM'0))

/-- **The operators along the scaling are Fredholm**, of the index of the ends less `2 d`. -/
theorem isFredholm_index_rectangleFramedMap (hφ : IsGenericEnds φ) (hh : 1 / 5 ≤ h) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFredholm (rectangleFramedMap hh K B τ) ∧
      (rectangleFramedMap hh K B τ).toLinearMap.index =
        ∑ j, ⌊φ 3 j / π⌋ - ∑ j, ⌊φ 0 j / π⌋ - ∑ j, ⌊φ 1 j / π⌋ - ∑ j, ⌊φ 2 j / π⌋ - 2 * d := by
  have hC := isSpaced_pair hh
  have hψ : ∀ (c : ({0, h} : Finset ℝ)) (j : Fin d) (n : ℤ), cornerEnds h φ c j ≠ n * π :=
    fun c j n => by unfold cornerEnds; split_ifs <;> exact hφ _ j n
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh hτ
  obtain ⟨hF, hI⟩ := (isFramedStrip_scaled hK hC hτ).isFredholm_index hC (p := 4)
    (by norm_num) (by norm_num) (hφ 3) (hφ 0) hψ (L := rectangleFramedMap hh K B τ) fun ξ => by
      filter_upwards [coeFn_rectangleFieldMap hA hB ξ] with x hx
      simpa [rectangleFramedMap, scaledFamily] using hx
  refine ⟨hF, hI.trans ?_⟩
  have hh0 : (0 : ℝ) ≠ h := by linarith
  rw [show ∑ c, ∑ j, ⌊cornerEnds h φ c j / π⌋ =
      ∑ c ∈ ({0, h} : Finset ℝ), ∑ j, ⌊(if c = 0 then φ 1 else φ 2) j / π⌋ from
        Finset.sum_coe_sort ({0, h} : Finset ℝ)
          (fun c => ∑ j, ⌊(if c = 0 then φ 1 else φ 2) j / π⌋),
    Finset.sum_pair hh0, Finset.card_pair hh0, if_pos rfl, if_neg hh0.symm]
  push_cast
  ring

/-- **The operators along the scaling are norm continuous.** -/
theorem continuousOn_rectangleFramedMap (hh : 1 / 5 ≤ h) :
    ContinuousOn (rectangleFramedMap hh K B) (Icc 0 1) := by
  have hC := isSpaced_pair hh
  obtain ⟨M, hM0, hM⟩ := exists_scaledTerm_sub_le hK hC
  intro τ hτ
  refine (Metric.tendsto_nhds (α := RectangleW d hh →L[ℝ] RectangleE d h)).2 fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := exists_close_family hK hC
    (show 0 < ε / (4 * (M + 1)) by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds τ hδ)]
    with τ' hτ' hd
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh hτ'
  obtain ⟨hA', hB'⟩ := isPuncturedTerm_scaled hK hh hτ
  refine lt_of_le_of_lt ((dist_eq_norm (rectangleFramedMap hh K B τ')
    (rectangleFramedMap hh K B τ)).trans_le
      (norm_rectangleFieldMap_sub_le (ε := (M + 1) * (ε / (4 * (M + 1)))) hA hA' hB hB'
        (by positivity) fun x hx => ?_)) ?_
  · have hK' := hclose τ' hτ' τ hτ hd x (interior_strip_subset hx)
    refine ⟨hK'.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hM0)),
      (hM τ' τ x hx).trans ((mul_le_mul_of_nonneg_left hK' hM0).trans ?_)⟩
    nlinarith [show 0 < ε / (4 * (M + 1)) by positivity]
  · rw [show 2 * ((M + 1) * (ε / (4 * (M + 1)))) = ε / 2 by field_simp; ring]
    linarith

end FloerTheory.RectangleSigns
