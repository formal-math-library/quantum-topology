/-
The handlebody of the 0-framed Hopf link mapped into the product of two spheres.
-/
import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Charts
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.HandleCoordinates

/-!
# The embedding of the handlebody

The ball with rounded handles along the model tube maps into `S² × S²` by the stretched
coordinates on the ball and the handle coordinates on the handles.  The map is an injective
immersion, so it gives the handlebody an orientation, which the map of the ball preserves.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.embedding`: the map, with
  `Lasagna.SphereSquare.Handlebody.contMDiff_embedding`,
  `Lasagna.SphereSquare.Handlebody.bijective_mfderiv_embedding` and
  `Lasagna.SphereSquare.Handlebody.injective_embedding`.
* `Lasagna.SphereSquare.Handlebody.exists_orientation_embedding`: the orientation and the maps of
  the 2-handlebody.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module Kirby HandleRounding

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The map of the ball. -/
def ballMap (p : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  productChart (stretchPair (complexCoords p))

/-- The map of a thickened handle; the second is the first with the factors exchanged. -/
def handleMap (i : Fin 2) (q : ℂ × ℂ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if i = 0 then mixedChart (handleCoord q) else (mixedChart (handleCoord q)).swap

/-- The first handle. -/
theorem handleMap_zero : handleMap 0 = mixedChart ∘ handleCoord := funext fun _ => if_pos rfl

/-- The second handle. -/
theorem handleMap_one : handleMap 1 = Prod.swap ∘ mixedChart ∘ handleCoord :=
  funext fun _ => if_neg (by decide)

/-- On the collar the maps of the ball and of the handles agree. -/
theorem ballMap_collarMap (i : Fin 2) {q : ℂ × ℂ} (h : 3 / 4 ≤ ‖q.1‖) (h' : ‖q.1‖ < 5 / 4) :
    ballMap (collarMap modelTube i q) = handleMap i q := by
  obtain ⟨hP, e0, e1⟩ := handleCoord_eq_collar h h'
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [ballMap, e0, productChart_inv_eq hP, handleMap_zero]
    rfl
  · rw [ballMap, e1, handleMap_one, comp_apply, comp_apply, ← productChart_inv_eq hP]
    rfl

/-- The map of the ball is smooth. -/
theorem contMDiff_ballMap : ContMDiff (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ ballMap :=
  contMDiff_productChart.comp (contDiff_stretchPair.comp complexCoords.contDiff).contMDiff

/-- The differential of the map of the ball is bijective. -/
theorem bijective_mfderiv_ballMap (p : EuclideanSpace ℝ (Fin 4)) :
    Bijective (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡 2)) ballMap p) := by
  have hd : DifferentiableAt ℝ (stretchPair ∘ complexCoords) p :=
    (contDiff_stretchPair.comp complexCoords.contDiff).differentiable (by simp) p
  rw [show ballMap = productChart ∘ (stretchPair ∘ complexCoords) from rfl,
    mfderiv_comp p (contMDiff_productChart.mdifferentiableAt (by simp)) hd.mdifferentiableAt]
  refine ((isLocalDiffeomorph_productChart _).mfderivToContinuousLinearEquiv
    (by simp)).bijective.comp ?_
  rw [mfderiv_eq_fderiv, fderiv_comp p (contDiff_stretchPair.differentiable (by simp) _)
    complexCoords.differentiableAt, complexCoords.fderiv]
  exact (bijective_fderiv_stretchPair _).comp complexCoords.bijective

/-- The maps of the handles are immersions on the thickened handle. -/
theorem contMDiffAt_handleMap (i : Fin 2) {q : ℂ × ℂ} (hq : ‖q.1‖ < 5 / 4) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ (handleMap i) q ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) (handleMap i) q) := by
  have hsm := contMDiff_mixedChart.contMDiffAt.comp q (contDiffAt_handleCoord hq).contMDiffAt
  have hbij : Bijective
      (mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) (mixedChart ∘ handleCoord) q) := by
    rw [mfderiv_comp q (contMDiff_mixedChart.mdifferentiableAt (by simp))
      ((contDiffAt_handleCoord hq).differentiableAt (by simp)).mdifferentiableAt]
    refine ((isLocalDiffeomorph_mixedChart _).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp ?_
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_handleCoord hq
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [handleMap_zero]
    exact ⟨hsm, hbij⟩
  · let σ := Diffeomorph.prodComm (𝓡 2) (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞
    rw [handleMap_one, show (Prod.swap ∘ mixedChart ∘ handleCoord) =
      σ ∘ (mixedChart ∘ handleCoord) from rfl]
    refine ⟨σ.contMDiff.contMDiffAt.comp q hsm, ?_⟩
    rw [mfderiv_comp q (σ.contMDiff.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))]
    exact (((σ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective).comp hbij

/-- The map of the handlebody into `S² × S²`. -/
def embedding (z : (roundedGluing modelTube).Space) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Sum.elim (fun x : Fin 2 × region => handleMap x.1 x.2)
    (fun y => ballMap (y.1 : EuclideanSpace ℝ (Fin 4))) z.val

/-- The map on a handle. -/
theorem embedding_inl (x : Fin 2 × region) :
    embedding ((roundedGluing modelTube).inl x) = handleMap x.1 x.2 :=
  rfl

/-- The map on the ball. -/
theorem embedding_inr (y : ballRegion modelTube) :
    embedding ((roundedGluing modelTube).inr y) = ballMap y := by
  by_cases h : y ∈ (roundedGluing modelTube).V
  · rw [(roundedGluing modelTube).inr_of_mem h, embedding_inl]
    obtain ⟨hU, hc⟩ := gluingInv_spec modelTube h
    obtain ⟨hs, -⟩ := mem_shell_of_mem_handleOverlap hU
    exact (ballMap_collarMap _ hs.1.le hs.2).symm.trans (congrArg ballMap hc)
  · rw [(roundedGluing modelTube).inr_of_notMem h]
    rfl

/-- On a handle the map is smooth with bijective differential. -/
theorem contMDiffAt_embedding_inl (i : Fin 2) (q : region) :
    ContMDiffAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ embedding ((roundedGluing modelTube).inl (i, q)) ∧
      Bijective (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) embedding
        ((roundedGluing modelTube).inl (i, q))) := by
  obtain ⟨hsm, hbij⟩ := contMDiffAt_handleMap i (q := (q : ℂ × ℂ)) q.2.1
  have hv := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart q
  have hloc := isLocalDiffeomorphAt_inl_roundedGluing modelTube i q
  have hcomp : ContMDiffAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞
      (embedding ∘ fun z => (roundedGluing modelTube).inl (i, z)) q :=
    hsm.comp q hv
  have hat := hloc.contMDiffAt_comp_iff.1 hcomp
  refine ⟨hat, ?_⟩
  have hd : Bijective (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2))
      (embedding ∘ fun z => (roundedGluing modelTube).inl (i, z)) q) := by
    rw [show (embedding ∘ fun z => (roundedGluing modelTube).inl (i, z)) =
      handleMap i ∘ Subtype.val from rfl,
      mfderiv_comp q (hsm.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
    refine hbij.comp (Manifold.DomainChart.bijective_mfderiv_val (I := 𝓡∂ 4) exists_domainChart
      ?_ q)
    rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex]
  rw [mfderiv_comp q (hat.mdifferentiableAt (by simp))
    (hloc.contMDiffAt.mdifferentiableAt (by simp))] at hd
  exact (Bijective.of_comp_iff _ (hloc.bijective_mfderiv (by simp))).1 hd

/-- On the ball the map is smooth with bijective differential. -/
theorem contMDiffAt_embedding_inr (y : ballRegion modelTube) :
    ContMDiffAt (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ embedding ((roundedGluing modelTube).inr y) ∧
      Bijective (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) embedding
        ((roundedGluing modelTube).inr y)) := by
  have hv := Manifold.DomainChart.contMDiff_val (exists_domainChart_ballRegion modelTube) y
  have hloc := isLocalDiffeomorphAt_inr_roundedGluing modelTube y
  have hfun : embedding ∘ (roundedGluing modelTube).inr = ballMap ∘ Subtype.val :=
    funext embedding_inr
  have hat := hloc.contMDiffAt_comp_iff.1 (hfun ▸ contMDiff_ballMap.contMDiffAt.comp y hv)
  refine ⟨hat, ?_⟩
  have hd : Bijective (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2))
      (embedding ∘ (roundedGluing modelTube).inr) y) := by
    rw [hfun, mfderiv_comp y (contMDiff_ballMap.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_ballMap _).comp
      (Manifold.DomainChart.bijective_mfderiv_val (exists_domainChart_ballRegion modelTube) rfl y)
  rw [mfderiv_comp y (hat.mdifferentiableAt (by simp))
    (hloc.contMDiffAt.mdifferentiableAt (by simp))] at hd
  exact (Bijective.of_comp_iff _ (hloc.bijective_mfderiv (by simp))).1 hd

/-- **The map is smooth.** -/
theorem contMDiff_embedding : ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ embedding := fun z => by
  obtain ⟨⟨i, q⟩ | y, rfl⟩ := (roundedGluing modelTube).surjective_proj z
  · exact (contMDiffAt_embedding_inl i q).1
  · exact (contMDiffAt_embedding_inr y).1

/-- **The map has bijective differential everywhere.** -/
theorem bijective_mfderiv_embedding (z : (roundedGluing modelTube).Space) :
    Bijective (mfderiv (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) embedding z) := by
  obtain ⟨⟨i, q⟩ | y, rfl⟩ := (roundedGluing modelTube).surjective_proj z
  · exact (contMDiffAt_embedding_inl i q).2
  · exact (contMDiffAt_embedding_inr y).2

/-- On the rounded region the product of the two lengths is less than `1`. -/
theorem farLength_mul_nearLength_lt_one {q : ℂ × ℂ} (hq : q ∈ region) :
    farLength ‖q.1‖ ‖q.2‖ * nearLength ‖q.1‖ ‖q.2‖ < 1 := by
  set x := ‖q.1‖ with hx
  set y := ‖q.2‖ with hy
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hb := le_blend x
  have hb0 : 0 < blend x := by linarith
  have hb2 : blend x < 2 := by linarith [height_pos hq.1]
  rw [farLength_mul_nearLength hb2]
  set r := y * (√(1 + y ^ 2))⁻¹ with hr
  set e := Real.exp (-(3 * (2 - blend x) ^ 2) / (1 + 2 * y ^ 2)) with he
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  suffices h : x / blend x * r < 1 from
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) he1) h
  rcases le_or_gt x (blend x) with hxb | hxb
  · calc x / blend x * r ≤ 1 * r :=
          mul_le_mul_of_nonneg_right ((div_le_one hb0).2 hxb) hr0
      _ < 1 := by rwa [one_mul]
  · have hx34 : x < 3 / 4 := lt_of_not_ge fun h => hxb.ne (blend_eq_self h)
    have hy1 : y ≤ 1 := by
      have hk : push q = 0 := push_eq_zero (Or.inl (show x ≤ 9 / 10 by linarith))
      rcases ((mem_region_iff_of_push_eq_zero hk).1 hq).2 with h | h
      · exact absurd h (not_le.2 (show x < 1 by linarith))
      · exact h
    have h1 : x / blend x ≤ 5 / 4 := by
      rw [div_le_iff₀ hb0]
      linarith
    have h2 : r ≤ 3 / 4 := by
      rw [hr, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : 4 / 3 * y ≤ √(1 + y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    calc x / blend x * r ≤ 5 / 4 * (3 / 4) := mul_le_mul h1 h2 hr0 (by norm_num)
      _ < 1 := by norm_num

/-- A point of the closed ball meeting the thickened handle lies over the collar. -/
theorem three_quarters_lt_of_lengths {x y A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hAB : A ^ 2 + B ^ 2 ≤ 1) (hfar : stretchLength A * farLength x y = 1)
    (hnear : stretchLength B = nearLength x y) : 3 / 4 < x := by
  by_contra hle
  push Not at hle
  have hx0 : x ≠ 0 := fun h => by
    rw [h, farLength, zero_mul, mul_zero] at hfar
    exact zero_ne_one hfar
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  set b := blend x with hb
  have hb35 : 3 / 5 ≤ b := le_blend x
  have hb34 : b ≤ 3 / 4 := (blend_le x).trans (max_le (by norm_num) hle)
  set s := 2 - b with hs
  have hs0 : 0 < s := by linarith
  have hN := sq_nonneg y
  set r := s * widthFst (y ^ 2) with hr
  have hr0 : 0 < r := mul_pos hs0 (widthFst_pos hN)
  have hB' : B = s * (widthSnd (y ^ 2) * y) :=
    strictMonoOn_stretchLength.injOn hB
      (mul_nonneg hs0.le (mul_nonneg (widthSnd_pos hN).le hy)) hnear
  have hkey : B ^ 2 = s ^ 2 - r ^ 2 := by
    rw [hB', hr, mul_pow, mul_pow, mul_pow, widthSnd_sq hN, widthFst_sq hN]
    field_simp
    ring
  have hA2 : A ^ 2 ≤ r ^ 2 - (s ^ 2 - 1) := by linarith
  have hs1 : 25 / 16 ≤ s ^ 2 := by nlinarith
  have hAr : A ≤ r := (pow_le_pow_iff_left₀ hA hr0.le two_ne_zero).1 (by linarith)
  have hE : stretchLength A * Real.exp (3 * (s ^ 2 - 1)) ≤ stretchLength r := by
    rw [stretchLength, stretchLength, mul_assoc, ← Real.exp_add]
    exact mul_le_mul hAr (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hr0.le
  have hexp : 5 / 4 < Real.exp (3 * (s ^ 2 - 1)) := by
    linarith [Real.add_one_le_exp (3 * (s ^ 2 - 1))]
  have hLr := stretchLength_pos hr0
  have hLA : stretchLength A = b * stretchLength r / x := by
    rw [farLength, ← hb, ← hs, ← hr] at hfar
    have hb0 : b ≠ 0 := by linarith
    field_simp at hfar ⊢
    linarith
  rw [hLA] at hE
  have h45 : 4 / 5 ≤ b / x := by
    rw [le_div_iff₀ hxpos]
    linarith
  have : stretchLength r < b / x * stretchLength r * Real.exp (3 * (s ^ 2 - 1)) := by
    have h1 : 1 < b / x * Real.exp (3 * (s ^ 2 - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right h45 (Real.exp_pos (3 * (s ^ 2 - 1))).le]
    nlinarith [mul_lt_mul_of_pos_left h1 hLr]
  rw [div_mul_eq_mul_div] at this
  linarith

/-- The squared norm in the complex coordinates. -/
theorem sq_norm_eq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 = ‖(complexCoords p).1‖ ^ 2 + ‖(complexCoords p).2‖ ^ 2 := by
  have hc : complexCoords p = ((⟨p 0, p 1⟩ : ℂ), (⟨p 2, p 3⟩ : ℂ)) := rfl
  rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.sq_norm, Fin.sum_univ_four, hc,
    Complex.normSq_mk, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- A point of the closed ball with the image of a point of a thickened handle is its image
under the collar map. -/
theorem collarMap_eq_of_ballMap_eq {i : Fin 2} {q : ℂ × ℂ} {p : EuclideanSpace ℝ (Fin 4)}
    (hq : ‖q.1‖ < 5 / 4) (hp : ‖p‖ ≤ 1) (h : ballMap p = handleMap i q) :
    q ∈ shell ∧ collarMap modelTube i q = p := by
  have hsq : ‖(complexCoords p).1‖ ^ 2 + ‖(complexCoords p).2‖ ^ 2 ≤ 1 := by
    rw [← sq_norm_eq]
    exact (sq_le_one_iff₀ (norm_nonneg p)).2 hp
  have h34 : 3 / 4 < ‖q.1‖ := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [handleMap_zero] at h
      have e1 := congrArg norm (mul_eq_one_of_spherePoint_eq (congrArg Prod.fst h).symm)
      have e2 := congrArg norm (spherePoint_one_injective (congrArg Prod.snd h))
      rw [norm_mul, norm_one, stretchPair, norm_stretchCoord, norm_handleCoord_fst hq] at e1
      simp only [stretchPair, norm_stretchCoord, norm_handleCoord_snd hq] at e2
      exact three_quarters_lt_of_lengths (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) hsq e1 e2
    · rw [handleMap_one] at h
      have e1 := congrArg norm (mul_eq_one_of_spherePoint_eq (congrArg Prod.snd h).symm)
      have e2 := congrArg norm (spherePoint_one_injective (congrArg Prod.fst h))
      rw [norm_mul, norm_one, stretchPair, norm_stretchCoord, norm_handleCoord_fst hq] at e1
      simp only [stretchPair, norm_stretchCoord, norm_handleCoord_snd hq] at e2
      exact three_quarters_lt_of_lengths (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (by linarith) e1 e2
  refine ⟨⟨h34, hq⟩, ?_⟩
  rw [← ballMap_collarMap i h34.le hq] at h
  exact (complexCoords.injective (injective_stretchPair (injective_productChart h))).symm

/-- Points of different handles have different images. -/
theorem handleMap_zero_ne_one {q q' : ℂ × ℂ} (hq : q ∈ region) (hq' : q' ∈ region) :
    handleMap 0 q ≠ handleMap 1 q' := by
  intro h
  rw [handleMap_zero, handleMap_one] at h
  have e1 := congrArg norm (mul_eq_one_of_spherePoint_eq (congrArg Prod.fst h))
  have e2 := congrArg norm (mul_eq_one_of_spherePoint_eq (congrArg Prod.snd h).symm)
  rw [norm_mul, norm_one, norm_handleCoord_fst hq.1, norm_handleCoord_snd hq'.1] at e1
  rw [norm_mul, norm_one, norm_handleCoord_fst hq'.1, norm_handleCoord_snd hq.1] at e2
  have l1 := farLength_mul_nearLength_lt_one hq
  have l2 := farLength_mul_nearLength_lt_one hq'
  have hn : ∀ r : ℂ × ℂ, r ∈ region →
      0 ≤ farLength ‖r.1‖ ‖r.2‖ * nearLength ‖r.1‖ ‖r.2‖ := fun r hr => by
    rw [← norm_handleCoord_fst hr.1, ← norm_handleCoord_snd hr.1]
    positivity
  nlinarith [mul_lt_mul'' l1 l2 (hn q hq) (hn q' hq')]

/-- The map separates the points of the handles. -/
theorem eq_of_handleMap_eq {i j : Fin 2} {q q' : region}
    (h : handleMap i q = handleMap j q') : (i, q) = (j, q') := by
  obtain rfl : i = j := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rfl
    · exact absurd h (handleMap_zero_ne_one q.2 q'.2)
    · exact absurd h.symm (handleMap_zero_ne_one q'.2 q.2)
    · rfl
  have h' : mixedChart (handleCoord q) = mixedChart (handleCoord q') := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rwa [handleMap_zero] at h
    · rw [handleMap_one] at h
      exact Prod.swap_injective h
  exact Prod.ext rfl (Subtype.ext (injOn_handleCoord q.2.1 q'.2.1 (injective_mixedChart h')))

/-- **The map is injective.** -/
theorem injective_embedding : Injective embedding := by
  have cross : ∀ (x : Fin 2 × region) (y : ballRegion modelTube),
      handleMap x.1 x.2 = ballMap y →
        (roundedGluing modelTube).inl x = (roundedGluing modelTube).inr y := by
    rintro ⟨i, q⟩ y h
    obtain ⟨hs, hc⟩ := collarMap_eq_of_ballMap_eq (p := (y : EuclideanSpace ℝ (Fin 4))) q.2.1
      (mem_closedBall_zero_iff.1 y.2.1) h.symm
    obtain ⟨hr, hU⟩ := mem_handleOverlap_of_collarMap_mem modelTube i hs (hc.symm ▸ y.2)
    refine (roundedGluing modelTube).inl_eq_inr_iff.2 ⟨hU, Subtype.ext ?_⟩
    exact (val_gluingMap modelTube (x := (i, q)) hU).trans hc
  intro z z' h
  obtain ⟨x | y, rfl⟩ := (roundedGluing modelTube).surjective_proj z <;>
    obtain ⟨x' | y', rfl⟩ := (roundedGluing modelTube).surjective_proj z'
  · exact congrArg _ (congrArg Sum.inl (eq_of_handleMap_eq (i := x.1) (j := x'.1) h))
  · exact cross x y' (h.trans (embedding_inr y'))
  · exact (cross x' y (h.symm.trans (embedding_inr y))).symm
  · refine congrArg _ (congrArg Sum.inr (Subtype.ext (complexCoords.injective (injective_stretchPair
      (injective_productChart ?_)))))
    exact ((embedding_inr y).symm.trans h).trans (embedding_inr y')

/-- Near the origin the map of the ball preserves the orientation. -/
theorem preservesAt_ballMap_zero :
    (Manifold.Orientation.euclidean 4).PreservesAt productOrientation ballMap 0 := by
  have hs : HasFDerivAt stretchCoord (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun w : ℂ => Real.exp (3 * Complex.normSq w)) 0 :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_normSq)).differentiable (n := ∞)
        (by simp) 0
    refine (hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
    simp
  set F := fun p : EuclideanSpace ℝ (Fin 4) => complexCoords.symm (stretchPair (complexCoords p))
    with hF
  have hp : HasFDerivAt stretchPair (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (complexCoords 0) := by
    rw [map_zero]
    have h1 : HasFDerivAt stretchPair _ (0 : ℂ × ℂ) :=
      (HasFDerivAt.comp (g := stretchCoord) (f := Prod.fst) (0 : ℂ × ℂ) hs hasFDerivAt_fst).prodMk
        (HasFDerivAt.comp (g := stretchCoord) (f := Prod.snd) (0 : ℂ × ℂ) hs hasFDerivAt_snd)
    exact h1.congr_fderiv (by ext v <;> simp)
  have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 :=
    (complexCoords.symm.hasFDerivAt.comp 0 (hp.comp 0 complexCoords.hasFDerivAt)).congr_fderiv
      (by ext v; simp)
  have hFp : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      F 0 :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans hFd.fderiv) (one_pos.trans_eq LinearMap.det_id.symm)
  have h := (preservesAt_productChart (F 0)).comp hFp
    ((contMDiff_productChart.comp complexCoords.contDiff.contMDiff).mdifferentiableAt (by simp))
    hFd.differentiableAt.mdifferentiableAt
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [F, ballMap])

/-- **The orientation of the handlebody** and the maps that exhibit it as the 2-handlebody of the
model tube. -/
theorem exists_orientation_embedding :
    ∃ o : Manifold.Orientation (𝓡∂ 4) (roundedGluing modelTube).Space,
      (∀ z, o.PreservesAt productOrientation embedding z) ∧
        IsTwoHandlebodyData o modelTube (roundedTraceHomeomorph modelTube)
          (roundedBall modelTube) (roundedHandle modelTube) := by
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves productOrientation
    (contMDiff_embedding.of_le (by simp)) bijective_mfderiv_embedding
  have ho' : ∀ z, o.PreservesAt productOrientation embedding z :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho
  refine ⟨o, ho', fun p => rfl, fun i q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall modelTube hp.1 hp.2,
    fun i q hq => isLocalDiffeomorphWithinAt_roundedHandle modelTube i hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ?_⟩
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hld : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedBall modelTube) (closedBall 0 1) p := fun p hp => by
    refine isLocalDiffeomorphWithinAt_roundedBall modelTube (ball_subset_closedBall hp) ?_
    intro hu
    obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hu
    have := mem_ball_zero_iff.1 hp
    rw [← hx, mem_sphere_zero_iff_norm.1 x.2] at this
    exact lt_irrefl _ this
  have hsm : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffAt (𝓡 4) (𝓡∂ 4) 1 (roundedBall modelTube) p := fun p hp =>
    ((hld p hp).1.contMDiffAt (hnh p hp)).of_le (by simp)
  have hbij : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (roundedBall modelTube) p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hld p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  refine fun p hp => Manifold.Orientation.PreservesAt.of_isPreconnected
    (convex_ball _ _).isPreconnected hsm hbij h0 ?_ hp
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := embedding) (ho' _) ?_
    (contMDiff_embedding.mdifferentiableAt (by simp))
    ((hsm 0 h0).mdifferentiableAt one_ne_zero)
  refine preservesAt_ballMap_zero.congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_boxes modelTube).isOpen_compl.mem_nhds
    (zero_mem_ballRegion modelTube).2, hnh 0 h0] with p hp hp'
  rw [comp_apply, roundedBall_eq_inr modelTube ⟨hp', hp⟩, embedding_inr,
    val_toBallRegion modelTube ⟨hp', hp⟩]

end Lasagna.SphereSquare.Handlebody

end
