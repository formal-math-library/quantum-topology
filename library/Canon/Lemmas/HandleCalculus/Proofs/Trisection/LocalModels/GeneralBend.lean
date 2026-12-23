/-
Blocks of arbitrary bends of the half space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ModelBlocks
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Relabel

/-!
# The block of a general bend

For a function `G` on three-space which is the last coordinate outside a ball, regular on its zero
level and with a bend of the half space as negative side, putting the blocks of `G` in a turned
trisection chart is a stabilisation.

## Main results

* `HandleCalculus.Trisect.exists_levelDefect`: model walls with the blocks of `G` as pieces.
* `HandleCalculus.Trisect.isStabilisation_localReplace_bentBlock`: the stabilisation.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

open private spaceSplit spaceSplit_apply spaceSplit_symm_apply from
  Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.SphereBend

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The blocks of `G`: the sector blocks, shifted by one, with `G` in place of the coordinate
`x₂`. -/
private def bentBlock (G : E3 → ℝ) (c : Fin 3) : Set E4 :=
  {x | (!₂[0, 0, G (spaceSplit x).1, x 3] : E4) ∈ sectorBlock (c + 1)}

/-- The pieces of the linear walls of slope `1 / √3` are the sector blocks, shifted by one. -/
theorem modelWalls_zero_piece (c : Fin 3) :
    (modelWalls (√3)⁻¹ fun _ => 0).piece c = sectorBlock (c + 1) := by
  refine sectorTurn.surjective.preimage_injective ?_
  rw [sectorTurn_preimage, ← thirdTurn_eq_sectorTurn, thirdTurn_preimage_sectorBlock]

/-- The blocks of `G` are the pieces of the walls `G ± x₃ / √3`, `2 x₃ / √3`. -/
theorem bentBlock_eq_piece (G : E3 → ℝ) (c : Fin 3) : bentBlock G c =
    (pairWalls (√3)⁻¹ (fun x : E4 => G (spaceSplit x).1) fun x => x 3).piece c := by
  ext x
  set y : E4 := !₂[0, 0, G (spaceSplit x).1, x 3]
  have h : x ∈ bentBlock G c ↔ y ∈ sectorBlock (c + 1) := Iff.rfl
  rw [h, ← modelWalls_zero_piece]
  fin_cases c <;> simp [WallTriple.piece, modelWalls, pairWalls, y]

/-- **The defect of a level.**  For large cut-off the model walls of slope at least `1 / √3` of
`G - x₂`, cut off in the last coordinate, are regular, and for the slope `1 / √3` their pieces are
the blocks of `G`. -/
theorem exists_levelDefect {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) :
    ∃ (D : E4 → ℝ) (R' : ℝ), ContDiff ℝ ∞ D ∧ (∀ x, R' < ‖x‖ → D x = 0) ∧
      (∀ q, q 2 + D (spaceSplit.symm (q, 0)) = G q) ∧
      (∀ b, (√3)⁻¹ ≤ b → (modelWalls b D).IsRegular) ∧
      ∀ c, (modelWalls (√3)⁻¹ D).piece c = bentBlock G c := by
  set a : ℝ := (√3)⁻¹
  have ha : 0 < a := inv_pos.2 (by positivity)
  set P : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E3) |R|).exists_bound_of_continuousOn
    (hG.continuous.sub P.continuous).continuousOn
  set C := |C₀|
  have hC : ∀ q, |G q - q 2| ≤ C := fun q => by
    rcases le_or_gt ‖q‖ |R| with h | h
    · exact (hC₀ q (mem_closedBall_zero_iff.2 h)).trans (le_abs_self C₀)
    · simp [hout q ((le_abs_self R).trans h.le), C]
  set L := (|R| + C + 1) / a
  have hL : 0 < L := div_pos (by positivity) ha
  have haL : a * L = |R| + C + 1 := mul_div_cancel₀ _ ha.ne'
  set D : E4 → ℝ := fun x =>
    (G (spaceSplit x).1 - x 2) * Real.smoothTransition (2 - (x 3 / L) ^ 2)
  have hD : ContDiff ℝ ∞ D :=
    ((hG.comp spaceSplit.contDiff.fst).sub
      (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).contDiff).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        (((EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).contDiff.div_const L).pow 2)))
  have hsec : ∀ x : E4, |R| ≤ ‖(spaceSplit x).1‖ → G (spaceSplit x).1 = x 2 := fun x hx =>
    (hout _ ((le_abs_self R).trans hx)).trans (by simp [spaceSplit_apply])
  have hzero : ∀ x, |R| ≤ ‖(spaceSplit x).1‖ → D x = 0 := fun x hx => by simp [D, hsec x hx]
  have hone : ∀ x : E4, |x 3| ≤ L → D x = G (spaceSplit x).1 - x 2 := fun x hx => by
    rw [show D x = _ * Real.smoothTransition _ from rfl, Real.smoothTransition.one_of_one_le ?_,
      mul_one]
    have h1 : |x 3 / L| ≤ 1 := by rwa [abs_div, abs_of_pos hL, div_le_one hL]
    nlinarith [sq_abs (x 3 / L), abs_nonneg (x 3 / L)]
  have hDC : ∀ x, |D x| ≤ C := fun x => by
    rw [show D x = _ * Real.smoothTransition _ from rfl, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
    simpa [spaceSplit_apply] using hC (spaceSplit x).1
  -- in the cut-off region the last coordinate decides
  have hsteep : ∀ x : E4, ∀ b, a ≤ b → ‖(spaceSplit x).1‖ ≤ |R| → L ≤ |x 3| →
      |x 2 + D x| < b * |x 3| ∧ |G (spaceSplit x).1| < b * |x 3| := fun x b hb hx h3 => by
    have h2 : |x 2| ≤ |R| := by
      have := PiLp.norm_apply_le (spaceSplit x).1 2
      simp [spaceSplit_apply] at this hx ⊢
      exact this.trans hx
    have hlow : |R| + C + 1 ≤ b * |x 3| := haL ▸ mul_le_mul hb h3 hL.le (ha.le.trans hb)
    refine ⟨?_, ?_⟩
    · linarith [abs_add_le (x 2) (D x), hDC x]
    · have := hC (spaceSplit x).1
      have e : (spaceSplit x).1 2 = x 2 := by simp [spaceSplit_apply]
      rw [e] at this
      linarith [abs_sub_abs_le_abs_sub (G (spaceSplit x).1) (x 2)]
  refine ⟨D, |R| + 2 * L, hD, fun x hx => ?_, fun q => ?_, fun b hb => ?_, fun c => ?_⟩
  · rcases le_or_gt |R| ‖(spaceSplit x).1‖ with h | h
    · exact hzero x h
    have hn : ‖x‖ ≤ ‖(spaceSplit x).1‖ + |x 3| := by
      have h₁ : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp
      have h₂ : ‖(spaceSplit x).1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [spaceSplit_apply]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      nlinarith [sq_abs (x 3), mul_nonneg (norm_nonneg (spaceSplit x).1) (abs_nonneg (x 3))]
    have h3 : 2 * L < |x 3| := by linarith
    rw [show D x = _ * Real.smoothTransition _ from rfl,
      Real.smoothTransition.zero_of_nonpos ?_, mul_zero]
    have h1 : 2 < |x 3 / L| := by rwa [abs_div, abs_of_pos hL, lt_div_iff₀ hL]
    nlinarith [sq_abs (x 3 / L)]
  · rw [hone _ (by simp [spaceSplit_symm_apply, hL.le]), ContinuousLinearEquiv.apply_symm_apply]
    simp [spaceSplit_symm_apply]
  · have hb0 : 0 < b := ha.trans_le hb
    have hflat : ∀ x : E4, (x 2 + D x + b * x 3 = 0 ∨ x 2 + D x - b * x 3 = 0) →
        fderiv ℝ D x (EuclideanSpace.single 3 1) = 0 := fun x hx => by
      have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single 3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add x
      have hq : ∀ s : ℝ, (spaceSplit (x + s • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).1 =
          (spaceSplit x).1 := fun s => by simp [spaceSplit_apply]
      refine ((hD.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
        (by simp)).unique ((hasDerivAt_const (0 : ℝ) (D x)).congr_of_eventuallyEq ?_)
      rcases le_or_gt |R| ‖(spaceSplit x).1‖ with h | h
      · exact Eventually.of_forall fun s => by
          rw [hzero x h, Function.comp_apply, hzero _ (by rwa [hq])]
      have h3 : |x 3| < L := by
        by_contra! h3
        have hlt := (hsteep x b hb h.le h3).1
        have he : |x 2 + D x| = b * |x 3| := by
          rcases hx with hx | hx
          · rw [show x 2 + D x = -(b * x 3) by linarith, abs_neg, abs_mul, abs_of_pos hb0]
          · rw [show x 2 + D x = b * x 3 by linarith, abs_mul, abs_of_pos hb0]
        linarith
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |x 3 + s| ≤ L :=
        ((continuous_const.add continuous_id).abs.tendsto' (0 : ℝ) _ (by simp)).eventually
          (eventually_le_nhds h3)
      filter_upwards [hev] with s hs
      rw [Function.comp_apply, hone _ (by simpa using hs), hone _ h3.le, hq]
      simp
    refine isRegular_modelWalls hb0 hD (fun x h _ => ⟨EuclideanSpace.single 3 1, ?_⟩)
      (fun x h _ => ⟨EuclideanSpace.single 3 1, ?_⟩) fun x h h3 => ?_
    · simp [hflat x (.inl h), hb0.ne']
    · simp [hflat x (.inr h), hb0.ne']
    have h3' : |x 3| < L := by simp [h3, hL]
    have hev : (fun y : E4 => y 2 + D y) =ᶠ[𝓝 x] fun y => G (spaceSplit y).1 := by
      filter_upwards [((EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).continuous.abs.tendsto x).eventually
        (eventually_le_nhds h3')] with y hy
      rw [hone y hy]
      ring
    have hG0 : G (spaceSplit x).1 = 0 := hev.eq_of_nhds.symm.trans h
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ G (spaceSplit x).1 w ≠ 0 :=
      not_forall.1 fun hall => hreg _ hG0 (ContinuousLinearMap.ext hall)
    set v := spaceSplit.symm (w, (0 : ℝ))
    refine ⟨v, by simp [v, spaceSplit_symm_apply], ?_⟩
    have h₁ : HasFDerivAt (fun y : E4 => y 2 + D y)
        ((EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ) + fderiv ℝ D x) x :=
      (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).hasFDerivAt.add
        (hD.differentiable (by simp) x).hasFDerivAt
    have h₂ : HasFDerivAt (fun y : E4 => G (spaceSplit y).1)
        ((fderiv ℝ G (spaceSplit x).1).comp
          ((ContinuousLinearMap.fst ℝ E3 ℝ).comp (spaceSplit : E4 →L[ℝ] E3 × ℝ))) x :=
      (hG.differentiable (by simp) _).hasFDerivAt.comp x
        ((ContinuousLinearMap.fst ℝ E3 ℝ).hasFDerivAt.comp x spaceSplit.hasFDerivAt)
    have he := DFunLike.congr_fun ((h₁.congr_of_eventuallyEq hev.symm).unique h₂) v
    have he' : v 2 + fderiv ℝ D x v = fderiv ℝ G (spaceSplit x).1 w := by
      simpa [v] using he
    rwa [he']
  · rw [bentBlock_eq_piece]
    ext x
    by_cases h : D x = G (spaceSplit x).1 - x 2
    · fin_cases c <;> simp [WallTriple.piece, modelWalls, pairWalls, h, a]
    have hR : ‖(spaceSplit x).1‖ ≤ |R| := by
      by_contra! hR
      exact h (by rw [hzero x hR.le, hsec x hR.le, sub_self])
    have h3 : L ≤ |x 3| := by
      by_contra! h3
      exact h (hone x h3.le)
    obtain ⟨h1, h2⟩ := hsteep x a le_rfl hR h3
    rw [abs_lt] at h1 h2
    rcases le_or_gt 0 (x 3) with hx | hx
    · rw [abs_of_nonneg hx] at h1 h2 h3
      have hp : 0 < x 3 := hL.trans_le h3
      have k₁ : 0 < x 2 + D x + a * x 3 := by linarith
      have k₂ : x 2 + D x - a * x 3 < 0 := by linarith
      have k₃ : 0 < G (spaceSplit x).1 + a * x 3 := by linarith
      have k₄ : G (spaceSplit x).1 - a * x 3 < 0 := by linarith
      have k₅ : 0 < 2 * a * x 3 := by positivity
      have ha' : (√3)⁻¹ = a := rfl
      fin_cases c <;> simp only [WallTriple.piece, modelWalls, pairWalls, ha', Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_ofPred_eq] <;>
        constructor <;> rintro ⟨e₁, e₂⟩ <;> constructor <;> linarith
    · rw [abs_of_neg hx] at h1 h2
      have k₁ : x 2 + D x + a * x 3 < 0 := by linarith
      have k₂ : 0 < x 2 + D x - a * x 3 := by linarith
      have k₃ : G (spaceSplit x).1 + a * x 3 < 0 := by linarith
      have k₄ : 0 < G (spaceSplit x).1 - a * x 3 := by linarith
      have k₅ : 2 * a * x 3 < 0 := by nlinarith
      have ha' : (√3)⁻¹ = a := rfl
      fin_cases c <;> simp only [WallTriple.piece, modelWalls, pairWalls, ha', Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_ofPred_eq] <;>
        constructor <;> rintro ⟨e₁, e₂⟩ <;> constructor <;> linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M}

/-- **The block of any bend is a stabilisation.** -/
theorem isStabilisation_localReplace_bentBlock {T : Fin 3 → Set M} {φ : E4 → M}
    (hφ : IsTrisectionChart T φ) {G : E3 → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hout : ∀ q, R ≤ ‖q‖ → G q = q 2) (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0)
    (hbend : Bridge.Stable.IsBend {q : E3 | q 2 < 0} {q | G q < 0}) :
    IsStabilisation o T (localReplace T (φ ∘ thirdTurn.symm) (bentBlock G)) := by
  have ha : (0 : ℝ) < (√3)⁻¹ := inv_pos.2 (by positivity)
  obtain ⟨D, R', hD, hR', hslice, hregD, hpiece⟩ := exists_levelDefect hG hout hreg
  -- the reflection of the first coordinate of three-space
  let r : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ.reflection
  have hr : ∀ q : E3, r q = q - (2 * q 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := fun q => by
    simp only [r]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      EuclideanSpace.inner_single_left]
    simp
    module
  have hrr : ∀ q, r (r q) = q := fun q => Submodule.reflection_reflection _ q
  have hbend' : Bridge.Stable.IsBend {q : E3 | q 2 < 0} {q | G (r q) < 0} := by
    have e : ∀ S : Set E3, r.toContinuousLinearEquiv.toDiffeomorph '' S = r ⁻¹' S := fun S => by
      ext q
      exact ⟨by rintro ⟨p, hp, rfl⟩; show r (r p) ∈ S; rwa [hrr],
        fun hq => ⟨r q, hq, hrr q⟩⟩
    have h := hbend.image r.toContinuousLinearEquiv.toDiffeomorph
    rw [e, e, show r ⁻¹' {q : E3 | q 2 < 0} = {q : E3 | q 2 < 0} from Set.ext fun q => by
      simp [hr]] at h
    exact h
  have hreg' : ∀ q, G (r q) = 0 → fderiv ℝ (G ∘ r) q ≠ 0 := fun q hq he => by
    refine hreg _ hq (ContinuousLinearMap.ext fun v => ?_)
    have h := DFunLike.congr_fun (((hG.differentiable (by simp) (r q)).hasFDerivAt.comp q
      r.toContinuousLinearEquiv.hasFDerivAt).fderiv.symm.trans he) (r v)
    simpa [hrr] using h
  have hslice' : ∀ q, q 2 + (D ∘ reflect) (spaceSplit.symm (q, 0)) = (G ∘ r) q := fun q => by
    have e : reflect (spaceSplit.symm (q, (0 : ℝ))) = spaceSplit.symm (r q, 0) := by
      ext i
      fin_cases i <;> simp [spaceSplit_symm_apply, reflect_apply, hr]
    simp only [Function.comp_apply, e, ← hslice (r q)]
    simp [hr]
  have hT := isTrisection_sphereWalls_of_isBend ha hD hR' hslice hreg hbend hregD
  have hT' := isTrisection_sphereWalls_of_isBend ha (hD.comp reflect.contDiff)
    (fun x hx => hR' _ (by rwa [LinearIsometryEquiv.norm_map])) hslice' hreg' hbend'
    fun b hb => isRegular_modelWalls_reflect hD (hregD b hb)
  have h := isStabilisation_localReplace_modelWalls_of_pair (o := o) ha hD hR'
    (hregD _ le_rfl) hT hT' (T := T) (φ := φ ∘ thirdTurn.symm)
    (hφ.1.comp thirdTurn.symm.toHomeomorph.isOpenEmbedding)
    (fun x => IsLocalDiffeomorphAt.comp _ _
      (thirdTurn.symm.toDiffeomorph.isLocalDiffeomorph x) (hφ.2.1 _))
    fun c => by
      rw [preimage_comp, hφ.2.2, modelWalls_zero_piece]
      ext x
      rw [mem_preimage, ← thirdTurn_preimage_sectorBlock c, mem_preimage,
        thirdTurn.apply_symm_apply]
  simpa only [hpiece] using h

end HandleCalculus.Trisect

end
