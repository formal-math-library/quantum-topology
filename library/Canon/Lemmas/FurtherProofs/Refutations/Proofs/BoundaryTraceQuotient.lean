/-
A quotient of traces that is not regular on the boundary characters of two-bridge knots.
-/
import Canon.Knot.RestrictionMorphism
import Canon.Lemmas.APolynomial.CyclicCharacters
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Longitude
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FigureEightTwoBridge
import Canon.Skein.DAHADeformation.Witnesses.FigureEightPole

/-!
# The boundary quotient of Berest and Samuelson: our formal reading of the first printing fails

For a knot `K` with meridian `m` and longitude `l` let

`F = (tr ρ(m l) - tr ρ(m l⁻¹)) / (tr ρ(m) ^ 2 - 4)`,

a rational function on the characters of the boundary torus. The two versions of the paper draw
different consequences for `F` from the theorem on two-bridge knots at `q = -1`.

* The preprint (arXiv, introduction) has `F` regular on the image of the restriction map, that is on
  those characters of the boundary torus that extend to the knot group. **As we read and formalise it, this fails in Lean**, and the proof
  is given here. The preprint itself warns that the poles of `F` are singular points.
* The published paper (Compositio 152, p. 1338) has the pullback of `F` regular on the characters of
  the knot group. This is true: see `Skein.twoBridge_spherical_daha_deformation_proved`.

**The witness** is the figure-eight knot, a two-bridge knot. The characters of the discrete faithful
representation and of its complex conjugate restrict to one character `ψ` of the boundary torus,
with `m` parabolic and `l` of eigenvalue `-1`. Near `ψ` the image is a curve with two branches, one
for each of them, and `F` tends to `-2 √-3` along one branch and to `2 √-3` along the other. So no
fraction of regular functions with a denominator that does not vanish at `ψ` represents `F`.

## Main results

* `FurtherProofs.exists_pole_figureEight`: the point `ψ`.
* `FurtherProofs.not_regular_on_boundary_image`: **the claim of the preprint, as we read and formalise it, fails in Lean.**
* `FurtherProofs.not_exists_regular_boundary_quotient`: no regular function on the characters of
  the torus has the values of `F` on the image.
-/

open CharacterVariety CharacterVariety.FigureEightPole Topology Filter
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherProofs

/-- The numerator and the denominator of the quotient along the family of Riley. -/
theorem eventually_quotient_rep {ε : ℝ} (hε : ε ^ 2 = 1) : ∀ᶠ M : ℝ in 𝓝[>] 1,
    traceFunction figureEightMeridian (characterMapB (rep ε M)) ^ 2 - 4 ≠ 0 ∧
      traceFunction (figureEightMeridian * figureEightLongitude) (characterMapB (rep ε M)) -
          traceFunction (figureEightMeridian * figureEightLongitude⁻¹) (characterMapB (rep ε M)) =
        -(((M : ℂ) + (M : ℂ)⁻¹) * (2 * root ε M - ((M : ℂ) ^ 2 + 1 - (M : ℂ)⁻¹ ^ 2))) *
          (traceFunction figureEightMeridian (characterMapB (rep ε M)) ^ 2 - 4) := by
  filter_upwards [(eventually_spec hε).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with M h hM1
  obtain ⟨hM, hR⟩ := h
  have hne : (M : ℂ) - (M : ℂ)⁻¹ ≠ 0 := by
    intro e
    field_simp at e
    have e'' : (M : ℂ) ^ 2 - 1 = 0 := by simpa using e
    have e' : M ^ 2 - 1 = 0 := by exact_mod_cast e''
    nlinarith [Set.mem_Ioi.1 hM1]
  have hd := longitude_diag_sub hM hR
  have h10 := longitudeWord_norm_one_zero hM hR
  have htr : traceFunction figureEightMeridian (characterMapB (rep ε M)) =
      (M : ℂ) + (M : ℂ)⁻¹ := by
    simp [traceFunction, characterMapB, character, figureEightMeridian, (rep_spec hM hR).1,
      coe_normA, Matrix.trace_fin_two]
  have hD : traceFunction figureEightMeridian (characterMapB (rep ε M)) ^ 2 - 4 =
      ((M : ℂ) - (M : ℂ)⁻¹) ^ 2 := by
    rw [htr]
    linear_combination 4 * mul_inv_cancel₀ hM
  refine ⟨by rw [hD]; exact pow_ne_zero 2 hne, ?_⟩
  rw [hD]
  simp only [traceFunction, characterMapB, character, map_mul, map_inv, rep_longitude hM hR,
    figureEightMeridian, (rep_spec hM hR).1]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_normA,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, h10]
  linear_combination ((M : ℂ) - (M : ℂ)⁻¹) * hd

/-- If the fraction `f / g` represents the quotient, its value at the parabolic character of a
branch is the limit along this branch. -/
theorem eq_mul_of_quotient {ε : ℝ} (hε : ε ^ 2 = 1) {f g : characterSet FigureEightGroup → ℂ}
    (hf : f ∈ characterCoordinateRing FigureEightGroup)
    (hg : g ∈ characterCoordinateRing FigureEightGroup)
    (h : ∀ χ, g χ * (traceFunction (figureEightMeridian * figureEightLongitude) χ -
        traceFunction (figureEightMeridian * figureEightLongitude⁻¹) χ) =
      f χ * (traceFunction figureEightMeridian χ ^ 2 - 4)) :
    f (characterMapB (rep ε 1)) = g (characterMapB (rep ε 1)) * (-2 * (2 * root ε 1 - 1)) := by
  let P : ℝ → ℂ := fun M =>
    -(((M : ℂ) + (M : ℂ)⁻¹) * (2 * root ε M - ((M : ℂ) ^ 2 + 1 - (M : ℂ)⁻¹ ^ 2)))
  have hP : ContinuousAt P 1 := by
    have := continuousAt_root ε
    fun_prop (disch := norm_num)
  have key : (fun M : ℝ => g (characterMapB (rep ε M)) * P M) =ᶠ[𝓝[>] 1]
      fun M => f (characterMapB (rep ε M)) := by
    filter_upwards [eventually_quotient_rep hε] with M ⟨hD, hN⟩
    refine mul_right_cancel₀ hD ?_
    rw [← h, hN, mul_assoc]
  have := tendsto_nhds_unique (((continuousAt_regular hε hf).tendsto.mono_left
    nhdsWithin_le_nhds)) ((((continuousAt_regular hε hg).mul hP).tendsto.mono_left
      nhdsWithin_le_nhds).congr' key)
  rw [this, Pi.mul_apply]
  simp only [P, Complex.ofReal_one, inv_one, one_pow]
  ring

/-- If the fraction `f / g` represents the quotient and its terms do not tell the two parabolic
characters apart, then `g` vanishes there. -/
theorem eq_zero_of_quotient {f g : characterSet FigureEightGroup → ℂ}
    (hf : f ∈ characterCoordinateRing FigureEightGroup)
    (hg : g ∈ characterCoordinateRing FigureEightGroup)
    (h : ∀ χ, g χ * (traceFunction (figureEightMeridian * figureEightLongitude) χ -
        traceFunction (figureEightMeridian * figureEightLongitude⁻¹) χ) =
      f χ * (traceFunction figureEightMeridian χ ^ 2 - 4))
    (hf' : f (characterMapB (rep 1 1)) = f (characterMapB (rep (-1) 1)))
    (hg' : g (characterMapB (rep 1 1)) = g (characterMapB (rep (-1) 1))) :
    g (characterMapB (rep 1 1)) = 0 := by
  have h₁ := eq_mul_of_quotient (ε := 1) (by norm_num) hf hg h
  have h₂ := eq_mul_of_quotient (ε := -1) (by norm_num) hf hg h
  rw [← hf', ← hg', h₁] at h₂
  have h₃ : g (characterMapB (rep 1 1)) * (root 1 1 - root (-1) 1) = 0 := by
    linear_combination (-1 / 4 : ℂ) * h₂
  refine (mul_eq_zero.1 h₃).resolve_right fun e => ?_
  have e' := congrArg Complex.im (sub_eq_zero.1 e)
  simp [root] at e'
  have h3 : 0 < Real.sqrt (4 - 1) := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The group of the figure-eight knot maps to the presented group so that the meridian and the
longitude go to those of the presentation, up to inversion. -/
theorem exists_hom_figureEightGroup {x : Knot.figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup Knot.figureEight.toSphere.complement x}
    (hp : Knot.IsPeripheralPair Knot.figureEight.toSphere μ ℓ) :
    ∃ θ : FundamentalGroup Knot.figureEight.toSphere.complement x →* FigureEightGroup,
      (θ μ = figureEightMeridian ∨ θ μ = figureEightMeridian⁻¹) ∧
        (θ ℓ = figureEightLongitude ∨ θ ℓ = figureEightLongitude⁻¹) := by
  obtain ⟨j, hjμ, hjℓ⟩ := Knot.FigureEightSurface.exists_mulEquiv_of_isPeripheralPair hp
  have hrel : (PresentedGroup.of 0 : FigureEightGroup)⁻¹ * PresentedGroup.of 1 *
      PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 =
      PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 := by
    rw [figureEight_rel]
    group
  let φ := FigureEightPresentation.lift (PresentedGroup.of 0 : FigureEightGroup)
    (PresentedGroup.of 1) hrel
  have ha : φ FigureEightPresentation.a = figureEightMeridian :=
    FigureEightPresentation.lift_a _ _ _
  have hb : φ FigureEightPresentation.b = PresentedGroup.of 1 :=
    FigureEightPresentation.lift_b _ _ _
  have hl : φ FigureEightPresentation.longitude = figureEightLongitude := by
    simp only [FigureEightPresentation.longitude, map_mul, map_inv, ha, hb]
    rfl
  refine ⟨φ.comp j.toMonoidHom, ?_, ?_⟩
  · rcases hjμ with h | h
    · exact .inl ((congrArg φ h).trans ha)
    · exact .inr ((congrArg φ h).trans ((map_inv φ _).trans (congrArg _ ha)))
  · rcases hjℓ with h | h
    · exact .inl ((congrArg φ h).trans hl)
    · exact .inr ((congrArg φ h).trans ((map_inv φ _).trans (congrArg _ hl)))

/-- The two parabolic characters agree on the boundary torus. -/
theorem restrict_rep_eq (κ : Multiplicative ℤ × Multiplicative ℤ →* FigureEightGroup)
    (hm : κ (Multiplicative.ofAdd 1, 1) = figureEightMeridian ∨
      κ (Multiplicative.ofAdd 1, 1) = figureEightMeridian⁻¹)
    (hl : κ (1, Multiplicative.ofAdd 1) = figureEightLongitude ∨
      κ (1, Multiplicative.ofAdd 1) = figureEightLongitude⁻¹) :
    characterSetRestrict κ (characterMapB (rep 1 1)) =
      characterSetRestrict κ (characterMapB (rep (-1) 1)) := by
  refine Subtype.ext (funext fun ⟨a, b⟩ => ?_)
  have hab : κ (a, b) = κ (Multiplicative.ofAdd 1, 1) ^ a.toAdd *
      κ (1, Multiplicative.ofAdd 1) ^ b.toAdd := by
    rw [← map_zpow, ← map_zpow, ← map_mul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [← ofAdd_zsmul]
  obtain ⟨c, d, h⟩ : ∃ c d : ℤ,
      κ (a, b) = figureEightMeridian ^ c * figureEightLongitude ^ d := by
    rw [hab]
    rcases hm with h | h <;> rcases hl with h' | h' <;> rw [h, h']
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, -b.toAdd, by rw [inv_zpow']⟩
    · exact ⟨-a.toAdd, _, by rw [inv_zpow']⟩
    · exact ⟨-a.toAdd, -b.toAdd, by rw [inv_zpow', inv_zpow']⟩
  rw [characterSetRestrict_apply, characterSetRestrict_apply, h]
  exact (trace_boundary_one (by norm_num) c d).trans (trace_boundary_one (by norm_num) c d).symm

/-- Inverse elements have the same trace. -/
theorem traceFunction_inv {G : Type*} [Group G] (g : G) :
    traceFunction g⁻¹ = traceFunction g := by
  funext ⟨_, ρ, rfl⟩
  simp [traceFunction, character, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

/-- The traces of `a⁻¹ b` and `a b⁻¹` agree. -/
theorem traceFunction_inv_mul {G : Type*} [Group G] (a b : G) :
    traceFunction (a⁻¹ * b) = traceFunction (a * b⁻¹) := by
  rw [← traceFunction_inv, mul_inv_rev, inv_inv]
  funext ⟨_, ρ, rfl⟩
  simp only [traceFunction, character, map_mul, Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.trace_mul_comm _ _

/-- **A point of the boundary where the quotient has no value.** For the figure-eight knot, some
point `ψ` of the image of the characters of the knot group among those of the boundary torus has
the following property: if regular functions `f` and `g` satisfy `F = f / g` on the image, that is
`g (tr (m l) - tr (m l⁻¹)) = f (tr m ^ 2 - 4)`, then `g` vanishes at `ψ`. -/
theorem exists_pole_figureEight {x : Knot.figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup Knot.figureEight.toSphere.complement x}
    (hp : Knot.IsPeripheralPair Knot.figureEight.toSphere μ ℓ) :
    ∃ ψ ∈ Set.range (characterSetRestrict (Knot.restrictionMorphism.peripheralHom hp)),
      ∀ f ∈ characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
      ∀ g ∈ characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
        (∀ φ ∈ Set.range (characterSetRestrict (Knot.restrictionMorphism.peripheralHom hp)),
          g φ * (traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) φ -
              traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)) φ) =
            f φ * (traceFunction (Multiplicative.ofAdd 1, 1) φ ^ 2 - 4)) →
        g ψ = 0 := by
  obtain ⟨θ, hθμ, hθℓ⟩ := exists_hom_figureEightGroup hp
  let r := Knot.restrictionMorphism.peripheralHom hp
  have hrm : r (Multiplicative.ofAdd 1, 1) = μ :=
    (MonoidHom.noncommCoprod_apply _ _ _ _).trans (by simp)
  have hrl : r (1, Multiplicative.ofAdd 1) = ℓ :=
    (MonoidHom.noncommCoprod_apply _ _ _ _).trans (by simp)
  let κ := θ.comp r
  have hm : κ (Multiplicative.ofAdd 1, 1) = figureEightMeridian ∨
      κ (Multiplicative.ofAdd 1, 1) = figureEightMeridian⁻¹ := by
    simpa only [κ, MonoidHom.comp_apply, hrm] using hθμ
  have hl : κ (1, Multiplicative.ofAdd 1) = figureEightLongitude ∨
      κ (1, Multiplicative.ofAdd 1) = figureEightLongitude⁻¹ := by
    simpa only [κ, MonoidHom.comp_apply, hrl] using hθℓ
  have hκ : ∀ χ, characterSetRestrict κ χ ∈ Set.range (characterSetRestrict r) := fun χ =>
    ⟨characterSetRestrict θ χ, rfl⟩
  have hres := restrict_rep_eq κ hm hl
  refine ⟨characterSetRestrict κ (characterMapB (rep 1 1)), hκ _, fun f hf g hg h => ?_⟩
  have hml : ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) :
      Multiplicative ℤ × Multiplicative ℤ) =
        (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1) := by simp
  have hml' : ((Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)) :
      Multiplicative ℤ × Multiplicative ℤ) =
        (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1)⁻¹ := by simp
  -- the traces on the boundary are those of the presented group, up to one sign
  obtain ⟨σ, hσ, hN, hD⟩ : ∃ σ : ℂ, σ * σ = 1 ∧
      (∀ χ, traceFunction (κ ((Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1))) χ -
          traceFunction (κ ((Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1)⁻¹)) χ =
        σ * (traceFunction (figureEightMeridian * figureEightLongitude) χ -
          traceFunction (figureEightMeridian * figureEightLongitude⁻¹) χ)) ∧
      ∀ χ, traceFunction (κ (Multiplicative.ofAdd 1, 1)) χ =
        traceFunction figureEightMeridian χ := by
    simp only [map_mul, map_inv]
    rcases hm with h | h <;> rcases hl with h' | h' <;> rw [h, h']
    · exact ⟨1, one_mul 1, fun χ => (one_mul _).symm, fun χ => rfl⟩
    · exact ⟨-1, by norm_num, fun χ => by rw [inv_inv]; ring, fun χ => rfl⟩
    · exact ⟨-1, by norm_num, fun χ => by
        rw [traceFunction_inv_mul, traceFunction_inv_mul, inv_inv]; ring,
        congrFun (traceFunction_inv _)⟩
    · exact ⟨1, one_mul 1, fun χ => by
        rw [traceFunction_inv_mul, traceFunction_inv_mul, inv_inv, one_mul],
        congrFun (traceFunction_inv _)⟩
  have hf' := comp_characterSetRestrict_mem κ ⟨f, hf⟩
  have hg' := comp_characterSetRestrict_mem κ ⟨g, hg⟩
  refine eq_zero_of_quotient (f := σ • (f ∘ characterSetRestrict κ)) (Subalgebra.smul_mem _ hf' σ)
    hg' (fun χ => ?_) (congrArg (fun z => σ * f z) hres) (congrArg g hres)
  have h₁ := h _ (hκ χ)
  rw [hml, hml'] at h₁
  change g (characterSetRestrict κ χ) * (traceFunction (κ _) χ - traceFunction (κ _) χ) =
    f (characterSetRestrict κ χ) * (traceFunction (κ _) χ ^ 2 - 4) at h₁
  rw [hN, hD] at h₁
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination σ * h₁ - g (characterSetRestrict κ χ) *
    (traceFunction (figureEightMeridian * figureEightLongitude) χ -
      traceFunction (figureEightMeridian * figureEightLongitude⁻¹) χ) * hσ

/-- **The claim of the preprint, as we read and formalise it, fails in Lean.** In this reading, it is
not true that, for every two-bridge knot, the quotient `F` of `tr (m l) - tr (m l⁻¹)` by
`tr m ^ 2 - 4` is regular on the image of the characters of the knot group among those of the
boundary torus, that is, near each point `ψ` of the image it is a fraction `f / g` of regular
functions with `g ψ ≠ 0`. -/
theorem not_regular_on_boundary_image :
    ¬ ∀ (p : ℕ) (m : ℤ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      Knot.IsTwoBridge p m K → ∀ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x)
        (h : Knot.IsPeripheralPair K μ ℓ),
      ∀ ψ ∈ Set.range (characterSetRestrict (Knot.restrictionMorphism.peripheralHom h)),
        ∃ f ∈ characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
        ∃ g ∈ characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ), g ψ ≠ 0 ∧
          ∀ φ ∈ Set.range (characterSetRestrict (Knot.restrictionMorphism.peripheralHom h)),
            g φ * (traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) φ -
                traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)) φ) =
              f φ * (traceFunction (Multiplicative.ofAdd 1, 1) φ ^ 2 - 4) := by
  intro H
  obtain ⟨p, m, hK⟩ := exists_isTwoBridge_figureEight
  obtain ⟨x, μ, ℓ, hp⟩ := Knot.exists_basePoint_isPeripheralPair Knot.figureEight.toSphere
  obtain ⟨ψ, hψ, hpole⟩ := exists_pole_figureEight hp
  obtain ⟨f, hf, g, hg, hne, h⟩ := H p m _ hK x μ ℓ hp ψ hψ
  exact hne (hpole f hf g hg h)

/-- For the figure-eight knot no regular function `G` on the characters of the boundary torus
satisfies `(tr m ^ 2 - 4) G = tr (m l) - tr (m l⁻¹)` on the image of the characters of the knot
group. -/
theorem not_exists_regular_boundary_quotient {x : Knot.figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup Knot.figureEight.toSphere.complement x}
    (hp : Knot.IsPeripheralPair Knot.figureEight.toSphere μ ℓ) :
    ¬ ∃ G ∈ characterCoordinateRing (Multiplicative ℤ × Multiplicative ℤ),
      ∀ φ ∈ Set.range (characterSetRestrict (Knot.restrictionMorphism.peripheralHom hp)),
        (traceFunction (Multiplicative.ofAdd 1, 1) φ ^ 2 - 4) * G φ =
          traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) φ -
            traceFunction (Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)) φ := by
  rintro ⟨G, hG, h⟩
  obtain ⟨ψ, -, hpole⟩ := exists_pole_figureEight hp
  refine one_ne_zero (α := ℂ) (hpole G hG 1 (one_mem _) fun φ hφ => ?_)
  rw [← h φ hφ, Pi.one_apply, one_mul, mul_comm]

end FurtherProofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
