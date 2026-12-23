/-
Lines of two degrees as quotients of the Kauffman category.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusionRanks
import Canon.Lemmas.KazhdanWenzl.SmallQuotients

/-!
# Lines of two degrees as quotients of the Kauffman category

* `FurtherTheory.AssociatedFusion.exists_marked_invertible`: a quotient with an invertible generator
  is labelled by the empty diagram and the one box.
* `FurtherTheory.AssociatedFusion.isKauffmanQuotient_lines`: lines of two degrees with
  self-braiding `ξ` are the quotient with kink value `ξ⁻¹` and loop value `ξ ^ 2`.
* `FurtherTheory.AssociatedFusion.inv_kink_lines`: they are no quotient of another kink value.
* `FurtherTheory.AssociatedFusion.pow_three_of_sub_inv_eq_I`: the skein parameters `q` of the line
  with self-braiding `i`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe v u

/-- An invertible generator is the one box of two labels. -/
theorem exists_marked_invertible {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    [IsSemisimple D] [IsTensor ℂ D] {V : D} {z r d : ℂ} (h : IsKauffmanQuotient ℂ V z r d)
    (hVV : Nonempty (V ⊗ V ≅ 𝟙_ D)) : HasMarkedLabels {⊥, oneBox} V := by
  classical
  obtain ⟨X, hXV, hX2, hX, hall⟩ :=
    h.exists_rankOne_of_iso hVV (RingEquiv.refl (GrothendieckRing D)) (Set.image_id _)
  obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_mk_eq ℂ hXV
  let L : YoungDiagram → D := fun μ => if μ = oneBox then X else 𝟙_ D
  have h0 : (⊥ : YoungDiagram) ≠ oneBox := fun h' => absurd (congrArg YoungDiagram.card h')
    (by rw [YoungDiagram.card_bot]; decide)
  exact ⟨L, isBoxRuleLabelling_rankOne (k := ℂ) hX2 hX hall L (if_neg h0) (if_pos rfl),
    ⟨eqToIso (if_pos rfl) ≪≫ e.symm⟩⟩

/-- Lines of two degrees with self-braiding `ξ` form the quotient at `z` with
`z (1 - ξ²) = ξ - ξ⁻¹`, kink value `ξ⁻¹` and loop value `ξ²`. -/
theorem isKauffmanQuotient_lines (ξ : ℂˣ) (hξ : ξ ^ 4 = 1) {z : ℂ}
    (hz : z * (1 - (ξ : ℂ) ^ 2) = (ξ : ℂ) - (ξ : ℂ)⁻¹) : IsKauffmanQuotient ℂ
    (AbelianCocycleCategory.delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
      (Multiplicative.ofAdd (1 : ZMod 2))) z (ξ : ℂ)⁻¹ ((ξ : ℂ) ^ 2) := by
  have := SmallQuotient.isFusion (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
  let ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
  let o : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) o o
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)
  refine isKauffmanQuotient_rankOne (k := ℂ) (C := VecG ℂ ω) (X := VecG.single ℂ ω o)
    ⟨e ≪≫ eqToIso (congrArg (VecG.single ℂ ω) (by decide)) ≪≫ u.symm⟩
    ⟨fun i => absurd (VecG.single_iso_iff.1 ⟨u.symm ≪≫ i⟩) (by decide)⟩
    (fun Y hY => by
      have : Simple (C := VecG ℂ ω) Y := hY
      obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple (k := ℂ) (ω := ω) Y
      obtain h1 | h1 : Y.deg i = 1 ∨ Y.deg i = o := by
        generalize Y.deg i = a
        revert a
        decide
      · exact Or.inl ⟨(asIso (VecG.incl Y i)).symm ≪≫ eqToIso (congrArg (VecG.single ℂ ω) h1) ≪≫
          u.symm⟩
      · exact Or.inr ⟨(asIso (VecG.incl Y i)).symm ≪≫ eqToIso (congrArg (VecG.single ℂ ω) h1)⟩)
    ?_ hz
  refine VecG.hom_ext (k := ℂ) ?_
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  exact (congrArg Units.val (pow_one ξ)).trans
    ((mul_one (ξ : ℂ)).symm.trans (congrArg ((ξ : ℂ) * ·) (Matrix.one_apply_eq _).symm))

/-- A solution of `q - q⁻¹ = i`. -/
theorem exists_sub_inv_eq_I : ∃ q : ℂ, q - q⁻¹ = Complex.I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set q : ℂ := (Complex.I + (Real.sqrt 3 : ℝ)) / 2 with hq
  have h : q ^ 2 = Complex.I * q + 1 := by
    rw [hq]; linear_combination (1 / 4 : ℂ) * h3 - (1 / 4 : ℂ) * Complex.I_sq
  have h0 : q ≠ 0 := fun e => by simp [e] at h
  exact ⟨q, mul_right_cancel₀ h0 (by rw [sub_mul, inv_mul_cancel₀ h0]; linear_combination h)⟩

/-- The solutions of `q - q⁻¹ = i` are the roots of unity with `q ^ 3 = i`, other than `-i`. -/
theorem pow_three_of_sub_inv_eq_I {q : ℂ} (hz : q - q⁻¹ = Complex.I) :
    q ^ 3 = Complex.I ∧ IsPrimitiveRoot (q ^ 2) 6 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hq0 : q ≠ 0 := fun e => hI0 (by rw [← hz, e, inv_zero, sub_zero])
  have h2 : q ^ 2 = Complex.I * q + 1 := by
    linear_combination q * hz + mul_inv_cancel₀ hq0
  have h3 : q ^ 3 = Complex.I := by
    linear_combination (q + Complex.I) * h2 + q * hI
  refine ⟨h3, ?_⟩
  rw [IsPrimitiveRoot.iff (by norm_num)]
  refine ⟨?_, fun m hm hm6 e => ?_⟩
  · rw [← pow_mul, show 2 * 6 = 3 * 4 from rfl, pow_mul, h3, Complex.I_pow_four]
  · have hne : q ^ 2 ≠ 1 := fun e2 => by
      have : Complex.I * q = 0 := by linear_combination e2 - h2
      exact mul_ne_zero hI0 hq0 this
    have hthree : (q ^ 2) ^ 3 = -1 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, h3, hI]
    have htwo : (q ^ 2) ^ 2 ≠ 1 := fun e2 => by
      have hq : q = -Complex.I := by
        linear_combination -(Complex.I : ℂ) * e2 + Complex.I * q * h3 + q * hI
      rw [hq] at hz
      simp at hz
      exact hI0 (by linear_combination (1 / 3 : ℂ) * (-hz))
    interval_cases m
    · exact hne (by rwa [pow_one] at e)
    · exact htwo e
    · rw [hthree] at e; norm_num at e
    · exact htwo (by linear_combination (q ^ 2 - 1) * (q ^ 2 * hthree - e))
    · exact hne (by linear_combination q ^ 2 * ((q ^ 2) ^ 2 * hthree - e) - hthree)

/-- A line with self-braiding `ξ` generates no quotient of another kink value than `ξ⁻¹`. -/
theorem inv_kink_lines (ξ : ℂˣ) (hξ : ξ ^ 4 = 1) {z r d : ℂ} (hK : IsKauffmanQuotient ℂ
    (AbelianCocycleCategory.delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
      (Multiplicative.ofAdd (1 : ZMod 2))) z r d) : r⁻¹ = ξ := by
  obtain ⟨p, -, h, -⟩ := hK.exists_pairing
  have hb : (β_ (AbelianCocycleCategory.delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
      (Multiplicative.ofAdd (1 : ZMod 2))) (AbelianCocycleCategory.delta
      (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
      (Multiplicative.ofAdd (1 : ZMod 2)))).hom = (ξ : ℂ) • 𝟙 _ := by
    refine VecG.hom_ext (k := ℂ) ?_
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    exact (congrArg Units.val (pow_one ξ)).trans
      ((mul_one (ξ : ℂ)).symm.trans (congrArg ((ξ : ℂ) * ·) (Matrix.one_apply_eq _).symm))
  rw [hb, Linear.comp_smul, Category.comp_id] at h
  let := p
  refine (smul_left_injective ℂ (Semisimple.coevaluation_ne_zero _ _ fun h0 => ?_) h).symm
  exact one_ne_zero (α := ℂ) ((Matrix.one_apply_eq (PUnit.unit : PUnit.{1})).symm.trans
    (congrArg (fun w => VecG.mat (k := ℂ) w PUnit.unit PUnit.unit) h0))

end FurtherTheory.AssociatedFusion
