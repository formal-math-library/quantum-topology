import Canon.Lemmas.FurtherNotions.WebsterWilliamson.FibrewiseRetract
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Closure

/-!
# The closed braid over the isometries of its closing strands

The space of a closed braid is a trivial bundle over the space of the isometries of its closing
strands. The fibre consists of the absolute values of the closing numbers.
-/

open WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The closing numbers are multiplied by positive numbers. -/
def stretch (y : ClosedCoordinates w) (l : Fin n → ℝ) : ClosedCoordinates w :=
  (y.1, fun q ↦ y.2 q * Units.mk0 (Real.exp (l q) : ℂ) (by simp))

/-- The numbers of the strands commute with the stretching. -/
theorem stretch_smul (t : torus w) (y : ClosedCoordinates w) (l : Fin n → ℝ) :
    stretch (t • y) l = t • stretch y l :=
  Prod.ext rfl (funext fun q ↦ by
    change t.1 (Fin.last _) q * y.2 q / t.1 0 q * _ = t.1 (Fin.last _) q * (y.2 q * _) / t.1 0 q
    rw [div_mul_eq_mul_div, mul_assoc])

/-- The stretching does not change the isometries of the closing strands. -/
theorem isometry_stretch (y : ClosedCoordinates w) (l : Fin n → ℝ) (q : Fin n) :
    (stretch y l).isometry q = y.isometry q := by
  have h : phase ((stretch y l).2 q) = phase (y.2 q) := by
    refine (phase_mul _ _).trans (mul_eq_left.2 (Circle.ext ?_))
    change ((‖(Real.exp (l q) : ℂ)‖⁻¹ : ℝ) : ℂ) * (Real.exp (l q) : ℂ) = 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.exp_ne_zero _), Complex.ofReal_one]
  rw [ClosedCoordinates.isometry, ClosedCoordinates.isometry, h]
  rfl

/-- The stretching multiplies the absolute values. -/
theorem size_stretch (y : ClosedCoordinates w) (l : Fin n → ℝ) (q : Fin n) :
    (stretch y l).size q = Real.exp (l q) * y.size q := by
  change ‖(y.2 q : ℂ) * (Real.exp (l q) : ℂ)‖ * ‖y.1.first q‖ / ‖(y.1.2 q).1‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ClosedCoordinates.size]
  ring

/-- The stretching is continuous. -/
theorem continuous_stretch :
    Continuous fun p : ClosedCoordinates w × (Fin n → ℝ) ↦ stretch p.1 p.2 := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun q ↦
    Units.isEmbedding_val₀.continuous_iff.2 ?_)
  exact (Units.continuous_val.comp ((continuous_apply q).comp
    (continuous_snd.comp continuous_fst))).mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_apply q).comp continuous_snd)))

variable (w) in
/-- The space of a closed braid is a fibrewise retract over the isometries of its closing
strands. -/
theorem isFibrewiseRetract_isometries : IsFibrewiseRetract (ClosedBraid.isometries w) := by
  obtain ⟨s, hs, hs'⟩ := ClosedBraid.exists_section (w := w)
  let f (p : ClosedBraid w × (Fin n → ℝ)) : ClosedBraid w := Quotient.map (stretch · p.2) (by
    rintro _ y ⟨t, rfl⟩
    exact ⟨t, (stretch_smul t y p.2).symm⟩) p.1
  have hf : Continuous f :=
    (ClosedBraid.isOpenQuotientMap_mk.prodMap .id).isQuotientMap.continuous_iff.2
      (ClosedBraid.mk.continuous.comp continuous_stretch)
  have h₁ (y : ClosedBraid w) (l : Fin n → ℝ) :
      ClosedBraid.isometries w (f (y, l)) = ClosedBraid.isometries w y := by
    obtain ⟨y, rfl⟩ := ClosedBraid.isOpenQuotientMap_mk.surjective y
    exact ClosedBraid.isometries_mk_eq (y := stretch y l) rfl (funext (isometry_stretch y l))
  have h₂ (y : ClosedBraid w) (l : Fin n → ℝ) (q : Fin n) :
      (f (y, l)).size q = Real.exp (l q) * y.size q := by
    obtain ⟨y, rfl⟩ := ClosedBraid.isOpenQuotientMap_mk.surjective y
    exact size_stretch y l q
  have h₃ (y : ClosedBraid w) (q : Fin n) : 0 < y.size q := by
    obtain ⟨y, rfl⟩ := ClosedBraid.isOpenQuotientMap_mk.surjective y
    exact y.size_pos q
  refine ⟨Fin n → ℝ, inferInstance, inferInstance, Set.univ, fun p ↦ f (s p.1, p.2),
    ⟨fun y q ↦ Real.log (y.size q), continuous_pi fun q ↦
      ((continuous_apply q).comp ClosedBraid.size.continuous).log fun y ↦ (h₃ y q).ne'⟩,
    isOpen_univ, (hf.comp (by fun_prop)).continuousOn, fun p _ ↦ (h₁ _ _).trans (hs _),
    fun y ↦ ⟨trivial, ClosedBraid.ext ((h₁ _ _).trans (hs _)) (funext fun q ↦ ?_)⟩⟩
  have h₄ : (s (ClosedBraid.isometries w y)).size q = 1 :=
    congrFun (hs' y ▸ ClosedBraid.size_contract_one y) q
  rw [h₂, h₄, mul_one]
  exact Real.exp_log (h₃ y q)

end FurtherNotions.WebsterWilliamson
