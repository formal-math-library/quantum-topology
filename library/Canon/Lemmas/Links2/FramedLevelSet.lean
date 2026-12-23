import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Published2.FramedLevelSet.NormalFrame

/-!
# Normal framings of level sets

The normal framing of a regular level set is inverse to the derivative. As an example, the two
points of the line with `x ^ 2 = 1` have a framing, and `x ^ 2 - 1` gives them the normal vectors
`x / 2`.
-/

namespace Published2.FramedLevelSet

section

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The normal framing is inverse to the derivative on the normal space. -/
theorem normalFrame_symm_apply {f : V → W} {x : V} (h : Function.Surjective (fderiv ℝ f x))
    (v : (fderiv ℝ f x).kerᗮ) : (normalFrame f x h).symm v = fderiv ℝ f x v := by
  rw [normalFrame, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply]
  rfl

/-- A vector of the normal space belongs to its derivative. -/
theorem normalFrame_fderiv {f : V → W} {x : V} (h : Function.Surjective (fderiv ℝ f x)) {v : V}
    (hv : v ∈ (fderiv ℝ f x).kerᗮ) : (normalFrame f x h (fderiv ℝ f x v) : V) = v := by
  rw [← normalFrame_symm_apply h ⟨v, hv⟩, LinearEquiv.apply_symm_apply]

end

section Pair

open HigherBord HigherTangle

open scoped ContDiff

/-- The derivative of a function on the line with values in `ℝ¹`. -/
theorem fderiv_fin_one {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) (y : ℝ) :
    fderiv ℝ (fun (x : ℝ) (_ : Fin 1) => g x) x y = fun _ => y * g' := by
  have h₁ := map_smul (fderiv ℝ (fun (x : ℝ) (_ : Fin 1) => g x) x) y (1 : ℝ)
  rw [smul_eq_mul, mul_one, fderiv_apply_one_eq_deriv, (hasDerivAt_pi.2 fun _ => h).deriv] at h₁
  exact h₁

theorem surjective_fderiv_fin_one {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) (h' : g' ≠ 0) :
    Function.Surjective (fderiv ℝ (fun (x : ℝ) (_ : Fin 1) => g x) x) := fun y =>
  ⟨y 0 / g', by
    rw [fderiv_fin_one h]
    ext i
    rw [Subsingleton.elim i 0, div_mul_cancel₀ _ h']⟩

/-- The normal vector of a point of the line that is cut out by a function. -/
theorem normalFrame_fin_one {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) (h' : g' ≠ 0)
    (h'' : Function.Surjective (fderiv ℝ (fun (x : ℝ) (_ : Fin 1) => g x) x)) (i : Fin 1) :
    (normalFrame (fun (x : ℝ) (_ : Fin 1) => g x) x h'' (Pi.single i 1) : ℝ) = g'⁻¹ := by
  have h₂ : g'⁻¹ ∈ (fderiv ℝ (fun (x : ℝ) (_ : Fin 1) => g x) x).kerᗮ := by
    intro v hv
    have h₃ : (fun _ => v * g' : Fin 1 → ℝ) = 0 := (fderiv_fin_one h v).symm.trans hv
    rw [(mul_eq_zero.1 (congrFun h₃ 0)).resolve_right h', inner_zero_left]
  have h₃ : Pi.single i 1 = (fun _ => g'⁻¹ * g' : Fin 1 → ℝ) := by
    ext j
    simp [Subsingleton.elim j i, h']
  rw [h₃, ← fderiv_fin_one h, normalFrame_fderiv _ h₂]

/-- The two points of the line with `x ^ 2 = 1` have a framing. -/
theorem nonempty_framing_pair :
    Nonempty (Framing (StableFraming.self ℝ) 1 {x : ℝ | x ^ 2 = 1} ⊤) := by
  have hd (x : ℝ) (hx : x ^ 2 = 1) : ((2 : ℕ) : ℝ) * x ^ (2 - 1) ≠ 0 := by
    rintro h
    simp at h
    simp [h] at hx
  have hl (x : ℝ) (hx : x ^ 2 = 1) :
      IsLocalEquation {x : ℝ | x ^ 2 = 1} x fun x (_ : Fin 1) => x ^ 2 - 1 :=
    ⟨contDiff_pi.2 fun _ => by fun_prop,
      surjective_fderiv_fin_one ((hasDerivAt_pow 2 x).sub_const 1) (hd x hx), Set.univ, isOpen_univ,
      trivial, by ext y; simp [funext_iff, sub_eq_zero]⟩
  have h₁ : (1 : ℝ →L[ℝ] ℝ).range = ⊤ := LinearMap.range_id
  refine ⟨Framing.ofEuclidean (fun x hx => ⟨_, hl x hx⟩)
    (fun _ _ => ⟨1, IsStarProjection.one _, by rw [h₁]; simp⟩) continuous_const (fun x => ?_)
    fun _ => h₁⟩
  have h₂ : tangentSpace {x : ℝ | x ^ 2 = 1} (x : ℝ) = ⊥ := by
    rw [tangentSpace_eq_ker (hl x x.2) x.2, Submodule.eq_bot_iff]
    intro v hv
    have h₃ : (fun _ => v * (((2 : ℕ) : ℝ) * (x : ℝ) ^ (2 - 1)) : Fin 1 → ℝ) = 0 :=
      (fderiv_fin_one ((hasDerivAt_pow 2 (x : ℝ)).sub_const 1) v).symm.trans hv
    exact (mul_eq_zero.1 (congrFun h₃ 0)).resolve_right (hd x x.2)
  rw [h₂, Submodule.bot_orthogonal_eq_top]
  exact h₁

end Pair

end Published2.FramedLevelSet
