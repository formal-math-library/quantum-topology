/-
The open solid torus with its core collapsed to a point.
-/
import Canon.Lemmas.Surface.Circle

/-!
# The open solid torus without its core

The open solid torus `S¹ × ℂ` without its core has an involution that exchanges the two circle
coordinates.  Adding one isolated point instead of the core gives a space that is no solid torus,
with a map of the solid torus onto it that is injective off the core.
-/

namespace Published2.SolidTori

/-- The open solid torus without its core. -/
abbrev Punctured : Type := {p : Circle × ℂ // p.2 ≠ 0}

/-- The exchange of the two circle coordinates, `(z, r w) ↦ (w, r z)`. -/
noncomputable def exchangeCoordinates : Punctured ≃ₜ Punctured :=
  have h (p : Punctured) : (‖p.1.2‖ : ℂ) * p.1.1 ≠ 0 :=
    mul_ne_zero (by simpa using p.2) (Circle.coe_ne_zero _)
  have hinv (p : Punctured) : (⟨(Circle.ofNonzero ⟨(‖p.1.2‖ : ℂ) * p.1.1, h p⟩,
      ‖(‖p.1.2‖ : ℂ) * p.1.1‖ * (Circle.ofNonzero ⟨p.1.2, p.2⟩ : ℂ)), by
        simpa using p.2⟩ : Punctured) = p := by
    have h1 : (‖p.1.2‖ : ℂ) ≠ 0 := by simpa using p.2
    have h2 : ‖(‖p.1.2‖ : ℂ) * p.1.1‖ = ‖p.1.2‖ := by
      rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · show (‖p.1.2‖ : ℂ) * p.1.1 / ‖(‖p.1.2‖ : ℂ) * p.1.1‖ = p.1.1
      rw [h2, mul_div_cancel_left₀ _ h1]
    · show (‖(‖p.1.2‖ : ℂ) * p.1.1‖ : ℂ) * (p.1.2 / ‖p.1.2‖) = p.1.2
      rw [h2, mul_div_cancel₀ _ h1]
  { toFun p := ⟨(Circle.ofNonzero ⟨p.1.2, p.2⟩, ‖p.1.2‖ * p.1.1), h p⟩
    invFun p := ⟨(Circle.ofNonzero ⟨p.1.2, p.2⟩, ‖p.1.2‖ * p.1.1), h p⟩
    left_inv := hinv
    right_inv := hinv
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem exchangeCoordinates_apply (p : Punctured) {z w : Circle} {r : ℝ} (hr : 0 < r)
    (hp : p.1 = (z, (r * w : ℂ))) : (exchangeCoordinates p : Circle × ℂ) = (w, (r * z : ℂ)) := by
  obtain ⟨_, h⟩ := p
  obtain rfl := hp
  have h1 : ‖(r * w : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (r * w : ℂ) / ‖(r * w : ℂ)‖ = w
    rw [h1, mul_div_cancel_left₀ _ h2]
  · show (‖(r * w : ℂ)‖ : ℂ) * z = r * z
    rw [h1]

/-- The points off the core of the solid torus. -/
noncomputable def offCore :
    {x : Circle × ℂ // ∀ (_ : Unit) (z : Circle), (z, (0 : ℂ)) ≠ x} ≃ₜ Punctured :=
  .setCongr (Set.ext fun x => ⟨fun h hx => h () x.1 (Prod.ext rfl hx.symm),
    fun h _ _ hz => h (congrArg Prod.snd hz).symm⟩)

theorem coe_offCore (x : {x : Circle × ℂ // ∀ (_ : Unit) (z : Circle), (z, (0 : ℂ)) ≠ x}) :
    (offCore x : Circle × ℂ) = x := rfl

open Classical in
/-- The map of the solid torus that collapses the core to an isolated point. -/
noncomputable def collapse (p : Circle × ℂ) : Punctured ⊕ Unit :=
  if h : p.2 = 0 then .inr () else .inl ⟨p, h⟩

theorem collapse_core (z : Circle) : collapse (z, 0) = .inr () := dif_pos rfl

theorem collapse_punctured (p : Punctured) : collapse p = .inl p := dif_neg p.2

/-- The collapsed solid torus is no open solid torus. -/
theorem not_injective_collapse : ¬ Function.Injective collapse := fun h => by
  have h1 : (1 : ℂ) = -1 := congrArg (fun p : Circle × ℂ => (p.1 : ℂ))
    (@h (1, 0) (-1, 0) ((collapse_core _).trans (collapse_core _).symm))
  norm_num at h1

end Published2.SolidTori
