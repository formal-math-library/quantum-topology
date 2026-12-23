/-
Frames of two tori are trivialisations over two totally real submanifolds.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Published2.TotallyRealFrame

/-!
# Frames of two tori

The proofs on coherent orientations put complex linear frames along the two tori of a Heegaard
diagram that differ by rotations at the common points.  They are defined on the whole manifold, but
only their values on the tori matter.  There they are the official trivialisations over totally real
submanifolds, for the multiplication by `i` in the charts.

## Main results

* `Published2.Links.TotallyRealFrame.exists_framedTori_iff`: the two notions agree.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open Published2.TotallyRealFrame (IsFrame)
open scoped Manifold ContDiff

namespace Published2.Links.TotallyRealFrame

variable {d : ℕ}

/-- A real linear map that commutes with the multiplication by `i` is complex linear. -/
theorem exists_restrictScalars_eq {f : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : ∀ v, f (Complex.I • v) = Complex.I • f v) :
    ∃ g : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), g.restrictScalars ℝ = f :=
  ⟨{ toFun := f
     map_add' := map_add f
     map_smul' := fun c v => by
      have h (w : Fin d → ℂ) : c • w = c.re • w + c.im • Complex.I • w := by
        conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
        simp only [Complex.coe_smul]
      rw [h v, map_add, map_smul, map_smul, hf]
      exact (h _).symm
     cont := f.continuous }, rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- **The frames of two tori** are the official trivialisations over totally real submanifolds: maps
with given values along the two sets, and given angles, come from frames of the two tori exactly
when the values are such trivialisations and differ at the common points by the rotations through
the angles, none of which is a multiple of `π`. -/
theorem exists_framedTori_iff {Φ₀ Φ₁ : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : X → Fin d → ℝ} :
    (∃ F : FramedTori (d := d) Tα Tβ, (∀ x ∈ Tβ, (F.frameβ x).restrictScalars ℝ = Φ₀ x) ∧
      (∀ x ∈ Tα, (F.frameα x).restrictScalars ℝ = Φ₁ x) ∧ F.angle = θ) ↔
        IsFrame (fun _ => Gauge.mulI d) Tβ Φ₀ ∧ IsFrame (fun _ => Gauge.mulI d) Tα Φ₁ ∧
          ∀ x ∈ Tβ ∩ Tα, (∀ v, Φ₁ x v = Φ₀ x fun k => Complex.exp (θ x k * Complex.I) * v k) ∧
            ∀ (k : Fin d) (n : ℤ), θ x k ≠ n * Real.pi := by
  constructor
  · rintro ⟨F, h₀, h₁, rfl⟩
    refine ⟨⟨fun x hx => ?_, fun x hx v => ?_, fun x hx => ?_, fun c s hc hs v => ?_⟩,
      ⟨fun x hx => ?_, fun x hx v => ?_, fun x hx => ?_, fun c s hc hs v => ?_⟩,
      fun x hx => ⟨fun v => ?_, F.isGeneric x hx.symm⟩⟩
    · exact h₀ x hx ▸ F.bijective_β x hx
    · rw [← h₀ x hx]
      exact map_smul (F.frameβ x) _ v
    · exact h₀ x hx ▸ F.image_β x hx
    · refine (F.smooth_β c s hc hs v).congr fun t ht => ?_
      rw [← h₀ _ (hs ht)]
      rfl
    · exact h₁ x hx ▸ F.bijective_α x hx
    · rw [← h₁ x hx]
      exact map_smul (F.frameα x) _ v
    · exact h₁ x hx ▸ F.image_α x hx
    · refine (F.smooth_α c s hc hs v).congr fun t ht => ?_
      rw [← h₁ _ (hs ht)]
      rfl
    · rw [← h₀ x hx.1, ← h₁ x hx.2]
      refine (F.rotation x hx.symm v).trans ?_
      simp
  · rintro ⟨h₀, h₁, h⟩
    have key : ∀ {T : Set X} {Φ : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        IsFrame (fun _ => Gauge.mulI d) T Φ → ∀ x, ∃ g : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
          x ∈ T → g.restrictScalars ℝ = Φ x := fun {T Φ} hΦ x => by
      by_cases hx : x ∈ T
      · obtain ⟨g, hg⟩ := exists_restrictScalars_eq (hΦ.map_I_smul x hx)
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose gβ hβ using key h₀
    choose gα hα using key h₁
    have hβ' : ∀ x ∈ Tβ, ∀ v, gβ x v = Φ₀ x v := fun x hx v => DFunLike.congr_fun (hβ x hx) v
    have hα' : ∀ x ∈ Tα, ∀ v, gα x v = Φ₁ x v := fun x hx v => DFunLike.congr_fun (hα x hx) v
    refine ⟨⟨gα, gβ, θ, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun c s hc hs v => ?_, fun c s hc hs v => ?_, fun x hx => (h x hx.symm).2,
      fun x hx v => ?_⟩, hβ, hα, rfl⟩
    · exact (funext (hα' x hx) : ⇑(gα x) = Φ₁ x) ▸ h₁.bijective x hx
    · exact (funext (hβ' x hx) : ⇑(gβ x) = Φ₀ x) ▸ h₀.bijective x hx
    · exact (funext (hα' x hx) : ⇑(gα x) = Φ₁ x) ▸ h₁.image_realVectors x hx
    · exact (funext (hβ' x hx) : ⇑(gβ x) = Φ₀ x) ▸ h₀.image_realVectors x hx
    · refine (h₁.contMDiffOn c s hc hs v).congr fun t ht => ?_
      rw [hα' _ (hs ht)]
    · refine (h₀.contMDiffOn c s hc hs v).congr fun t ht => ?_
      rw [hβ' _ (hs ht)]
    · rw [hα' x hx.1, hβ' x hx.2, (h x hx.symm).1]
      simp

end Published2.Links.TotallyRealFrame
