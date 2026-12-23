/-
The values of the families of almost complex structures over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming

/-!
# The values of families over the triangle

The proofs treat the families of nearly symmetric structures over the triangle as the smooth maps
whose value at each point lies in a closed set, `FloerAnalysis.triangleValues`, and that tame a
form.  This is the official notion `FloerAnalysis.IsTriangleFamily`.

## Main results

* `Published2.Links.TriangleFamily.isTriangleFamily_iff`: the families are the smooth tame maps with
  these values.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer

namespace Published2.Links.TriangleFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The families over the triangle are the smooth maps with admitted values that tame the form.**
Whether the sets of curves, the marked points, `V` and the metric are data for such families is a
condition of its own. -/
theorem isTriangleFamily_iff : IsTriangleFamily a b c B V g Jab Jbc Jac T J ↔
    (IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g ∧
      IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g) ∧
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (puncturedTriangle ×ˢ Set.univ) ∧
    (∀ z ∈ puncturedTriangle, ∀ x, J z x ∈ triangleValues V Jab Jbc Jac T z x) ∧
    ∀ z ∈ puncturedTriangle, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p w =
          J z (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
        0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  constructor
  · intro h
    have h0 : (0 : ℂ) ∈ puncturedTriangle := ⟨by simp, by simp [Complex.ext_iff]⟩
    have hd := h.2.1 0 h0
    obtain ⟨hQ, hn⟩ := (FloerAnalysis.isTriangleFamily_iff hd.1.1 hd.2.1).1 h
    exact ⟨⟨hd.1.1, hd.2.1⟩, h.1, hQ.2, fun z hz p => (hn z hz).2.2 0 (by simp) p⟩
  · rintro ⟨⟨hab, hbc⟩, hs, hv, ht⟩
    exact (FloerAnalysis.isTriangleFamily_iff hab hbc).2
      ⟨⟨contDiffOn_coefficients_family hs, hv⟩, fun z hz => ⟨⟨fun s _ x v => ((hv z hz x).1 v).1,
        hs.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hz, Set.mem_univ _⟩⟩,
        fun s _ x hx v => ((hv z hz x).1 v).2 hx, fun _ _ => ht z hz⟩⟩

end Published2.Links.TriangleFamily
