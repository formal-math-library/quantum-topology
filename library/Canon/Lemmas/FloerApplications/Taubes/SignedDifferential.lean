/-
The differential of embedded contact homology over the integers adds the signs of the currents.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.ModTwo.Matrix

/-!
# The signed differential of embedded contact homology

For finite counts the coefficients of the differential over the integers are the sums of the signs
of the currents of index one, up to translation. Modulo two it is the differential over the field
with two elements.

## Main results

* `FarFloer.Taubes.differential_single_eq_finsum`: **the coefficients are sums of signs**.
* `FarFloer.Taubes.differential_modTwo`: **the reduction modulo two**.
-/

universe u

open scoped Manifold ContDiff
open Set EmbeddedContact

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- The counts of a generator vanish but for finitely many. -/
theorem finite_integralCount_ne_zero (hf : HasFiniteCounts α J Γ) (p : Generator α Γ) :
    {m | integralCount d Γ p m ≠ 0}.Finite :=
  (hf p).1.subset fun m hm => by
    by_contra h
    exact hm (by simp [integralCount, MonopoleFloer.signedCount, not_nonempty_iff_eq_empty.1 h])

/-- **The coefficients of the differential are sums of signs**: that of `m` in the image of `p` is
the sum, over the currents of index one from `p` to `m` up to translation, of their signs. -/
theorem differential_single_eq_finsum (hf : HasFiniteCounts α J Γ) {p m : Generator α Γ}
    {s : Set (Set (ℝ × M) →₀ ℕ) → ℤ} (hs : ∀ P ∈ unparametrisedModuli α J p.1 m.1, ∀ σ,
      (∃ 𝒞 ∈ P, HasCurrentSign d p.1 m.1 𝒞 σ) ↔ σ = s P) :
    differential d Γ (Finsupp.single p 1) m = ∑ᶠ P ∈ unparametrisedModuli α J p.1 m.1, s P := by
  rw [differential,
    MonopoleFloer.matrixEndomorphism_single_apply (finite_integralCount_ne_zero hf p),
    integralCount, MonopoleFloer.signedCount, if_pos ((hf p).2 m)]
  refine finsum_congr fun P => finsum_congr fun hP => ?_
  have h : ∃! σ, IsClassSign d p.1 m.1 P σ := ⟨s P, (hs P hP _).2 rfl, fun σ => (hs P hP σ).1⟩
  rw [dif_pos h]
  exact (hs P hP _).1 h.choose_spec.1

/-- **Modulo two the differential is that over the field with two elements.** -/
theorem differential_modTwo (hf : HasFiniteCounts α J Γ) (hs : HasSigns d Γ)
    (x : Generator α Γ →₀ ℤ) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (differential d Γ x) =
      EmbeddedContact.differential α J Γ
        (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) x) := by
  rw [differential, MonopoleFloer.mapRange_matrixEndomorphism (finite_integralCount_ne_zero hf),
    EmbeddedContact.differential]
  congr 2
  funext p m
  exact MonopoleFloer.intCast_signedCount (hs p m) fun P _ σ h => let ⟨_, _, h, _⟩ := h; h.1

end FarFloer.Taubes
