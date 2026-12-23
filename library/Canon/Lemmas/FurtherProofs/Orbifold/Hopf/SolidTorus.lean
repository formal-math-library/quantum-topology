/-
The bundle of the two coordinates of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Conformal
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor

/-!
# The coordinates of a solid torus

The two coordinates of a solid torus are a Hopf map.  A bundle along a solid torus is often given by
two other functions, which differ from the coordinates by positive factors and conjugations.  It is
then also the bundle of the coordinates.

## Main results

* `FurtherProofs.Orbifold.isHopfMap_solidTorus`: the coordinates of a solid torus.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAlong.of_mul`: positive factors and conjugations.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open Manifold OrbifoldSpace

/-- The coordinates of a solid torus are a Hopf map. -/
theorem isHopfMap_solidTorus :
    IsHopfMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun x : Circle × ℂ => (x.2, (x.1 : ℂ)) where
  contMDiff :=
    haveI := finrank_real_complex_fact'
    contMDiff_snd.prodMk_space (contMDiff_coe_sphere.comp contMDiff_fst)
  ne_zero x h := Circle.coe_ne_zero x.1 (congrArg Prod.snd h)
  surjective_fst {x} _ := by
    rw [mfderiv_snd]
    exact fun z => ⟨(0, z), rfl⟩
  surjective_snd h := (Circle.coe_ne_zero _ h).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] {n : ℕ}
  {T : MetricFrame I X n} {F : QuaternionBundle T} {o : Manifold.Orientation J M}
  {ψ ψ' : M → ℂ × ℂ} {j : OpenPartialHomeomorph M X}

/-- **Positive factors and conjugations** of the two functions do not change the bundle. -/
theorem QuaternionBundle.IsHopfAlong.of_mul (h : F.IsHopfAlong o ψ j) (hψ' : IsHopfMap J ψ')
    (σ τ : ℂ →ₐ[ℝ] ℂ) {r s : M → ℝ} (hr : ContMDiff J 𝓘(ℝ, ℝ) ∞ r) (hs : ContMDiff J 𝓘(ℝ, ℝ) ∞ s)
    (h0 : ∀ x, 0 < r x ∧ 0 < s x ∧ ψ x = (r x * σ (ψ' x).1, s x * τ (ψ' x).2)) :
    F.IsHopfAlong o ψ' j := by
  obtain ⟨_, T', F', U, V, hF, hp, hV, hc⟩ := h
  have hofReal {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ) := Complex.ofRealCLM.contDiff.contMDiff.comp hf
  have hσ (σ : ℂ →ₐ[ℝ] ℂ) (z : ℂ) : σ (σ z) = z := by
    obtain h | h := Complex.real_algHom_eq_id_or_conj σ <;> simp [h]
  have hsqrt {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) (h0 : ∀ y, 0 < f y) :
      ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => (((√(f y))⁻¹ : ℝ) : ℂ) := hofReal fun y =>
    ((contDiffAt_id.sqrt (h0 y).ne').inv (Real.sqrt_ne_zero'.2 (h0 y))).contMDiffAt.comp y (hf y)
  have hsq {r : ℝ} (hr : 0 < r) (z : ℂ) : (((√r)⁻¹ : ℝ) : ℂ) ^ 2 * (r * z) = z := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hr.le, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have hne {r : ℝ} (hr : 0 < r) : (((√r)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hr))
  obtain ⟨U₁, hU₁⟩ := hF.exists_of_algHom σ τ
  have h1 (σ : ℂ →ₐ[ℝ] ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
      z = (((√r)⁻¹ : ℝ) : ℂ) ^ 2 * σ (r * σ z) := by
    rw [map_mul, hσ, ← Complex.coe_algebraMap, σ.commutes, Complex.coe_algebraMap, hsq hr]
  obtain ⟨U₂, hU₂⟩ := hU₁.exists_of_sq_mul (ψ' := ψ')
    (s := fun x => ((((√(r x))⁻¹ : ℝ) : ℂ), (((√(s x))⁻¹ : ℝ) : ℂ)))
    (((hsqrt hr fun x => (h0 x).1).prodMk_space (hsqrt hs fun x => (h0 x).2.1)).comp
      hF.isHopfSpace.contMDiff_proj) (fun x => ⟨hne (h0 x).1, hne (h0 x).2.1⟩) fun x => by
        rw [(h0 x).2.2]
        exact Prod.ext (h1 σ (h0 x).1 _) (h1 τ (h0 x).2.1 _)
  have h2 (σ : ℂ →ₐ[ℝ] ℂ) {r : M → ℝ} (hr : ContMDiff J 𝓘(ℝ, ℝ) ∞ r) {f g : M → ℂ}
      (h : ∀ x, 0 < r x ∧ f x = r x * σ (g x)) (x : M) : IsConformalAt J g f x :=
    IsConformalAt.symm ⟨fun y => r y, .of_forall (hofReal hr), Complex.ofReal_ne_zero.2 (h x).1.ne',
      (Complex.real_algHom_eq_id_or_conj σ).imp (fun k => .of_forall fun y => by simp [(h y).2, k])
        fun k => .of_forall fun y => by simp [(h y).2, k]⟩
  exact ⟨_, T', F', U₂, V, ⟨hU₂, hψ', hF.isHopfSpace.of_isConformalAt
    (h2 σ hr fun x => ⟨(h0 x).1, congrArg Prod.fst (h0 x).2.2⟩)
    (h2 τ hs fun x => ⟨(h0 x).2.1, congrArg Prod.snd (h0 x).2.2⟩), hF.isOver⟩, hp, hV, hc⟩

end FurtherProofs.Orbifold
