/-
The values of knots whose projections cross themselves.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.KnotCrossingless
import Canon.Lemmas.Skein.RogerYang.Classical.KnotInvariance
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroupExists
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoopIdentity

/-!
# The values of knots whose projections cross themselves

The value of a knot at a point of decorated space has the size `2 cosh (l / 2)`, where `l` is the
length of the projection, whether this projection crosses itself or not.  A curl of the projection
is a part of it that is closed and null-homotopic, so it has a closed lift to the upper half-plane.
Without curls the value is `-2` for a null-homotopic projection and positive for any other.

## Main results

* `FurtherTheory.RogerYang.norm_knotValue`: the size of the value.
* `FurtherTheory.RogerYang.knotValue_of_forall_ne`: the value without curls.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller Skein Skein.FrameSign
open Skein.RogerYang Skein.RogerYang.Classical

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- The traces of a spin group have at least the size `2`. -/
theorem two_le_abs_trace (hΓ : IsSpinGroup ι j N p Γ) {M : SL(2, ℝ)} (hM : M ∈ Γ) :
    2 ≤ |M 0 0 + M 1 1| := by
  by_cases h : ∃ z : ℍ, M • z = z
  · obtain ⟨z, hz⟩ := h
    rw [hΓ.eq_of_smul_eq hM Γ.one_mem (hz.trans (one_smul _ z).symm)]
    norm_num
  · exact two_le_abs_trace_of_forall_ne (not_exists.1 h)

variable [T2Space S] {hpA : IsFiniteAreaUniformization p} {x : DecoratedSpace ι} {f : C(Circle, S)}

/-- **The size of the value of a knot** is twice the hyperbolic cosine of half the length of its
projection. -/
theorem norm_knotValue (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hx : FiniteAreaSpace.mk p hpA = x.forget) {β : ℝ × ℝ → Sbar × ℝ}
    (hf : ∀ s : ℝ, ι (f (Circle.exp (2 * Real.pi * s))) = (β (s, 0)).1) :
    ‖knotValue ι j N p Γ β‖ = 2 * Real.cosh (FiniteAreaSpace.lengthFunction f x.forget / 2) := by
  obtain ⟨L, M, hM, hL, hLM⟩ := exists_lift_periodic hΓ hι
    (f := fun q => ι (f (Circle.exp (2 * Real.pi * q.2)))) (hι.continuous.comp (by fun_prop))
    (fun r s => by rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
    fun q => mem_range_self _
  have hMl : M • L.comp ⟨fun s => (0, s), by fun_prop⟩ 0 =
      L.comp ⟨fun s => (0, s), by fun_prop⟩ 1 := by simpa using hLM 0 0
  rw [two_cosh_lengthFunction hΓ.isUniformization hx (fun s => hι.injective (hL (0, s))) hM hMl,
    max_eq_right (two_le_abs_trace hΓ hM), knotValue_eq hΓ hι.injective
      (fun s => (hL (0, s)).trans (hf s)) hM hMl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases Int.units_eq_one_or (bandLoop ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N) β)
    with e | e <;> simp [e]

variable [IsManifold (𝓡 2) ∞ Sbar] {D : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Ψ : ℍ × Manifold.PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}

/-- **The value of a knot without curls.**  If no part of a period of a lift of the projection is
closed, the value of the knot is `-2` for a closed lift, and otherwise twice the hyperbolic cosine
of half the length of the projection. -/
theorem knotValue_of_forall_ne (hD : IsDirectionTransfer ι p D) (hΨ : IsSpinor ι j N p D Ψ)
    (hΓ : IsSpinGroup ι j N p (spinLifts ι p Ψ)) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hN : Continuous N) (hx : FiniteAreaSpace.mk p hpA = x.forget) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range ι)ᶜ c a) {i : Fin n}
    (hv : ∀ s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (hf : ∀ s : ℝ, ι (f (Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1) {l : C(ℝ, ℍ)}
    (hl : ∀ s, ι (p (l s)) = (c i (s, 0)).1) (hcurl : ∀ s t, s < t → t < s + 1 → l s ≠ l t) :
    (l 1 = l 0 → knotValue ι j N p (spinLifts ι p Ψ) (c i) = -2) ∧
      (l 1 ≠ l 0 → knotValue ι j N p (spinLifts ι p Ψ) (c i) =
        ((2 * Real.cosh (FiniteAreaSpace.lengthFunction f x.forget / 2) : ℝ) : ℂ)) := by
  obtain ⟨⟨hs, hper, himm, -⟩, -⟩ := h
  have hu := hΓ.isUniformization
  have hkper : Function.Periodic (fun s => (c i (s, 0)).1) 1 := fun s =>
    congrArg Prod.fst (hper i s 0)
  obtain ⟨M, hM, hMl⟩ := (hu.2.2.2 (l 0) (l 1)).1
    (hι.injective (by rw [hl, hl]; simpa using (hkper 0).symm))
  have hval := knotValue_eq hΓ hι.injective hl hM hMl
  rw [bandLoop_of_vertical hτ hN (hs i) (hper i) (fun s => himm i s 0 (by simp)) hv] at hval
  obtain ⟨σ, hval, hσ⟩ : ∃ σ : ℤˣ, knotValue ι j N p (spinLifts ι p Ψ) (c i) =
      ((σ : ℤ) : ℂ) * ((M 0 0 + M 1 1 : ℝ) : ℂ) ∧
        (l 1 = l 0 ∧ σ = -1 ∨ l 1 ≠ l 0 ∧ 2 ≤ ((σ : ℤ) : ℝ) * (M 0 0 + M 1 1)) :=
    ⟨_, hval, hΨ.two_le_trace_of_lift hD hι.injective rfl hu (fun s => (c i (s, 0)).1)
      (contMDiff_fst.comp ((hs i).comp (contDiff_id.prodMk contDiff_const).contMDiff))
      (fun s => mfderiv_core_ne_zero ((hs i).mdifferentiableAt (by simp)) (hv s)
        (himm i s 0 (by simp))) hkper l M hl hM hMl hcurl⟩
  constructor
  · intro hcl
    have hM1 : M = 1 := hΓ.eq_of_smul_eq hM (one_mem _) (by rw [hMl, hcl, one_smul])
    rw [hval, (hσ.resolve_right fun h' => h'.1 hcl).2, hM1]
    norm_num
  · intro hne
    rw [← norm_knotValue hΓ hι hx hf, hval, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      Complex.norm_real,
      Real.norm_of_nonneg (zero_le_two.trans (hσ.resolve_left fun h' => hne h'.1).2)]

end FurtherTheory.RogerYang
