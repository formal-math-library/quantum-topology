import Canon.QuantumTeichmuller.PartitionFunction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pinched triangulations

A closed ordered triangulation is pinched at two tetrahedra of opposite signs if the variables of
their dilogarithms agree wherever the delta factors do not vanish.  When the first angles of both
tend to zero, the poles of the two dilogarithms then pinch the domain of integration.  It is also
required that the variables of all dilogarithms vanish together on a single line; the variable on
that line occurs only in a phase.

## Main definitions

* `FurtherProofs.HTriangulationLimit.IsPinched`: pinched triangulations.

## Main results

* `FurtherProofs.HTriangulationLimit.IsPinched.exists_coordinates`: linear coordinates on the
  common zero set of the forms.
-/

noncomputable section

open QuantumTeichmuller

namespace FurtherProofs.HTriangulationLimit

variable (X : OrderedTriangulation)

/-- The variable `x₃ - x₂` of the dilogarithm of a tetrahedron, as a linear form of the face
variables. -/
def difference (t : X.Tet) : (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj (X.face t 2)

/-- The coefficient of the variable along `w` in the phase of the integrand, for `w` on which the
variables of all dilogarithms vanish. -/
def momentum (w : X.Face → ℝ) : (X.Face → ℝ) →ₗ[ℝ] ℝ :=
  ∑ t, (((X.sign t : ℤ) : ℝ) * w (X.face t 0)) • difference X t

/-- A closed triangulation with independent forms is **pinched** at the tetrahedra `c` and `c'`, of
opposite signs, with the free direction `w`: the variables of their dilogarithms agree on the
common zero set of the forms, those of all dilogarithms vanish together exactly on the line of `w`,
and the coefficient of the phase along `w` is independent of the variable at `c`. -/
structure IsPinched (c c' : X.Tet) (w : X.Face → ℝ) : Prop where
  /-- Every side is glued to another one. -/
  isClosed : X.IsClosed
  /-- The forms are independent. -/
  surjective : Function.Surjective X.faceForms
  /-- The two tetrahedra are different. -/
  ne : c ≠ c'
  /-- They have opposite signs. -/
  sign_eq : X.sign c' = -X.sign c
  /-- The free direction is a direction. -/
  ne_zero : w ≠ 0
  /-- The free direction lies in the common zero set of the forms. -/
  faceForms_eq : X.faceForms w = 0
  /-- The variables of the dilogarithms vanish on the free direction. -/
  difference_eq : ∀ t, difference X t w = 0
  /-- They vanish together nowhere else. -/
  exists_smul : ∀ x, X.faceForms x = 0 → (∀ t, difference X t x = 0) → ∃ r : ℝ, x = r • w
  /-- The variables at the two tetrahedra agree. -/
  pinch : ∀ x, X.faceForms x = 0 → difference X c' x = difference X c x
  /-- The coefficient of the phase is independent of the variable at `c`. -/
  exists_point : ∀ r s : ℝ, ∃ x, X.faceForms x = 0 ∧ momentum X w x = r ∧ difference X c x = s

variable {X} {c c' : X.Tet} {w : X.Face → ℝ}

/-- **Linear coordinates** on the common zero set of the forms of a pinched triangulation: the
variable along the free direction, the coefficient of the phase, the variable at `c`, and the
remaining ones. -/
theorem IsPinched.exists_coordinates (h : IsPinched X c c' w) :
    ∃ (r : ℕ) (L : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] X.Face → ℝ),
      Function.Injective L ∧ LinearMap.range L = LinearMap.ker X.faceForms ∧
        (∀ z p, L (z, p) = z • w + L (0, p)) ∧ (∀ p, momentum X w (L p) = p.2.1) ∧
          ∀ p, difference X c (L p) = p.2.2.1 := by
  obtain ⟨f, hf⟩ : ∃ f, w f ≠ 0 := Function.ne_iff.1 h.ne_zero
  have hmw : momentum X w w = 0 := by
    simp [momentum, h.difference_eq]
  obtain ⟨v₁, h₁, h₁m, h₁d⟩ := h.exists_point 1 0
  obtain ⟨v₂, h₂, h₂m, h₂d⟩ := h.exists_point 0 1
  set E : Submodule ℝ (X.Face → ℝ) := LinearMap.ker X.faceForms ⊓ LinearMap.ker (momentum X w) ⊓
    LinearMap.ker (difference X c) ⊓ LinearMap.ker (LinearMap.proj f : (X.Face → ℝ) →ₗ[ℝ] ℝ)
    with hE
  have hmem : ∀ x, x ∈ E ↔ ((X.faceForms x = 0 ∧ momentum X w x = 0) ∧ difference X c x = 0) ∧
      x f = 0 := fun x => by
    simp only [hE, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply]
  set e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗ[ℝ] E :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  set L : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] X.Face → ℝ :=
    (LinearMap.toSpanSingleton ℝ _ w).coprod ((LinearMap.toSpanSingleton ℝ _ v₁).coprod
      ((LinearMap.toSpanSingleton ℝ _ v₂).coprod (E.subtype ∘ₗ e.toLinearMap))) with hL
  have hLa : ∀ p, L p = p.1 • w + (p.2.1 • v₁ + (p.2.2.1 • v₂ + (e p.2.2.2 : X.Face → ℝ))) :=
    fun p => by simp [hL]
  have hk : ∀ y, _ := fun y => (hmem (e y)).1 (e y).2
  have hm : ∀ p, momentum X w (L p) = p.2.1 := fun p => by
    simp only [hLa, map_add, map_smul, hmw, h₁m, h₂m, (hk _).1.1.2, smul_eq_mul]
    ring
  have hd : ∀ p, difference X c (L p) = p.2.2.1 := fun p => by
    simp only [hLa, map_add, map_smul, h.difference_eq, h₁d, h₂d, (hk _).1.2, smul_eq_mul]
    ring
  have hF : ∀ p, X.faceForms (L p) = 0 := fun p => by
    simp only [hLa, map_add, map_smul, h.faceForms_eq, h₁, h₂, (hk _).1.1.1, smul_zero, add_zero]
  refine ⟨_, L, ?_, ?_, fun z p => ?_, hm, hd⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, ℓ, u, y⟩ h0
    have h2 : ℓ = 0 := (hm (z, ℓ, u, y)).symm.trans (by rw [h0, map_zero])
    have h3 : u = 0 := (hd (z, ℓ, u, y)).symm.trans (by rw [h0, map_zero])
    subst h2 h3
    rw [hLa] at h0
    simp only [zero_smul, zero_add] at h0
    have h4 : z = 0 := by
      have := congrFun h0 f
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hk y).2, add_zero, Pi.zero_apply,
        mul_eq_zero, hf, or_false] at this
      exact this
    subst h4
    rw [zero_smul, zero_add, ZeroMemClass.coe_eq_zero, map_eq_zero_iff e e.injective] at h0
    rw [h0]
    rfl
  · refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨p, rfl⟩
      exact hF p
    set x' := x - momentum X w x • v₁ - difference X c x • v₂ with hx'
    have hx0 : X.faceForms x = 0 := hx
    have h5 : x' - (x' f / w f) • w ∈ E := by
      rw [hmem]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp [hx', hx0, h₁, h₂, h.faceForms_eq]
      · simp [hx', h₁m, h₂m, hmw]
      · simp [hx', h₁d, h₂d, h.difference_eq]
      · simp [hf]
    refine ⟨(x' f / w f, momentum X w x, difference X c x, e.symm ⟨_, h5⟩), ?_⟩
    rw [hLa]
    simp only [LinearEquiv.apply_symm_apply, hx']
    abel
  · simp only [hLa, zero_smul, zero_add]

end FurtherProofs.HTriangulationLimit

end
