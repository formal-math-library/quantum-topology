/-
Deck transformations of a closed surface and functions with two poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Partner

/-!
# Deck transformations and functions of degree two

A deck transformation `t` of a closed surface `ℍ/Γ` and two differentials on the surface, on which
`t` has different eigenvalues.  The partners of a point `x` are the points `y` with a function on
the surface that has the zeros `x` and `t y` and the poles `t x` and `y`.

## Main definitions

* `FurtherTheory.Faithful.IsDeck`: deck transformations without fixed points.
* `FurtherTheory.Faithful.IsPartner`: the partners of a point.
* `FurtherTheory.Faithful.IsGeneral`: the points that two differentials see as general ones.

## Main results

* `FurtherTheory.Faithful.IsDeck.relation`: if a general point has a partner in another orbit, then
  the eigenvalue of the second differential has the square one.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {φ : Γ ≃* Γ} {t : SL(2, ℝ)} {η : ℂ}
  {ω₀ ω₁ : differentials ι} {x y : ℂ}

/-- The matrix `t` normalises the group of the surface `ℍ/Γ`, and the transformation of the surface
that it gives has no fixed point. -/
structure IsDeck (ι : Γ →* SL(2, ℝ)) (φ : Γ ≃* Γ) (t : SL(2, ℝ)) : Prop where
  mul_eq : ∀ γ, t * ι γ = ι (φ γ) * t
  not_exists : ∀ z ∈ upperHalfPlaneSet, ¬∃ γ, moebius (ι γ) z = moebius t z

/-- The transformation `t` multiplies the one-form `ω dz` with the constant `η`. -/
def IsEigenform (t : SL(2, ℝ)) (η : ℂ) (ω : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlaneSet, ω (moebius t z) * deriv (moebius t) z = η * ω z

/-- Some function on the surface has the zeros `x` and `t y` and the poles `t x` and `y`. -/
def IsPartner (ι : Γ →* SL(2, ℝ)) (t : SL(2, ℝ)) (x y : ℂ) : Prop :=
  HasMultiplier ι (orbitDivisor ι x + orbitDivisor ι (moebius t y) - orbitDivisor ι (moebius t x) -
    orbitDivisor ι y) 1

/-- A point that two differentials see as a general one. -/
structure IsGeneral (t : SL(2, ℝ)) (ω₀ ω₁ : differentials ι) (x : ℂ) : Prop where
  mem : x ∈ upperHalfPlaneSet
  left : ω₀.1 x ≠ 0
  right : ω₁.1 x ≠ 0
  exists_eq_one : ∃ ω : differentials ι, meromorphicOrderAt ω.1 x = 1
  exists_moebius_eq_one : ∃ ω : differentials ι, meromorphicOrderAt ω.1 (moebius t x) = 1

namespace IsDeck

/-- A transformation that normalises the group carries orbits to orbits. -/
theorem moebius_moebius (ht : IsDeck ι φ t) (γ : Γ) (hx : x ∈ upperHalfPlaneSet) :
    moebius t (moebius (ι γ) x) = moebius (ι (φ γ)) (moebius t x) := by
  rw [← moebius_mul _ _ hx, ht.mul_eq, moebius_mul _ _ hx]

/-- Two points are in one orbit exactly if their images are. -/
theorem exists_moebius_iff (ht : IsDeck ι φ t) (hx : x ∈ upperHalfPlaneSet)
    (hy : y ∈ upperHalfPlaneSet) :
    (∃ γ, moebius (ι γ) (moebius t x) = moebius t y) ↔ ∃ γ, moebius (ι γ) x = y := by
  refine ⟨fun ⟨γ, hγ⟩ => ⟨φ.symm γ, ?_⟩, fun ⟨γ, hγ⟩ => ⟨φ γ, ?_⟩⟩
  · refine injOn_moebius t (moebius_mem _ hx) hy ?_
    rw [ht.moebius_moebius _ hx, φ.apply_symm_apply, hγ]
  · rw [← ht.moebius_moebius _ hx, hγ]

/-- **The square of the transformation.**  If a general point `x` has a partner in another orbit,
then the eigenvalue of the second differential has the square one. -/
theorem relation (ht : IsDeck ι φ t) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hx : IsGeneral t ω₀ ω₁ x)
    (hy : y ∈ upperHalfPlaneSet) (hxy : ¬∃ γ, moebius (ι γ) x = y) (hp : IsPartner ι t x y) :
    (¬∃ γ, moebius (ι γ) (moebius t x) = y) ∧ ω₀.1 y ≠ 0 ∧ ω₁.1 y ≠ 0 ∧
      ω₀.1 x * ω₁.1 y = η * (ω₁.1 x * ω₀.1 y) ∧ η ^ 2 = 1 := by
  obtain ⟨u, hu⟩ := hp
  have hxU := hx.mem
  have hTx := moebius_mem t hxU
  have hTy := moebius_mem t hy
  have e1 := ht.not_exists x hxU
  have e2 := ht.not_exists y hy
  have e3 : ¬∃ γ, moebius (ι γ) (moebius t x) = moebius t y := fun hs =>
    hxy ((ht.exists_moebius_iff hxU hy).1 hs)
  have e1' : ¬∃ γ, moebius (ι γ) (moebius t x) = x := fun hs => e1 (exists_moebius_symm hTx hs)
  have e2' : ¬∃ γ, moebius (ι γ) (moebius t y) = y := fun hs => e2 (exists_moebius_symm hTy hs)
  have e3' : ¬∃ γ, moebius (ι γ) (moebius t y) = moebius t x := fun hs =>
    e3 (exists_moebius_symm hTy hs)
  have n := fun p z => orbitDivisor_nonneg (ι := ι) p z
  have f1 : ¬∃ γ, moebius (ι γ) (moebius t x) = y := fun hs => by
    obtain ⟨ω, hω⟩ := hx.exists_moebius_eq_one
    have hD := orbitDivisor_congr hTx hy hs
    refine hu.ne_neg_two h hTx (hfree · _ hTx) hω (fun z _ hzx => ?_) ?_
    · simp only [Pi.sub_apply, Pi.add_apply, ← hD, orbitDivisor_of_notMem hzx]
      linarith [n x z, n (moebius t y) z]
    · simp [← hD, orbitDivisor_of_notMem e1, orbitDivisor_of_notMem e3', orbitDivisor_self hTx]
  have f2 : ¬∃ γ, moebius (ι γ) x = moebius t y := fun hs => by
    obtain ⟨ω, hω⟩ := hx.exists_eq_one
    have hD := orbitDivisor_congr hxU hTy hs
    have hu' := hu.inv
    rw [inv_one] at hu'
    refine hu'.ne_neg_two h hxU (hfree · _ hxU) hω (fun z _ hzx => ?_) ?_
    · simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, ← hD, orbitDivisor_of_notMem hzx]
      linarith [n (moebius t x) z, n y z]
    · simp [← hD, orbitDivisor_of_notMem e1', orbitDivisor_of_notMem fun hs =>
        hxy (exists_moebius_symm hy hs), orbitDivisor_self hxU]
  have f1' : ¬∃ γ, moebius (ι γ) y = moebius t x := fun hs => f1 (exists_moebius_symm hy hs)
  have r1 : ∀ ω : differentials ι, ω.1 (moebius t x) = 0 → ω.1 y = 0 := fun ω =>
    hu.differentials_eq_zero h hTx hy (hfree · y hy) (by
      simp [orbitDivisor_of_notMem hxy, orbitDivisor_of_notMem e2', orbitDivisor_of_notMem f1,
        orbitDivisor_self hy]) fun z _ => by
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [n x z, n (moebius t y) z]
  have r1' : ∀ ω : differentials ι, ω.1 y = 0 → ω.1 (moebius t x) = 0 := fun ω =>
    hu.differentials_eq_zero h hy hTx (hfree · _ hTx) (by
      simp [orbitDivisor_of_notMem e1, orbitDivisor_of_notMem e3', orbitDivisor_of_notMem f1',
        orbitDivisor_self hTx]) fun z _ => by
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [n x z, n (moebius t y) z]
  have hu' := hu.inv
  rw [inv_one] at hu'
  have r2 : ∀ ω : differentials ι, ω.1 x = 0 → ω.1 (moebius t y) = 0 := fun ω =>
    hu'.differentials_eq_zero h hxU hTy (hfree · _ hTy) (by
      simp [orbitDivisor_of_notMem f2, orbitDivisor_of_notMem e2, orbitDivisor_of_notMem e3,
        orbitDivisor_self hTy]) fun z _ => by
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      linarith [n (moebius t x) z, n y z]
  have k0 := h₀ x hxU
  have k1 := h₁ x hxU
  have l0 := h₀ y hy
  have l1 := h₁ y hy
  have hη : η ≠ 0 := fun h0 => hx.right (by
    have h2 := h₁ (moebius t⁻¹ x) (moebius_mem _ hxU)
    have h3 := moebius_inv_moebius t⁻¹ hxU
    rw [inv_inv] at h3
    rw [h3, h0, zero_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right (analyticAt_moebius t (moebius_mem _ hxU)).2)
  have a0 : ω₀.1 (moebius t x) ≠ 0 := fun h0 => hx.left (by simpa [h0] using k0.symm)
  have a1 : ω₁.1 (moebius t x) ≠ 0 := fun h0 => hx.right (by simpa [h0, hη] using k1.symm)
  have b0 : ω₀.1 y ≠ 0 := fun h0 => a0 (r1' _ h0)
  have b1 : ω₁.1 y ≠ 0 := fun h0 => a1 (r1' _ h0)
  have s1 : ω₀.1 (moebius t x) * ω₁.1 y - ω₁.1 (moebius t x) * ω₀.1 y = 0 :=
    r1 (ω₀.1 (moebius t x) • ω₁ - ω₁.1 (moebius t x) • ω₀) (by
      change ω₀.1 (moebius t x) * ω₁.1 (moebius t x) - ω₁.1 (moebius t x) * ω₀.1 (moebius t x) = 0
      ring)
  have s2 : ω₀.1 x * ω₁.1 (moebius t y) - ω₁.1 x * ω₀.1 (moebius t y) = 0 :=
    r2 (ω₀.1 x • ω₁ - ω₁.1 x • ω₀) (by
      change ω₀.1 x * ω₁.1 x - ω₁.1 x * ω₀.1 x = 0
      ring)
  have t1 : ω₀.1 x * ω₁.1 y = η * (ω₁.1 x * ω₀.1 y) := by
    linear_combination deriv (moebius t) x * s1 - ω₁.1 y * k0 + ω₀.1 y * k1
  have t2 : η * (ω₀.1 x * ω₁.1 y) = ω₁.1 x * ω₀.1 y := by
    linear_combination deriv (moebius t) y * s2 - ω₀.1 x * l1 + ω₁.1 x * l0
  refine ⟨f1, b0, b1, t1, ?_⟩
  rw [t1] at t2
  refine mul_right_cancel₀ (mul_ne_zero hx.right b0) ?_
  linear_combination t2

end IsDeck

end FurtherTheory.Faithful
