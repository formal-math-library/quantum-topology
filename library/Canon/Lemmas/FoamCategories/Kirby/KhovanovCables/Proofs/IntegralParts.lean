/-
Integral parts of linear maps of labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CastStates
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral parts

A linear map of labelled states with coefficients in a torsion-free ring is a combination of maps
with integral coefficients, and these satisfy every linear condition with integral coefficients that
the map satisfies.  So what is unique over the integers is unique over the ring.

## Main definitions

* `Canon.LinkHomology.extendStates`: integral maps with other coefficients.
* `Canon.LinkHomology.AreIntegralParts`: a map as a combination of integral ones.

## Main results

* `Canon.LinkHomology.exists_areIntegralParts`: every map has integral parts.
* `Canon.LinkHomology.AreIntegralParts.comm`, `Canon.LinkHomology.AreIntegralParts.ne_zero`: they
  satisfy the conditions that the map satisfies.
-/

noncomputable section

namespace Canon.LinkHomology

variable {D D' D'' : LinkDiagram} (k : Type*) [CommRing k]

open scoped Classical in
variable {k} in
/-- Labelled states are integral chains. -/
theorem castStates_single (g : KhovanovGenerator D.toUnorientedDiagram) :
    castStates k D (Pi.single g 1) = Pi.single g 1 := by
  funext g'
  by_cases h : g' = g
  · subst h
    simp [castStates_apply]
  · simp [castStates_apply, h]

variable {k} in
/-- Linear maps that agree on integral chains are equal. -/
theorem hom_ext_castStates {M : Type*} [AddCommGroup M] [Module k M] {E E' : Chains k D →ₗ[k] M}
    (h : ∀ v, E (castStates k D v) = E' (castStates k D v)) : E = E' := by
  classical
  refine (Pi.basisFun k _).ext fun g => ?_
  have e := h (Pi.single g 1)
  rw [castStates_single] at e
  rw [Pi.basisFun_apply]
  convert e

open scoped Classical in
/-- An integral map with other coefficients. -/
def extendStates (B : Chains ℤ D →ₗ[ℤ] Chains ℤ D') : Chains k D →ₗ[k] Chains k D' :=
  (Pi.basisFun k _).constr k fun g => castStates k D' (B (Pi.single g 1))

variable {k}

/-- It is the integral map on integral chains. -/
theorem extendStates_castStates (B : Chains ℤ D →ₗ[ℤ] Chains ℤ D') (v : Chains ℤ D) :
    extendStates k B (castStates k D v) = castStates k D' (B v) := by
  classical
  have hv : v = ∑ g, v g • (Pi.single g 1 : Chains ℤ D) := by
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun g _ => congrArg (v g • ·) ?_
  have := (Pi.basisFun k (KhovanovGenerator D.toUnorientedDiagram)).constr_basis k
    (fun g => castStates k D' (B (Pi.single g 1))) g
  rw [Pi.basisFun_apply] at this
  rw [castStates_single, extendStates]
  convert this

/-- Composites with other coefficients. -/
theorem extendStates_comp (B : Chains ℤ D →ₗ[ℤ] Chains ℤ D') (B' : Chains ℤ D' →ₗ[ℤ] Chains ℤ D'') :
    extendStates k (B' ∘ₗ B) = extendStates k B' ∘ₗ extendStates k B :=
  hom_ext_castStates fun v => by
    simp only [LinearMap.comp_apply, extendStates_castStates]

/-- Vectors over a torsion-free ring are combinations of integral ones. -/
theorem exists_integral_coordinates {ι : Type*} [Finite ι] [Module.IsTorsionFree ℤ k] (v : ι → k) :
    ∃ (n : ℕ) (b : Fin n → k) (w : Fin n → ι → ℤ), LinearIndependent ℤ b ∧
      ∀ i, v i = ∑ j, w j i • b j := by
  let M : Submodule ℤ k := Submodule.span ℤ (Set.range v)
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  refine ⟨n, fun j => b j, fun j i => b.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ j,
    b.linearIndependent.map' M.subtype (Submodule.ker_subtype M), fun i => ?_⟩
  have e := congrArg M.subtype (b.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
  rw [map_sum] at e
  simpa using e.symm

/-- The integral maps `P` are parts of the map `E`: with independent coefficients `b` they add up to
it. -/
structure AreIntegralParts (E : Chains k D →ₗ[k] Chains k D') {n : ℕ} (b : Fin n → k)
    (P : Fin n → Chains ℤ D →ₗ[ℤ] Chains ℤ D') : Prop where
  linearIndependent : LinearIndependent ℤ b
  apply_castStates : ∀ v, E (castStates k D v) = ∑ j, b j • castStates k D' (P j v)

/-- **Every linear map of labelled states has integral parts.** -/
theorem exists_areIntegralParts [Module.IsTorsionFree ℤ k] (E : Chains k D →ₗ[k] Chains k D') :
    ∃ (n : ℕ) (b : Fin n → k) (P : Fin n → Chains ℤ D →ₗ[ℤ] Chains ℤ D'),
      AreIntegralParts E b P := by
  classical
  obtain ⟨n, b, w, hb, hw⟩ := exists_integral_coordinates fun x : KhovanovGenerator
    D.toUnorientedDiagram × KhovanovGenerator D'.toUnorientedDiagram =>
      E (Pi.single x.1 1) x.2
  refine ⟨n, b, fun j => (Pi.basisFun ℤ _).constr ℤ fun g g' => w j (g, g'), hb, fun v => ?_⟩
  have hv : v = ∑ g, v g • (Pi.single g 1 : Chains ℤ D) := by
    funext g
    simp [Finset.sum_apply, Pi.single_apply]
  have hP : ∀ j g, (Pi.basisFun ℤ (KhovanovGenerator D.toUnorientedDiagram)).constr ℤ
      (fun g (g' : KhovanovGenerator D'.toUnorientedDiagram) => w j (g, g')) (Pi.single g 1) =
        fun g' => w j (g, g') := fun j g => by
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
  rw [hv]
  simp only [map_sum, map_zsmul, hP, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [castStates_single]
  funext g'
  rw [Pi.smul_apply, hw (g, g'), Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show v g • w j (g, g') • b j = b j • v g • ((w j (g, g') : ℤ) : k)
  simp only [zsmul_eq_mul, smul_eq_mul]
  ring

/-- Combinations with independent coefficients are zero only if all parts are. -/
theorem eq_zero_of_sum_smul_castStates {n : ℕ} {b : Fin n → k} (hb : LinearIndependent ℤ b)
    {u : Fin n → Chains ℤ D} {g : KhovanovGenerator D.toUnorientedDiagram}
    (h : (∑ j, b j • castStates k D (u j)) g = 0) (j : Fin n) : u j g = 0 := by
  refine Fintype.linearIndependent_iff.1 hb (fun j => u j g) ?_ j
  rw [Finset.sum_apply] at h
  simpa [castStates_apply, mul_comm] using h

namespace AreIntegralParts

variable {E : Chains k D →ₗ[k] Chains k D'} {n : ℕ} {b : Fin n → k}
  {P : Fin n → Chains ℤ D →ₗ[ℤ] Chains ℤ D'} (h : AreIntegralParts E b P)
include h

/-- **The parts commute with the integral maps with which the map commutes.** -/
theorem comm {A : Chains k D →ₗ[k] Chains k D} {A₀ : Chains ℤ D →ₗ[ℤ] Chains ℤ D}
    {B : Chains k D' →ₗ[k] Chains k D'} {B₀ : Chains ℤ D' →ₗ[ℤ] Chains ℤ D'}
    (hA : ∀ v, A (castStates k D v) = castStates k D (A₀ v))
    (hB : ∀ v, B (castStates k D' v) = castStates k D' (B₀ v)) (hE : B ∘ₗ E = E ∘ₗ A) (j : Fin n) :
    B₀ ∘ₗ P j = P j ∘ₗ A₀ := by
  refine LinearMap.ext fun v => funext fun g => ?_
  have e : ∑ j, b j • castStates k D' (B₀ (P j v) - P j (A₀ v)) = 0 := by
    have := LinearMap.congr_fun hE (castStates k D v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.apply_castStates, hA, h.apply_castStates,
      map_sum] at this
    simp only [map_smul, hB] at this
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, this, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_sum_smul_castStates h.linearIndependent (congrFun e g) j)

/-- **The parts have coefficients only where the map has.** -/
theorem ne_zero {v : Chains ℤ D} {g : KhovanovGenerator D'.toUnorientedDiagram} {j : Fin n}
    (hj : P j v g ≠ 0) : E (castStates k D v) g ≠ 0 := fun h0 =>
  hj (eq_zero_of_sum_smul_castStates h.linearIndependent (by rw [← h.apply_castStates, h0]) j)

/-- The map is a multiple of an integral one if the parts are. -/
theorem exists_eq_smul {G : Chains ℤ D →ₗ[ℤ] Chains ℤ D'} (hG : ∀ j, ∃ m : ℤ, P j = m • G) :
    ∃ c : k, E = c • extendStates k G := by
  choose m hm using hG
  refine ⟨∑ j, b j * m j, hom_ext_castStates fun v => ?_⟩
  rw [h.apply_castStates, LinearMap.smul_apply, extendStates_castStates, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm, LinearMap.smul_apply, map_zsmul, mul_smul, Int.cast_smul_eq_zsmul]

end AreIntegralParts

end Canon.LinkHomology

end
