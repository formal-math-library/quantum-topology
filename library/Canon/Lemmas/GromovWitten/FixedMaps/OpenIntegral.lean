/-
The open invariants of torus-knot branes as integrals over the fixed maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.FixedClasses
import Canon.Lemmas.GromovWitten.FixedMaps.FixedIntegral

/-!
# Open invariants as integrals over the fixed maps with boundary

Let `F` be the space of the stable maps `u : (Σ, ∂Σ) → (X, L)` to the resolved conifold and the
brane of a torus knot that the circle fixes.  The open invariants are the integrals over the virtual
class of `F` of the classes that are pulled back by the evaluation maps, divided by the Euler class
of the virtual normal bundle of `F`.

## Main definitions

* `GromovWitten.FixedMaps.closedPart`: the closed part of a fixed map with boundary.
* `GromovWitten.FixedMaps.borderedVirtualClass`: the virtual class of `F`.
* `GromovWitten.FixedMaps.borderedNormalClass`: the Euler class of its virtual normal bundle.

## Main results

* `GromovWitten.FixedMaps.fixedPointInvariant_eq_integral`: the closed equivariant invariants.
* `GromovWitten.FixedMaps.fixedIntegral_eq_borderedIntegral`: the equivariant integrals.
* `GromovWitten.FixedMaps.openInvariant_eq_borderedIntegral`: the open invariants.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ}

/-- **The equivariant integral over the fixed maps** is that over the space of their closed parts,
times the factors of the discs. -/
theorem fixedIntegral_eq_integral_virtualClass (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0)
    (hμ : ∀ i, 0 < μ i) (κ : Fin n → ℕ) (γ : Fin n → Fin 2 → ℂ)
    (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) :
    fixedIntegral P Q g d u μ (List.ofFn fun k => (κ k, γ k)) =
      (∏ i, discClass P Q (μ i) u / μ i) * FixedSpace.integral
        ((FixedSpace.virtualClass (-(P + Q) * u) (braneWeights P Q u) *
          Ring.inverse
            (FixedSpace.normalClass (fun i => u / μ i) (-(P + Q) * u) (braneWeights P Q u)) *
          (List.ofFn fun k => FixedSpace.psi (-(P + Q) * u) k ^ κ k * FixedSpace.ev k (γ k)).prod :
            ComplexCohomology (FixedSpace g h n d))) := by
  obtain ⟨L, hL, hn, hk⟩ : ∃ L : List (ℕ × (Fin 2 → ℂ)), List.ofFn (fun k => (κ k, γ k)) = L ∧
      ∃ hn : L.length = n, ∀ k, (κ k, γ k) = L.get (k.cast hn.symm) :=
    ⟨_, rfl, List.length_ofFn, fun k => by simp⟩
  rw [hL]
  clear hL
  subst hn
  refine fixedIntegral_eq_integral hP hQ hu hμ hgd fun Γ => ?_
  rw [FixedSpace.pullback_glue_integrand, graphClass_braneWeights hP hQ hu hμ Γ.exists_slot]
  have h1 (k) : κ k = (L.get k).1 := congrArg Prod.fst (hk k)
  have h2 (k) : γ k = (L.get k).2 := congrArg Prod.snd (hk k)
  simp only [h1, h2]

/-- **The equivariant Gromov–Witten invariants** of the resolved conifold are the integrals over the
space of the stable maps that the circle fixes: that of `∏ ψ_k^(κ_k) ev_k^* γ_k` over the Euler
class of the virtual normal bundle, against the virtual class. -/
theorem fixedPointInvariant_eq_integral (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0)
    (κ : Fin n → ℕ) (γ : Fin n → Fin 2 → ℂ) (hgd : 0 < d ∨ 2 < 2 * g + n) :
    fixedPointInvariant P Q g d u (List.ofFn fun k => (κ k, γ k)) = FixedSpace.integral
      ((FixedSpace.virtualClass (-(P + Q) * u) (braneWeights P Q u) *
        Ring.inverse (FixedSpace.normalClass ![] (-(P + Q) * u) (braneWeights P Q u)) *
        (List.ofFn fun k => FixedSpace.psi (-(P + Q) * u) k ^ κ k * FixedSpace.ev k (γ k)).prod :
          ComplexCohomology (FixedSpace g 0 n d))) := by
  refine (fixedIntegral_eq_integral_virtualClass (μ := ![]) hP hQ hu finZeroElim κ γ
    (by simpa using hgd)).trans ?_
  rw [univ_eq_empty, prod_empty, one_mul, show (fun i => u / (![] i : ℕ)) = ![] from
    funext finZeroElim]

variable (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
  (hgd : 0 < d ∨ 2 < 2 * g + (h + n))

/-- The **closed part** of a fixed map with boundary.  The rest consists of discs, which are
joined to it over `0`. -/
def closedPart : C(BorderedMap.fixedLocus P Q ε g n d μ, FixedSpace g h n d) :=
  (joinFixedHomeomorph ε hP hQ hPQ hμ hgd).symm

/-- The **virtual class** of the space of the fixed maps with boundary, as a class on it: that of
the closed parts.  The circle acts with the equivariant parameter `u`. -/
def borderedVirtualClass (u : ℂ) : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) :=
  ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd)
    (FixedSpace.virtualClass (-(P + Q) * u) (braneWeights P Q u))

/-- The Euler class of the **virtual normal bundle** of the space of the fixed maps with boundary:
that of the closed part with the nodes of the discs, times the Euler class of
`H⁰(D, u^*TX) - H¹(D, u^*TX)` for every disc `D`.  These are its factors by the exact sequence of
the deformations of such a map and of its parts (`GromovWitten.FixedMaps.exact_deformations`). -/
def borderedNormalClass (u : ℂ) : ComplexCohomology (BorderedMap.fixedLocus P Q ε g n d μ) :=
  (∏ j, discClass P Q (μ j) u)⁻¹ • ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd)
    (FixedSpace.normalClass (fun j => u / μ j) (-(P + Q) * u) (braneWeights P Q u))

/-- The factor of a disc is not `0`. -/
theorem discClass_ne_zero (P Q : ℕ) {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : u ≠ 0) :
    discClass P Q m u ≠ 0 := by
  have hE {V : Type} [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ Circle V) :
      movingEuler ρ (u / m) ≠ 0 :=
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun k => pow_ne_zero _
      (mul_ne_zero (Nat.cast_add_one_ne_zero k) (div_ne_zero hu (Nat.cast_ne_zero.2 hm.ne')))
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hE _)) (hE _)

/-- The **equivariant integrals over the fixed maps with boundary** are those of the classes over
the Euler class of the virtual normal bundle. -/
theorem fixedIntegral_eq_borderedIntegral {u : ℂ} (hu : u ≠ 0) (κ : Fin n → ℕ)
    (γ : Fin n → Fin 2 → ℂ) :
    fixedIntegral P Q g d u μ (List.ofFn fun k => (κ k, γ k)) =
      borderedIntegral ε hP hQ hPQ hμ hgd (borderedVirtualClass ε hP hQ hPQ hμ hgd u *
        Ring.inverse (borderedNormalClass ε hP hQ hPQ hμ hgd u) * (List.ofFn fun k =>
          ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd)
              (FixedSpace.psi (-(P + Q) * u) k) ^ κ k *
            ComplexCohomology.pullback (closedPart ε hP hQ hPQ hμ hgd)
              (FixedSpace.ev k (γ k))).prod) := by
  set p := closedPart ε hP hQ hPQ hμ hgd
  have hD : ∏ j, discClass P Q (μ j) u ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => discClass_ne_zero P Q (hμ j) hu
  have h1 : Ring.inverse (borderedNormalClass ε hP hQ hPQ hμ hgd u) =
      (∏ j, discClass P Q (μ j) u) • ComplexCohomology.pullback p (Ring.inverse
        (FixedSpace.normalClass (fun j => u / μ j) (-(P + Q) * u) (braneWeights P Q u))) := by
    have h2 := FixedSpace.isUnit_normalClass (g := g) (d := d) (n := n) (fun j => u / μ j)
      (-(P + Q) * u) (braneWeights P Q u)
    exact Ring.inverse_unit ⟨borderedNormalClass ε hP hQ hPQ hμ hgd u, _,
      (smul_mul_smul_comm _ _ _ _).trans (by
        rw [← map_mul, Ring.mul_inverse_cancel _ h2, map_one, inv_mul_cancel₀ hD, one_smul]),
      (smul_mul_smul_comm _ _ _ _).trans (by
        rw [← map_mul, Ring.inverse_mul_cancel _ h2, map_one, mul_inv_cancel₀ hD, one_smul])⟩
  have h3 : (List.ofFn fun k =>
      ComplexCohomology.pullback p (FixedSpace.psi (-(P + Q) * u) k) ^ κ k *
        ComplexCohomology.pullback p (FixedSpace.ev k (γ k))).prod = ComplexCohomology.pullback p
      (List.ofFn fun k => FixedSpace.psi (-(P + Q) * u) k ^ κ k * FixedSpace.ev k (γ k)).prod := by
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_mul, map_pow]
  rw [h1, h3, borderedVirtualClass, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, map_smul,
    fixedIntegral_eq_integral_virtualClass hP hQ hu hμ κ γ hgd]
  refine Eq.trans ?_ (congrArg (_ • ·) (borderedIntegral_pullback _).symm)
  rw [prod_div_distrib, smul_eq_mul]
  ring

/-- **The open Gromov–Witten invariants of a torus knot** are the integrals over the virtual class
of the space of the fixed maps with boundary of the classes `γ` that are pulled back by the
evaluation maps, over the Euler class of the virtual normal bundle. -/
theorem openInvariant_eq_borderedIntegral (γ : Fin n → Fin 2 → ℚ) :
    let p := closedPart ε hP hQ hPQ hμ hgd
    (openInvariant P Q g d μ (List.ofFn γ) : ℂ) =
      borderedIntegral ε hP hQ hPQ hμ hgd (borderedVirtualClass ε hP hQ hPQ hμ hgd 1 *
        Ring.inverse (borderedNormalClass ε hP hQ hPQ hμ hgd 1) * (List.ofFn fun k =>
          ComplexCohomology.pullback p (FixedSpace.ev k fun i => (γ k i : ℂ))).prod) := by
  intro p
  have h1 : (openInvariant P Q g d μ (List.ofFn γ) : ℂ) = _ :=
    (existsUnique_ratCast_eq_fixedIntegral P Q g d μ (List.ofFn γ)).choose_spec.1
  rw [h1, List.map_ofFn]
  refine (fixedIntegral_eq_borderedIntegral ε hP hQ hPQ hμ hgd one_ne_zero 0 _).trans ?_
  simp only [Pi.zero_apply, pow_zero, one_mul, p]

end GromovWitten.FixedMaps
