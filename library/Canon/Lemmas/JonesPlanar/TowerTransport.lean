/-
A planar algebra identified with the relative commutants of a Jones tower is the planar algebra of
that tower.
-/
import Canon.Subfactor.TowerPlanarAlgebra
import Canon.Lemmas.PlanarAlgebra.Transport
import Canon.Lemmas.Subfactor.TowerPresentationUnique

/-!
# The planar algebra of a tower, through an identification of its relative commutants

Let algebra isomorphisms of the relative commutants `(T 0)' ∩ T k` onto the levels of a planar
algebra `Φ` be compatible with the inclusions, carry the Jones projections to the tangles `E i`
divided by `δ`, and carry the two trace-preserving expectations to the two closures divided by
`δ`.  Then they carry the planar algebra of the tower to `Φ`: they commute with all tangles.

## Main results

* `Subfactor.IsTowerPlanarAlgebra.map_toFun_relabel`: the identification commutes with tangles.
-/

open PlanarAlgebraB

universe u v w

namespace Subfactor.IsTowerPlanarAlgebra

/-- Adding a string on the right of `E i` gives `E i` on one more string. -/
private theorem jonesE_succ {L : ℕ → Type u} {k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k) :
    (TangleB.jonesE k i : TangleB L false k k).addStrand = TangleB.jonesE (k + 1) i := by
  unfold TangleB.jonesE
  rw [dif_pos ⟨hi, hk⟩, dif_pos ⟨hi, Nat.le_succ_of_le hk⟩]
  rfl

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl'}
  {L : ℕ → Type u} {P : ℕ → Type w} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  {Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i}

/-- Isomorphisms of the relative commutants of a Jones tower onto the levels of a planar algebra
that respect inclusions, Jones projections and both closures carry the planar algebra of the
tower to that planar algebra: they commute with every tangle, a label being read in the tower as
the preimage of the value of its box. -/
theorem map_toFun_relabel (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (h : IsAlgebraicJonesTower T e tr) (hδ : δ ≠ 0)
    (hincl : ∀ (i : ℕ) (x : relativeCommutant (T 0) (T i))
      (x' : relativeCommutant (T 0) (T (i + 1))), (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x))
    (hjones : ∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
      Ω (i + 1) x =
        (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i)))
    (hcap : ∀ (i : ℕ) (E : B → B), IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
        (relativeCommutant (T 0) (T (i + 1))) E →
      ∀ (x : relativeCommutant (T 0) (T (i + 1)))
        (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
        Φ.toFun (i + 1) y = Ω (i + 1) x →
        ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
          Ω (i + 1) x' =
            (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y))
    (hclose : ∀ (i : ℕ) (E : B → B), IsTraceExpectation tr (T i) (T (i + 1)) E →
      ∀ (x : relativeCommutant (T 0) (T (i + 1)))
        (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
        Φ.toFun (i + 1) y = Ω (i + 1) x →
        ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
          Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y))
    (k : ℕ) (S : TangleB L false k k) :
    Ω k (Ψ.toFun k (MonoidAlgebra.of ℂ _
      (TangleB.relabel (fun j l => (Ω j).symm (Φ.toFun j (MonoidAlgebra.of ℂ _ (TangleB.box l))))
        S))) = Φ.toFun k (MonoidAlgebra.of ℂ _ S) := by
  obtain ⟨-, -, hbox, hE, E', E, hE', hEx, hΨclose⟩ := hΨ
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ
  have hbox' : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := fun k x => (hbox k x).1
  have hincl' : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Ω (k + 1) (incl' k x) = incl k (Ω k x) := fun k x => hincl k x _ (hbox k x).2.1
  have hjonesΩ : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      Ω k (Ψ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i))) =
        Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) := by
    intro k i hi hik
    induction k, hik using Nat.le_induction with
    | base =>
      obtain ⟨x, hx, hΩx⟩ := hjones i hi
      have e1 : Ψ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i)) = (δ : ℂ) • x :=
        Subtype.ext ((hE (i + 1) i hi le_rfl).trans (congrArg ((δ : ℂ) • ·) hx.symm))
      rw [e1, map_smul, hΩx, smul_inv_smul₀ hδ0]
    | succ k hik ih =>
      rw [← jonesE_succ hi hik, ← jonesE_succ hi hik,
        Ψ.map_addStrand, hincl', ih, Φ.map_addStrand]
  have hclose' : ∀ (k : ℕ)
      (S' : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1))
      (S : TangleB L false (k + 1) (k + 1)),
      Ω (k + 1) (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S')) =
        Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S) →
      Ω k (Ψ.toFun k (MonoidAlgebra.of ℂ _ S'.closeRight)) =
        Φ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) := by
    intro k S' S hS
    obtain ⟨x', hx', hΩx'⟩ := hclose k _ (hEx k) _ _ hS.symm
    have e1 : Ψ.toFun k (MonoidAlgebra.of ℂ _ S'.closeRight) = (δ : ℂ) • x' :=
      Subtype.ext ((IsAlgebraicJonesTower.toFun_closeRight Ψ hbox'
        (fun k x => (hΨclose k x).2) S').trans (congrArg ((δ : ℂ) • ·) hx'.symm))
    rw [e1, map_smul, hΩx', smul_inv_smul₀ hδ0, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
  refine Φ.map_toFun_relabel Ψ Ω _ (fun k l => ?_) hjonesΩ hincl' hclose' (fun k S' S hS => ?_)
    (fun k q hq => ?_) k S
  · rw [hbox', AlgEquiv.apply_symm_apply]
  · obtain ⟨x', hx', hΩx'⟩ := hcap k _ (hE' (k + 1)) _ _ hS.symm
    have e1 : Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S'.capLeft) = (δ : ℂ) • x' := by
      rw [Ψ.toFun_capLeft_congr (hbox' (k + 1) (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S'))).symm]
      exact Subtype.ext ((hΨclose k _).1.trans (congrArg ((δ : ℂ) • ·) hx'.symm))
    rw [e1, map_smul, hΩx', smul_inv_smul₀ hδ0, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
  · have e1 : Ψ.toFun k (MonoidAlgebra.of ℂ _
        (1 : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)).closeRight) =
        (δ : ℂ) • 1 := by
      refine Subtype.ext ?_
      rw [IsAlgebraicJonesTower.toFun_closeRight Ψ hbox' (fun k x => (hΨclose k x).2),
        Ψ.toFun_of_one]
      show (δ : ℂ) • E k 1 = (δ : ℂ) • (1 : B)
      rw [h.traceExpectation_one (hEx k)]
    have e2 := hclose' k 1 (1 : TangleB L false (k + 1) (k + 1))
      (by rw [Ψ.toFun_of_one, map_one, Φ.toFun_of_one])
    rw [e1, map_smul, map_one] at e2
    rw [← e2, smul_mul_assoc, one_mul] at hq
    exact (smul_eq_zero.mp hq).resolve_left hδ0

end Subfactor.IsTowerPlanarAlgebra
