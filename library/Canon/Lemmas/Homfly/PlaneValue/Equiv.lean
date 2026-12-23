/-
The skein of the plane is free of rank one on the empty link.
-/
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.PlaneValue.Span

/-!
# The skein of the plane is free of rank one

A linear form on the skein of the plane that takes the class of a framed link to its value gives,
with the spanning by the empty link, a linear equivalence with the ring; the values lie in the
subring of the parameters.

## Main results

* `Homfly.exists_planeEquiv_of_linearMap`.
-/

noncomputable section

namespace Homfly

open Set

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R}

/-- A linear form with the values of framed links is an equivalence, with values in the subring
of the parameters. -/
theorem exists_planeEquiv_of_linearMap (hz : IsUnit z) {z' : R} (hz' : z' * z = 1)
    (Φ : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R)
    (hΦ : ∀ L, Φ (ClosedSkein.mk x v z L) = planeInvariant x v hz L) :
    ∃ H : ClosedSkein (univ : Set ℂ) x v z ≃ₗ[R] R,
      (∀ L, H (ClosedSkein.mk x v z L) = planeInvariant x v hz L) ∧
      ∀ L, H (ClosedSkein.mk x v z L) ∈ Subring.closure
        ({(x : R), ↑x⁻¹, (v : R), ↑v⁻¹, z, z'} : Set R) := by
  set e := ClosedSkein.mk x v z (ClosedLink.empty (univ : Set ℂ)) with he
  have h1 : Φ e = 1 := by rw [he, hΦ, planeInvariant_empty]
  have hmk : ∀ L, ClosedSkein.mk x v z L = Φ (ClosedSkein.mk x v z L) • e := fun L => by
    obtain ⟨c, -, hc⟩ := exists_mem_closure_mk_eq_smul_empty x v z hz' L
    rw [hc, map_smul, ← he, h1, smul_eq_mul, mul_one]
  have hall : ∀ a, a = Φ a • e := by
    intro a
    obtain ⟨b, rfl⟩ := ClosedSkein.proj_surjective univ x v z a
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, zero_smul]
    | add b b' hb hb' => rw [map_add, map_add, add_smul, ← hb, ← hb']
    | single q c =>
      obtain ⟨L, rfl⟩ := Quot.exists_rep q
      rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_assoc]
      exact congrArg (c • ·) (hmk L)
  refine ⟨LinearEquiv.ofLinearMap Φ (LinearMap.toSpanSingleton R _ e)
    (LinearMap.ext_ring ?_) (LinearMap.ext fun a => (hall a).symm), hΦ, fun L => ?_⟩
  · simp [h1]
  · obtain ⟨c, hc, hL⟩ := exists_mem_closure_mk_eq_smul_empty x v z hz' L
    show Φ (ClosedSkein.mk x v z L) ∈ _
    rwa [hL, map_smul, ← he, h1, smul_eq_mul, mul_one]

end Homfly
