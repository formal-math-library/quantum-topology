import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Chain
import Canon.Published.CStarDynamics.CovariantRepresentation

/-!
# Covariant pairs and covariant representations

`CStarAlgebra.IsCovariantPair β c ρ u` says that the unitary operators `u g` implement the
automorphisms `β g` of a C⋆-algebra in the representation `ρ` and multiply up to the numbers `c g h`
of modulus one.  `Published.CStarDynamics.IsCovariantRepresentation` is this notion for a twisted
C⋆-dynamical system, which consists of an action and a normalised 2-cocycle.

For such a system the two notions are the same.  On a nonzero Hilbert space the numbers `c g h` of
any covariant pair satisfy the cocycle identity, but `c 1 1` may be any number of modulus one.
Therefore a covariant pair for an action is a covariant representation of a system up to a constant
factor.

## Main results

* `Published.Links.CovariantRepresentation.isCovariantPair_iff`: the notions agree for every twisted
  system.
* `Published.Links.CovariantRepresentation.isCovariantPair_iff_exists`: all covariant pairs for
  actions come from covariant representations.
-/

open Published.CStarDynamics

namespace Published.Links.CovariantRepresentation

/-- A number of the circle is a unitary element of `ℂ`. -/
theorem coe_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> simp [← Circle.coe_inv_eq_conj]

/-- Conjugation with an element does not change when the element is multiplied by a number of the
circle. -/
theorem smul_mul_mul_star_smul {A : Type*} [CStarAlgebra A] (z : Circle) (u a : A) :
    ((z : ℂ) • u) * a * star ((z : ℂ) • u) = u * a * star u := by
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    Unitary.mul_star_self_of_mem (coe_mem_unitary z), one_smul]

variable {G B K : Type*} [Group G] [CStarAlgebra B] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} {u : G → unitary (K →L[ℂ] K)}

/-- **Covariant pairs are covariant representations.** For a twisted C⋆-dynamical system `S`, the
representation `ρ` and the unitaries `u` are a covariant pair, `CStarAlgebra.IsCovariantPair`, for
the action and the cocycle of `S` if and only if they are a covariant representation of `S`,
`Published.CStarDynamics.IsCovariantRepresentation`. -/
theorem isCovariantPair_iff (S : TwistedSystem G B) :
    CStarAlgebra.IsCovariantPair (fun g => S.action g) (fun g h => (S.cocycle g h : ℂ)) ρ u ↔
      IsCovariantRepresentation S ρ u :=
  ⟨fun h => ⟨fun g a => (h.implements g a).symm, h.mul⟩,
    fun h => ⟨fun g a => (h.implements g a).symm, h.mul, fun _ _ => Circle.norm_coe _⟩⟩

/-- On a nonzero Hilbert space the numbers `c g h` of a covariant pair satisfy the cocycle
identity. -/
theorem cocycle_mul_cocycle [Nontrivial K] {β : G → B ≃⋆ₐ[ℂ] B} {c : G → G → ℂ}
    (h : CStarAlgebra.IsCovariantPair β c ρ u) (g k l : G) :
    c g k * c (g * k) l = c k l * c g (k * l) := by
  have hu : (u (g * k * l) : K →L[ℂ] K) ≠ 0 := fun h0 => by
    have := Unitary.star_mul_self_of_mem (u (g * k * l)).2
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have h1 : (u g : K →L[ℂ] K) * u k * u l =
      (c g k * c (g * k) l) • (u (g * k * l) : K →L[ℂ] K) := by
    rw [h.mul, smul_mul_assoc, h.mul, smul_smul]
  have h2 : (u g : K →L[ℂ] K) * u k * u l =
      (c k l * c g (k * l)) • (u (g * k * l) : K →L[ℂ] K) := by
    rw [mul_assoc, h.mul, mul_smul_comm, h.mul, smul_smul, mul_assoc]
  exact smul_left_injective ℂ hu (h1.symm.trans h2)

/-- On a nonzero Hilbert space every covariant pair, `CStarAlgebra.IsCovariantPair`, for an action
`β` comes from a covariant representation, `Published.CStarDynamics.IsCovariantRepresentation`, of a
twisted system with the action `β`: its unitaries and its numbers `c g h` are those of the covariant
representation times a number `z` of the circle.  This number is `c 1 1`, so that it is `1` exactly
when `c` is normalised. -/
theorem isCovariantPair_iff_exists [Nontrivial K] {β : G → B ≃⋆ₐ[ℂ] B} {c : G → G → ℂ} :
    CStarAlgebra.IsCovariantPair β c ρ u ∧ (∀ g h b, β (g * h) b = β g (β h b)) ↔
      ∃ (S : TwistedSystem G B) (z : Circle) (v : G → unitary (K →L[ℂ] K)),
        (∀ g, β g = S.action g) ∧ (∀ g h, c g h = z * S.cocycle g h) ∧
          (∀ g, (u g : K →L[ℂ] K) = (z : ℂ) • (v g : K →L[ℂ] K)) ∧
            IsCovariantRepresentation S ρ v := by
  constructor
  · rintro ⟨h, hβ⟩
    obtain ⟨C, hc⟩ : ∃ C : G → G → Circle, ∀ g k, c g k = C g k :=
      ⟨fun g k => ⟨c g k, mem_sphere_zero_iff_norm.2 (h.norm_cocycle g k)⟩, fun _ _ => rfl⟩
    have hC (g k l : G) : C g k * C (g * k) l = C k l * C g (k * l) :=
      Circle.ext (by simpa [hc] using cocycle_mul_cocycle h g k l)
    have h1 (g : G) : C 1 g = C 1 1 := by
      have := hC 1 1 g
      simp only [one_mul] at this
      exact (mul_right_cancel this).symm
    have h2 (g : G) : C g 1 = C 1 1 := by
      have := hC g 1 1
      simp only [mul_one] at this
      exact mul_right_cancel this
    refine ⟨
      { action := MonoidHom.mk' β fun g k => StarAlgEquiv.ext (hβ g k)
        cocycle g k := (C 1 1)⁻¹ * C g k
        cocycle_mul_cocycle g k l := by rw [mul_mul_mul_comm, hC, mul_mul_mul_comm]
        cocycle_one_right g := by rw [h2 g, inv_mul_cancel]
        cocycle_one_left g := by rw [h1 g, inv_mul_cancel] }, C 1 1,
      fun g => ⟨(((C 1 1)⁻¹ : Circle) : ℂ) • (u g : K →L[ℂ] K),
        Unitary.smul_mem_of_mem (coe_mem_unitary _) (u g).2⟩,
      fun _ => rfl, fun g k => ?_, fun g => ?_, ⟨fun g a => ?_, fun g k => ?_⟩⟩
    · rw [← Circle.coe_mul, mul_inv_cancel_left, hc]
    · rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
    · exact (smul_mul_mul_star_smul _ _ _).trans (h.implements g a).symm
    · dsimp only
      rw [smul_mul_assoc, mul_smul_comm, h.mul, hc, smul_smul, smul_smul, smul_smul,
        Circle.coe_mul]
      congr 1
      ring
  · rintro ⟨S, z, v, hβ, hc, hu, h⟩
    refine ⟨⟨fun g b => ?_, fun g k => ?_, fun g k => ?_⟩, fun g k b => ?_⟩
    · rw [hu, smul_mul_mul_star_smul, h.implements, hβ]
    · rw [hu, hu, hu, smul_mul_assoc, mul_smul_comm, h.mul, hc, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    · rw [hc, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
    · rw [hβ, hβ, hβ, map_mul]
      rfl

end Published.Links.CovariantRepresentation
