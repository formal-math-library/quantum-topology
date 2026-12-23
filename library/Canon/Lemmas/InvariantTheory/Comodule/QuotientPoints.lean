/-
Points of the quotient of an affine scheme by a linearly reductive group.
-/
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient
import Canon.Lemmas.ShortProofs.GoodLocus.OrbitMap
import Canon.Lemmas.Unicity.Density

/-!
# Points of an invariant quotient

Let a commutative Hopf algebra with a normalised integral coact on an algebra `A` of finite type
over an algebraically closed field, and let `I` be a stable ideal.  Every point of the spectrum of
the invariants of `A ⧸ I` comes from a point of `A` on which `I` vanishes, and two points of `A`
agree on the invariants exactly when the closures of their orbits meet.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_algHom`: points lift to the algebra.
* `RightComodule.IsAlgebraCoaction.forall_invariants_eq_iff`: points with the same invariants.
-/

noncomputable section

open TensorProduct ShortProofs.GoodLocus

namespace RightComodule

variable {k A H W : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] [CommRing H] [CommRing W] [Algebra k W]

/-- Every point of an algebra with a map from the invariants that vanishes on the ideal comes from a
point of the algebra. -/
theorem IsAlgebraCoaction.exists_algHom [Bialgebra k H] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {I : Ideal A}
    (hI : P.IsStable (I.restrictScalars k)) {π : hP.invariantSubalgebra →ₐ[k] W}
    (h : ∀ s : hP.invariantSubalgebra, s.1 ∈ I → π s = 0) (w : W →ₐ[k] k) :
    ∃ x : A →ₐ[k] k, (∀ a ∈ I, x a = 0) ∧ ∀ s : hP.invariantSubalgebra, x s = w (π s) := by
  let t : Set hP.invariantSubalgebra := {s | w (π s) = 0}
  have hJ : I ⊔ Ideal.span (Subtype.val '' t) ≠ ⊤ := fun htop ↦ by
    have h1 := hP.map_mem_span_of_mem_sup hμ hI π h (s := t) (x := 1)
      (htop ▸ Submodule.mem_top)
    have h2 : Ideal.span (π '' t) ≤ RingHom.ker w := Ideal.span_le.2 <| by
      rintro _ ⟨s, hs, rfl⟩
      exact hs
    exact one_ne_zero ((map_one w).symm.trans ((map_one π) ▸ h2 h1))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨x, hx⟩ := Unicity.exists_algHom_ker_eq (k := k) M
  have hxJ : ∀ a ∈ I ⊔ Ideal.span (Subtype.val '' t), x a = 0 := fun a ha ↦
    RingHom.mem_ker.1 (hx ▸ hJM ha)
  refine ⟨x, fun a ha ↦ hxJ a (le_sup_left (a := I) ha), fun s ↦ ?_⟩
  have hs : s - algebraMap k _ (w (π s)) ∈ t := by simp [t]
  have := hxJ _ (le_sup_right (a := I) (Ideal.subset_span ⟨_, hs, rfl⟩))
  simpa [sub_eq_zero] using this

/-- Two points agree on the invariants exactly when some point lies in the closures of both
orbits. -/
theorem IsAlgebraCoaction.forall_invariants_eq_iff [HopfAlgebra k H] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {x x' : A →ₐ[k] k} :
    (∀ a ∈ P.invariants, x a = x' a) ↔ ∃ y : A →ₐ[k] k,
      (∀ a, orbitMap hP x a = 0 → y a = 0) ∧ ∀ a, orbitMap hP x' a = 0 → y a = 0 := by
  have hinv : ∀ (z : A →ₐ[k] k), ∀ a ∈ P.invariants, orbitMap hP z a = algebraMap k H (z a) :=
    fun z a ha ↦ by
      simp [orbitMap, mem_invariants.1 ha, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro h
    have hJ : RingHom.ker (orbitMap hP x) ⊔ RingHom.ker (orbitMap hP x') ≠ ⊤ := fun htop ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
      have ha' : x (P.reynolds μ a) = 0 := by
        rw [← apply_orbitMap_linear hP, RingHom.mem_ker.1 ha, map_zero]
      have hb' : x' (P.reynolds μ b) = 0 := by
        rw [← apply_orbitMap_linear hP, RingHom.mem_ker.1 hb, map_zero]
      have h1 : P.reynolds μ a + P.reynolds μ b = 1 := by
        rw [← map_add, hab]
        exact P.reynolds_of_mem hμ (one_mem hP.invariantSubalgebra)
      have h2 := congrArg x h1
      rw [map_add, ha', h _ (P.reynolds_mem_invariants hμ b), hb', map_one, add_zero] at h2
      exact zero_ne_one h2
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hJ
    obtain ⟨y, hy⟩ := Unicity.exists_algHom_ker_eq (k := k) M
    exact ⟨y, fun a ha ↦ RingHom.mem_ker.1 (hy ▸ hJM (Ideal.mem_sup_left ha)),
      fun a ha ↦ RingHom.mem_ker.1 (hy ▸ hJM (Ideal.mem_sup_right ha))⟩
  · rintro ⟨y, hy, hy'⟩ a ha
    have key : ∀ z : A →ₐ[k] k, (∀ a, orbitMap hP z a = 0 → y a = 0) → y a = z a := fun z hz ↦ by
      have := hz (a - algebraMap k A (z a))
        (by rw [map_sub, hinv z a ha, AlgHom.commutes, sub_self])
      simpa [sub_eq_zero] using this
    exact (key x hy).symm.trans (key x' hy')

end RightComodule
