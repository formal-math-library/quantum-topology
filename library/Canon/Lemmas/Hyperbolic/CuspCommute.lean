/-
Commuting independent elements of a structure with cusps lie in the group of a cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspMalnormal
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic

/-!
# Abelian subgroups of rank two lie in cusp groups

Commuting independent elements are parabolic, so the deep part of a horoball at the fixed point
of the first is mapped into one of the horoballs of the cusps, and a conjugate of that element
lies in the group of this cusp.  As cusp groups are malnormal, so does the same conjugate of the
second.

## Main results

* `Hyperbolic.CompleteStructure.CuspBasis.exists_conj_eq_of_commute`
-/

open Matrix Set

noncomputable section

namespace Hyperbolic.CompleteStructure.CuspBasis

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- **An abelian subgroup of rank two lies in the group of a cusp, up to conjugation.** -/
theorem exists_conj_eq_of_commute (B : S.CuspBasis k)
    (hπ : Function.Surjective (moebius.subgroupComap S.Γ)) {x y : S.Γ} (hxy : x * y = y * x)
    (hind : ∀ m n : ℤ, x ^ m * y ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (i : Fin k) (γ : S.Γ) (d e : ℤ × ℤ),
      γ * x * γ⁻¹ = B.meridian i ^ d.1 * B.longitude i ^ d.2 ∧
        γ * y * γ⁻¹ = B.meridian i ^ e.1 * B.longitude i ^ e.2 := by
  have hx : x ≠ 1 := fun h => one_ne_zero (hind 1 0 (by simp [h])).1
  obtain ⟨A, hA, htr⟩ := exists_moebius_trace_eq_two_of_commute S.free S.properlyDiscontinuous
    x.2 y.2 (congrArg Subtype.val hxy) fun m n h => hind m n (Subtype.ext (by simpa using h))
  obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2
    ⟨fun h => hx (Subtype.ext (hA.trans h)), Or.inl (by rw [Matrix.trace_fin_two]; exact htr)⟩
  rw [moebius_affineMatrix_zero_one] at hP
  have hshift : ∀ p, (x : UpperHalfSpace ≃ᵢ UpperHalfSpace) (P • p) =
      P • UpperHalfSpace.shift 1 p := fun p => by
    rw [hA, hP, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← map_inv, moebius_apply,
      moebius_apply, inv_smul_smul]
    rfl
  obtain ⟨g, a, b, -, hm, hl, hprec, K, hK, hcov⟩ := B.isCuspBasis
  obtain ⟨i, γ₀, T, hγ₀, hT, hdeep⟩ := S.exists_forall_lt_t_apply_mem_horoball one_ne_zero hshift
    g a b B.meridian B.longitude hm hl hprec hK hcov
  let γ : S.Γ := ⟨γ₀, hγ₀⟩
  let q : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith)
  have hq : T < q.t := by simp [q]
  have hmem : ((γ * x * γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ₀ (P • q)) ∈
      horoball (g i) := by
    show γ₀ ((x : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ₀⁻¹ (γ₀ (P • q)))) ∈ _
    rw [show γ₀⁻¹ (γ₀ (P • q)) = P • q from γ₀.symm_apply_apply _, hshift]
    exact hdeep _ hq
  obtain ⟨d, hd⟩ := (B.mem_closure_pair_iff i _).1
    (hprec i i _ (γ * x * γ⁻¹).2 ⟨_, ⟨_, hdeep q hq, rfl⟩, hmem⟩).2
  have hd' : γ * x * γ⁻¹ = B.meridian i ^ d.1 * B.longitude i ^ d.2 := (Subtype.ext hd).symm
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd'
    exact hx hd'
  obtain ⟨e, he⟩ := B.exists_eq_of_conj_eq i hπ hd0 (γ := γ * y * γ⁻¹) (d' := d) (by
    rw [← hd']
    calc γ * y * γ⁻¹ * (γ * x * γ⁻¹) * (γ * y * γ⁻¹)⁻¹ = γ * (y * x) * y⁻¹ * γ⁻¹ := by group
      _ = γ * x * γ⁻¹ := by rw [← hxy]; group)
  exact ⟨i, γ, d, e, hd', he⟩

end Hyperbolic.CompleteStructure.CuspBasis

end
