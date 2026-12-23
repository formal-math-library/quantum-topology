/-
Mostow's rigidity theorem for an equivariant quasiconformal homeomorphism.
-/
import Canon.Lemmas.Analysis.QuasisymmetricDifferentiable
import Canon.Lemmas.Hyperbolic.Rigidity.Covolume.Recurrence
import Canon.Lemmas.Hyperbolic.Rigidity.Quasiconformal.Coarse
import Canon.Lemmas.Hyperbolic.Rigidity.Zoom

/-!
# An equivariant quasiconformal homeomorphism is at finite covolume a conjugation

Let a group of isometries of hyperbolic space of dimension at least three have a non-zero finite
invariant measure on its cosets, torsion allowed, and let a quasiconformal homeomorphism intertwine
it with an action by isometries. The homeomorphism is a quasi-isometry, so it has a quasisymmetric
boundary map. Almost every boundary point is conical, so the boundary map is differentiable with
injective derivative at a conical point, and zooming in there it is the boundary map of an
isometry, which conjugates the one action to the other.

## Main result

* `Hyperbolic.HalfSpaceModel.exists_conj_isometry_of_quasiconformal`
-/

open Real Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ} [TopologicalSpace (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]
  [IsTopologicalGroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]
  [SecondCountableTopology (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)]

/-- **Mostow's main theorem**: an isomorphism, or any homomorphism into the isometries, of a group
of finite covolume that is induced by a quasiconformal homeomorphism is a conjugation by an
isometry, in dimension at least three. -/
theorem exists_conj_isometry_of_quasiconformal (hn : 2 ≤ n)
    (hev : ∀ x, Continuous fun g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => g x)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    [MeasurableSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)]
    [BorelSpace ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)]
    (m : Measure ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ)) [IsFiniteMeasure m]
    [SMulInvariantMeasure (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
      ((HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ⧸ Γ) m] (hm : m ≠ 0)
    (θ : Γ →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n) {M : ℝ}
    (hφ : ∀ x, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z, dist y x = s → dist z x = s →
      dist (φ y) (φ x) ≤ M * dist (φ z) (φ x))
    (he : ∀ (γ : Γ) x, φ ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) x) = θ γ (φ x)) :
    ∃ Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      ∀ γ : Γ, θ γ = Φ * (γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) * Φ⁻¹ := by
  obtain ⟨L, C, hcb⟩ := exists_isCoarseBilipschitz_of_dilatation (n := n) (by omega) M
  have hF := hcb φ hφ
  have hL : 0 < L := zero_lt_one.trans_le hF.one_le
  obtain ⟨H, hH⟩ := exists_boundaryData (n := n) L C hL
  obtain ⟨T, f, hB⟩ := hH φ hF ⟨0, fun z => ⟨φ.symm z, by simp⟩⟩
  set p₀ : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨u, A, ⟨R, hu⟩, hA, hd⟩ := Quasisymmetric.exists_hasFDerivAt_injective_ae hn
    hB.continuous hB.bijective hB.one_le hB.quasisymmetric
    (ae_conical_of_finiteInvariant m (by omega) hev hm p₀)
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometry (by omega) (L := L) (C := C) hL.le
    (fun p q => (T.dist_eq _ _).trans_le (hF.upper p q)) Γ.subtype
    ((MulAut.conj T).toMonoidHom.comp θ) (fun γ p => by simp [he]) p₀ hA hd (R := R)
    (fun ε hε => by
      obtain ⟨s, hs, hsε, g, hg, hd⟩ := hu ε hε
      exact ⟨s, hs, hsε, ⟨g, hg⟩, hd⟩)
    (fun ξ => by
      obtain ⟨g, hg, hne⟩ := exists_boundaryMap_ne_of_finiteInvariant m (by omega) hev hm ξ
      exact ⟨⟨g, hg⟩, hne⟩)
  refine ⟨T⁻¹ * Φ, fun γ => ?_⟩
  have h := hΦ γ
  simp only [Subgroup.coe_subtype, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, MulAut.conj_apply] at h
  rw [eq_mul_inv_iff_mul_eq, mul_assoc T⁻¹ Φ, h]
  group

end Hyperbolic.HalfSpaceModel

end
