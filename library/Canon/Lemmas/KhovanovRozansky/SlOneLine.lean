import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Lemmas.KhovanovRozansky.SlOneHomology

/-!
# The endomorphisms of link homology for `n = 1`

For `n = 1` the sum of all spaces of the homology of a link diagram is a line, so that each of its
endomorphisms is a multiple of the identity.
-/

noncomputable section

open scoped DirectSum

namespace KhovanovRozansky

variable (D : Diagram.PD) (o : D.Orientation)

/-- For `n = 1` link homology is spanned by one class. -/
theorem exists_forall_eq_smul_one :
    ∃ e : ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology 1 D o a.1 a.2), ∀ w, ∃ r : ℚ, w = r • e := by
  classical
  obtain ⟨ε₀, h⟩ := exists_finrank_homology_linkComplex_one D o
  have hfin := finite_homology_linkComplex 1 D o
  have hzero : ∀ a : ℤ × ℤ, a ≠ (0, 0) → Subsingleton (linkHomology 1 D o a.1 a.2) := fun a ha => by
    have hs : ∀ ε, Subsingleton ((linkComplex 1 D o ε a.2).homology a.1) := fun ε => by
      refine Module.finrank_zero_iff.1 ((h ε a.1 a.2).trans (if_neg fun h' => ha ?_))
      exact Prod.ext h'.2.1 h'.2.2
    have h0 := hs 0
    have h1 := hs 1
    exact inferInstanceAs (Subsingleton
      (((linkComplex 1 D o 0 a.2).homology a.1) × ((linkComplex 1 D o 1 a.2).homology a.1)))
  have hone : Module.finrank ℚ (linkHomology 1 D o 0 0) = 1 := by
    have h0 := hfin 0 0 0
    have h1 := hfin 1 0 0
    change Module.finrank ℚ
      (((linkComplex 1 D o 0 0).homology 0) × ((linkComplex 1 D o 1 0).homology 0)) = 1
    rw [Module.finrank_prod, h, h]
    rcases (show ∀ ε : ZMod 2, ε = 0 ∨ ε = 1 by decide) ε₀ with rfl | rfl <;> simp
  obtain ⟨z, -, hz⟩ := finrank_eq_one_iff'.1 hone
  refine ⟨DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology 1 D o a.1 a.2)) (0, 0) z,
    fun w => ?_⟩
  obtain ⟨r, hr⟩ := hz (w (0, 0))
  refine ⟨r, DFinsupp.ext fun a => ?_⟩
  by_cases ha : a = (0, 0)
  · subst ha
    rw [← hr]
    exact (congrArg (r • ·) (DirectSum.lof_apply (M := fun a : ℤ × ℤ =>
      ModuleCat.of ℚ (linkHomology 1 D o a.1 a.2)) ℚ (0, 0) z)).symm
  · have := hzero a ha
    exact Subsingleton.elim _ _

/-- For `n = 1` every endomorphism of link homology is a multiple of the identity. -/
theorem exists_eq_smul_id_one
    (φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology 1 D o a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology 1 D o a.1 a.2)) :
    ∃ c : ℚ, φ = c • LinearMap.id := by
  obtain ⟨e, he⟩ := exists_forall_eq_smul_one D o
  obtain ⟨c, hc⟩ := he (φ e)
  refine ⟨c, LinearMap.ext fun w => ?_⟩
  obtain ⟨r, rfl⟩ := he w
  rw [map_smul, hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

end KhovanovRozansky
