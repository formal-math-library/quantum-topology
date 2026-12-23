/-
The parity of the Maslov index of three Lagrangian subspaces.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.LinearAlgebra.LagrangianTriple

/-!
# The parity of the Maslov index

The quadratic form whose signature is the Maslov index of three Lagrangian subspaces has a rank
that the dimensions of their intersections determine, so they determine the index modulo two.

## Main results

* `LaszloTransport.even_maslovIndexB_add`.
-/

open Module QuadraticForm LinearMap.BilinForm

noncomputable section

namespace LaszloTransport

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V} {A B C : Submodule ℝ V}

/-- The dimension of a subspace that contains the kernel of a linear map. -/
theorem finrank_eq_of_ker_le {K W : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup W] [Module ℝ W] (f : K →ₗ[ℝ] W) {R : Submodule ℝ K}
    (hR : LinearMap.ker f ≤ R) :
    finrank ℝ R = finrank ℝ (R.map f) + finrank ℝ (LinearMap.ker f) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict R), LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hR).finrank_eq]

/-- **The parity of the Maslov index** of three Lagrangian subspaces. -/
theorem even_maslovIndexB_add (hω : ω.IsAlt) (hA : ω.IsLagrangianB A) (hB : ω.IsLagrangianB B)
    (hC : ω.IsLagrangianB C) :
    Even (ω.maslovIndexB A B C + ((finrank ℝ B + finrank ℝ ↥(A ⊓ B) + finrank ℝ ↥(B ⊓ C) +
      finrank ℝ ↥(A ⊓ C) : ℕ) : ℤ)) := by
  set Q := maslovForm ω A B C
  let p : maslovDomain A B C →ₗ[ℝ] V := LinearMap.snd ℝ V V ∘ₗ (maslovDomain A B C).subtype
  have hmem : ∀ x : V × V, x ∈ maslovDomain A B C ↔ x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∈ C :=
    fun x => by simp [maslovDomain, Submodule.mem_prod, and_assoc]
  -- the polar form
  have hpol : ∀ x y : maslovDomain A B C, QuadraticMap.polarBilin Q x y =
      2 * ω (x : V × V).2 (y : V × V).1 := by
    rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨a', b'⟩, hy⟩
    obtain ⟨ha, hb, hc⟩ := (hmem _).1 hx
    obtain ⟨ha', hb', hc'⟩ := (hmem _).1 hy
    have h0 := hC.apply_eq_zero hc hc'
    have h1 : -ω b' a = ω a b' := LinearMap.IsAlt.neg (B := ω) hω b' a
    simp only [map_add, LinearMap.add_apply, hA.apply_eq_zero ha ha',
      hB.apply_eq_zero hb hb'] at h0
    have hQ : ∀ z : maslovDomain A B C, Q z = ω (z : V × V).2 (z : V × V).1 := fun z => by
      simp [Q, maslovForm, hω.self_eq_zero]
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ, hQ, hQ]
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
    linarith
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hmemrad : ∀ x : maslovDomain A B C, x ∈ Q.radical ↔
      ∀ y : maslovDomain A B C, ω (x : V × V).2 (y : V × V).1 = 0 := fun x => by
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff]
    simp [hpol]
  have hker : LinearMap.ker p ≤ Q.radical := fun x hx => (hmemrad x).2 fun y => by
    rw [show (x : V × V).2 = 0 from hx, map_zero, LinearMap.zero_apply]
  have h1 := finrank_eq_of_ker_le p hker
  have h2 := LinearMap.finrank_range_add_finrank_ker p
  have h3 := sigPos_add_sigNeg_add_radical (Q := Q)
  -- the images
  have hrange : LinearMap.range p = B ⊓ (A ⊔ C) := by
    ext v
    constructor
    · rintro ⟨⟨⟨a, b⟩, hx⟩, rfl⟩
      obtain ⟨ha, hb, hc⟩ := (hmem _).1 hx
      exact ⟨hb, Submodule.mem_sup.2 ⟨-a, A.neg_mem ha, a + b, hc, by abel⟩⟩
    · rintro ⟨hb, hv⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
      exact ⟨⟨(-a, a + c), (hmem _).2 ⟨A.neg_mem ha, hb, by simpa using hc⟩⟩, rfl⟩
  have hrad : Q.radical.map p = A ⊓ B ⊔ B ⊓ C := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hb := ((hmem _).1 x.2).2.1
      have h : (x : V × V).2 ∈ ω.orthogonal (A ⊓ (B ⊔ C)) := by
        rintro a ⟨ha, hbc⟩
        obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hbc
        have h := (hmemrad x).1 hx ⟨(b + c, -b), (hmem _).2 ⟨ha, B.neg_mem hb, by simpa using hc⟩⟩
        show ω _ _ = 0
        rw [← hω.neg_eq, h, neg_zero]
      rw [IsLagrangianB.orthogonal_inf_sup hω hB hA hC] at h
      obtain ⟨a, ha, d, hd, he⟩ := Submodule.mem_sup.1 h
      exact Submodule.mem_sup.2 ⟨a, ⟨ha, by
        rw [eq_sub_of_add_eq he]
        exact B.sub_mem hb hd.1⟩, d, hd, he⟩
    · intro hv
      obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.1 hv
      refine ⟨⟨(-a, a + d), (hmem _).2 ⟨A.neg_mem ha.1, B.add_mem ha.2 hd.1, by simpa using hd.2⟩⟩,
        (hmemrad _).2 fun y => ?_, rfl⟩
      obtain ⟨hy, hy', hc⟩ := (hmem _).1 y.2
      have h := hC.apply_eq_zero hd.2 hc
      rw [map_add, hB.apply_eq_zero hd.1 hy', add_zero] at h
      rw [map_add, LinearMap.add_apply, hA.apply_eq_zero ha.1 hy, h, add_zero]
  have h4 := finrank_add_finrank_orthogonal_of_ker_le (hB.ker_le hω)
  have h5 := finrank_add_finrank_orthogonal_of_ker_le (β := ω) (X := B ⊓ (A ⊔ C))
    (le_inf (hB.ker_le hω) ((hA.ker_le hω).trans le_sup_left))
  rw [hω.isLagrangian_iff_orthogonal_eq.1 hB] at h4
  rw [IsLagrangianB.orthogonal_inf_sup hω hA hB hC] at h5
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq B (A ⊓ C)
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (B ⊓ C)
  rw [show A ⊓ B ⊓ (B ⊓ C) = B ⊓ (A ⊓ C) by ac_nf] at h7
  rw [hrange] at h2
  rw [hrad] at h1
  change Even ((sigPos Q : ℤ) - (sigNeg Q : ℤ) + _)
  rw [Int.even_iff]
  omega

end LaszloTransport

end
