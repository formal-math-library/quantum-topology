import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Line
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# Common lattices on a larger disc from those on a smaller one

The pairs on a larger disc that restrict into a common lattice on a smaller one form a common
lattice with the same quotients.  So the relative determinant on the smaller disc is canonically
that on the larger one.

## Main results

* `LanglandsStatement.RelativeDet.exists_restrictedLattice`
* `LanglandsStatement.RelativeDet.exists_isExtensionOf_of_restriction`
-/

noncomputable section

universe u

open LanglandsTheory.RunMul

namespace LanglandsStatement.RelativeDet

open RankedDet (Stage)

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J J' : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB JB' : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- Isomorphic quotients are extended along the identity. -/
theorem isExtendedQuotient_of_equiv {K : Submodule B P₀} {L : Submodule A N₀}
    (e : (P₀ ⧸ K) ≃ₗ[R] N₀ ⧸ L) (he : ∀ v, e (K.mkQ v) = L.mkQ (π₀ v)) :
    IsExtendedQuotient π₀ K L :=
  ⟨e.toLinearMap, he, IsBaseChange.ofEquiv e⟩

/-- The quotient by the inverse image of a submodule, under a map that is surjective modulo it. -/
theorem exists_equiv_quotient {K : Submodule B P₀} {L : Submodule A N₀}
    (hπ : Function.Surjective (L.mkQ.restrictScalars R ∘ₗ π₀)) (h : ∀ u, u ∈ K ↔ π₀ u ∈ L) :
    ∃ e : (P₀ ⧸ K) ≃ₗ[R] N₀ ⧸ L, ∀ v, e (K.mkQ v) = L.mkQ (π₀ v) := by
  obtain ⟨q, hq, hqe⟩ := exists_quotientMap_of_surjective_comp K L hπ fun u hu => (h u).1 hu
  refine ⟨LinearEquiv.ofBijective q ⟨(injective_iff_map_eq_zero q).2 fun v hv => ?_, hq⟩, hqe⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).2
    ((h v).2 ((Submodule.Quotient.mk_eq_zero _).1 ((hqe v).symm.trans hv)))

variable (H : IsStageRestriction π₀ π₁ J' Γ JB' ΓB) {ψ : B →+* A}
  (hπ₀ : ∀ b u, π₀ (b • u) = ψ b • π₀ u) (hπ₁ : ∀ b u, π₁ (b • u) = ψ b • π₁ u)
  (hJB : ∃ a, JB ^ a ≤ JB') (hcof : ∀ L : CommonLattice R J Γ, ∃ s : Stage R J' Γ, s.1.1 ≤ L.pairs)

include H hπ₀ hπ₁ hJB hcof in
/-- **The pairs that restrict into a common lattice are one with the same quotients.** -/
theorem exists_restrictedLattice (L : CommonLattice R J Γ) :
    ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
      ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs := by
  let K : Submodule B (P₀ × P₁) :=
    { carrier := {p | p ∈ ΓB ∧ (π₀ p.1, π₁ p.2) ∈ L.pairs}
      zero_mem' := ⟨zero_mem _, by
        rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
        exact zero_mem L.pairs⟩
      add_mem' := fun {p q} hp hq => ⟨add_mem hp.1 hq.1, by
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        exact add_mem hp.2 hq.2⟩
      smul_mem' := fun b p hp => ⟨ΓB.smul_mem b hp.1, by
        rw [Prod.smul_fst, Prod.smul_snd, hπ₀, hπ₁]
        exact L.pairs.smul_mem (ψ b) hp.2⟩ }
  have hl (u : P₀) : u ∈ K.map (LinearMap.fst B P₀ P₁) ↔ π₀ u ∈ L.left := by
    refine ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨_, hp.2, rfl⟩, fun ⟨q, hq, hqu⟩ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := H.exists_fst u ⟨q, L.2.1 hq, hqu⟩
    have e : (π₀ p.1, π₁ p.2) = q := sub_eq_zero.1 (H.eq_zero_fst _
      (sub_mem (H.restrict_mem p hp) (L.2.1 hq)) (sub_eq_zero.2 hqu.symm))
    exact ⟨p, ⟨hp, e ▸ hq⟩, rfl⟩
  have hr (u : P₁) : u ∈ K.map (LinearMap.snd B P₀ P₁) ↔ π₁ u ∈ L.right := by
    refine ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨_, hp.2, rfl⟩, fun ⟨q, hq, hqu⟩ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := H.exists_snd u ⟨q, L.2.1 hq, hqu⟩
    have e : (π₀ p.1, π₁ p.2) = q := sub_eq_zero.1 (H.eq_zero_snd _
      (sub_mem (H.restrict_mem p hp) (L.2.1 hq)) (sub_eq_zero.2 hqu.symm))
    exact ⟨p, ⟨hp, e ▸ hq⟩, rfl⟩
  obtain ⟨s, hs⟩ := hcof L
  obtain ⟨t⟩ := H.nonempty'
  obtain ⟨t', -, ht'⟩ := H.exists_restrict s t
  obtain ⟨a, ha⟩ := hJB
  obtain ⟨N, hN₀, hN₁⟩ := t'.2.2.2.2
  have hK : t'.1.1 ≤ K := fun p hp => ⟨t'.2.1 hp, hs (ht' p hp)⟩
  have hpow : JB ^ (a * N) ≤ JB' ^ N := (pow_mul JB a N).le.trans (Ideal.pow_right_mono ha N)
  have _ := L.2.2.1.1
  have _ := L.2.2.1.2.1
  have _ := L.2.2.2.1
  have _ := L.2.2.2.2.1
  obtain ⟨e₀, he₀⟩ := exists_equiv_quotient (L := L.left) (fun z => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, hu⟩ := H.surjective_fst s (Submodule.Quotient.mk z)
    exact ⟨u, (Submodule.Quotient.eq _).2
      (Submodule.map_mono hs ((Submodule.Quotient.eq _).1 hu))⟩) hl
  obtain ⟨e₁, he₁⟩ := exists_equiv_quotient (L := L.right) (fun z => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, hu⟩ := H.surjective_snd s (Submodule.Quotient.mk z)
    exact ⟨u, (Submodule.Quotient.eq _).2
      (Submodule.map_mono hs ((Submodule.Quotient.eq _).1 hu))⟩) hr
  exact ⟨⟨K, fun p hp => hp.1,
    ⟨Module.Finite.equiv e₀.symm, Module.Projective.of_equiv e₀.symm, a * N,
      (Submodule.smul_mono_left hpow).trans (hN₀.trans (Submodule.map_mono hK))⟩,
    Module.Finite.equiv e₁.symm, Module.Projective.of_equiv e₁.symm, a * N,
      (Submodule.smul_mono_left hpow).trans (hN₁.trans (Submodule.map_mono hK))⟩,
    ⟨fun p hp => hp.2, isExtendedQuotient_of_equiv e₀ he₀, isExtendedQuotient_of_equiv e₁ he₁⟩,
    fun p hp h => ⟨hp, h⟩⟩

include H hπ₀ hπ₁ hJB hcof in
/-- **The relative determinant on a smaller disc is canonically that on a larger one.** -/
theorem exists_isExtensionOf_of_restriction (hJ : ∃ a, J ^ a ≤ J')
    (hcof' : ∀ L : CommonLattice R JB ΓB, ∃ s : Stage R JB' ΓB, s.1.1 ≤ L.pairs) :
    ∃ e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB, IsExtensionOf π₀ π₁ e :=
  H.nonempty.elim fun s => exists_isExtensionOf H.eq_zero_fst H.eq_zero_snd
    (exists_lattice_le hJ H.directed hcof) H.eq_zero_fst' H.eq_zero_snd'
    (exists_lattice_le hJB H.directed' hcof') H.restrict_mem
    (exists_restrictedLattice H hπ₀ hπ₁ hJB hcof) (ofStage hJ s)

end LanglandsStatement.RelativeDet
