/-
The characters of a finite cyclic group in each degree of the framed cohomology.
-/
import Canon.Lemmas.CharacterVariety.FiniteCyclic
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDeformation
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDiagonal
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.FurtherTheory.SkeinFloer.RigidDegrees

/-!
# The degrees of the characters of a finite cyclic group

A representation of a finite cyclic group in `SL₂(ℂ)` is central, with values `±1`, or has an orbit
of dimension two.  A group of order `m` has `m / 2 + 1` characters, of which `(m - 1) / 2` belong to
representations that are not central.

## Main results

* `FurtherTheory.SkeinFloer.rigid_of_isCyclic`
* `FurtherTheory.SkeinFloer.ncard_degreeCharacters_of_isCyclic`
-/

open CharacterVariety FarTopology.SkeinFloer Matrix Polynomial TrivSqZeroExt
open scoped MatrixGroups

namespace FurtherTheory.SkeinFloer

/-- The representations of a finite cyclic group are diagonalisable, their first-order deformations
are conjugations, and their characters are finite in number. -/
theorem rigid_of_isCyclic (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    (∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0) ∧
    (∀ (ρ : G →* SL(2, ℂ)) (σ : G →* SL(2, DualNumber ℂ)),
      (∀ a, (σ a).1.map fst = (ρ a).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ a, (σ a).1.map snd = A * (ρ a).1 - (ρ a).1 * A) ∧
    Finite (CharRing ℂ G →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hgen⟩ := IsCyclic.exists_generator (α := G)
  have hz : ∀ {H : Type} [Group H] (τ : G →* H) (a), τ a ∈ Subgroup.zpowers (τ m) := fun τ a => by
    obtain ⟨n, hn⟩ := hgen a
    exact ⟨n, by rw [← hn, map_zpow]⟩
  have hm : ∀ {H : Type} [Group H] (τ : G →* H), τ m ^ orderOf m = 1 := fun τ => by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  refine ⟨fun τ _ => exists_conj_diag_of_forall_mem_zpowers τ (orderOf_pos m).ne' (hm τ) (hz τ),
    fun ρ σ hσ => ?_, characterPointsEquiv.finite_iff.2 (Set.finite_of_ncard_pos ?_).to_subtype⟩
  · have hker : ∀ a b : DualNumber ℂ,
        fstHom ℂ ℂ ℂ a = 0 → fstHom ℂ ℂ ℂ b = 0 → a * b = 0 := fun a b ha hb => by
      simp only [fstHom_apply] at ha hb
      ext <;> simp [ha, hb]
    obtain ⟨Q, hQ, hc⟩ := exists_conj_const_of_forall_mem_zpowers _ hker σ (orderOf_pos m).ne'
      (hm σ) (hz σ)
    exact exists_commutator_eq_of_conj_const hσ hQ hc
  · rw [ncard_characterSet_of_isCyclic]
    omega

/-- The orbit of a representation of a finite cyclic group has dimension two, unless the trace at a
generator is `±2`, and then it is a point. -/
theorem finrank_range_commutatorMap_of_generator {G : Type} [Group G] [Finite G] {g₀ : G}
    (hg₀ : ∀ g, g ∈ Subgroup.zpowers g₀) (ρ : G →* SL(2, ℂ)) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) =
      if character ρ g₀ ^ 2 = 4 then 0 else 2 := by
  have hz : ∀ g, ∃ n : ℤ, ρ g = ρ g₀ ^ n := fun g => by
    obtain ⟨n, rfl⟩ := hg₀ g
    exact ⟨n, map_zpow ρ g₀ n⟩
  split_ifs with h
  · obtain ⟨P, hP⟩ := exists_conj_diag_of_forall_mem_zpowers ρ (m := g₀) (orderOf_pos g₀).ne'
      (by rw [← map_pow, pow_orderOf_eq_one, map_one]) fun g => (hz g).imp fun _ e => e.symm
    have hconj := finrank_range_commutatorMap_comp (MonoidHom.id G) Function.surjective_id P ρ
    rw [MonoidHom.comp_id] at hconj
    rw [← hconj]
    have hcen : conjRep P ρ g₀ ∈ Subgroup.center SL(2, ℂ) := by
      obtain ⟨h01, h10⟩ := hP g₀
      have hdet := (conjRep P ρ g₀).2
      rw [← character_conjRep P ρ, character, Matrix.trace_fin_two] at h
      rw [Matrix.det_fin_two] at hdet
      rw [← conjRep_apply_eq] at h01 h10
      rw [h01, zero_mul, sub_zero] at hdet
      have e : (conjRep P ρ g₀).1 0 0 = (conjRep P ρ g₀).1 1 1 :=
        sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h - 4 * hdet))
      refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨(conjRep P ρ g₀).1 0 0, ?_, ?_⟩
      · rw [Fintype.card_fin, sq]
        nth_rw 2 [e]
        exact hdet
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, e]
    refine finrank_range_commutator_central fun g => ?_
    obtain ⟨n, hn⟩ := hg₀ g
    have hg : conjRep P ρ g ∈ Subgroup.center SL(2, ℂ) := by
      rw [← show g₀ ^ n = g from hn, map_zpow]
      exact zpow_mem hcen n
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
    rw [← hr]
    simp
  · rw [character] at h
    refine finrank_range_commutator_abelian h fun g => ?_
    obtain ⟨n, hn⟩ := hz g
    rw [hn]
    exact ((Commute.refl (ρ g₀)).zpow_left n).eq

/-- The characters of the central representations of a finite cyclic group `G` are as many as the
solutions of `ε ^ |G| = 1` among `±1`. -/
theorem ncard_centralCharacters {G : Type} [Group G] [Finite G] {g₀ : G}
    (hg₀ : ∀ g, g ∈ Subgroup.zpowers g₀) :
    {χ | χ ∈ characterSet G ∧ χ g₀ ^ 2 = 4}.ncard = if Even (Nat.card G) then 2 else 1 := by
  have hm : orderOf g₀ = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hinj : Set.InjOn (fun χ : G → ℂ => χ g₀) {χ | χ ∈ characterSet G ∧ χ g₀ ^ 2 = 4} := by
    rintro _ ⟨⟨ρ, rfl⟩, -⟩ _ ⟨⟨ρ', rfl⟩, -⟩ h
    funext g
    obtain ⟨k, rfl⟩ := ((isOfFinOrder_of_finite g₀).mem_powers_iff_mem_zpowers).2 (hg₀ g)
    show character ρ (g₀ ^ k) = character ρ' (g₀ ^ k)
    rw [character_pow, character_pow]
    exact congrArg (fun t => (Chebyshev.C ℂ k).eval t) h
  have himg : (fun χ : G → ℂ => χ g₀) '' {χ | χ ∈ characterSet G ∧ χ g₀ ^ 2 = 4} =
      if Even (Nat.card G) then {2, -2} else {2} := by
    have h2 : (2 : ℂ) ∈ (fun χ : G → ℂ => χ g₀) '' {χ | χ ∈ characterSet G ∧ χ g₀ ^ 2 = 4} :=
      ⟨_, ⟨⟨1, rfl⟩, by norm_num [character]⟩, by norm_num [character]⟩
    have hsub : ∀ t ∈ (fun χ : G → ℂ => χ g₀) '' {χ | χ ∈ characterSet G ∧ χ g₀ ^ 2 = 4},
        t = 2 ∨ t = -2 := by
      rintro _ ⟨χ, ⟨-, h⟩, rfl⟩
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by norm_num))
    split_ifs with he
    · refine Set.Subset.antisymm (fun t ht => by simpa using hsub t ht)
        (Set.insert_subset h2 (Set.singleton_subset_iff.2 ?_))
      have hord : orderOf (-1 : SL(2, ℂ)) ∣ orderOf g₀ :=
        hm ▸ orderOf_dvd_of_pow_eq_one he.neg_one_pow
      refine ⟨_, ⟨⟨monoidHomOfForallMemZpowers hg₀ hord, rfl⟩, ?_⟩, ?_⟩ <;>
      · simp only [character, monoidHomOfForallMemZpowers_apply_gen]
        norm_num
    · refine Set.Subset.antisymm (fun t ht => (hsub t ht).resolve_right ?_)
        (Set.singleton_subset_iff.2 h2)
      obtain ⟨_, ⟨⟨ρ, rfl⟩, -⟩, rfl⟩ := ht
      intro (h : character ρ g₀ = -2)
      have h1 := character_pow ρ g₀ (Nat.card G)
      rw [← hm, pow_orderOf_eq_one, h, Chebyshev.C_eval_neg_two, hm,
        Int.negOnePow_odd _ ((Int.odd_coe_nat _).2 (Nat.not_even_iff_odd.1 he))] at h1
      norm_num [character] at h1
  rw [← hinj.ncard_image, himg]
  split_ifs
  · exact Set.ncard_pair (by norm_num)
  · exact Set.ncard_singleton _

/-- **The characters of a finite cyclic group of order `m`**: all `m / 2 + 1` of them contribute to
degree zero, the `(m - 1) / 2` of representations that are not central also to degree `-2`. -/
theorem ncard_degreeCharacters_of_isCyclic (G : Type*) [Group G] [IsCyclic G] [Finite G] (i : ℤ) :
    (degreeCharacters G i).ncard =
      if i = 0 then Nat.card G / 2 + 1 else if i = -2 then (Nat.card G - 1) / 2 else 0 := by
  suffices h : ∀ (H : Type) [Group H] [IsCyclic H] [Finite H], (degreeCharacters H i).ncard =
      if i = 0 then Nat.card H / 2 + 1 else if i = -2 then (Nat.card H - 1) / 2 else 0 by
    let e := zmodCyclicMulEquiv (G := G) inferInstance
    have : Finite (Multiplicative (ZMod (Nat.card G))) := Finite.of_equiv _ e.symm.toEquiv
    rw [← ncard_degreeCharacters_congr e, h, Nat.card_congr e.toEquiv]
  intro H _ _ _
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := H)
  have hrank := finrank_range_commutatorMap_of_generator hg₀
  split_ifs with h0 h2
  · have hall : degreeCharacters H 0 = characterSet H := by
      ext χ
      simp [degreeCharacters, characterSet]
    rw [h0, hall, ncard_characterSet_of_isCyclic]
  · have hset : degreeCharacters H (-2) =
        characterSet H \ {χ | χ ∈ characterSet H ∧ χ g₀ ^ 2 = 4} := by
      ext χ
      constructor
      · rintro ⟨ρ, rfl, h | h⟩
        · norm_num at h
        · refine ⟨⟨ρ, rfl⟩, fun h4 => ?_⟩
          rw [hrank ρ, if_pos h4.2] at h
          norm_num at h
      · rintro ⟨⟨ρ, rfl⟩, h⟩
        refine ⟨ρ, rfl, Or.inr ?_⟩
        rw [hrank ρ, if_neg fun h4 => h ⟨⟨ρ, rfl⟩, h4⟩]
        norm_num
    have hfin : {χ | χ ∈ characterSet H ∧ χ g₀ ^ 2 = 4}.Finite :=
      Set.finite_of_ncard_ne_zero (by rw [ncard_centralCharacters hg₀]; split_ifs <;> norm_num)
    rw [h2, hset, Set.ncard_sdiff (fun χ h => h.1) hfin, ncard_characterSet_of_isCyclic,
      ncard_centralCharacters hg₀]
    have hpos : 0 < Nat.card H := Nat.card_pos
    split_ifs with he
    · obtain ⟨r, hr⟩ := he
      omega
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 he
      omega
  · rw [Set.eq_empty_of_forall_notMem (s := degreeCharacters H i), Set.ncard_empty]
    rintro _ ⟨ρ, rfl, h | h⟩
    · exact h0 h
    · rw [hrank ρ] at h
      split_ifs at h
      exacts [h0 (by simpa using h), h2 (by simpa using h)]

end FurtherTheory.SkeinFloer
