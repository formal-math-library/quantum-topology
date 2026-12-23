/-
Generators of the fundamental group of a closed surface less finitely many points.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.Generators
import Canon.Lemmas.Surface.MarkedNormalForm
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# Existence of generators

The fundamental group of a closed surface of genus `g` less `n ≥ 1` points is free on `αᵢ`, `βᵢ` and
all but one of the loops `γⱼ` round the punctures, and the last loop is given by
`∏ [αᵢ, βᵢ] ∏ γⱼ = 1`.

## Main statements

* `FockGoncharov.nonempty_punctureGenerators`: there are generators `αᵢ, βᵢ, γⱼ`.
-/

open Topology Set FundamentalGroup
open scoped commutatorElement

noncomputable section

namespace FockGoncharov

universe u

/-- The letters `αᵢ, βᵢ, γⱼ` in the free basis of `Surface.peripheralWord`. -/
def basisWord (g m : ℕ) : Fin g ⊕ Fin g ⊕ Fin (m + 1) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  Sum.elim (fun i => .of (.inl (.inl i)))
    (Sum.elim (fun i => .of (.inl (.inr i))) (Surface.peripheralWord g m))

/-- The letters generate the free group. -/
theorem surjective_lift_basisWord (g m : ℕ) :
    Function.Surjective (FreeGroup.lift (basisWord g m)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨(i | i) | j, rfl⟩
  · exact ⟨.of (.inl i), by simp [basisWord]⟩
  · exact ⟨.of (.inr (.inl i)), by simp [basisWord]⟩
  · exact ⟨.of (.inr (.inr j.castSucc)), by simp [basisWord]⟩

/-- The relator, read as the last of the loops round the punctures after the others. -/
theorem puncturedRelator_succ (g m : ℕ) : puncturedRelator g (m + 1) =
    (List.ofFn fun i : Fin g => ⁅(FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin (m + 1))),
      FreeGroup.of (.inr (.inl i))⁆).prod *
        (List.ofFn fun j : Fin m => FreeGroup.of (.inr (.inr j.castSucc))).prod *
      FreeGroup.of (.inr (.inr (Fin.last m))) := by
  rw [puncturedRelator, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, mul_assoc]

/-- A homomorphism that kills the relator factors through the free basis. -/
theorem exists_comp_lift_basisWord {g m : ℕ} {Q : Type*} [Group Q]
    (π : FreeGroup (Fin g ⊕ Fin g ⊕ Fin (m + 1)) →* Q) (hπ : π (puncturedRelator g (m + 1)) = 1) :
    ∃ s : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Q,
      s.comp (FreeGroup.lift (basisWord g m)) = π := by
  refine ⟨FreeGroup.lift (Sum.elim (Sum.elim (fun i => π (.of (.inl i)))
    fun i => π (.of (.inr (.inl i)))) fun j => π (.of (.inr (.inr j.castSucc)))),
    FreeGroup.ext_hom _ _ fun y => ?_⟩
  rcases y with i | i | j
  · simp [basisWord]
  · simp [basisWord]
  · induction j using Fin.lastCases with
    | cast j => simp [basisWord]
    | last =>
      rw [puncturedRelator_succ, map_mul] at hπ
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, basisWord, Sum.elim_inr,
        Surface.peripheralWord_last, map_inv]
      rw [inv_eq_iff_mul_eq_one]
      convert hπ using 2
      simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
        commutatorElement_def]

/-- The only relation between the letters is `∏ [αᵢ, βᵢ] ∏ γⱼ = 1`. -/
theorem ker_lift_basisWord (g m : ℕ) : (FreeGroup.lift (basisWord g m)).ker =
    Subgroup.normalClosure {puncturedRelator g (m + 1)} := by
  refine le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal ?_)
  · obtain ⟨s, hs⟩ := exists_comp_lift_basisWord
      (QuotientGroup.mk' (Subgroup.normalClosure {puncturedRelator g (m + 1)}))
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (mem_singleton _)))
    rw [← QuotientGroup.ker_mk' (Subgroup.normalClosure _), MonoidHom.mem_ker, ← hs,
      MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
  · rintro _ rfl
    rw [SetLike.mem_coe, MonoidHom.mem_ker, puncturedRelator_succ, map_mul]
    simp only [FreeGroup.lift_apply_of, basisWord, Sum.elim_inr, Surface.peripheralWord_last]
    rw [mul_inv_eq_one]
    simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {g : ℕ}

/-- **Generators of the fundamental group** of a closed surface of genus `g` less `n ≥ 1` points. -/
theorem nonempty_punctureGenerators (hM : Surface.IsOfType M g 0 0) (hP : P.Nonempty)
    (x₀ : ↥((P : Set M)ᶜ)) : Nonempty (PunctureGenerators P x₀ g P.card) := by
  have := hM.t2Space
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hP).ne'
  have hS : Surface.IsPuncturedSurface (Subtype.val : ↥((P : Set M)ᶜ) → M) g P.card :=
    ⟨hM, P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal,
      by rw [Subtype.range_coe, compl_compl]; exact P.finite_toSet,
      by rw [Subtype.range_coe, compl_compl, ncard_coe_finset]⟩
  rw [hm] at hS ⊢
  obtain ⟨D, hD, hdisj, hr⟩ := hS.exists_centred_discs
  obtain ⟨ψ, hψ⟩ := Surface.exists_mulEquiv_freeGroup_punctured hM .subtypeVal hD
    (fun i j hij => (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)) hr x₀
  rw [Subtype.range_coe, compl_inj_iff] at hr
  choose ε hε using hψ
  choose σ hσ using fun k => Surface.exists_linearIsometryEquiv_circlePlane_zpow (ε k)
  let d : Fin (m + 1) → ℂ → M := fun k z => D k (σ k (Complex.orthonormalBasisOneI.repr z))
  have hd : ∀ k, IsOpenEmbedding (d k) := fun k => (hD k).comp
    (((σ k).toHomeomorph.isOpenEmbedding).comp
      Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding)
  have hd0 : ∀ k, d k 0 = D k 0 := fun k => by simp [d]
  have hmem : ∀ k z, d k z ∈ P ↔ z = 0 := fun k z => by
    rw [← Finset.mem_coe, hr]
    constructor
    · rintro ⟨l, hl⟩
      obtain rfl : l = k := by_contra fun h => disjoint_left.1 (hdisj h) ⟨0, hl⟩ ⟨_, rfl⟩
      exact (hd l).injective (hl.symm.trans (hd0 l).symm)
    · rintro rfl
      exact ⟨k, (hd0 k).symm⟩
  have hcirc : ∀ k (z : Circle), d k z = D k (Surface.circlePlane (z ^ (ε k : ℤ))) := fun k z => by
    rw [← hσ]
    rfl
  let c : Fin (m + 1) → C(Circle, ↥((P : Set M)ᶜ)) := fun k =>
    ⟨fun z => ⟨d k z, fun h => z.coe_ne_zero ((hmem k z).1 h)⟩,
      ((hd k).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hloop : ∀ k, RepresentsLoop (ψ.symm (Surface.peripheralWord g m k)) (c k) := fun k => by
    have h := hε k ((c k).comp ⟨fun z => z ^ (ε k : ℤ), continuous_zpow _⟩) fun z => by
      rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      refine (hcirc k _).trans ?_
      rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    rcases Int.units_eq_one_or (ε k) with e | e
    · rw [e] at h
      simpa [show (⟨fun z => z, continuous_id⟩ : C(Circle, Circle)) = .id _ from rfl] using h
    · rw [e] at h
      have h' := h.inv (γ' := c k) fun z => by simp
      simpa using h'
  choose q hq using hloop
  have hlift : FreeGroup.lift (Sum.elim (fun i => ψ.symm (.of (.inl (.inl i))))
      (Sum.elim (fun i => ψ.symm (.of (.inl (.inr i))))
        fun k => ψ.symm (Surface.peripheralWord g m k))) =
      ψ.symm.toMonoidHom.comp (FreeGroup.lift (basisWord g m)) := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with i | i | j <;> simp [basisWord]
  exact ⟨{
    α := fun i => ψ.symm (.of (.inl (.inl i)))
    β := fun i => ψ.symm (.of (.inl (.inr i)))
    γ := fun k => ψ.symm (Surface.peripheralWord g m k)
    disc := d
    isOpenEmbedding_disc := hd
    disc_mem_iff := hmem
    bijective_disc_zero := by
      refine ⟨fun i j hij => by_contra fun h => disjoint_left.1 (hdisj h) ⟨0, rfl⟩
        ⟨0, ?_⟩, fun p => ?_⟩
      · rw [← hd0, ← hd0]
        exact (congrArg Subtype.val hij).symm
      · obtain ⟨k, hk⟩ := hr.subset p.2
        exact ⟨k, Subtype.ext ((hd0 k).trans hk)⟩
    circle := c
    circle_apply := fun _ _ => rfl
    arc := q
    γ_eq := hq
    surjective_lift := by
      rw [hlift]
      exact ψ.symm.surjective.comp (surjective_lift_basisWord g m)
    ker_lift := by
      rw [hlift, ← ker_lift_basisWord]
      exact MonoidHom.ker_mulEquiv_comp _ ψ.symm }⟩

end FockGoncharov
