import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Fin.Basic

/-!
# Chains of submodules with free quotients

A chain of submodules, from the whole module down to zero, whose quotients are free of the ranks
`μ r` has an adapted basis: it consists of blocks of `μ r` vectors, and every member of the chain is
spanned by the blocks from its own number on. Conversely such a basis gives a chain with free
quotients.
-/

open Module Submodule

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ} {μ : Fin m → ℕ}

/-- The quotient of the span of the blocks from `r` on by the span of the later blocks is free, of
rank equal to the number of vectors in the block `r`. -/
theorem nonempty_quotient_span_blocks (b : Basis (Σ r : Fin m, Fin (μ r)) R M) (r : Fin m) :
    Nonempty ((span R (b '' {j | r.1 ≤ j.1.1}) ⧸
      (span R (b '' {j | r.1 + 1 ≤ j.1.1})).submoduleOf (span R (b '' {j | r.1 ≤ j.1.1})))
        ≃ₗ[R] (Fin (μ r) → R)) := by
  let f : span R (b '' {j | r.1 ≤ j.1.1}) →ₗ[R] (Fin (μ r) → R) :=
    LinearMap.pi (fun i => b.coord ⟨r, i⟩) ∘ₗ (span R (b '' {j | r.1 ≤ j.1.1})).subtype
  have hf : Function.Surjective f := by
    intro w
    refine ⟨⟨∑ i, w i • b ⟨r, i⟩, sum_mem fun i _ => smul_mem _ _
      (subset_span ⟨_, le_refl r.1, rfl⟩)⟩, ?_⟩
    ext i
    simp [f, Finsupp.single_apply]
  have hk : LinearMap.ker f = (span R (b '' {j | r.1 + 1 ≤ j.1.1})).submoduleOf
      (span R (b '' {j | r.1 ≤ j.1.1})) := by
    ext v
    have hv := b.mem_span_image.1 v.2
    refine Iff.trans ?_ b.mem_span_image.symm
    constructor
    · intro h j hj
      rcases Nat.lt_or_eq_of_le (show r.1 ≤ j.1.1 from hv hj) with hlt | heq
      · exact hlt
      · obtain ⟨s, i⟩ := j
        obtain rfl : r = s := Fin.ext heq
        exact absurd (congrFun h i) (Finsupp.mem_support_iff.1 hj)
    · intro h
      ext i
      by_contra hne
      exact absurd (h (Finsupp.mem_support_iff.2 hne)) (not_le.2 (Nat.lt_succ_self r.1))
  exact ⟨(quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)⟩

/-- A chain of submodules with free quotients has an adapted basis. -/
theorem exists_basis_of_free_quotients {F : Fin (m + 1) → Submodule R M} (h₀ : F 0 = ⊤)
    (h₁ : F (Fin.last m) = ⊥) (hle : ∀ r : Fin m, F r.succ ≤ F r.castSucc)
    (hq : ∀ r : Fin m, Nonempty ((F r.castSucc ⧸ (F r.succ).submoduleOf (F r.castSucc))
      ≃ₗ[R] (Fin (μ r) → R))) :
    ∃ b : Basis (Σ r : Fin m, Fin (μ r)) R M, ∀ r, F r = span R (b '' {j | r.1 ≤ j.1.1}) := by
  have hF : Antitone F := Fin.antitone_iff_succ_le.2 hle
  let e (r : Fin m) := (hq r).some
  choose w hw using fun r j => mkQ_surjective _ ((e r).symm (Pi.single j 1))
  -- The classes of the vectors `w r j` form a basis of the quotient with number `r`.
  have key (r : Fin m) (c : Fin (μ r) → R) : e r (mkQ _ (∑ j, c j • w r j)) = c := by
    simp_rw [map_sum, map_smul, hw, LinearEquiv.apply_symm_apply]
    exact (pi_eq_sum_univ' c).symm
  let v : (Σ r : Fin m, Fin (μ r)) → M := fun j => w j.1 j.2
  have hv (r : Fin (m + 1)) : F r = span R (v '' {j | r.1 ≤ j.1.1}) := by
    induction r using Fin.reverseInduction with
    | last =>
      rw [h₁, show {j : Σ r, Fin (μ r) | (Fin.last m).1 ≤ j.1.1} = ∅ from
        Set.eq_empty_of_forall_notMem fun j hj => absurd hj (not_le.2 j.1.2), Set.image_empty,
        span_empty]
    | cast r ih =>
      refine le_antisymm (fun x hx => ?_) (span_le.2 ?_)
      · let c := e r (mkQ _ ⟨x, hx⟩)
        have h : mkQ ((F r.succ).submoduleOf (F r.castSucc)) (⟨x, hx⟩ - ∑ j, c j • w r j) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact (e r).injective (key r c).symm
        have h' : x - ∑ j, c j • v ⟨r, j⟩ ∈ F r.succ := by
          simpa [v] using mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
        rw [← sub_add_cancel x (∑ j, c j • v ⟨r, j⟩)]
        refine add_mem (span_mono (Set.image_mono fun j hj => Nat.le_of_succ_le hj) (ih ▸ h'))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, le_refl r.1, rfl⟩))
      · rintro _ ⟨⟨s, j⟩, hs, rfl⟩
        exact hF (show r.castSucc ≤ s.castSucc from hs) (w s j).2
  have hli : LinearIndependent R v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have (n : ℕ) : ∀ r : Fin m, r.1 = n → ∀ j, g ⟨r, j⟩ = 0 := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro r rfl
        rw [Fintype.sum_sigma, Fintype.sum_eq_add_sum_compl r] at hg
        have h : ∑ j, g ⟨r, j⟩ • v ⟨r, j⟩ ∈ F r.succ := by
          rw [eq_neg_of_add_eq_zero_left hg]
          refine neg_mem (sum_mem fun s hs => ?_)
          rcases lt_or_gt_of_ne (Finset.mem_compl.1 hs ∘ Finset.mem_singleton.2) with h | h
          · simp [ih s h s rfl]
          · exact sum_mem fun j _ => smul_mem _ _ (hF (show r.succ ≤ s.castSucc from h) (w s j).2)
        have h' : mkQ ((F r.succ).submoduleOf (F r.castSucc)) (∑ j, g ⟨r, j⟩ • w r j) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 (mem_comap.2 (by simpa [v] using h))
        exact congrFun ((key r fun j => g ⟨r, j⟩).symm.trans (by rw [h', map_zero]; rfl))
    exact fun j => this j.1.1 j.1 rfl j.2
  refine ⟨Basis.mk hli ?_, fun r => ?_⟩
  · rw [← h₀, hv]
    exact span_mono (Set.image_subset_range _ _)
  · rw [hv, Basis.coe_mk]

end ComparisonTheorems.GeometricCanonicalBasis
