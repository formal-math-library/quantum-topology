/-
The tensor square of the completed group algebra of loops of configurations.
-/
import Canon.Lemmas.KZ.LoopMalcev

/-!
# The holonomy on the group algebra of pairs of loops

The tensor square of the Knizhnik–Zamolodchikov holonomy, read on the group algebra of pairs of
loops, takes in each total degree values in the tensor square of the horizontal chord diagrams.
It detects the powers of the augmentation ideal, attains every truncated series, is
multiplicative, and carries the diagonal to the comultiplication and the two inclusions to
`D ↦ D ⊗ 1` and `D ↦ 1 ⊗ D`.  So the completed group algebra of pairs of loops is the completed
tensor square of the completed chord diagrams, and the holonomy respects the completed
comultiplications.

## Main results

* `KZ.pairTerm`, `KZ.pairTerm_mem`, `KZ.mem_augPow_iff_pairTerm`, `KZ.exists_pairTerm_eq`,
  `KZ.pairTerm_mul`, `KZ.pairTerm_diag`, `KZ.pairTerm_inl`, `KZ.pairTerm_inr`.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open Group.GroupAlgebraCompletion TensorProduct
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- The term of degree `d` of the holonomy on the group algebra of loops. -/
def loopTerm (x : TopCat.configurationSpace (Fin n) ℂ) (d : ℕ) :
    MonoidAlgebra ℂ (LoopGroup x) →ₗ[ℂ] HorizontalAlgebra ℂ n :=
  component (HorizontalAlgebra.gradedPart ℂ n) d ∘ₗ lin ℂ (loopHolonomy x)

/-- The term of total degree `d` of the tensor square of the holonomy on the group algebra of
pairs of loops. -/
def pairTerm (x : TopCat.configurationSpace (Fin n) ℂ) (d : ℕ) :
    MonoidAlgebra ℂ (LoopGroup x × LoopGroup x) →ₗ[ℂ]
      HorizontalAlgebra ℂ n ⊗[ℂ] HorizontalAlgebra ℂ n :=
  (∑ p ∈ antidiagonal d, TensorProduct.map (loopTerm x p.1) (loopTerm x p.2)) ∘ₗ
    (ofSquare ℂ (LoopGroup x)).toLinearMap

/-- The part of total degree `d` of the tensor square of the horizontal chord diagrams. -/
def pairPart (n d : ℕ) : Submodule ℂ (HorizontalAlgebra ℂ n ⊗[ℂ] HorizontalAlgebra ℂ n) :=
  ⨆ p ∈ antidiagonal d, Submodule.map₂ (TensorProduct.mk ℂ _ _)
    (HorizontalAlgebra.gradedPart ℂ n p.1) (HorizontalAlgebra.gradedPart ℂ n p.2)

/-- The term of a tensor of two elements. -/
theorem pairTerm_toSquare_tmul (d : ℕ) (a b : MonoidAlgebra ℂ (LoopGroup x)) :
    pairTerm x d (toSquare ℂ _ (a ⊗ₜ[ℂ] b)) =
      ∑ p ∈ antidiagonal d, loopTerm x p.1 a ⊗ₜ[ℂ] loopTerm x p.2 b := by
  simp [pairTerm, ofSquare_toSquare]

/-- The tensor square of the holonomy through an isomorphism with the pure braid group. -/
theorem pairTerm_transport (ψ : ↥(Braid.PureBraidGroup n) ≃* LoopGroup x) (d : ℕ)
    (w : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n) ⊗[ℂ] MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) :
    pairTerm x d (toSquare ℂ _ (Algebra.TensorProduct.map (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom)
        (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom) w)) =
      Braid.tensorTerm ((loopHolonomy x).comp ψ.toMonoidHom) d w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, pairTerm_toSquare_tmul, Braid.tensorTerm_tmul]
    simp only [loopTerm, LinearMap.comp_apply, lin_loopHolonomy_mapDomain]

/-- Every element of the group algebra of pairs comes from the tensor square of the group algebra
of pure braids. -/
theorem exists_eq_toSquare_map (ψ : ↥(Braid.PureBraidGroup n) ≃* LoopGroup x)
    (z : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)) :
    ∃ w, z = toSquare ℂ _ (Algebra.TensorProduct.map (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom)
        (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom) w) := by
  refine ⟨Algebra.TensorProduct.map (mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom)
    (mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom) (ofSquare ℂ _ z), ?_⟩
  have h : ∀ u, Algebra.TensorProduct.map (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom)
      (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom) (Algebra.TensorProduct.map
        (mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom) (mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom) u) =
      u := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp only [Algebra.TensorProduct.map_tmul, mapDomain_symm_loop]
  rw [h, toSquare_ofSquare]

/-- The tensor square of the holonomy has values of the given total degree. -/
theorem pairTerm_mem (d : ℕ) (z : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)) :
    pairTerm x d z ∈ pairPart n d := by
  rw [← toSquare_ofSquare z]
  induction ofSquare ℂ (LoopGroup x) z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv
  | tmul a b =>
    rw [pairTerm_toSquare_tmul]
    refine Submodule.sum_mem _ fun p hp => ?_
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
      (Submodule.apply_mem_map₂ _ (component_mem _ _) (component_mem _ _)))

/-- An element of the group algebra of pure braids is recovered from its image in loops. -/
theorem mapDomain_symm_braid (ψ : ↥(Braid.PureBraidGroup n) ≃* LoopGroup x)
    (a : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) :
    mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

/-- The tensor square of the holonomy detects the powers of the augmentation ideal. -/
theorem mem_augPow_iff_pairTerm (N : ℕ) (z : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)) :
    z ∈ augPow ℂ (LoopGroup x × LoopGroup x) N ↔ ∀ d < N, pairTerm x d z = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_pureHolonomy x
  obtain ⟨w, rfl⟩ := exists_eq_toSquare_map ψ z
  rw [← ofSquare_mem_augTensor_iff, ofSquare_toSquare]
  simp only [pairTerm_transport]
  refine ⟨fun h d hd => hψ.tensorTerm_eq_zero hd (z := w) ?_, fun h =>
    map_mem_augTensor _ (hψ.mem_augTensor_of_tensorTerm_eq_zero h)⟩
  have h' := map_mem_augTensor ψ.symm.toMonoidHom h
  convert h' using 1
  clear h h'
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, ← hu, ← hv]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, mapDomain_symm_braid]

/-- The term of lowest degree of an element of a power. -/
theorem exists_leading_pair (d : ℕ) {T : HorizontalAlgebra ℂ n ⊗[ℂ] HorizontalAlgebra ℂ n}
    (hT : T ∈ pairPart n d) :
    ∃ z ∈ augPow ℂ (LoopGroup x × LoopGroup x) d, pairTerm x d z = T := by
  suffices h : pairPart n d ≤ (augPow ℂ (LoopGroup x × LoopGroup x) d).map (pairTerm x d) from
    h hT
  refine iSup₂_le fun q hq => Submodule.map₂_le.mpr fun D hD D' hD' => ?_
  have hsec : ∀ e, ∀ D ∈ HorizontalAlgebra.gradedPart ℂ n e,
      ∃ a ∈ augPow ℂ (LoopGroup x) e, loopTerm x e a = D := fun e D hD => by
    obtain ⟨a, ha⟩ := exists_lin_loopHolonomy_sub_mem (x := x)
      (GradedCompletion.ofHomogeneous _ e ⟨D, hD⟩) (e + 1)
    refine ⟨a, (lin_loopHolonomy_mem_degreeGE_iff a e).1 ?_, ?_⟩
    · have h1 := degreeGE_antitone _ (Nat.le_succ e) ha
      simpa using add_mem h1 (ofHomogeneous_mem_degreeGE e ⟨D, hD⟩)
    · have h2 := mem_degreeGE.1 ha e (Nat.lt_succ_self e)
      rw [map_sub, sub_eq_zero, component_ofHomogeneous_self] at h2
      exact h2
  obtain ⟨a, ha, rfl⟩ := hsec q.1 D hD
  obtain ⟨b, hb, rfl⟩ := hsec q.2 D' hD'
  refine ⟨toSquare ℂ _ (a ⊗ₜ[ℂ] b), ?_, ?_⟩
  · rw [SetLike.mem_coe, ← ofSquare_mem_augTensor_iff, ofSquare_toSquare]
    exact Braid.tmul_mem_augTensor (mem_antidiagonal.1 hq).ge ha hb
  · rw [pairTerm_toSquare_tmul, TensorProduct.mk_apply]
    refine Finset.sum_eq_single q (fun p hp hne => ?_) fun h => absurd hq h
    have h1 := mem_antidiagonal.1 hp
    have h2 := mem_antidiagonal.1 hq
    rcases Nat.lt_or_ge p.1 q.1 with h | h
    · rw [show loopTerm x p.1 a = 0 from
        mem_degreeGE.1 ((lin_loopHolonomy_mem_degreeGE_iff a q.1).2 ha) _ h, zero_tmul]
    · have h' : p.2 < q.2 := by
        by_contra h'
        exact hne (Prod.ext (by omega) (by omega))
      rw [show loopTerm x p.2 b = 0 from
        mem_degreeGE.1 ((lin_loopHolonomy_mem_degreeGE_iff b q.2).2 hb) _ h', tmul_zero]

/-- Every series in total degree is attained up to high degree. -/
theorem exists_pairTerm_eq (T : ℕ → HorizontalAlgebra ℂ n ⊗[ℂ] HorizontalAlgebra ℂ n)
    (hT : ∀ d, T d ∈ pairPart n d) (N : ℕ) :
    ∃ z : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x), ∀ d < N, pairTerm x d z = T d := by
  induction N with
  | zero => exact ⟨0, fun d hd => absurd hd d.not_lt_zero⟩
  | succ N ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw, hw'⟩ := exists_leading_pair (x := x) N (sub_mem (hT N) (pairTerm_mem N z))
    refine ⟨z + w, fun d hd => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | rfl
    · rw [map_add, hz d h, (mem_augPow_iff_pairTerm N w).1 hw d h, add_zero]
    · rw [map_add, hw', add_sub_cancel]

/-- The terms of a pair of single loops. -/
theorem pairTerm_single (d : ℕ) (g h : LoopGroup x) :
    pairTerm x d (single (g, h) 1) =
      ∑ p ∈ antidiagonal d, loopTerm x p.1 (single g 1) ⊗ₜ[ℂ] loopTerm x p.2 (single h 1) := by
  rw [← pairTerm_toSquare_tmul]
  simp [toSquare, mapDomainAlgHom_apply, single_mul_single]

/-- Four indices of given total in two groupings. -/
theorem sum_antidiagonal_middle_comm {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → ℕ → M)
    (d : ℕ) :
    ∑ p ∈ antidiagonal d, ∑ i ∈ antidiagonal p.1, ∑ j ∈ antidiagonal p.2, F i.1 i.2 j.1 j.2 =
      ∑ p ∈ antidiagonal d, ∑ i ∈ antidiagonal p.1, ∑ j ∈ antidiagonal p.2,
        F i.1 j.1 i.2 j.2 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun t => ⟨(t.2.1.1 + t.2.2.1, t.2.1.2 + t.2.2.2), (t.2.1.1, t.2.2.1), (t.2.1.2, t.2.2.2)⟩)
    (fun t => ⟨(t.2.1.1 + t.2.2.1, t.2.1.2 + t.2.2.2), (t.2.1.1, t.2.2.1), (t.2.1.2, t.2.2.2)⟩)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    rintro ⟨⟨p, q⟩, ⟨i, i'⟩, ⟨j, j'⟩⟩ h
    simp only [Finset.mem_sigma, mem_antidiagonal] at h ⊢
  · refine ⟨?_, trivial, trivial⟩
    omega
  · refine ⟨?_, trivial, trivial⟩
    omega
  · obtain ⟨-, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, rfl, rfl⟩ := h; rfl

/-- The tensor square of the holonomy is multiplicative. -/
theorem pairTerm_mul (d : ℕ) (z w : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)) :
    pairTerm x d (z * w) = ∑ p ∈ antidiagonal d, pairTerm x p.1 z * pairTerm x p.2 w := by
  rw [← toSquare_ofSquare z, ← toSquare_ofSquare w, ← map_mul]
  induction ofSquare ℂ (LoopGroup x) z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, add_mul, Finset.sum_add_distrib, hu, hv]
  | tmul a b =>
    induction ofSquare ℂ (LoopGroup x) w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, Finset.sum_add_distrib, hu, hv]
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, pairTerm_toSquare_tmul, loopTerm,
        LinearMap.comp_apply, lin_mul, component_mul, Finset.sum_mul, sum_tmul]
      simp only [Finset.mul_sum, tmul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      exact sum_antidiagonal_middle_comm (fun i i' j j' =>
        (component (HorizontalAlgebra.gradedPart ℂ n) i (lin ℂ (loopHolonomy x) a) *
            component (HorizontalAlgebra.gradedPart ℂ n) i' (lin ℂ (loopHolonomy x) a')) ⊗ₜ[ℂ]
          (component (HorizontalAlgebra.gradedPart ℂ n) j (lin ℂ (loopHolonomy x) b) *
            component (HorizontalAlgebra.gradedPart ℂ n) j' (lin ℂ (loopHolonomy x) b'))) d

/-- The diagonal of loops goes to the comultiplication of chord diagrams. -/
theorem pairTerm_diag (d : ℕ) (a : MonoidAlgebra ℂ (LoopGroup x)) :
    pairTerm x d (mapDomainAlgHom ℂ ℂ
        ((MonoidHom.id (LoopGroup x)).prod (MonoidHom.id (LoopGroup x))) a) =
      chordsComul ℂ n (loopTerm x d a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single g c =>
    rw [show single g c = c • single g (1 : ℂ) by simp]
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [mapDomainAlgHom_apply, mapDomain_single]
    simp only [MonoidHom.prod_apply, MonoidHom.id_apply, pairTerm_single, loopTerm,
      LinearMap.comp_apply, lin_single, one_smul]
    exact (chordsComul_component_loopHolonomy g d).symm

/-- The first inclusion goes to `D ↦ D ⊗ 1`. -/
theorem pairTerm_inl (d : ℕ) (a : MonoidAlgebra ℂ (LoopGroup x)) :
    pairTerm x d (mapDomainAlgHom ℂ ℂ (MonoidHom.inl (LoopGroup x) (LoopGroup x)) a) =
      loopTerm x d a ⊗ₜ[ℂ] 1 := by
  have e : mapDomainAlgHom ℂ ℂ (MonoidHom.inl (LoopGroup x) (LoopGroup x)) a =
      toSquare ℂ _ (a ⊗ₜ[ℂ] 1) := by simp [toSquare]
  rw [e, pairTerm_toSquare_tmul, Finset.sum_eq_single (d, 0)]
  · simp [loopTerm, one_def]
  · intro p hp hne
    have hp' := mem_antidiagonal.1 hp
    have h0 : p.2 ≠ 0 := fun h => hne (Prod.ext (by simp only; omega) h)
    simp [loopTerm, one_def, map_one, h0]
  · intro h; exact absurd (mem_antidiagonal.2 (by simp)) h

/-- The second inclusion goes to `D ↦ 1 ⊗ D`. -/
theorem pairTerm_inr (d : ℕ) (a : MonoidAlgebra ℂ (LoopGroup x)) :
    pairTerm x d (mapDomainAlgHom ℂ ℂ (MonoidHom.inr (LoopGroup x) (LoopGroup x)) a) =
      1 ⊗ₜ[ℂ] loopTerm x d a := by
  have e : mapDomainAlgHom ℂ ℂ (MonoidHom.inr (LoopGroup x) (LoopGroup x)) a =
      toSquare ℂ _ (1 ⊗ₜ[ℂ] a) := by simp [toSquare]
  rw [e, pairTerm_toSquare_tmul, Finset.sum_eq_single (0, d)]
  · simp [loopTerm, one_def]
  · intro p hp hne
    have hp' := mem_antidiagonal.1 hp
    have h0 : p.1 ≠ 0 := fun h => hne (Prod.ext h (by simp only; omega))
    simp [loopTerm, one_def, map_one, h0]
  · intro h; exact absurd (mem_antidiagonal.2 (by simp)) h

end KZ

end
