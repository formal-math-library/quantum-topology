/-
The completed holonomy with values in the completed enveloping algebra, as a map of Hopf algebras.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Lemmas.KZ.LoopTensorCompletion

/-!
# The completed holonomy in the completed enveloping algebra of the Drinfeld–Kohno Lie algebra

Read through the isomorphism with the chord diagrams, the Knizhnik–Zamolodchikov holonomy gives
an isomorphism from the completed group algebra of loops onto the completed enveloping algebra of
the Drinfeld–Kohno Lie algebra and one from the completed group algebra of pairs of loops onto
its completed tensor square; they match the filtrations and commute with the comultiplications
and the inclusions of the factors.

## Main results

* `KZ.envelopingHolonomy`, `KZ.exists_completedHopfEquiv`.
* `KZ.chordsEquiv_component_envelopingHolonomy`.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open Group.GroupAlgebraCompletion TensorProduct
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- The holonomy with values in the completed enveloping algebra. -/
def envelopingHolonomy (x : TopCat.configurationSpace (Fin n) ℂ) :
    LoopGroup x →* GradedCompletion (envelopingPart ℂ n) :=
  (envelopingEquiv ℂ n).symm.toAlgHom.toRingHom.toMonoidHom.comp (loopHolonomy x)

/-- The terms of the holonomy in the enveloping algebra. -/
theorem chordsEquiv_component_envelopingHolonomy (d : ℕ) (g : LoopGroup x) :
    chordsEquiv ℂ n (component (envelopingPart ℂ n) d (envelopingHolonomy x g)) =
      component (HorizontalAlgebra.gradedPart ℂ n) d (loopHolonomy x g) := by
  rw [← component_envelopingEquiv]
  exact congrArg _ ((envelopingEquiv ℂ n).apply_symm_apply _)

/-- A representative of the class modulo a power of the augmentation ideal. -/
def pairRep (d : ℕ) (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x)) :
    MonoidAlgebra ℂ (LoopGroup x × LoopGroup x) :=
  (Ideal.Quotient.mk_surjective (proj ℂ _ d z)).choose

/-- It represents the class. -/
theorem proj_eq_mk_pairRep (d : ℕ)
    (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x)) :
    proj ℂ _ d z = Ideal.Quotient.mk _ (pairRep d z) :=
  (Ideal.Quotient.mk_surjective (proj ℂ _ d z)).choose_spec.symm

/-- The term of degree `d` of the tensor square of the holonomy depends only on the class modulo
the next power. -/
theorem pairTerm_eq_of_proj_eq {d : ℕ}
    {z : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x)}
    {a : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)}
    (ha : proj ℂ _ (d + 1) z = Ideal.Quotient.mk _ a) :
    pairTerm x d (pairRep (d + 1) z) = pairTerm x d a := by
  rw [← sub_eq_zero, ← map_sub]
  exact (mem_augPow_iff_pairTerm (d + 1) _).1
    (mk_eq_mk_iff.1 ((proj_eq_mk_pairRep (d + 1) z).symm.trans ha)) d (Nat.lt_succ_self d)

/-- The term of a pair read in the tensor square of the enveloping algebra has the degree. -/
theorem symm_pairTerm_mem (d : ℕ) (a : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)) :
    (squareEquiv ℂ n).symm (pairTerm x d a) ∈ squarePart ℂ n d := by
  obtain ⟨u, hu, e⟩ := (map_squarePart d).ge (pairTerm_mem d a)
  rw [← e]
  simpa using hu

/-- The completed tensor square of the holonomy, with values in the completed tensor square of
the enveloping algebra. -/
def pairCompletion (x : TopCat.configurationSpace (Fin n) ℂ) :
    Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x) →ₐ[ℂ]
      GradedCompletion (squarePart ℂ n) :=
  AlgHom.ofLinearMap
    { toFun := fun z => GradedCompletion.mk _ fun d =>
        ⟨(squareEquiv ℂ n).symm (pairTerm x d (pairRep (d + 1) z)), symm_pairTerm_mem d _⟩
      map_add' := fun z w => GradedCompletion.ext fun d => by
        rw [map_add]
        simp only [component_mk]
        rw [← map_add, ← map_add]
        refine congrArg _ (pairTerm_eq_of_proj_eq ?_)
        simp only [map_add, ← proj_eq_mk_pairRep]
      map_smul' := fun r z => GradedCompletion.ext fun d => by
        rw [RingHom.id_apply, map_smul]
        simp only [component_mk]
        rw [← map_smul, ← map_smul]
        refine congrArg _ (pairTerm_eq_of_proj_eq ?_)
        rw [map_smul, proj_eq_mk_pairRep]
        rfl }
    (GradedCompletion.ext fun d => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, component_mk, component_one]
      rw [pairTerm_eq_of_proj_eq (a := single (1, 1) 1) (by rw [map_one, show single ((1 : LoopGroup x), (1 : LoopGroup x)) (1 : ℂ) = 1 from rfl, map_one]),
        pairTerm_single]
      split_ifs with h
      · subst h
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, loopTerm, LinearMap.comp_apply,
          lin_single, one_smul, map_one, component_one, if_true, ← Algebra.TensorProduct.one_def]
      · have h0 : ∀ p ∈ antidiagonal d, loopTerm x p.1 (single (1 : LoopGroup x) 1) ⊗ₜ[ℂ]
            loopTerm x p.2 (single (1 : LoopGroup x) 1) = 0 := fun p hp => by
          have hp' := mem_antidiagonal.1 hp
          rcases Nat.eq_zero_or_pos p.1 with h1 | h1
          · have h2 : p.2 ≠ 0 := by omega
            simp [loopTerm, h2]
          · simp [loopTerm, h1.ne']
        rw [Finset.sum_eq_zero h0, map_zero])
    (fun z w => GradedCompletion.ext fun d => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, component_mk, component_mul, ← map_mul]
      rw [← map_sum]
      refine congrArg _ ?_
      rw [pairTerm_eq_of_proj_eq (a := pairRep (d + 1) z * pairRep (d + 1) w)
        (by rw [map_mul, proj_eq_mk_pairRep, proj_eq_mk_pairRep, ← map_mul]), pairTerm_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := mem_antidiagonal.1 hp
      congr 1 <;> refine (pairTerm_eq_of_proj_eq ?_).symm <;>
        exact Group.GroupAlgebraCompletion.proj_eq_of_le (by omega) (proj_eq_mk_pairRep _ _))

/-- The terms of the completed tensor square of the holonomy. -/
theorem squareEquiv_component_pairCompletion {d : ℕ}
    {z : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x)}
    {a : MonoidAlgebra ℂ (LoopGroup x × LoopGroup x)}
    (ha : proj ℂ _ (d + 1) z = Ideal.Quotient.mk _ a) :
    squareEquiv ℂ n (component (squarePart ℂ n) d (pairCompletion x z)) = pairTerm x d a := by
  refine (congrArg (squareEquiv ℂ n) (component_mk _ d)).trans ?_
  rw [AlgEquiv.apply_symm_apply, pairTerm_eq_of_proj_eq ha]

/-- The completed tensor square of the holonomy matches the filtrations. -/
theorem pairCompletion_mem_degreeGE_iff
    (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x)) (N : ℕ) :
    pairCompletion x z ∈ degreeGE (squarePart ℂ n) N ↔
      z ∈ filtration ℂ (LoopGroup x × LoopGroup x) N := by
  have key : ∀ d < N, (component (squarePart ℂ n) d (pairCompletion x z) = 0 ↔
      pairTerm x d (pairRep N z) = 0) := fun d hd => by
    rw [← squareEquiv_component_pairCompletion
      (proj_eq_of_le (Nat.succ_le_of_lt hd) (proj_eq_mk_pairRep N z)), map_eq_zero_iff _
      (squareEquiv ℂ n).injective]
  rw [mem_filtration_iff_sequence (proj_eq_mk_pairRep N z), mem_augPow_iff_pairTerm, mem_degreeGE]
  exact ⟨fun h d hd => (key d hd).1 (h d hd), fun h d hd => (key d hd).2 (h d hd)⟩

/-- The completed tensor square of the holonomy is bijective. -/
theorem bijective_pairCompletion : Function.Bijective (pairCompletion x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ext ℂ _ fun N => ?_, fun y => ?_⟩
  · rw [map_zero]
    exact (pairCompletion_mem_degreeGE_iff z N).1 (by rw [hz]; exact zero_mem _)
  · choose a ha using exists_pairTerm_eq (x := x)
      (fun d => squareEquiv ℂ n (component (squarePart ℂ n) d y))
      (fun d => (map_squarePart d).le (Submodule.mem_map_of_mem
        (f := (squareEquiv ℂ n).toAlgHom.toLinearMap) (component_mem d y)))
    obtain ⟨z, hz⟩ := exists_of_sequence (k := ℂ) (G := LoopGroup x × LoopGroup x) (a := a)
      fun N => (mem_augPow_iff_pairTerm N _).2 fun d hd => by
        rw [map_sub, ha (N + 1) d (hd.trans (Nat.lt_succ_self N)), ha N d hd, sub_self]
    refine ⟨z, GradedCompletion.ext fun d => (squareEquiv ℂ n).injective ?_⟩
    rw [squareEquiv_component_pairCompletion (hz (d + 1)), ha (d + 1) d (Nat.lt_succ_self d)]

/-- **The completed holonomy is an isomorphism of complete Hopf algebras**, matching the
filtrations, and is the only map of algebras respecting them that extends the holonomy. -/
theorem exists_completedHopfEquiv (x : TopCat.configurationSpace (Fin n) ℂ) :
    ∃ (e : Group.GroupAlgebraCompletion ℂ (LoopGroup x) ≃ₐ[ℂ]
          GradedCompletion (envelopingPart ℂ n))
      (e₂ : Group.GroupAlgebraCompletion ℂ (LoopGroup x × LoopGroup x) ≃ₐ[ℂ]
          GradedCompletion (squarePart ℂ n)),
      (∀ g, e (Group.GroupAlgebraCompletion.of ℂ _ (single g 1)) = envelopingHolonomy x g) ∧
      (∀ z m, e z ∈ degreeGE (envelopingPart ℂ n) m ↔ z ∈ filtration ℂ (LoopGroup x) m) ∧
      (∀ z m, e₂ z ∈ degreeGE (squarePart ℂ n) m ↔
        z ∈ filtration ℂ (LoopGroup x × LoopGroup x) m) ∧
      (∀ z, completedComul ℂ n (e z) = e₂ (comul ℂ _ z)) ∧
      (∀ z, completedIncludeLeft ℂ n (e z) = e₂ (includeLeft ℂ _ z)) ∧
      (∀ z, completedIncludeRight ℂ n (e z) = e₂ (includeRight ℂ _ z)) ∧
      (∀ z, z ∈ malcevLie ℂ (LoopGroup x) ↔ ∀ d, component (envelopingPart ℂ n) d (e z) ∈
        (DrinfeldKohnoLieAlgebra.gradedPart ℂ n d).map
          (UniversalEnvelopingAlgebra.ι ℂ (L := DrinfeldKohnoLieAlgebra ℂ n)).toLinearMap) ∧
      ∀ Φ : Group.GroupAlgebraCompletion ℂ (LoopGroup x) →ₐ[ℂ]
          GradedCompletion (envelopingPart ℂ n),
        (∀ g, Φ (Group.GroupAlgebraCompletion.of ℂ _ (single g 1)) = envelopingHolonomy x g) →
        (∀ m, ∀ z ∈ filtration ℂ (LoopGroup x) m, Φ z ∈ degreeGE (envelopingPart ℂ n) m) →
        Φ = e.toAlgHom := by
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := exists_loopCompletionEquiv x
  have hterm : ∀ (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x)) (d : ℕ) a,
      proj ℂ _ (d + 1) z = Ideal.Quotient.mk _ a →
        chordsEquiv ℂ n (component (envelopingPart ℂ n) d ((envelopingEquiv ℂ n).symm (E z))) =
          loopTerm x d a := fun z d a ha => by
    rw [← component_envelopingEquiv, AlgEquiv.apply_symm_apply, eq_comm, ← sub_eq_zero]
    have h := mem_degreeGE.1 (hE3 z (d + 1) a ha) d (Nat.lt_succ_self d)
    rwa [map_sub] at h
  refine ⟨E.trans (envelopingEquiv ℂ n).symm,
    AlgEquiv.ofBijective _ (bijective_pairCompletion (x := x)), fun g => ?_, fun z m => ?_,
    pairCompletion_mem_degreeGE_iff, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun Φ h1 h2 => ?_⟩
  · rw [AlgEquiv.trans_apply, hE1]
    rfl
  · rw [← envelopingEquiv_mem_degreeGE_iff, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, hE2]
  · refine GradedCompletion.ext fun d => (squareEquiv ℂ n).injective ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ (LoopGroup x) (d + 1) z)
    rw [completedComul, component_map, squareEquiv_comul, AlgEquiv.trans_apply,
      hterm z d a ha.symm, ← pairTerm_diag]
    exact (squareEquiv_component_pairCompletion (proj_map _ ha.symm)).symm
  · refine GradedCompletion.ext fun d => (squareEquiv ℂ n).injective ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ (LoopGroup x) (d + 1) z)
    rw [completedIncludeLeft, component_map, AlgEquiv.trans_apply]
    refine Eq.trans ?_ (squareEquiv_component_pairCompletion (proj_map _ ha.symm)).symm
    rw [pairTerm_inl, ← hterm z d a ha.symm]
    simp only [squareEquiv, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · refine GradedCompletion.ext fun d => (squareEquiv ℂ n).injective ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ (LoopGroup x) (d + 1) z)
    rw [completedIncludeRight, component_map, AlgEquiv.trans_apply]
    refine Eq.trans ?_ (squareEquiv_component_pairCompletion (proj_map _ ha.symm)).symm
    rw [pairTerm_inr, ← hterm z d a ha.symm]
    simp only [squareEquiv, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · rw [mem_malcevLie_loop_iff (hE3 z)]
    refine forall_congr' fun d => ?_
    rw [Submodule.mem_map, AlgEquiv.trans_apply,
      ← congrArg (component (HorizontalAlgebra.gradedPart ℂ n) d)
        ((envelopingEquiv ℂ n).apply_symm_apply (E z)), component_envelopingEquiv]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [← (chordsEquiv ℂ n).injective.eq_iff]
    exact Iff.of_eq (congrArg (· = _) (UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ t).symm)
  · have h := hE4 ((envelopingEquiv ℂ n).toAlgHom.comp Φ) (fun g => ?_) (fun m z hz => ?_)
    · refine AlgHom.ext fun z => (envelopingEquiv ℂ n).injective ?_
      exact (DFunLike.congr_fun h z).trans ((envelopingEquiv ℂ n).apply_symm_apply _).symm
    · rw [AlgHom.comp_apply, h1]
      exact (envelopingEquiv ℂ n).apply_symm_apply _
    · exact (envelopingEquiv_mem_degreeGE_iff m _).2 (h2 m z hz)

end KZ

end
