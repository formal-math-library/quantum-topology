/-
The degrees of the units and counits of the dualities between words in the letters `E_i` and
words in the letters `F_i`.
-/
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# Degrees of the dualities between upward and downward words

In a graded 2-category the unit and the counit of a composite of dualities are homogeneous of
the sum of the degrees of the units and counits of the factors
(`CategoryTheory.Bicategory.Grading.adjunction_comp_unit_mem`,
`CategoryTheory.Bicategory.Grading.adjunction_comp_counit_mem`).

For a 2-category presented with the generators `KacMoody.Gen`, graded by the degrees of the
generators for a Cartan datum, this gives the degrees of the unit and counit of

* the duality of the letters `E_i 1_λ` and `F_i`: `± d_i (1 + ⟨h_i, λ⟩)`
  (`KacMoody.adjEF_unit_mem`, `KacMoody.adjEF_counit_mem`);
* the duality of `E_i ^ n 1_λ` and `F_i ^ n`: `± d_i (n (1 + ⟨h_i, λ⟩) + n (n - 1))`
  (`KacMoody.adjB_unit_mem`, `KacMoody.adjB_counit_mem`);
* the duality of `E_s ^ a E_t E_s ^ b 1_λ` and `F_s ^ b F_t F_s ^ a`: `± KacMoody.serreUnitDeg`,
  which only depends on `a + b` (`KacMoody.adjSerre_unit_mem`, `KacMoody.adjSerre_counit_mem`).
  So the dualities of all the terms of the complex of the quantum Serre relation have units of
  one degree and counits of the opposite degree.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace CategoryTheory.Bicategory.Grading

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The unit of the duality of an identity 1-morphism with itself has degree zero. -/
theorem adjunction_id_unit_mem (a : B) : (Adjunction.id a).unit ∈ deg _ _ 0 :=
  rightUnitor_inv_mem _

/-- The counit of the duality of an identity 1-morphism with itself has degree zero. -/
theorem adjunction_id_counit_mem (a : B) : (Adjunction.id a).counit ∈ deg _ _ 0 :=
  rightUnitor_hom_mem _

/-- The unit of a composite of two dualities with homogeneous units is homogeneous of the sum
of their degrees. -/
theorem adjunction_comp_unit_mem {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) {u₁ u₂ : ℤ} (h₁ : adj₁.unit ∈ deg _ _ u₁)
    (h₂ : adj₂.unit ∈ deg _ _ u₂) : (adj₁.comp adj₂).unit ∈ deg _ _ (u₁ + u₂) := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom]
  exact mem_of_eq (by ring) (comp_mem h₁ (comp_mem
    (whiskerLeft_mem _ (comp_mem (id_mem _) (leftUnitor_inv_mem _)))
    (comp_mem (whiskerLeft_mem _ (whiskerRight_mem _ h₂))
      (comp_mem (comp_mem (whiskerLeft_mem _ (comp_mem (associator_hom_mem _ _ _)
        (whiskerRight_mem _ (id_mem _)))) (associator_inv_mem _ _ _)) (id_mem _)))))

/-- The counit of a composite of two dualities with homogeneous counits is homogeneous of the
sum of their degrees. -/
theorem adjunction_comp_counit_mem {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c}
    {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) {u₁ u₂ : ℤ}
    (h₁ : adj₁.counit ∈ deg _ _ u₁) (h₂ : adj₂.counit ∈ deg _ _ u₂) :
    (adj₁.comp adj₂).counit ∈ deg _ _ (u₁ + u₂) := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  exact mem_of_eq (by ring) (comp_mem (id_mem _) (comp_mem
    (comp_mem (associator_hom_mem _ _ _) (whiskerLeft_mem _ (comp_mem
      (whiskerRight_mem _ (id_mem _)) (associator_inv_mem _ _ _))))
    (comp_mem (whiskerLeft_mem _ (whiskerRight_mem _ h₁))
      (comp_mem (whiskerLeft_mem _ (comp_mem (leftUnitor_hom_mem _) (id_mem _))) h₂))))

end CategoryTheory.Bicategory.Grading

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

/-- The degree of the unit of the duality of `E_s ^ a E_t E_s ^ b 1_λ` with
`F_s ^ b F_t F_s ^ a`, which only depends on `N = a + b`. -/
def serreUnitDeg (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (s t : I) (N : ℕ)
    (lam : X) : ℤ :=
  (C.d s : ℤ) * (N * (1 + h s lam) + N * (N - 1) + N * C.cartan s t) +
    (C.d t : ℤ) * (1 + h t lam)

/-- The unit of the duality of `E_i 1_λ` and `F_i` has degree `d_i (1 + ⟨h_i, λ⟩)`. -/
theorem adjEF_unit_mem (i : I) (lam : X) :
    (adjEF (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam).unit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        ((C.d i : ℤ) * (1 + h i lam)) := by
  rw [adjEF_unit, Presented.unit_eq_cell]
  exact mk_mem_grading_deg _ _ _ (gen_unit_mem_homogeneousPart C h exDeg lam [] i [])

include hα in
/-- The counit of the duality of `E_i 1_λ` and `F_i` has degree `-d_i (1 + ⟨h_i, λ⟩)`. -/
theorem adjEF_counit_mem (i : I) (lam : X) :
    (adjEF (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam).counit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (-((C.d i : ℤ) * (1 + h i lam))) := by
  rw [adjEF_counit, Presented.counit_eq_cell]
  refine mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
    (gen_counit_mem_homogeneousPart C h exDeg (lam + α i) [] i []) ?_)
  simp only [wordAct, List.foldr_nil, map_add, hα, C.cartan_diag]
  ring

include hα in
/-- The pairing of a coroot with the weight reached by `n` letters `E_i`. -/
theorem coroot_wtUp (i j : I) (lam : X) (n : ℕ) :
    h j (wtUp α i lam n) = h j lam + n * C.cartan j i := by
  rw [wtUp_eq, map_add, map_nsmul, hα, nsmul_eq_mul]

include hα in
/-- The unit of the duality of `E_i ^ n 1_λ` and `F_i ^ n` has degree
`d_i (n (1 + ⟨h_i, λ⟩) + n (n - 1))`. -/
theorem adjB_unit_mem (i : I) (lam : X) (n : ℕ) :
    (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).unit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        ((C.d i : ℤ) * (n * (1 + h i lam) + n * (n - 1))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  induction n with
  | zero =>
    exact Grading.mem_of_eq (by simp) (Grading.adjunction_id_unit_mem _)
  | succ n ih =>
    refine Grading.mem_of_eq ?_ (Grading.adjunction_comp_unit_mem _ _ ih
      (adjEF_unit_mem hR C exDeg hRh i (wtUp α i lam n)))
    rw [coroot_wtUp C hα, C.cartan_diag]
    push_cast
    ring

include hα in
/-- The counit of the duality of `E_i ^ n 1_λ` and `F_i ^ n` has degree
`-d_i (n (1 + ⟨h_i, λ⟩) + n (n - 1))`. -/
theorem adjB_counit_mem (i : I) (lam : X) (n : ℕ) :
    (adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam n).counit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (-((C.d i : ℤ) * (n * (1 + h i lam) + n * (n - 1)))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  induction n with
  | zero =>
    exact Grading.mem_of_eq (by simp) (Grading.adjunction_id_counit_mem _)
  | succ n ih =>
    refine Grading.mem_of_eq ?_ (Grading.adjunction_comp_counit_mem _ _ ih
      (adjEF_counit_mem hR C exDeg hα hRh i (wtUp α i lam n)))
    rw [coroot_wtUp C hα, C.cartan_diag]
    push_cast
    ring

include hα in
/-- The unit of the duality of `E_s ^ a E_t E_s ^ b 1_λ` and `F_s ^ b F_t F_s ^ a` composed of
the dualities of the three blocks has the degree `KacMoody.serreUnitDeg` of `a + b`. -/
theorem adjSerre_unit_mem (s t : I) (a b : ℕ) (lam : X) :
    ((adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s lam b).comp
      ((adjEF Q hR t (wtUp α s lam b)).comp (adjB Q hR s (wtUp α s lam b + α t) a))).unit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (serreUnitDeg C h s t (a + b) lam) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  refine Grading.mem_of_eq ?_ (Grading.adjunction_comp_unit_mem _ _
    (adjB_unit_mem hR C exDeg hα hRh s lam b)
    (Grading.adjunction_comp_unit_mem _ _ (adjEF_unit_mem hR C exDeg hRh t (wtUp α s lam b))
      (adjB_unit_mem hR C exDeg hα hRh s (wtUp α s lam b + α t) a)))
  have hsym := C.symm s t
  simp only [serreUnitDeg, map_add, coroot_wtUp C hα, hα, C.cartan_diag]
  push_cast
  linear_combination (-(b : ℤ)) * hsym

include hα in
/-- The counit of the duality of `E_s ^ a E_t E_s ^ b 1_λ` and `F_s ^ b F_t F_s ^ a` composed
of the dualities of the three blocks has the opposite of the degree `KacMoody.serreUnitDeg` of
`a + b`. -/
theorem adjSerre_counit_mem (s t : I) (a b : ℕ) (lam : X) :
    ((adjB (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR s lam b).comp
      ((adjEF Q hR t (wtUp α s lam b)).comp (adjB Q hR s (wtUp α s lam b + α t) a))).counit ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
        (-serreUnitDeg C h s t (a + b) lam) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  refine Grading.mem_of_eq ?_ (Grading.adjunction_comp_counit_mem _ _
    (adjB_counit_mem hR C exDeg hα hRh s lam b)
    (Grading.adjunction_comp_counit_mem _ _
      (adjEF_counit_mem hR C exDeg hα hRh t (wtUp α s lam b))
      (adjB_counit_mem hR C exDeg hα hRh s (wtUp α s lam b + α t) a)))
  have hsym := C.symm s t
  simp only [serreUnitDeg, map_add, coroot_wtUp C hα, hα, C.cartan_diag]
  push_cast
  linear_combination (b : ℤ) * hsym

end KacMoody
