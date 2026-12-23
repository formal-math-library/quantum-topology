/-
Three strands of one colour in a Kac–Moody 2-category: the 1-morphism `E_i^3` is the sum of six
shifted copies of the third divided power.
-/
import Canon.Lemmas.KLR.NilHeckeThree
import Canon.Lemmas.KacMoody.DividedPowerOrder
import Canon.Lemmas.KacMoody.HalfDecategorificationThree

/-!
# The third divided power in a Kac–Moody 2-category

In a 2-category presented with the generators `KacMoody.Gen` whose relations contain the common
ones for a matrix `Q` with `Q i i = 0`, the dots and crossings of the 1-morphism `E_i^3 1_λ`
satisfy the relations of the nilHecke ring on three strands (`KacMoody.isNilHecke_blockUp`).
With the Schubert polynomials `u_j` in the dots and their dual basis `v_j`
(`Canon.Lemmas.KLR.NilHeckeThree`), the six 2-morphisms `KacMoody.divThreeProj`, the polynomial
`v_j` followed by the idempotent `e_{+i,3}`, and the six 2-morphisms `KacMoody.divThreeIncl`,
the crossing of all the strands followed by `u_j`, satisfy

* `KacMoody.divThreeIncl_comp_divThreeProj`: `divThreeIncl j ≫ divThreeProj j'` is the
  idempotent `e_{+i,3}` for `j = j'` and zero otherwise;
* `KacMoody.sum_divThreeProj_comp_divThreeIncl`: the sum of the
  `divThreeProj j ≫ divThreeIncl j` is the identity of `E_i^3 1_λ`;
* `KacMoody.divThreeProj_divThreeIncl_mem_grading_deg`: for the grading by the degrees of the
  generators they have the degrees `(3 - e_j) 2 d_i` and `(e_j - 3) 2 d_i`, where
  `e = (0, 1, 1, 2, 2, 3)` are the degrees of the Schubert polynomials.

Hence `E_i^3 1_λ` is the sum of six copies of the image of `e_{+i,3}`, with these shifts: as
classes (`KacMoody.classOfShiftedIdem_divHom_three`) and as an isomorphism in the category of
shifted 1-morphisms completed by formal finite direct sums and images of idempotents
(`KacMoody.nonempty_karOfIdem_divHom_three_iso`). The statement on biproducts behind the
isomorphism is `CategoryTheory.Bicategory.nonempty_karOfIdem_iso_biproduct`.
-/

namespace CategoryTheory.Bicategory

open Idempotents Limits

section Biproduct

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}

/-- A finite sum of matrices with one entry. -/
theorem matOfMap_sum {f g : a ⟶ b} {ι : Type*} (s : Finset ι) (η : ι → (f ⟶ g)) :
    matOfMap (∑ i ∈ s, η i) = ∑ i ∈ s, matOfMap (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, matOfMap_add, ih]

/-- If 2-morphisms `η i : f ⟶ g i` and `θ i : g i ⟶ f`, for `i` in a finite type, satisfy
`θ i ≫ η i = e i`, `θ i ≫ η j = 0` for `i ≠ j` and `∑ i, η i ≫ θ i = 𝟙 f`, then, in the
category of 1-morphisms completed by formal finite direct sums and images of idempotents, `f` is
the direct sum of the images of the idempotents `e i` of the `g i`. -/
theorem nonempty_karOfIdem_iso_biproduct {f : a ⟶ b} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → (a ⟶ b)) (e : ∀ i, g i ⟶ g i) (he : ∀ i, e i ≫ e i = e i) (η : ∀ i, f ⟶ g i)
    (θ : ∀ i, g i ⟶ f) (h₁ : ∀ i, θ i ≫ η i = e i) (h₀ : ∀ i j, i ≠ j → θ i ≫ η j = 0)
    (h₂ : ∑ i, η i ≫ θ i = 𝟙 f) :
    Nonempty (karOfIdem f (𝟙 f) (Category.id_comp _) ≅
      ⨁ fun i => karOfIdem (g i) (e i) (he i)) := by
  have hηe : ∀ i, η i ≫ e i = η i := fun i => by
    have h := congrArg (· ≫ η i) h₂
    simp only [Preadditive.sum_comp, Category.assoc, Category.id_comp] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h₀ j i hj, comp_zero])
      (fun h => absurd (Finset.mem_univ i) h), h₁] at h
    exact h
  have heθ : ∀ i, e i ≫ θ i = θ i := fun i => by
    have h := congrArg (θ i ≫ ·) h₂
    simp only [Preadditive.comp_sum, Category.comp_id] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [← Category.assoc, h₀ i j (Ne.symm hj), zero_comp])
      (fun h => absurd (Finset.mem_univ i) h), ← Category.assoc, h₁] at h
    exact h
  let c : Bicone fun i => karOfIdem (g i) (e i) (he i) :=
    { pt := karOfIdem f (𝟙 f) (Category.id_comp _)
      π := fun i => ⟨matOfMap (η i), by
        show matOfMap (𝟙 f) ≫ matOfMap (η i) ≫ matOfMap (e i) = matOfMap (η i)
        rw [matOfMap_comp, matOfMap_comp, hηe, Category.id_comp]⟩
      ι := fun i => ⟨matOfMap (θ i), by
        show matOfMap (e i) ≫ matOfMap (θ i) ≫ matOfMap (𝟙 f) = matOfMap (θ i)
        rw [matOfMap_comp, matOfMap_comp, Category.comp_id, heθ]⟩
      ι_π := fun i j => by
        by_cases hij : i = j
        · subst hij
          rw [dif_pos rfl, eqToHom_refl]
          refine Karoubi.hom_ext _ _ ?_
          show matOfMap (θ i) ≫ matOfMap (η i) = matOfMap (e i)
          rw [matOfMap_comp, h₁]
        · rw [dif_neg hij]
          refine Karoubi.hom_ext _ _ ?_
          show matOfMap (θ i) ≫ matOfMap (η j) = 0
          rw [matOfMap_comp, h₀ i j hij]
          rfl }
  have hc : c.IsBilimit := isBilimitOfTotal c (Karoubi.hom_ext _ _ (by
    rw [Karoubi.sum_hom]
    show ∑ i, matOfMap (η i) ≫ matOfMap (θ i) = matOfMap (𝟙 f)
    simp only [matOfMap_comp]
    rw [← matOfMap_sum, h₂]))
  exact ⟨biproduct.uniqueUpToIso _ hc⟩

end Biproduct

end CategoryTheory.Bicategory

namespace KacMoody

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra

universe u v w w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

section Block

/-- The word of the 1-morphism of a sequence of one letter `(1, i, n)` is a block of `n` letters
`E_i`. -/
theorem divHom_single_val (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    (divHom [(1, i, n)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu).1 =
      [] ++ List.replicate n (1, i) ++ [] := by
  simp [divHom, plainWord, homMk]

/-- The idempotent of a sequence of one letter `(1, i, n)` is the product of the staircase of
the dots and the longest word in the crossings of the block, in the ring of 2-endomorphisms of
`E_i^n 1_λ`. -/
theorem divIdem_single_up (i : I) (n : ℕ) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n)] = mu) :
    (KacMoody.divIdem [(1, i, n)] lam mu hw : End (divHom [(1, i, n)] lam mu hw :
      (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx)
        (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu)) =
      nilStair (blockDot (divHom [(1, i, n)] lam mu hw) 1 i [] [] n) n *
        nilLong (blockCross (divHom [(1, i, n)] lam mu hw) 1 i [] [] n) n := by
  have h1 := divIdem_single (k := k) (regEx := regEx) (domEx := domEx) (codEx := codEx)
    (R := R) 1 i n lam mu hw
  rw [if_pos rfl, one_smul] at h1
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(1, i, n)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate n (1, i) ++ [] := divHom_single_val i n lam mu hw
  have e1 := toEnd_stairDots f 1 i [] [] n hf
  have e2 := toEnd_longCross f 1 i [] [] n hf
  rw [toEnd_of_mem f (stairDots_mem_cells_single 1 i n lam)] at e1
  rw [toEnd_of_mem f (longCross_mem_cells_single 1 i n lam)] at e2
  rw [← e1, ← e2]
  exact h1

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)
  {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
  (f : a ⟶ b) (ε : ℤˣ) (i : I) (u v : List (Letter I)) (m : ℕ)

include hα in
/-- The dot on a strand of a block has degree `2 d_i` for the grading by the degrees of the
generators. -/
theorem blockDot_mem_grading_deg (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) {r : ℕ}
    (hr : r < m) :
    (blockDot f ε i u v m r : f ⟶ f) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f (2 * (C.d i : ℤ)) := by
  unfold blockDot
  rw [toEnd_of_mem f (strandDot_mem_of_eq f ε i u v m hf hr)]
  exact mk_mem_grading_deg _ _ _ (strandDot_mem_homogeneousPart C exDeg hα a.as ε i _ _)

include hα in
/-- The staircase of the dots of a block of `m` strands has degree `m (m - 1) d_i`. -/
theorem nilStair_blockDot_mem_grading_deg (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    ((nilStair (blockDot f ε i u v m) m : End f) : f ⟶ f) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f
        ((m.choose 2 : ℤ) * (2 * (C.d i : ℤ))) := by
  have hS : stairDots k α a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact stairDots_mem_cells _ _ _ _ _ _
  rw [← toEnd_stairDots f ε i u v m hf, toEnd_of_mem f hS]
  exact mk_mem_grading_deg _ _ _ (stairDots_mem_homogeneousPart C exDeg hα a.as ε i m u v)

include hα in
/-- The longest word in the crossings of a block of `m` strands has degree
`-m (m - 1) d_i`. -/
theorem nilLong_blockCross_mem_grading_deg (hf : f.1 = u ++ List.replicate m (ε, i) ++ v) :
    ((nilLong (blockCross f ε i u v m) m : End f) : f ⟶ f) ∈
      (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg f f
        ((m.choose 2 : ℤ) * (-(2 * (C.d i : ℤ)))) := by
  have hL : longCross k α a.as ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 f.1 := by
    rw [hf]; exact longCross_mem_cells _ _ _ _ _ _
  rw [← toEnd_longCross f ε i u v m hf, toEnd_of_mem f hL]
  exact mk_mem_grading_deg _ _ _ (longCross_mem_homogeneousPart C exDeg hα a.as ε i m u v)

end Block

section Three

open SplitGrothendieck

/-- Products in the ring of 2-endomorphisms add degrees. -/
theorem end_mul_mem_deg {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : B} {f : a ⟶ b} {x y : End f} {m n : ℤ} (hx : (x : f ⟶ f) ∈ Grading.deg f f m)
    (hy : (y : f ⟶ f) ∈ Grading.deg f f n) :
    ((x * y : End f) : f ⟶ f) ∈ Grading.deg f f (m + n) :=
  Grading.mem_of_eq (add_comm n m) (Grading.comp_mem hy hx)

/-- The degrees `0, 1, 1, 2, 2, 3` of the six Schubert polynomials in three variables. -/
def schubertDeg : Fin 6 → ℤ := ![0, 1, 1, 2, 2, 3]

variable (regEx domEx codEx R) (i : I) (lam mu : X)
  (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, 3)] = mu)

/-- The projection of `E_i^3 1_λ` to the `j`-th of its six summands `E_i^{(3)} 1_λ`: the `j`-th
polynomial in the dots of the basis dual to the Schubert polynomials, followed by the
idempotent `e_{+i,3}`, the crossing of all the strands and then the staircase of dots. -/
noncomputable def divThreeProj (j : Fin 6) :
    (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom [(1, i, 3)] lam mu hw :=
  (nilStair (blockDot (divHom [(1, i, 3)] lam mu hw) 1 i [] [] 3) 3 *
    nilLong (blockCross (divHom [(1, i, 3)] lam mu hw) 1 i [] [] 3) 3 *
    schubertDual (blockDot (divHom [(1, i, 3)] lam mu hw) 1 i [] [] 3) j :
    End (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k
      (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu))

/-- The inclusion of the `j`-th of the six summands `E_i^{(3)} 1_λ` of `E_i^3 1_λ`: the
crossing of all the strands followed by the `j`-th Schubert polynomial in the dots. -/
noncomputable def divThreeIncl (j : Fin 6) :
    (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom [(1, i, 3)] lam mu hw :=
  (schubert (blockDot (divHom [(1, i, 3)] lam mu hw) 1 i [] [] 3) j *
    nilLong (blockCross (divHom [(1, i, 3)] lam mu hw) 1 i [] [] 3) 3 :
    End (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k
      (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu))

variable {regEx domEx codEx R} (Q : I → I → MvPolynomial (Fin 2) k)
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) (hQ0 : ∀ i, Q i i = 0)

include hR hQ0 in
/-- On `E_i^3 1_λ`, the inclusion of the `j`-th summand followed by the projection to the
`j'`-th summand is the idempotent `e_{+i,3}` for `j = j'` and zero otherwise. -/
theorem divThreeIncl_comp_divThreeProj (j j' : Fin 6) :
    divThreeIncl regEx domEx codEx R i lam mu hw j ≫
        divThreeProj regEx domEx codEx R i lam mu hw j' =
      if j = j' then KacMoody.divIdem [(1, i, 3)] lam mu hw else 0 := by
  have hN := isNilHecke_blockUp (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam :
    PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      PresentedBicategory.mk mu) i [] [] 3 Q hR (hQ0 i) (divHom_single_val i 3 lam mu hw)
  refine (hN.nilStair_mul_nilLong_mul_schubertDual_mul j' j).trans ?_
  by_cases hjj : j = j'
  · rw [if_pos hjj, if_pos hjj.symm]
    exact (divIdem_single_up i 3 lam mu hw).symm
  · rw [if_neg hjj, if_neg (Ne.symm hjj)]

include hR hQ0 in
/-- On `E_i^3 1_λ`, the sum over the six summands of the projection followed by the inclusion is
the identity. -/
theorem sum_divThreeProj_comp_divThreeIncl :
    ∑ j, divThreeProj regEx domEx codEx R i lam mu hw j ≫
      divThreeIncl regEx domEx codEx R i lam mu hw j = 𝟙 _ :=
  (isNilHecke_blockUp (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam :
    PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      PresentedBicategory.mk mu) i [] [] 3 Q hR (hQ0 i)
    (divHom_single_val i 3 lam mu hw)).sum_schubert_mul_nilLong_mul

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ} (exDeg : Ex → ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hRh : ∀ a x y ρ, ρ ∈ R a x y →
    ρ ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg) n)

include hα in
/-- For the grading by the degrees of the generators, the projection of `E_i^3 1_λ` to its
`j`-th summand has degree `(3 - e_j) 2 d_i` and the inclusion of the summand has the opposite
degree, where `e = (0, 1, 1, 2, 2, 3)` are the degrees of the Schubert polynomials. -/
theorem divThreeProj_divThreeIncl_mem_grading_deg (j : Fin 6) :
    divThreeProj regEx domEx codEx R i lam mu hw j ∈
        (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
          ((3 - schubertDeg j) * (2 * (C.d i : ℤ))) ∧
      divThreeIncl regEx domEx codEx R i lam mu hw j ∈
        (PresentedBicategory.grading (Gen.deg C h exDeg) hRh).deg _ _
          (-((3 - schubertDeg j) * (2 * (C.d i : ℤ)))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  set f : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
    (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    divHom [(1, i, 3)] lam mu hw with hfdef
  have hf : f.1 = [] ++ List.replicate 3 (1, i) ++ [] := divHom_single_val i 3 lam mu hw
  have h0 := blockDot_mem_grading_deg C exDeg hα hRh f 1 i [] [] 3 hf (r := 0) (by norm_num)
  have h1 := blockDot_mem_grading_deg C exDeg hα hRh f 1 i [] [] 3 hf (r := 1) (by norm_num)
  have h2 := blockDot_mem_grading_deg C exDeg hα hRh f 1 i [] [] 3 hf (r := 2) (by norm_num)
  have hS := nilStair_blockDot_mem_grading_deg C exDeg hα hRh f 1 i [] [] 3 hf
  have hL := nilLong_blockCross_mem_grading_deg C exDeg hα hRh f 1 i [] [] 3 hf
  have hu : ((schubert (blockDot f 1 i [] [] 3) j : End f) : f ⟶ f) ∈
      Grading.deg f f (schubertDeg j * (2 * (C.d i : ℤ))) := by
    fin_cases j
    · exact Grading.mem_of_eq (by simp [schubertDeg]) (Grading.id_mem f)
    · exact Grading.mem_of_eq (by simp [schubertDeg]) h0
    · exact Grading.mem_of_eq (by simp [schubertDeg]) (AddSubgroup.add_mem _ h0 h1)
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring) (end_mul_mem_deg h0 h0)
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring) (end_mul_mem_deg h0 h1)
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring)
        (end_mul_mem_deg (end_mul_mem_deg h0 h0) h1)
  have hv : ((schubertDual (blockDot f 1 i [] [] 3) j : End f) : f ⟶ f) ∈
      Grading.deg f f ((3 - schubertDeg j) * (2 * (C.d i : ℤ))) := by
    fin_cases j
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring)
        (AddSubgroup.neg_mem _ (end_mul_mem_deg (end_mul_mem_deg h1 h2) h2))
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring) (end_mul_mem_deg h2 h2)
    · exact Grading.mem_of_eq (by simp [schubertDeg]; ring) (end_mul_mem_deg h1 h2)
    · exact Grading.mem_of_eq (by simp [schubertDeg]) (AddSubgroup.neg_mem _ h2)
    · exact Grading.mem_of_eq (by simp [schubertDeg])
        (AddSubgroup.neg_mem _ (AddSubgroup.add_mem _ h1 h2))
    · exact Grading.mem_of_eq (by simp [schubertDeg]) (Grading.id_mem f)
  exact ⟨Grading.mem_of_eq (by simp [Nat.choose])
      (end_mul_mem_deg (end_mul_mem_deg hS hL) hv),
    Grading.mem_of_eq (by simp [Nat.choose]; ring) (end_mul_mem_deg hu hL)⟩

include hα hR in
/-- The class of `E_i^3 1_λ` shifted by `t` is the sum of the classes of six copies of the
image of the idempotent `e_{+i,3}`, shifted by `t - (3 - e_j) 2 d_i` for
`e = (0, 1, 1, 2, 2, 3)`, in the split Grothendieck category of the shifted 1-morphisms of a
2-category whose relations contain the common ones and are homogeneous. -/
theorem classOfShiftedIdem_divHom_three (t : ℤ) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    classOfShiftedIdem (divHom [(1, i, 3)] lam mu hw : (PresentedBicategory.mk lam :
        PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
          PresentedBicategory.mk mu) t (𝟙 _) (Category.id_comp _) (Grading.id_mem _) =
      ∑ j : Fin 6, classOfShiftedIdem (divHom [(1, i, 3)] lam mu hw)
        (t - (3 - schubertDeg j) * (2 * (C.d i : ℤ))) (KacMoody.divIdem [(1, i, 3)] lam mu hw)
        (divIdem_comp_self Q hR hQ0 [(1, i, 3)] lam mu hw)
        (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, 3)] lam mu hw) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  exact classOfShiftedIdem_eq_sum_of_factor t
    (fun j : Fin 6 => (3 - schubertDeg j) * (2 * (C.d i : ℤ)))
    (divIdem_comp_self Q hR hQ0 [(1, i, 3)] lam mu hw)
    (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, 3)] lam mu hw)
    (divThreeProj regEx domEx codEx R i lam mu hw) (divThreeIncl regEx domEx codEx R i lam mu hw)
    (fun j => (divThreeProj_divThreeIncl_mem_grading_deg i lam mu hw C exDeg hα hRh j).1)
    (fun j => (divThreeProj_divThreeIncl_mem_grading_deg i lam mu hw C exDeg hα hRh j).2)
    (divThreeIncl_comp_divThreeProj i lam mu hw Q hR hQ0)
    (sum_divThreeProj_comp_divThreeIncl i lam mu hw Q hR hQ0)

include hα hR in
/-- In the category of shifted 1-morphisms completed by formal finite direct sums and images of
idempotents, `E_i^3 1_λ` shifted by `t` is the direct sum of six copies of the image of the
idempotent `e_{+i,3}`, with the shifts `s j = t - (3 - e_j) 2 d_i` for
`e = (0, 1, 1, 2, 2, 3)`. -/
theorem nonempty_karOfIdem_divHom_three_iso (t : ℤ) (s : Fin 6 → ℤ)
    (hs : ∀ j, s j = t - (3 - schubertDeg j) * (2 * (C.d i : ℤ))) :
    letI := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
    Nonempty (karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
          (b := Shifted.mk (PresentedBicategory.mk mu))
          (Shifted.Hom.mk (divHom [(1, i, 3)] lam mu hw) t) (𝟙 _) (Category.id_comp _) ≅
      ⨁ fun j : Fin 6 => karOfIdem (B := Shifted (PresentedBicategory k (act α) (Gen.reg regEx)
          (Gen.dom domEx) (Gen.cod codEx) R)) (a := Shifted.mk (PresentedBicategory.mk lam))
          (b := Shifted.mk (PresentedBicategory.mk mu))
          (Shifted.Hom.mk (divHom [(1, i, 3)] lam mu hw) (s j))
          ⟨KacMoody.divIdem [(1, i, 3)] lam mu hw, Grading.mem_of_eq (sub_self (s j)).symm
            (divIdem_mem_grading_deg C exDeg hα hRh [(1, i, 3)] lam mu hw)⟩
          (Subtype.ext (divIdem_comp_self Q hR hQ0 [(1, i, 3)] lam mu hw))) := by
  let _ := PresentedBicategory.grading (Gen.deg C h exDeg) hRh
  have hd := divThreeProj_divThreeIncl_mem_grading_deg (regEx := regEx) (domEx := domEx)
    (codEx := codEx) (R := R) i lam mu hw C exDeg hα hRh
  refine nonempty_karOfIdem_iso_biproduct (B := Shifted (PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R))
    (a := Shifted.mk (PresentedBicategory.mk lam)) (b := Shifted.mk (PresentedBicategory.mk mu))
    (f := Shifted.Hom.mk (divHom [(1, i, 3)] lam mu hw) t)
    (fun j => Shifted.Hom.mk (divHom [(1, i, 3)] lam mu hw) (s j)) _ _
    (fun j => ⟨divThreeProj regEx domEx codEx R i lam mu hw j,
      Grading.mem_of_eq (by rw [hs j]; ring) (hd j).1⟩)
    (fun j => ⟨divThreeIncl regEx domEx codEx R i lam mu hw j,
      Grading.mem_of_eq (by rw [hs j]; ring) (hd j).2⟩)
    (fun j => Subtype.ext ((divThreeIncl_comp_divThreeProj i lam mu hw Q hR hQ0 j j).trans
      (if_pos rfl)))
    (fun j j' hjj => Subtype.ext ((divThreeIncl_comp_divThreeProj i lam mu hw Q hR hQ0 j j').trans
      (if_neg hjj))) (Subtype.ext ?_)
  refine (AddSubgroup.val_finsetSum _ _ _).trans ?_
  exact sum_divThreeProj_comp_divThreeIncl i lam mu hw Q hR hQ0

end Three

end KacMoody
