/-
The relations of Khovanov and Lauda that are images of inversion relations hold in Rouquier's
2-category once the round trip fixes its generators.
-/
import Canon.Lemmas.KacMoody.Brundan.USide

/-!
# Relations that are images of inversion relations

Four families of the relations `KacMoody.extendedRel` of the 2-category `U` of Khovanov and Lauda
are, up to sign, the images under the substitution along `KacMoody.imgAU` of inversion
relations of Rouquier's 2-category `A`: the two mixed relations `σ_ij ; σ'_ij = 1` and
`σ'_ij ; σ_ij = 1` for `i ≠ j`, and the two decompositions of the identities of `E_i F_i` and of
`F_i E_i`. If the composite of the substitutions along `imgAU` and then along `imgUA` fixes the
generators of `A` up to its relations, it sends every relation of `A` to a relation of `A`
(`KacMoody.A.subst_imgUA_subst_imgAU_mem_rel`), so the substitution along `imgUA` sends these
four families to relations of `A`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- If the round trip fixes the generators of `A` up to relations, then it sends every
inversion relation to a relation of `A`. -/
theorem A.subst_imgUA_subst_imgAU_mem_rel
    (H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e))
    {lam : X} {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ invRel k α h lam x y) :
    subst (imgUA k α h c) (subst (imgAU k α h c) ρ) ∈ A.rel α h k Q lam x y := by
  have hc := invRel_subset_cells h lam x y hρ
  have h1 : subst (imgUA k α h c) (subst (imgAU k α h c) ρ) - ρ ∈ A.rel α h k Q lam x y :=
    subst_subst_sub_mem_ideal (imgAU_mem_cells k α h c) (imgUA_mem_cells k α h c)
      (subst_imgUA_imgAU_sub_mem_rel H3) hc
  have h2 : ρ ∈ A.rel α h k Q lam x y := mem_ideal_of_mem (Or.inr hρ) hc
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3

variable (H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
  FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
    A.rel α h k Q (invReg h e) (invDom h e) (invCod h e))

include H3

/-- For `i ≠ j` the image of the mixed relation `σ_ij ; σ'_ij = 1` is a relation of `A`, if the
round trip fixes the generators of `A` up to relations. -/
theorem subst_imgUA_sigma_mul_sigma'_sub_mem_rel (lam : X) {i j : I} (hij : i ≠ j) :
    subst (imgUA k α h c) (sigma k α lam i j * sigma' k α lam i j - 1) ∈
      A.rel α h k Q lam [(1, i), (-1, j)] [(1, i), (-1, j)] := by
  have e : sigma k α lam i j * sigma' k α lam i j - 1 =
      subst (imgAU k α h c) (sigma k α lam i j * psi k h lam i j - 1) := by
    rw [map_sub, map_mul, map_one, subst_imgAU_sigma, subst_imgAU_psi, imgAU_psi_of_ne hij]
  rw [e]
  exact A.subst_imgUA_subst_imgAU_mem_rel H3 (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)

/-- For `i ≠ j` the image of the mixed relation `σ'_ij ; σ_ij = 1` is a relation of `A`, if the
round trip fixes the generators of `A` up to relations. -/
theorem subst_imgUA_sigma'_mul_sigma_sub_mem_rel (lam : X) {i j : I} (hij : i ≠ j) :
    subst (imgUA k α h c) (sigma' k α lam i j * sigma k α lam i j - 1) ∈
      A.rel α h k Q lam [(-1, j), (1, i)] [(-1, j), (1, i)] := by
  have e : sigma' k α lam i j * sigma k α lam i j - 1 =
      subst (imgAU k α h c) (psi k h lam i j * sigma k α lam i j - 1) := by
    rw [map_sub, map_mul, map_one, subst_imgAU_sigma, subst_imgAU_psi, imgAU_psi_of_ne hij]
  rw [e]
  exact A.subst_imgUA_subst_imgAU_mem_rel H3 (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))

/-- The image of the decomposition of the identity of `E_i F_i 1_λ` is a relation of `A`, if
the round trip fixes the generators of `A` up to relations. -/
theorem subst_imgUA_rel_EF_mem_rel (lam : X) (i : I) :
    subst (imgUA k α h c) (1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) ∈
      A.rel α h k Q lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
  have e : 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) =
      -subst (imgAU k α h c) (sigma k α lam i i * psi k h lam i i +
        ∑ n : Fin (h i lam).toNat, gen k α lam [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α lam [] (Gen.counit i) [] * phi k h lam i n - 1) := by
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_psi, subst_imgAU_phi, subst_imgAU_gen_dot, subst_imgAU_gen_counit,
      imgAU_psi_self, imgAU_phi]
    rw [Fin.sum_univ_eq_sum_range (fun n => gen k α lam [] (Gen.dot i) [(-1, i)] ^ n *
      gen k α lam [] (Gen.counit i) [] * ∑ f ∈ Finset.range ((h i lam).toNat - n),
        ccwBubble k α h c lam i f * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - n - f)) (h i lam).toNat]
    simp only [Finset.mul_sum, mul_assoc, mul_neg]
    abel
  rw [e, map_neg]
  exact neg_mem (A.subst_imgUA_subst_imgAU_mem_rel H3 (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))

/-- The image of the decomposition of the identity of `F_i E_i 1_λ` is a relation of `A`, if
the round trip fixes the generators of `A` up to relations. -/
theorem subst_imgUA_rel_FE_mem_rel (lam : X) (i : I) :
    subst (imgUA k α h c) (1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) ∈
      A.rel α h k Q lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
  have e : 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂) =
      -subst (imgAU k α h c) (psi k h lam i i * sigma k α lam i i +
        ∑ n : Fin (-h i lam).toNat, chi k h lam i n * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1) := by
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_psi, subst_imgAU_chi, subst_imgAU_gen_dot, subst_imgAU_gen_unit,
      imgAU_psi_self, imgAU_chi]
    rw [Fin.sum_univ_eq_sum_range (fun n => (∑ g ∈ Finset.range ((-h i lam).toNat - n),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - n - g) *
          gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g) *
        gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ n)
      (-h i lam).toNat,
      ← sum_range_sum_range_sub_reflect (-h i lam).toNat fun a g b =>
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ a * gen k α lam [] (Gen.lcounit i) [] *
          cwBubble k α h c lam i g * gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ b]
    simp only [Finset.sum_mul, neg_mul]
    abel
  rw [e, map_neg]
  exact neg_mem (A.subst_imgUA_subst_imgAU_mem_rel H3
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))

end KacMoody
