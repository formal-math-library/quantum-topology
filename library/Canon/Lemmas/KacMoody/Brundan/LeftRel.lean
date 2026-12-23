/-
The relations of Khovanov and Lauda hold in Rouquier's 2-category: reduction to six families.
-/
import Canon.Lemmas.KacMoody.Brundan.Bubbles
import Canon.Lemmas.KacMoody.Brundan.RoundTrip

/-!
# The relations of Khovanov and Lauda in Rouquier's 2-category: the case split

The substitution along `KacMoody.imgUA` sends every relation of `KacMoody.extendedRel` to a relation
of Rouquier's 2-category `A` (`KacMoody.subst_imgUA_mem_rel_of_mem_extendedRel_of`) as soon as

* it does so for the two zigzag relations of the second duality, for the cyclicity of the dot
  and of the crossing, and for the two curl relations, and
* the composite of the substitutions along `KacMoody.imgAU` and `KacMoody.imgUA` fixes the
  generators `ψ`, `φ`, `χ` of `A` up to its relations.

The bubble relations are in `Canon.Lemmas.KacMoody.Brundan.Bubbles`, the
mixed relations and the decompositions of the identities of `E_i F_i` and `F_i E_i` in
`Canon.Lemmas.KacMoody.Brundan.RoundTrip`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The substitution along `imgUA` sends the relations `KacMoody.extendedRel` to relations of `A`,
given this for the second duality, the two cyclicity relations and the two curl relations, and
given that the round trip fixes the generators of `A` up to relations. -/
theorem subst_imgUA_mem_rel_of_mem_extendedRel_of
    (hzig : ∀ (lam : X) (i : I), subst (imgUA k α h c)
      (gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∈
        A.rel α h k Q lam [(1, i)] [(1, i)])
    (hzig' : ∀ (lam : X) (i : I), subst (imgUA k α h c)
      (gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∈
        A.rel α h k Q lam [(-1, i)] [(-1, i)])
    (hdot : ∀ (lam : X) (i : I), subst (imgUA k α h c)
      (gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∈ A.rel α h k Q lam [(-1, i)] [(-1, i)])
    (hcross : ∀ (lam : X) (i j : I), subst (imgUA k α h c)
      (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [] -
        gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) ∈
        A.rel α h k Q lam [(-1, i), (-1, j)] [(-1, j), (-1, i)])
    (hcurl : ∀ (lam : X) (i : I), subst (imgUA k α h c)
      (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h c lam i f)) ∈ A.rel α h k Q lam [(1, i)] [(1, i)])
    (hcurl' : ∀ (lam : X) (i : I), subst (imgUA k α h c)
      (gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
            gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) ∈
        A.rel α h k Q lam [(1, i)] [(1, i)])
    (H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e))
    (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ extendedRel k α h c lam x y) :
    subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y := by
  rcases hρ with ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · exact hzig lam i
  · exact hzig' lam i
  · exact hdot lam i
  · exact hcross lam i j
  · exact subst_imgUA_bubbleCW_mem_rel_of_lt Q lam i hm
  · exact subst_imgUA_bubbleCW_sub_mem_rel Q lam i hm
  · exact subst_imgUA_bubbleCCW_mem_rel_of_lt Q lam i hm
  · exact subst_imgUA_bubbleCCW_sub_mem_rel Q lam i hm
  · exact subst_imgUA_sigma_mul_sigma'_sub_mem_rel H3 lam hij
  · exact subst_imgUA_sigma'_mul_sigma_sub_mem_rel H3 lam hij
  · exact hcurl lam i
  · exact hcurl' lam i
  · exact subst_imgUA_rel_EF_mem_rel H3 lam i
  · exact subst_imgUA_rel_FE_mem_rel H3 lam i

/-- The round trip fixes the generators `ψ`, `φ`, `χ` of `A` up to relations, given this for
each of the three kinds of generators. -/
theorem subst_imgUA_imgAU_extra_sub_mem_rel_of
    (hpsi : ∀ (i j : I) (lam : X),
      subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inl (i, j, lam)))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inl (i, j, lam)),
          ([] : List (Letter I))) ∈
        A.rel α h k Q lam [(-1, j), (1, i)] [(1, i), (-1, j)])
    (hphi : ∀ (i : I) (lam : X) (n : Fin (h i lam).toNat),
      subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)),
          ([] : List (Letter I))) ∈
        A.rel α h k Q lam [] [(1, i), (-1, i)])
    (hchi : ∀ (i : I) (lam : X) (n : Fin (-h i lam).toNat),
      subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)),
          ([] : List (Letter I))) ∈
        A.rel α h k Q lam [(-1, i), (1, i)] [])
    (e : InvGen h) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e) := by
  rcases e with ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ | ⟨⟨i, lam⟩, n⟩
  · exact hpsi i j lam
  · exact hphi i lam n
  · exact hchi i lam n

end KacMoody
