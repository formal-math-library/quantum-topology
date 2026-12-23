/-
The mirror image in a vertical axis maps the relations of the Kac–Moody 2-category to relations.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorGen

/-!
# The relations of `U` read from right to left

For a matrix with `Q t s (u, v) = Q s t (v, u)` the mirror image `FoamCat.mirrorU` maps the
relations with the parameters `c` to relations with the parameters `c'`, where
`c' μ i = (c (-μ) i)⁻¹` (`FoamCat.isMirror_gen`).  Most relations go to one of them up to a sign;
the values of `Q` and the bubble terms of the two curls need the interchange law as well.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

/-- The value of a polynomial at two commuting spans is that of the polynomial with the variables
exchanged at the spans exchanged. -/
theorem evalTwo_sub_evalTwo_rename_mem {lam : X} {x : List (Letter I)}
    (p : MvPolynomial (Fin 2) k) {m n : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hmn : CommutesU α h Q c lam x m n) :
    evalTwo p 1 n m - evalTwo (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) 1 m n ∈
      idealU α h Q c lam x x := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) d 0 = d 1 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) d 1
      rwa [Equiv.swap_apply_right] at this
    have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) d 1 = d 0 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) d 0
      rwa [Equiv.swap_apply_left] at this
    rw [MvPolynomial.rename_monomial, evalTwo_monomial, evalTwo_monomial, h0, h1, one_mul,
      one_mul, ← smul_sub]
    exact Submodule.smul_mem _ _ (hmn.pow_pow hm hn _ _).symm
  | add p q hp hq =>
    rw [map_add, evalTwo_add, evalTwo_add, add_sub_add_comm]
    exact add_mem hp hq

/-- A divided difference at three commuting spans is symmetric in the outer two. -/
theorem divDiff_sub_mem {lam : X} {x : List (Letter I)} (p : MvPolynomial (Fin 2) k)
    {m n o : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hn : n ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (ho : o ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x x)
    (hmo : CommutesU α h Q c lam x m o) :
    divDiff p 1 o n m - divDiff p 1 m n o ∈ idealU α h Q c lam x x := by
  rw [divDiff, divDiff, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [← smul_sub, ← Finset.sum_range_reflect
    (fun j => (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) * o ^ j * m ^ (d 0 - 1 - j) *
      n ^ d 1), ← Finset.sum_sub_distrib]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  rw [show d 0 - 1 - (d 0 - 1 - j) = j by omega, one_mul, one_mul, ← sub_mul]
  exact mul_mem_ideal_of_mem_cells (hmo.pow_pow hm ho _ _).symm (pow_mem_cells hn _)

/-- The mirror image of a quiver Hecke relation or of the first duality is a relation. -/
theorem mirrorU_mem_idealU_of_core
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    (lam : X) (x y : List (Letter I)) {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    mirrorU α ρ ∈ idealU α h Q c (-wordAct (act α) x lam) x.reverse y.reverse := by
  obtain ⟨M, hM⟩ : ∃ M, M = -wordAct (act α) x lam := ⟨_, rfl⟩
  rw [← hM]
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  all_goals simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  · simp (disch := (rw [hM]; simp <;> abel)) only [map_sub, map_mul, map_evalTwo, map_one,
      mirrorU_gen_cross M, mirrorU_gen_dot M]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, neg_mul_neg]
    have h1 := mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inl ⟨j, i, rfl, rfl, rfl⟩)
    have hc := commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) M [] [] [] [] j i
    have h2 := evalTwo_sub_evalTwo_rename_mem (h := h) (c := c) (Q := Q) (Q i j)
      (gen_dot_mem_cells M [] j [(1, i)]) (gen_dot_mem_cells M [(1, j)] i [])
      (by simpa using hc)
    rw [← hQs] at h2
    convert add_mem h1 h2 using 1
    abel
  · convert neg_mem (mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inl ⟨j, i, Ne.symm hij, rfl, rfl, rfl⟩)))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_cross M, mirrorU_gen_dot M]
    abel
  · convert neg_mem (mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inl ⟨j, i, Ne.symm hij, rfl, rfl, rfl⟩))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_cross M, mirrorU_gen_dot M]
    abel
  · convert neg_mem (mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_cross M, mirrorU_gen_dot M]
    abel
  · convert neg_mem (mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_cross M, mirrorU_gen_dot M]
    abel
  · convert mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨l, j, i, Ne.symm hil, rfl, rfl, rfl⟩)))))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_cross M]
    abel
  · have h1 := mem_idealU_of_core (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))))
    have h2 := divDiff_sub_mem (h := h) (c := c) (Q := Q) (Q i j)
      (gen_dot_mem_cells M [] i [(1, j), (1, i)]) (gen_dot_mem_cells M [(1, i)] j [(1, i)])
      (gen_dot_mem_cells M [(1, i), (1, j)] i [])
      (by simpa using commutesU_dot_dot (h := h) (Q := Q) (c := c) (α := α) M
            [] [] [(1, j)] [] i i)
    convert sub_mem h1 h2 using 1
    simp (disch := (rw [hM]; simp <;> abel)) [map_divDiff, mirrorU_gen_cross M, mirrorU_gen_dot M]
    abel
  · convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inl ⟨i, rfl, rfl, rfl⟩) using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_unit M, mirrorU_gen_counit M]
  · convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)) using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_unit M, mirrorU_gen_counit M]

variable (hc : ∀ mu i, c' mu i = (c (-mu) i)⁻¹)

include hc in
/-- The mirror image of a further relation of `U` is a relation. -/
theorem mirrorU_mem_idealU_of_ext (lam : X) (x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ extendedRel k α h c lam x y) :
    mirrorU α ρ ∈ idealU α h Q c' (-wordAct (act α) x lam) x.reverse y.reverse := by
  obtain ⟨M, hM⟩ : ∃ M, M = -wordAct (act α) x lam := ⟨_, rfl⟩
  rw [← hM]
  rcases hρ with ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, hy, rfl⟩ |
    ⟨i, j, hij, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ | ⟨i, rfl, hy, rfl⟩ |
    ⟨i, rfl, hy, rfl⟩
  all_goals try subst hy
  all_goals simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  · convert mem_idealU_of_core (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, rfl, rfl, rfl⟩)))))))) using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_lunit M, mirrorU_gen_lcounit M]
  · convert mem_idealU_of_core (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨i, rfl, rfl, rfl⟩)))))))) using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_lunit M, mirrorU_gen_lcounit M]
  · convert neg_mem (mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))) using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_unit M, mirrorU_gen_counit M, mirrorU_gen_lunit M,
      mirrorU_gen_lcounit M, mirrorU_gen_dot M]
  · convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl, rfl⟩)))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_gen_unit M, mirrorU_gen_counit M,
      mirrorU_gen_lunit M, mirrorU_gen_lcounit M, mirrorU_gen_cross M]
    abel
  · simp only [wordAct_nil] at hM
    subst hM
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, by simpa using hm, rfl, rfl, rfl⟩))))))) using 1
    exact mirrorU_bubbleCW lam i m
  · simp only [wordAct_nil] at hM
    subst hM
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, m, by simpa using hm, rfl, rfl, rfl⟩)))))))) using 1
    simp [mirrorU_bubbleCW, hc]
  · simp only [wordAct_nil] at hM
    subst hM
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by simpa using hm, rfl, rfl, rfl⟩)))))
      using 1
    exact mirrorU_bubbleCCW lam i m
  · simp only [wordAct_nil] at hM
    subst hM
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by simpa using hm, rfl, rfl,
        rfl⟩)))))) using 1
    simp [mirrorU_bubbleCCW, hc]
  · convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_sigma M, mirrorU_sigma' M]
  · convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, j, hij, rfl, rfl, rfl⟩))))))))) using 1
    simp (disch := (rw [hM]; simp <;> abel)) [mirrorU_sigma M, mirrorU_sigma' M]
  · have hM' : act α (1, i) M = -lam := by rw [hM]; simp
    have hN : (h i (-lam) + 1).toNat = (1 - h i lam).toNat := by
      rw [map_neg]
      congr 1
      ring
    have h1 := neg_mem (mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))))
    rw [hM', hN, neg_sub] at h1
    have h2 : ∀ g e, gen k α M [] (Gen.dot i) [] ^ e *
          whisk k [] [(1, i)] (ccwBubble k α h c' (-lam) i g) -
        whisk k [] [(1, i)] (ccwBubble k α h c' (-lam) i g) *
          gen k α M [] (Gen.dot i) [] ^ e ∈ idealU α h Q c' M [(1, i)] [(1, i)] := fun g e => by
      have hd : gen k α M [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) M [(1, i)] [(1, i)] := gen_dot_mem_cells M [] i []
      have hb : CommutesU α h Q c' M [(1, i)]
          (whisk k [] [(1, i)] (ccwBubble k α h c' (act α (1, i) M) i g))
          (gen k α M [] (Gen.dot i) []) := by
        simpa using commutesMod_append (R := relU α h Q c') (a := M) (p := []) (q := [(1, i)])
          (ccwBubble_mem_cells h c' (act α (1, i) M) i g) hd
      rw [hM'] at hb
      exact hb.symm.pow_left hd e
    have h3 := add_mem h1 (Submodule.sum_mem _ fun g (_ : g ∈ Finset.range (1 - h i lam).toNat) =>
      h2 g ((1 - h i lam).toNat - 1 - g))
    rw [Finset.sum_sub_distrib] at h3
    convert h3 using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_lunit M, mirrorU_gen_counit M, mirrorU_gen_cross M,
      mirrorU_gen_dot M, mirrorCell_whisk, mirrorU_cwBubble hc]
    abel
  · have hM' : act α (1, i) lam = -M := by rw [hM]; simp
    have hN : (1 - h i M).toNat = (h i (act α (1, i) lam) + 1).toNat := by
      rw [hM', map_neg]
      congr 1
      ring
    have h1 := neg_mem (mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := M)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
    rw [hN, neg_add] at h1
    have h2 : ∀ g e, gen k α M [] (Gen.dot i) [] ^ e *
          whisk k [(1, i)] [] (cwBubble k α h c' M i g) -
        whisk k [(1, i)] [] (cwBubble k α h c' M i g) *
          gen k α M [] (Gen.dot i) [] ^ e ∈ idealU α h Q c' M [(1, i)] [(1, i)] := fun g e => by
      have hd : gen k α M [] (Gen.dot i) [] ∈ cells k (act α) (Gen.reg leftReg)
          (Gen.dom leftDom) (Gen.cod leftCod) M [(1, i)] [(1, i)] := gen_dot_mem_cells M [] i []
      have hb : CommutesU α h Q c' M [(1, i)] (gen k α M [] (Gen.dot i) [])
          (whisk k [(1, i)] [] (cwBubble k α h c' M i g)) := by
        simpa using commutesMod_append (R := relU α h Q c') (a := M) (p := [(1, i)]) (q := [])
          hd (cwBubble_mem_cells h c' M i g)
      exact hb.pow_left hd e
    have h3 := add_mem h1 (Submodule.sum_mem _ fun g
      (_ : g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat) =>
      h2 g ((h i (act α (1, i) lam) + 1).toNat - 1 - g))
    rw [Finset.sum_sub_distrib] at h3
    convert h3 using 1
    simp (disch := (rw [hM]; simp)) [mirrorU_gen_unit M, mirrorU_gen_lcounit M, mirrorU_gen_cross M,
      mirrorU_gen_dot M, mirrorCell_whisk, mirrorU_ccwBubble hc, hM', -act_one]
    abel
  · have e : M = -lam := by rw [hM]; simp
    subst e
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨i, rfl, rfl, rfl⟩))))))))))))) using 1
    simp (disch := (simp)) [mirrorU_sigma (-lam), mirrorU_sigma' (-lam), mirrorU_gen_dot (-lam),
      mirrorU_gen_counit (-lam), mirrorU_gen_lunit (-lam), mirrorU_ccwBubble hc]
  · have e : M = -lam := by rw [hM]; simp
    subst e
    convert mem_idealU_of_ext (h := h) (c := c') (Q := Q) (α := α) (lam := -lam)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))) using 1
    simp (disch := (simp)) [mirrorU_sigma (-lam), mirrorU_sigma' (-lam), mirrorU_gen_dot (-lam),
      mirrorU_gen_lcounit (-lam), mirrorU_gen_unit (-lam), mirrorU_cwBubble hc]

variable (α h Q c c') in
include hc in
/-- The generators and relations of `U` have the symmetry that reverses the words. -/
theorem isMirror_gen
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)) :
    IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)
      (relU α h Q c') Neg.neg (mirrorGen α) (mirrorSign k) where
  act_neg := act_mirror
  reg_eq := by
    rintro (_ | _ | _ | _ | _ | _) <;>
      simp [mirrorGen, Gen.reg, Gen.dom, leftReg, leftDom, Gen.dot, Gen.cross, Gen.unit,
        Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra]
  dom_eq := by
    rintro (_ | _ | _ | _ | _ | _) <;>
      simp [mirrorGen, Gen.dom, leftDom, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.lunit,
        Gen.lcounit, Gen.extra]
  cod_eq := by
    rintro (_ | _ | _ | _ | _ | _) <;>
      simp [mirrorGen, Gen.cod, leftCod, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.lunit,
        Gen.lcounit, Gen.extra]
  rel lam x y _ hρ _ :=
    hρ.elim (mirrorU_mem_idealU_of_core hQs lam x y) (mirrorU_mem_idealU_of_ext hc lam x y)

end FoamCat
