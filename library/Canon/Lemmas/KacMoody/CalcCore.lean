/-
The quiver Hecke and duality relations as equalities of operators.
-/
import Canon.Lemmas.KacMoody.Calc
import Canon.Lemmas.KLR.Basic

/-!
# The common relations of the Kac–Moody 2-categories as equalities of operators

In a 2-category presented with the generators `KacMoody.Gen` whose relations contain
`KacMoody.coreRel` (`KacMoody.HasCoreRel`), the quiver Hecke relations and the two relations
of the duality between `E_i` and `F_i` hold between the operators of `KacMoody.Zdot`,
`KacMoody.Zcross`, `KacMoody.Zunit`, `KacMoody.Zcounit` with arbitrary words on both sides:
`KacMoody.Zcross_Zcross` (the square of a crossing), `KacMoody.Zdot_Zcross_of_ne` and the
three lemmas after it (dots through crossings), `KacMoody.Zcross_braid` (the braid relation
with its correction), `KacMoody.Zunit_Zcounit`, `KacMoody.Zunit_Zcounit'` (the zigzags).
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The relations `R` contain the quiver Hecke relations for `Q` and the relations of the
duality between `E_i` and `F_i`. -/
class HasCoreRel (α : I → X) (Q : outParam (I → I → MvPolynomial (Fin 2) k))
    (R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))) :
    Prop where
  /-- Every common relation is a relation of `R`. -/
  sub : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y

/-- A common relation between the words `x` and `y` over the weight `v · a`, with the words
`ur.reverse` and `v` written around it, acts by zero on the entries at its first word. -/
theorem P_rep_whisk_coreRel [HasCoreRel α Q R] (a : X) (ur v x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X Ex)} (hρ : ρ ∈ coreRel k α Q (wordAct (act α) v a) x y)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur (x ++ v) (rep k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a
      (whisk k ur.reverse v ρ) f) = 0 := by
  have h := wordProj_rep_whisk_eq_zero ur.reverse v rfl
    (mem_ideal_of_mem (HasCoreRel.sub _ _ _ hρ) (coreRel_subset_cells Q _ _ _ hρ)) f
  rw [P]
  simpa only [List.append_assoc] using h

/-- The first zigzag relation: a unit on the right of a strand `E_i` followed by the counit on
the left is the identity of `E_i`. -/
theorem Zunit_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ((1, i) :: ur) i v (Zcounit a ur i ((1, i) :: v) f) = P a ur ((1, i) :: v) f := by
  have h := P_rep_whisk_coreRel a ur v [(1, i)] [(1, i)] (ρ := gen k α (wordAct (act α) v a)
    [(1, i)] (Gen.unit i) [] * gen k α (wordAct (act α) v a) [] (Gen.counit i) [(1, i)] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))) f
  simp only [map_sub, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
      Zgen_unit, Zgen_counit,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h
  rw [← h]
  exact (P_Zunit a _ _ _ _ _ (by simp) _).symm

/-- The second zigzag relation: a unit on the left of a strand `F_i` followed by the counit on
the right is the identity of `F_i`. -/
theorem Zunit_Zcounit' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i ((-1, i) :: v) (Zcounit a ((-1, i) :: ur) i v f) = P a ur ((-1, i) :: v) f := by
  have h := P_rep_whisk_coreRel a ur v [(-1, i)] [(-1, i)] (ρ := gen k α (wordAct (act α) v a)
    [] (Gen.unit i) [(-1, i)] * gen k α (wordAct (act α) v a) [(-1, i)] (Gen.counit i) [] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))) f
  simp only [map_sub, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
      Zgen_unit, Zgen_counit,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h
  rw [← h]
  exact (P_Zunit a _ _ _ _ _ (by simp) _).symm

/-- A dot on the first strand passes through a crossing of two strands of different
colours. -/
theorem Zdot_Zcross_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i ((1, j) :: v) (Zcross a ur i j v f) =
      Zcross a ur i j v (Zdot a ((1, j) :: ur) i v f) := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, j)] [(1, j), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.dot i) [(1, j)] *
        gen k α (wordAct (act α) v a) [] (Gen.cross i j) [] -
      gen k α (wordAct (act α) v a) [] (Gen.cross i j) [] *
        gen k α (wordAct (act α) v a) [(1, j)] (Gen.dot i) [])
    (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)) f
  simp only [map_sub, map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_cross,
      List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, sub_eq_zero] at h
  rw [P_Zdot a _ _ _ _ _ (by simp), P_Zcross a _ _ _ _ _ _ (by simp)]
    at h
  exact h

/-- A dot on the second strand passes through a crossing of two strands of different
colours. -/
theorem Zdot_Zcross_of_ne' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ((1, i) :: ur) j v (Zcross a ur i j v f) =
      Zcross a ur i j v (Zdot a ur j ((1, i) :: v) f) := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, j)] [(1, j), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [(1, i)] (Gen.dot j) [] *
        gen k α (wordAct (act α) v a) [] (Gen.cross i j) [] -
      gen k α (wordAct (act α) v a) [] (Gen.cross i j) [] *
        gen k α (wordAct (act α) v a) [] (Gen.dot j) [(1, i)])
    (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))) f
  simp only [map_sub, map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_cross,
      List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, sub_eq_zero] at h
  rw [P_Zdot a _ _ _ _ _ (by simp), P_Zcross a _ _ _ _ _ _ (by simp)]
    at h
  exact h

/-- A dot on the first strand passes through a crossing of two strands of the same colour up
to the identity. -/
theorem Zdot_Zcross [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ur i ((1, i) :: v) (Zcross a ur i i v f) =
      Zcross a ur i i v (Zdot a ((1, i) :: ur) i v f) + P a ur ((1, i) :: (1, i) :: v) f := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, i)] [(1, i), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.dot i) [(1, i)] *
        gen k α (wordAct (act α) v a) [] (Gen.cross i i) [] -
      gen k α (wordAct (act α) v a) [] (Gen.cross i i) [] *
        gen k α (wordAct (act α) v a) [(1, i)] (Gen.dot i) [] - 1)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))) f
  simp only [map_sub, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot,
      Zgen_cross,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at h
  rw [P_Zdot a _ _ _ _ _ (by simp), P_Zcross a _ _ _ _ _ _ (by simp)]
    at h
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h
  exact h.trans (add_comm _ _)

/-- A dot on the second strand passes through a crossing of two strands of the same colour up
to minus the identity. -/
theorem Zdot_Zcross' [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zdot a ((1, i) :: ur) i v (Zcross a ur i i v f) =
      Zcross a ur i i v (Zdot a ur i ((1, i) :: v) f) - P a ur ((1, i) :: (1, i) :: v) f := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, i)] [(1, i), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [(1, i)] (Gen.dot i) [] *
        gen k α (wordAct (act α) v a) [] (Gen.cross i i) [] -
      gen k α (wordAct (act α) v a) [] (Gen.cross i i) [] *
        gen k α (wordAct (act α) v a) [] (Gen.dot i) [(1, i)] + 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))) f
  simp only [map_sub, map_add, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
      Zgen_dot, Zgen_cross,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at h
  rw [P_Zdot a _ _ _ _ _ (by simp), P_Zcross a _ _ _ _ _ _ (by simp)]
    at h
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]
  abel

/-- The square of a crossing: `τ_ij ; τ_ji = Q_ji(x₂, x₁)`. -/
theorem Zcross_Zcross [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j v (Zcross a ur j i v f) =
      KLRAlgebra.evalTwo (Q j i) (P a ur ((1, i) :: (1, j) :: v)) (Zdot a ((1, i) :: ur) j v)
        (Zdot a ur i ((1, j) :: v)) f := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, j)] [(1, i), (1, j)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.cross i j) [] *
        gen k α (wordAct (act α) v a) [] (Gen.cross j i) [] -
      KLRAlgebra.evalTwo (Q j i) 1 (gen k α (wordAct (act α) v a) [(1, i)] (Gen.dot j) [])
        (gen k α (wordAct (act α) v a) [] (Gen.dot i) [(1, j)]))
    (Or.inl ⟨i, j, rfl, rfl, rfl⟩) f
  simp only [map_sub, map_mul, map_one, KLRAlgebra.map_evalTwo,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_cross,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, sub_eq_zero] at h
  rw [P_Zcross a _ _ _ _ _ _ (by simp)] at h
  rw [h, KLRAlgebra.evalTwo_eq_mul (Q j i) (P a ur ((1, i) :: (1, j) :: v))]
  rfl

/-- The braid relation for three strands of colours `i`, `j`, `i`: the two ways of crossing
all three strands differ by the divided difference of `Q_ij`. -/
theorem Zcross_braid [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((1, i) :: v) (Zcross a ((1, j) :: ur) i i v
        (Zcross a ur j i ((1, i) :: v) f)) =
      Zcross a ((1, i) :: ur) j i v (Zcross a ur i i ((1, j) :: v)
        (Zcross a ((1, i) :: ur) i j v f)) +
      KLRAlgebra.divDiff (Q i j) (P a ur ((1, i) :: (1, j) :: (1, i) :: v))
        (Zdot a ur i ((1, j) :: (1, i) :: v)) (Zdot a ((1, i) :: ur) j ((1, i) :: v))
        (Zdot a ((1, j) :: (1, i) :: ur) i v) f := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, j), (1, i)] [(1, i), (1, j), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.cross i j) [(1, i)] *
          gen k α (wordAct (act α) v a) [(1, j)] (Gen.cross i i) [] *
          gen k α (wordAct (act α) v a) [] (Gen.cross j i) [(1, i)] -
        gen k α (wordAct (act α) v a) [(1, i)] (Gen.cross j i) [] *
          gen k α (wordAct (act α) v a) [] (Gen.cross i i) [(1, j)] *
          gen k α (wordAct (act α) v a) [(1, i)] (Gen.cross i j) [] -
        KLRAlgebra.divDiff (Q i j) 1
          (gen k α (wordAct (act α) v a) [] (Gen.dot i) [(1, j), (1, i)])
          (gen k α (wordAct (act α) v a) [(1, i)] (Gen.dot j) [(1, i)])
          (gen k α (wordAct (act α) v a) [(1, i), (1, j)] (Gen.dot i) []))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))))) f
  simp only [map_sub, map_mul, map_one, KLRAlgebra.map_divDiff,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot, Zgen_cross,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [P_Zcross a _ _ _ _ _ _ (by simp),
    P_Zcross a _ _ _ _ _ _ (by simp)] at h
  rw [KLRAlgebra.divDiff_eq_mul (Q i j) (P a ur ((1, i) :: (1, j) :: (1, i) :: v)),
    ← sub_eq_zero, ← h]
  simp only [Module.End.mul_apply]
  abel

end KacMoody
