/-
The second duality of Khovanov and Lauda holds in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.CyclicDot
import Canon.Lemmas.KacMoody.Brundan.LeftZigzagF

/-!
# The second duality in Rouquier's 2-category, as relations

For a colour `i` with `Q_ii = 0`, `⟨h_i, α_i⟩ = 2` and bubble parameters that do not change
along `α_i`, the substitution along `KacMoody.imgUA` sends to relations of Rouquier's
2-category `A`

* the two zigzag relations of the duality in which `F_i` is left dual to `E_i`
  (`KacMoody.subst_imgUA_lunit_lcounit_sub_mem_rel`,
  `KacMoody.subst_imgUA_lunit_lcounit_sub_mem_rel'`), and
* the cyclicity of the dot (`KacMoody.subst_imgUA_cyclic_dot_mem_rel_of`).

These are the first three families of `KacMoody.extendedRel`. The operator identities behind them
are in `Canon.Lemmas.KacMoody.Brundan.LeftZigzag`, `Canon.Lemmas.KacMoody.Brundan.LeftZigzagF`
and `Canon.Lemmas.KacMoody.Brundan.CyclicDot`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {c : X → I → kˣ} (Q : I → I → MvPolynomial (Fin 2) k)

/-- The image of the zigzag relation on `E_i` of the second duality is a relation of `A`. -/
theorem subst_imgUA_lunit_lcounit_sub_mem_rel (hQ₀ : ∀ i, Q i i = 0) {i : I}
    (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (lam : X) :
    subst (imgUA k α h c)
        (gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∈
      A.rel α h k Q lam [(1, i)] [(1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep
    (sub_mem (mul_mem_cells (gen_lunit_mem_cells lam [] i [(1, i)])
      (gen_lcounit_mem_cells lam [(1, i)] i [])) (one_mem_cells _ _)) fun f => ?_
  simp only [map_sub, map_mul, map_one, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_lcounit,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, List.reverse_nil,
    List.reverse_cons, List.nil_append]
  rw [ZlunitA_ZlcounitA hQ₀ hα hc lam [] [] f, P_P, sub_self]

/-- The image of the zigzag relation on `F_i` of the second duality is a relation of `A`. -/
theorem subst_imgUA_lunit_lcounit_sub_mem_rel' (hQ₀ : ∀ i, Q i i = 0) {i : I}
    (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (lam : X) :
    subst (imgUA k α h c)
        (gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∈
      A.rel α h k Q lam [(-1, i)] [(-1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep
    (sub_mem (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i)] i [])
      (gen_lcounit_mem_cells lam [] i [(-1, i)])) (one_mem_cells _ _)) fun f => ?_
  simp only [map_sub, map_mul, map_one, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_lcounit,
    LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, List.reverse_nil,
    List.reverse_cons, List.nil_append]
  rw [ZlunitA_ZlcounitA' hQ₀ hα hc lam [] [] f, P_P, sub_self]

/-- The image of the cyclicity of the dot is a relation of `A`. -/
theorem subst_imgUA_cyclic_dot_mem_rel_of (hQ₀ : ∀ i, Q i i = 0) {i : I}
    (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (lam : X) :
    subst (imgUA k α h c)
      (gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∈
      A.rel α h k Q lam [(-1, i)] [(-1, i)] :=
  subst_imgUA_cyclic_dot_mem_rel Q lam i fun f => ZlunitA_ZlcounitA' hQ₀ hα hc lam [] [] f

end KacMoody
