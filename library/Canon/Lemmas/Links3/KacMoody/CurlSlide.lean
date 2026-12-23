/-
Dots slide around the loop of a curl in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Spanning.Base
import Canon.Lemmas.KacMoody.Spanning.Datum

/-!
# Dots on the loop of a curl

In the operator calculus of the 2-category `KacMoody.U` a dot slides around the cup `η'`
(`KacMoody.Zlunit_ZdotF`).  So a dot on the loop of a curl may stand before or after the crossing
(`KacMoody.Zlunit_dots_Zcross_dots_Zcounit`, `KacMoody.Zunit_dots_Zcross_dots_Zlcounit`), as
relations `KacMoody.U.lunit_dots_cross_dots_counit_sub_mem_rel` and
`KacMoody.U.unit_dots_cross_dots_lcounit_sub_mem_rel`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A dot slides around the cup `η'`: `η' ; (E_i x') = η' ; (x F_i)`. -/
theorem Zlunit_ZdotF [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i v (ZdotF a ((1, i) :: ur) i v f) =
      Zlunit a ur i v (Zdot a ur i ((-1, i) :: v) f) := by
  have hl := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hd := (Spanning.isCellOp_dotU (α := α) (R := R) a i).isSpanOp
  have e1 := fun g => hl.exch hl ur [] v g
  have e2 := fun g => hl.exch hd ur [] ((-1, i) :: v) g
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2
  rw [ZdotF_apply, Zunit_Zdot_Zcounit_eq_Zlunit_Zdot_Zlcounit, e1, e2, Zlunit_Zlcounit,
    Zdot_P a _ _ _ _ _ (by simp)]

/-- On the loop of a curl on the right of `E_i` a dot before the crossing may be moved behind it. -/
theorem Zlunit_dots_Zcross_dots_Zcounit [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X) (i : I)
    (m n : ℕ) (f : UFam k α R a) :
    Zlunit a [(1, i)] i [] ((Zdot a [(1, i)] i [(-1, i)] ^ (m + 1)) (Zcross a [] i i [(-1, i)]
        ((Zdot a [(1, i)] i [(-1, i)] ^ n) (Zcounit a [(1, i)] i [] f)))) =
      Zlunit a [(1, i)] i [] ((Zdot a [(1, i)] i [(-1, i)] ^ m) (Zcross a [] i i [(-1, i)]
        ((Zdot a [(1, i)] i [(-1, i)] ^ (n + 1)) (Zcounit a [(1, i)] i [] f)))) := by
  have hd := (Spanning.isCellOp_dotU (α := α) (R := R) a i).isSpanOp
  have hF := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  have hx := (Spanning.isCellOp_crossU (α := α) (R := R) a i i).isSpanOp
  have e1 := fun g => hd.exch hF [(1, i)] [] [] g
  have e2 := fun g => hx.exch hF [] [] [] g
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2
  rw [pow_succ', pow_succ _ n, Module.End.mul_apply, Module.End.mul_apply, ← Zlunit_ZdotF,
    ← pow_apply_comm_left e1, ← e2, ← pow_apply_comm_left e1, ZdotF_Zcounit]

/-- On the loop of a curl on the left of `E_i` a dot before the crossing may be moved behind it. -/
theorem Zunit_dots_Zcross_dots_Zlcounit [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X) (i : I)
    (m n : ℕ) (f : UFam k α R a) :
    Zunit a [] i [(1, i)] ((Zdot a [(-1, i)] i [(1, i)] ^ (m + 1)) (Zcross a [(-1, i)] i i []
        ((Zdot a [(-1, i)] i [(1, i)] ^ n) (Zlcounit a [] i [(1, i)] f)))) =
      Zunit a [] i [(1, i)] ((Zdot a [(-1, i)] i [(1, i)] ^ m) (Zcross a [(-1, i)] i i []
        ((Zdot a [(-1, i)] i [(1, i)] ^ (n + 1)) (Zlcounit a [] i [(1, i)] f)))) := by
  have hd := (Spanning.isCellOp_dotU (α := α) (R := R) a i).isSpanOp
  have hF := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  have hx := (Spanning.isCellOp_crossU (α := α) (R := R) a i i).isSpanOp
  have e1 := fun g => hF.exch hd [] [] [(1, i)] g
  have e2 := fun g => hF.exch hx [] [] [] g
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2
  rw [pow_succ', pow_succ _ n, Module.End.mul_apply, Module.End.mul_apply, ← Zunit_ZdotF,
    ← pow_apply_comm_left fun g => (e1 g).symm, e2, ← pow_apply_comm_left fun g => (e1 g).symm,
    ZdotF_Zlcounit]

variable (k α h c Q)

/-- A diagram with one layer, as an operator. -/
theorem U.rep_gen (lam : X) (u v : List (Letter I)) (g : X → Gen I X (LeftGen I X)) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R lam (gen k α lam u g v) =
      Zgen lam u.reverse (fun μ => some (g μ)) v := by
  simpa [whisk_nil] using rep_whisk_gen k α lam lam [] [] u v g rfl

/-- On the loop of a curl on the right of `E_i` a dot may be moved through the loop. -/
theorem U.lunit_dots_cross_dots_counit_sub_mem_rel (lam : X) (i : I) (m n : ℕ) :
    gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (m + 1) *
          gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ n * gen k α lam [(1, i)] (Gen.counit i) [] -
        gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m *
          gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ (n + 1) *
          gen k α lam [(1, i)] (Gen.counit i) [] ∈ U.rel α h k Q c lam [(1, i)] [(1, i)] := by
  have hc : ∀ m n : ℕ, gen k α lam [(1, i)] (Gen.lunit i) [] *
      gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m * gen k α lam [] (Gen.cross i i) [(-1, i)] *
      gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ n * gen k α lam [(1, i)] (Gen.counit i) [] ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)]
          [(1, i)] := fun m n =>
    mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_lunit_mem_cells lam [(1, i)] i [])
      (pow_mem_cells (gen_dot_mem_cells lam [(1, i)] i [(-1, i)]) m))
      (gen_cross_mem_cells lam [] i i [(-1, i)]))
      (pow_mem_cells (gen_dot_mem_cells lam [(1, i)] i [(-1, i)]) n))
      (gen_counit_mem_cells lam [(1, i)] i [])
  refine (mem_ideal_iff_wordProj_rep (sub_mem (hc (m + 1) n) (hc m (n + 1)))).2 fun f => ?_
  have h1 := Zlunit_dots_Zcross_dots_Zcounit (Q := Q) (c := c) (h := h) lam i m n f
  rw [map_sub, LinearMap.sub_apply]
  simp only [map_mul, map_pow, U.rep_gen, Module.End.mul_apply]
  refine (congrArg _ (sub_eq_zero.2 h1)).trans (map_zero _)

/-- On the loop of a curl on the left of `E_i` a dot may be moved through the loop. -/
theorem U.unit_dots_cross_dots_lcounit_sub_mem_rel (lam : X) (i : I) (m n : ℕ) :
    gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ (m + 1) *
          gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ n * gen k α lam [] (Gen.lcounit i) [(1, i)] -
        gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ m *
          gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ (n + 1) *
          gen k α lam [] (Gen.lcounit i) [(1, i)] ∈ U.rel α h k Q c lam [(1, i)] [(1, i)] := by
  have hc : ∀ m n : ℕ, gen k α lam [] (Gen.unit i) [(1, i)] *
      gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ m * gen k α lam [(-1, i)] (Gen.cross i i) [] *
      gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ n * gen k α lam [] (Gen.lcounit i) [(1, i)] ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam [(1, i)]
          [(1, i)] := fun m n =>
    mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_unit_mem_cells lam [] i [(1, i)])
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i [(1, i)]) m))
      (gen_cross_mem_cells lam [(-1, i)] i i []))
      (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i [(1, i)]) n))
      (gen_lcounit_mem_cells lam [] i [(1, i)])
  refine (mem_ideal_iff_wordProj_rep (sub_mem (hc (m + 1) n) (hc m (n + 1)))).2 fun f => ?_
  have h1 := Zunit_dots_Zcross_dots_Zlcounit (Q := Q) (c := c) (h := h) lam i m n f
  rw [map_sub, LinearMap.sub_apply]
  simp only [map_mul, map_pow, U.rep_gen, Module.End.mul_apply]
  refine (congrArg _ (sub_eq_zero.2 h1)).trans (map_zero _)

end KacMoody
