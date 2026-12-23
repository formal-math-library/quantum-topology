/-
The dot on a strand `F_i` and the cyclicity of the dot in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.Bubbles
import Canon.Lemmas.KacMoody.Brundan.CalcLeftSwap
import Canon.Lemmas.KacMoody.Brundan.Pitchfork
import Canon.Lemmas.KacMoody.Brundan.RhoTest

/-!
# Cyclicity of the dot in Rouquier's 2-category

The dot `x' = (η F_i) ; (F_i x F_i) ; (F_i ε)` on a strand `F_i` is the mate of the dot `x` on
`E_i` under the duality in which `F_i` is right dual to `E_i`. Its operator between two words is
`KacMoody.ZdotF`. This file shows

* the interchange of `x'` with generators on either side (`KacMoody.Zgen_ZdotF_exch`,
  `KacMoody.ZdotF_Zgen_exch`), and that it slides around the unit and the counit
  (`KacMoody.Zunit_ZdotF`, `KacMoody.ZdotF_Zcounit`) and through the sideways crossing
  (`KacMoody.ZdotF_Zsigma`);
* that a dot slides around the image `η'` of the cup of the second duality:
  `η' ; (E_i x') = η' ; (x F_i)` (`KacMoody.ZlunitA_ZdotF`);
* that the mates of the dot under the two dualities agree, given the zigzag relation of the
  second duality on `F_i` (`KacMoody.ZlunitA_Zdot_ZlcounitA`), which is the cyclicity of the dot
  among the relations `KacMoody.extendedRel` (`KacMoody.subst_imgUA_cyclic_dot_mem_rel`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Core

variable {Ex : Type*} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The operator of the dot `x' = (η F_i) ; (F_i x F_i) ; (F_i ε)` on a strand `F_i` between
the words `ur.reverse` and `v`. -/
noncomputable def ZdotF (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :=
  Zunit a ur i ((-1, i) :: v) * Zdot a ((-1, i) :: ur) i ((-1, i) :: v) *
    Zcounit a ((-1, i) :: ur) i v

/-- The operator of the dot on a strand `F_i`, applied to a family. -/
theorem ZdotF_apply (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZdotF a ur i v f = Zunit a ur i ((-1, i) :: v) (Zdot a ((-1, i) :: ur) i ((-1, i) :: v)
      (Zcounit a ((-1, i) :: ur) i v f)) :=
  rfl

/-- The operator of the dot on `F_i` is concentrated in the entries at the word where it
starts. -/
theorem P_ZdotF (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    P a ur' w' (ZdotF a ur i v f) = ZdotF a ur i v f := by
  rw [ZdotF_apply, P_Zunit a _ _ _ _ _ hw]

/-- The operator of the dot on `F_i` only sees the entries at the word where it ends. -/
theorem ZdotF_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZdotF a ur i v (P a ur' w' f) = ZdotF a ur i v f := by
  rw [ZdotF_apply, ZdotF_apply, Zcounit_P a _ _ _ _ _ (by simpa using hw)]

/-- Interchange: a generator and, on its right behind the word `q`, a dot on a strand `F_i` can
be applied in either order. -/
theorem Zgen_ZdotF_exch {γ : X → Option (Gen I X Ex)} {d₀ c₀ : List (Letter I)}
    (hγ : IsGenFam α regEx domEx codEx γ d₀ c₀) (a : X) (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zgen a ur γ (q ++ (-1, i) :: r) (ZdotF a (q.reverse ++ c₀.reverse ++ ur) i r f) =
      ZdotF a (q.reverse ++ d₀.reverse ++ ur) i r (Zgen a ur γ (q ++ (-1, i) :: r) f) := by
  have e1 := fun g => Zgen_exch (k := k) (R := R) hγ (isGenFam_unit i) a ur q ((-1, i) :: r) g
  have e2 := fun g =>
    Zgen_exch (k := k) (R := R) hγ (isGenFam_dot i) a ur (q ++ [(-1, i)]) ((-1, i) :: r) g
  have e3 := fun g =>
    Zgen_exch (k := k) (R := R) hγ (isGenFam_counit i) a ur (q ++ [(-1, i)]) r g
  simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.reverse_append, List.reverse_cons, List.reverse_nil] at e1 e2 e3 ⊢
  rw [ZdotF_apply, ZdotF_apply, Zunit, Zdot, Zcounit, e1, e2, e3]
  rfl

/-- Interchange: a dot on a strand `F_i` and, on its right behind the word `q`, a generator can
be applied in either order. -/
theorem ZdotF_Zgen_exch {γ' : X → Option (Gen I X Ex)} {d' c' : List (Letter I)}
    (hγ' : IsGenFam α regEx domEx codEx γ' d' c') (a : X) (ur q r : List (Letter I)) (i : I)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZdotF a ur i (q ++ d' ++ r) (Zgen a (q.reverse ++ (-1, i) :: ur) γ' r f) =
      Zgen a (q.reverse ++ (-1, i) :: ur) γ' r (ZdotF a ur i (q ++ c' ++ r) f) := by
  have e1 := fun g =>
    Zgen_exch (k := k) (R := R) (isGenFam_unit i) hγ' a ur ((-1, i) :: q) r g
  have e2 := fun g =>
    Zgen_exch (k := k) (R := R) (isGenFam_dot i) hγ' a ((-1, i) :: ur) ((-1, i) :: q) r g
  have e3 := fun g =>
    Zgen_exch (k := k) (R := R) (isGenFam_counit i) hγ' a ((-1, i) :: ur) q r g
  simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    List.reverse_cons, List.reverse_nil] at e1 e2 e3 ⊢
  rw [ZdotF_apply, ZdotF_apply, Zunit, Zdot, Zcounit, e3, e2, e1]
  rfl

/-- A dot slides around the unit: `η ; (x' E_i) = η ; (F_i x)`. -/
theorem Zunit_ZdotF [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zunit a ur i v (ZdotF a ur i ((1, i) :: v) f) =
      Zunit a ur i v (Zdot a ((-1, i) :: ur) i v f) := by
  rw [ZdotF_apply, ← sw_unit_unit_0, ← sw_dot_unit_0, Zunit_Zcounit,
    Zdot_P a _ _ _ _ _ (by simp)]

/-- A dot slides around the counit: `(E_i x') ; ε = (x F_i) ; ε`. -/
theorem ZdotF_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZdotF a ((1, i) :: ur) i v (Zcounit a ur i v f) =
      Zdot a ur i ((-1, i) :: v) (Zcounit a ur i v f) := by
  rw [ZdotF_apply, ← sw_counit_counit_0, ← sw_counit_dot_0, Zunit_Zcounit,
    P_Zdot a _ _ _ _ _ (by simp)]

/-- A dot on the strand `F_i` passes through the sideways crossing `σ_ii` up to the composite
of the counit and the unit: `(E_i x') ; σ = σ ; (x' E_i) - ε ; η`. -/
theorem ZdotF_Zsigma [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    ZdotF a ((1, i) :: ur) i v (Zsigma a ur i i v f) =
      Zsigma a ur i i v (ZdotF a ur i ((1, i) :: v) f) -
        Zcounit a ur i v (Zunit a ur i v f) := by
  have e1 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
    Zgen_ZdotF_exch (isGenFam_unit i) a ur [(1, i)] v i g
  have e2 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
    Zgen_ZdotF_exch (isGenFam_cross i i) a ((-1, i) :: ur) [] v i g
  have e3 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
    ZdotF_Zgen_exch (isGenFam_cross i i) a ur [] ((-1, i) :: v) i g
  have e4 := fun g : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a =>
    ZdotF_Zgen_exch (isGenFam_counit i) a ur [(1, i)] v i g
  simp only [List.append_nil, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil, Zgen_unit, Zgen_cross, Zgen_counit] at e1 e2 e3 e4
  rw [Zsigma_apply, Zsigma_apply, ← e1, ← e2, ZdotF_Zcounit,
    eq_sub_of_add_eq (Zdot_Zcross a ((-1, i) :: ur) i ((-1, i) :: v) _).symm, map_sub,
    ← Zunit_ZdotF, e3, e4, P_Zcounit a _ _ _ _ _ (by simp), sw_unit_counit_0]

end Core

section Left

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- After the unit and any number of dots on `E_i`, a dot on `F_i` can be replaced by a dot on
`E_i`: `η ; (F_i x)^m ; (x' E_i) = η ; (F_i x)^m ; (F_i x)`. -/
theorem Zunit_Zdots_ZdotF [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (m : ℕ)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZdotF a ur i ((1, i) :: v) f)) =
      Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (Zdot a ((-1, i) :: ur) i v f)) := by
  have e := fun g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a => ZdotF_Zgen_exch (isGenFam_dot i) a ur [] v i g
  simp only [List.nil_append, List.reverse_nil, List.cons_append, Zgen_dot] at e
  rw [← pow_apply_comm_right e, Zunit_ZdotF]
  exact congrArg _ (pow_apply_comm_left (A := Zdot a ((-1, i) :: ur) i v) (fun _ => rfl) m f).symm

/-- A dot slides around the image of the cup of the second duality:
`η' ; (E_i x') = η' ; (x F_i)`. -/
theorem ZlunitA_ZdotF [HasCoreRel α Q R] [HasInvRel α h R] (a : X) (ur : List (Letter I))
    (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v (ZdotF a ((1, i) :: ur) i v f) =
      ZlunitA c a ur i v (Zdot a ur i ((-1, i) :: v) f) := by
  by_cases hd : 0 < h i (wordAct (act α) v a)
  · rw [ZlunitA_of_pos a ur i v hd, ZlunitA_of_pos a ur i v hd]
    congr 1
    have e := fun g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a => Zgen_ZdotF_exch (isGenFam_dot i) a ur [] v i g
    simp only [List.nil_append, List.reverse_nil, List.reverse_cons, List.cons_append,
      Zgen_dot] at e
    refine eq_of_Zsigma_of_Zcounit a ur i v
      (Zphi a ur i ((h i (wordAct (act α) v a)).toNat - 1) v * ZdotF a ((1, i) :: ur) i v)
      (Zphi a ur i ((h i (wordAct (act α) v a)).toNat - 1) v * Zdot a ur i ((-1, i) :: v))
      (fun g => ?_) (fun g => ?_) (fun g => ?_) (fun n _ g => ?_) f
    · rw [Module.End.mul_apply, Module.End.mul_apply, ZdotF_P a _ _ _ _ _ (by simp)]
    · rw [Module.End.mul_apply, Module.End.mul_apply, Zdot_P a _ _ _ _ _ (by simp)]
    · rw [Module.End.mul_apply, Module.End.mul_apply, ZdotF_Zsigma, Zdot_Zsigma, map_sub,
        map_sub, Zphi_Zsigma, Zphi_Zsigma]
    · rw [Module.End.mul_apply, Module.End.mul_apply, ← pow_apply_comm_left e, ZdotF_Zcounit]
      exact congrArg _ (pow_apply_comm_left (A := Zdot a ur i ((-1, i) :: v)) (fun _ => rfl) n
        (Zcounit a ur i v g))
  · have hd' : h i (wordAct (act α) v a) ≤ 0 := not_lt.1 hd
    have h0 : (h i (wordAct (act α) v a)).toNat = 0 := by omega
    have hP : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        R a, Zsigma a ur i i v (Zpsi a ur i i v g) = P a ur ((1, i) :: (-1, i) :: v) g := by
      intro g
      have e := Zsigma_Zpsi a ur i v g
      rwa [h0, Finset.range_zero, Finset.sum_empty, add_zero] at e
    have key : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a,
        Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat)
          (Zpsi a ur i i v (Zsigma a ur i i v (ZdotF a ur i ((1, i) :: v) g)))) =
        Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat)
          (Zpsi a ur i i v (Zsigma a ur i i v (Zdot a ((-1, i) :: ur) i v g)))) := by
      intro g
      rw [eq_sub_of_add_eq (Zpsi_Zsigma a ur i v _), eq_sub_of_add_eq (Zpsi_Zsigma a ur i v _),
        map_sub, map_sub, map_sub, map_sub, map_sum, map_sum, map_sum, map_sum,
        P_ZdotF a _ _ _ _ _ (by simp), P_Zdot a _ _ _ _ _ (by simp), Zunit_Zdots_ZdotF]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      rw [Zunit_Zdots_ZdotF]
    have e1 : ZdotF a ((1, i) :: ur) i v f = Zsigma a ur i i v (ZdotF a ur i ((1, i) :: v)
        (Zpsi a ur i i v f)) - Zcounit a ur i v (Zunit a ur i v (Zpsi a ur i i v f)) := by
      rw [← ZdotF_Zsigma, hP, ZdotF_P a _ _ _ _ _ (by simp)]
    have e2 : Zdot a ur i ((-1, i) :: v) f = Zsigma a ur i i v (Zdot a ((-1, i) :: ur) i v
        (Zpsi a ur i i v f)) - Zcounit a ur i v (Zunit a ur i v (Zpsi a ur i i v f)) := by
      rw [← Zdot_Zsigma, hP, Zdot_P a _ _ _ _ _ (by simp)]
    rw [ZlunitA_of_nonpos a ur i v hd', ZlunitA_of_nonpos a ur i v hd', e1, e2]
    simp only [map_sub, key]

/-- The interchange of a cap of the second duality with a dot on a strand `F_i` on its
right. -/
theorem ZdotF_ZlcounitA (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZdotF a ((1, j) :: (-1, j) :: ur) i v (ZlcounitA c a ur j ((-1, i) :: v) f) =
      ZlcounitA c a ur j ((-1, i) :: v) (ZdotF a ur i v f) := by
  have e1 := fun g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a =>
    ZlcounitA_Zgen_exch (c := c) (isGenFam_unit i) a ur [] ((-1, i) :: v) j g
  have e2 := fun g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a =>
    ZlcounitA_Zgen_exch (c := c) (isGenFam_dot i) a ur [(-1, i)] ((-1, i) :: v) j g
  have e3 := fun g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a =>
    ZlcounitA_Zgen_exch (c := c) (isGenFam_counit i) a ur [(-1, i)] v j g
  simp only [List.append_nil, List.cons_append, List.nil_append, List.reverse_cons,
    List.reverse_nil, Zgen_unit, Zgen_dot, Zgen_counit] at e1 e2 e3
  rw [ZdotF_apply, ZdotF_apply, ← e3, ← e2, ← e1]

/-- The mates of the dot under the two dualities agree, given the zigzag relation of the second
duality on `F_i`: `(F_i η') ; (F_i x F_i) ; (ε' F_i) = x'`. -/
theorem ZlunitA_Zdot_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hzig : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        R a, ZlunitA c a ((-1, i) :: ur) i v (ZlcounitA c a ur i ((-1, i) :: v) f) =
      P a ur ((-1, i) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((-1, i) :: ur) i v (Zdot a ((-1, i) :: ur) i ((-1, i) :: v)
      (ZlcounitA c a ur i ((-1, i) :: v) f)) = ZdotF a ur i v f := by
  rw [← ZlunitA_ZdotF, ZdotF_ZlcounitA, hzig, P_ZdotF a _ _ _ _ _ (by simp)]

end Left

variable {h : I → X →+ ℤ} {c : X → I → kˣ} (Q : I → I → MvPolynomial (Fin 2) k)

/-- The image of the cyclicity of the dot is a relation of `A`, given the zigzag relation of the
second duality on `F_i` as an identity of operators. -/
theorem subst_imgUA_cyclic_dot_mem_rel (lam : X) (i : I)
    (hzig : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam,
      ZlunitA c lam [(-1, i)] i [] (ZlcounitA c lam [] i [(-1, i)] f) =
        P lam [] [(-1, i)] f) :
    subst (imgUA k α h c)
      (gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∈
      A.rel α h k Q lam [(-1, i)] [(-1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep
    (sub_mem (mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(-1, i)])
        (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_counit_mem_cells lam [(-1, i)] i []))
      (mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i)] i [])
        (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_lcounit_mem_cells lam [] i [(-1, i)])))
    fun f => ?_
  simp only [map_sub, map_mul, rep_subst_imgUA_gen_unit, rep_subst_imgUA_gen_dot,
    rep_subst_imgUA_gen_counit, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_lcounit,
    LinearMap.sub_apply, Module.End.mul_apply, List.reverse_nil, List.reverse_cons,
    List.nil_append]
  rw [ZlunitA_Zdot_ZlcounitA lam [] i [] hzig, ← ZdotF_apply, sub_self]

end KacMoody
