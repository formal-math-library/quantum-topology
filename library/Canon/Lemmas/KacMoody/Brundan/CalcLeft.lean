/-
Operators of the cups and caps of the second duality in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.CalcInv
import Canon.Lemmas.KacMoody.Brundan.Assembly

/-!
# The second duality in Rouquier's 2-category, as operators

The assignment `KacMoody.imgUA` sends the cup `η'_{i,μ}` and the cap `ε'_{i,μ}` of the second
duality of the 2-category of Khovanov and Lauda to spans of diagrams of Rouquier's 2-category.
This file names their operators between two words (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`),
in the calculus of `Canon.Lemmas.KacMoody.Calc`, and gives the bridge between the two
languages:

* `KacMoody.rep_subst_imgUA_gen_dot` and the lemmas after it compute the operator of the
  substitution of a one-layer diagram;
* `KacMoody.A.mem_rel_of_P_rep` turns an equality of operators into a relation of `A`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The relations of `A` contain the common relations. -/
instance A.hasCoreRel :
    HasCoreRel α Q (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_left⟩

/-- The relations of `A` contain the inversion relations. -/
instance A.hasInvRel :
    HasInvRel α h (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) :=
  ⟨fun _ _ _ => Set.subset_union_right⟩

/-- A span of diagrams of `A` from `x` to `y` whose operator vanishes on the entries at `x` is
a relation of `A`. -/
theorem A.mem_rel_of_P_rep {lam : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y)
    (hf : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam,
      P lam [] x (rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam m f) = 0) :
    m ∈ A.rel α h k Q lam x y :=
  (mem_ideal_iff_wordProj_rep hm).2 hf

variable {R : X → List (Letter I) → List (Letter I) → Set
    (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- The operator, between the words `ur.reverse` and `v`, of the image in Rouquier's
2-category of the cup `η'_{i,μ}` of the second duality, where `μ = v · a` and `d = ⟨h_i, μ⟩`:
`c • φ_{d-1}` if `d > 0`, and `-c • (η ; x^(-d) ; ψ)` if `d ≤ 0`. -/
noncomputable def ZlunitA (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  if 0 < h i (wordAct (act α) v a) then
    (c (wordAct (act α) v a) i : k) • Zphi a ur i ((h i (wordAct (act α) v a)).toNat - 1) v
  else
    -((c (wordAct (act α) v a) i : k) • (Zunit a ur i v *
      Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat * Zpsi a ur i i v))

/-- The operator, between the words `ur.reverse` and `v`, of the image in Rouquier's
2-category of the cap `ε'_{i,μ}` of the second duality, where `μ = v · a` and `d = ⟨h_i, μ⟩`:
`c⁻¹ • χ_{-d-1}` if `d < 0`, and `c⁻¹ • (ψ ; x^d ; ε)` if `d ≥ 0`. -/
noncomputable def ZlcounitA (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  if h i (wordAct (act α) v a) < 0 then
    (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
      Zchi a ur i ((-h i (wordAct (act α) v a)).toNat - 1) v
  else
    (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • (Zpsi a ur i i v *
      Zdot a ur i ((-1, i) :: v) ^ (h i (wordAct (act α) v a)).toNat * Zcounit a ur i v)

variable {c : X → I → kˣ}

/-- The cup of the second duality over a weight with `⟨h_i, μ⟩ > 0`. -/
theorem ZlunitA_of_pos (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : 0 < h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v f = (c (wordAct (act α) v a) i : k) •
      Zphi a ur i ((h i (wordAct (act α) v a)).toNat - 1) v f := by
  rw [ZlunitA, if_pos hd]
  rfl

/-- The cup of the second duality over a weight with `⟨h_i, μ⟩ ≤ 0`. -/
theorem ZlunitA_of_nonpos (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) v a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v f = -((c (wordAct (act α) v a) i : k) • Zunit a ur i v
      ((Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat) (Zpsi a ur i i v f))) := by
  rw [ZlunitA, if_neg (not_lt.2 hd)]
  rfl

/-- The cap of the second duality over a weight with `⟨h_i, μ⟩ < 0`. -/
theorem ZlcounitA_of_neg (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) v a) < 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i v f = (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
      Zchi a ur i ((-h i (wordAct (act α) v a)).toNat - 1) v f := by
  rw [ZlcounitA, if_pos hd]
  rfl

/-- The cap of the second duality over a weight with `⟨h_i, μ⟩ ≥ 0`. -/
theorem ZlcounitA_of_nonneg (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : 0 ≤ h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlcounitA c a ur i v f = (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • Zpsi a ur i i v
      ((Zdot a ur i ((-1, i) :: v) ^ (h i (wordAct (act α) v a)).toNat) (Zcounit a ur i v f)) := by
  rw [ZlcounitA, if_neg (not_lt.2 hd)]
  rfl

variable (k α c) in
/-- The operator of the image of the cup `η'_{i,λ}` over the weight `λ = v · a`, with the
words `u` and `v` written around it. -/
theorem rep_whisk_imgUA_lunit (a lam : X) (u v : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (imgUA k α h c (Gen.lunit i lam))) = ZlunitA c a u.reverse i v := by
  subst hlam
  by_cases hd : 0 < h i (wordAct (act α) v a)
  · rw [imgUA_lunit_of_pos i _ hd, map_smul, map_smul, rep_whisk_phi k α a _ u v i _ rfl,
      ZlunitA, if_pos hd]
  · rw [imgUA_lunit_of_nonpos i _ (not_lt.1 hd), map_neg, map_smul, map_mul, map_mul, map_pow,
      map_neg, map_smul, map_mul, map_mul, map_pow, rep_whisk_gen k α a _ u v _ _ _ rfl,
      rep_whisk_gen k α a _ u v _ _ _ rfl, rep_whisk_psi k α a _ u v i i rfl, ZlunitA,
      if_neg hd]
    rfl

variable (k α c) in
/-- The operator of the image of the cap `ε'_{i,λ}` over the weight `λ = v · a`, with the
words `u` and `v` written around it. -/
theorem rep_whisk_imgUA_lcounit (a lam : X) (u v : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (imgUA k α h c (Gen.lcounit i lam))) = ZlcounitA c a u.reverse i v := by
  subst hlam
  by_cases hd : h i (wordAct (act α) v a) < 0
  · rw [imgUA_lcounit_of_neg i _ hd, map_smul, map_smul, rep_whisk_chi k α a _ u v i _ rfl,
      ZlcounitA, if_pos hd]
  · rw [imgUA_lcounit_of_nonneg i _ (not_lt.1 hd), map_smul, map_mul, map_mul, map_pow,
      map_smul, map_mul, map_mul, map_pow, rep_whisk_gen k α a _ u v _ _ _ rfl,
      rep_whisk_gen k α a _ u v _ _ _ rfl, rep_whisk_psi k α a _ u v i i rfl, ZlcounitA,
      if_neg hd]
    rfl

section Subst

variable (k α c)

/-- The operator of the substitution of a dot with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_dot (a lam : X) (u v u' v' : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.dot i) v'))) =
      Zdot a (u'.reverse ++ u.reverse) i (v' ++ v) := by
  rw [subst_imgUA_gen_dot, rep_whisk_gen k α a lam u v u' v' _ hlam, Zgen_dot]

/-- The operator of the substitution of a crossing with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_cross (a lam : X) (u v u' v' : List (Letter I)) (i j : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.cross i j) v'))) =
      Zcross a (u'.reverse ++ u.reverse) i j (v' ++ v) := by
  rw [subst_imgUA_gen_cross, rep_whisk_gen k α a lam u v u' v' _ hlam, Zgen_cross]

/-- The operator of the substitution of a unit with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_unit (a lam : X) (u v u' v' : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.unit i) v'))) =
      Zunit a (u'.reverse ++ u.reverse) i (v' ++ v) := by
  rw [subst_imgUA_gen_unit, rep_whisk_gen k α a lam u v u' v' _ hlam, Zgen_unit]

/-- The operator of the substitution of a counit with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_counit (a lam : X) (u v u' v' : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.counit i) v'))) =
      Zcounit a (u'.reverse ++ u.reverse) i (v' ++ v) := by
  rw [subst_imgUA_gen_counit, rep_whisk_gen k α a lam u v u' v' _ hlam, Zgen_counit]

/-- The operator of the substitution of a cup `η'` with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_lunit (a lam : X) (u v u' v' : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.lunit i) v'))) =
      ZlunitA c a (u'.reverse ++ u.reverse) i (v' ++ v) := by
  rw [subst_imgUA_gen_lunit, whisk_whisk, rep_whisk_imgUA_lunit k α c a _ _ _ i
    (by rw [wordAct_append, hlam]), List.reverse_append]

/-- The operator of the substitution of a cap `ε'` with words written around it. -/
theorem rep_whisk_subst_imgUA_gen_lcounit (a lam : X) (u v u' v' : List (Letter I)) (i : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (gen k α lam u' (Gen.lcounit i) v'))) =
      ZlcounitA c a (u'.reverse ++ u.reverse) i (v' ++ v) := by
  rw [subst_imgUA_gen_lcounit, whisk_whisk, rep_whisk_imgUA_lcounit k α c a _ _ _ i
    (by rw [wordAct_append, hlam]), List.reverse_append]

/-- The operator of the substitution of a dot over the base weight. -/
theorem rep_subst_imgUA_gen_dot (a : X) (u v : List (Letter I)) (i : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.dot i) v)) = Zdot a u.reverse i v := by
  have e := rep_whisk_subst_imgUA_gen_dot (R := R) k α c a a [] [] u v i rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

/-- The operator of the substitution of a crossing over the base weight. -/
theorem rep_subst_imgUA_gen_cross (a : X) (u v : List (Letter I)) (i j : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.cross i j) v)) = Zcross a u.reverse i j v := by
  have e := rep_whisk_subst_imgUA_gen_cross (R := R) k α c a a [] [] u v i j rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

/-- The operator of the substitution of a unit over the base weight. -/
theorem rep_subst_imgUA_gen_unit (a : X) (u v : List (Letter I)) (i : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.unit i) v)) = Zunit a u.reverse i v := by
  have e := rep_whisk_subst_imgUA_gen_unit (R := R) k α c a a [] [] u v i rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

/-- The operator of the substitution of a counit over the base weight. -/
theorem rep_subst_imgUA_gen_counit (a : X) (u v : List (Letter I)) (i : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.counit i) v)) = Zcounit a u.reverse i v := by
  have e := rep_whisk_subst_imgUA_gen_counit (R := R) k α c a a [] [] u v i rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

/-- The operator of the substitution of a cup `η'` over the base weight. -/
theorem rep_subst_imgUA_gen_lunit (a : X) (u v : List (Letter I)) (i : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.lunit i) v)) = ZlunitA c a u.reverse i v := by
  have e := rep_whisk_subst_imgUA_gen_lunit (R := R) k α c a a [] [] u v i rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

/-- The operator of the substitution of a cap `ε'` over the base weight. -/
theorem rep_subst_imgUA_gen_lcounit (a : X) (u v : List (Letter I)) (i : I) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (gen k α a u (Gen.lcounit i) v)) = ZlcounitA c a u.reverse i v := by
  have e := rep_whisk_subst_imgUA_gen_lcounit (R := R) k α c a a [] [] u v i rfl
  rwa [whisk_nil, List.reverse_nil, List.append_nil, List.append_nil] at e

end Subst

end KacMoody
