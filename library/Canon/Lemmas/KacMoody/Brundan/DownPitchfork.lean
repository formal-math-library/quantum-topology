/-
The crossing of two downward strands of one colour in Rouquier's 2-category is cyclic.
-/
import Canon.Lemmas.KacMoody.Brundan.Bubbles
import Canon.Lemmas.KacMoody.Brundan.DownCrossing
import Canon.Lemmas.KacMoody.Brundan.LeftCrossing

/-!
# Cyclicity of the crossing of one colour

In Rouquier's 2-category let `η'`, `ε'` be the images of the cup and the cap of the second
duality of the 2-category of Khovanov and Lauda (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`), for
a colour `i` with `Q_ii = 0`, `⟨h_i, α_i⟩ = 2` and bubble parameters that do not change along
`α_i`, and let `τ'` be the crossing of two strands `F_i` (`KacMoody.ZcrossF`), the mate of the
crossing `τ` under the first duality. This file proves that `τ'` is also the mate of `τ` under
the second duality. As the image of the leftward crossing is `-ψ`
(`KacMoody.ZlunitA_Zcross_ZlcounitA_self`), the statement is

* `KacMoody.ZlunitA_Zpsi_ZlcounitA`: `(F F η') ; (F ψ F) ; (ε' F F) = -τ'` on `F_i F_i 1_λ`.

Over a weight with `⟨h_i, λ⟩ ≥ 2` it follows from a pitchfork for the cup,
`(η' F) ; (E τ') = -(F η') ; (ψ F)` (`KacMoody.ZlunitA_ZcrossF`), and over a weight with
`⟨h_i, λ⟩ ≤ 2` from a pitchfork for the cap, `(τ' E) ; (F ε') = -(F ψ) ; (ε' F)`
(`KacMoody.ZcrossF_ZlcounitA`), each time with the zigzag identity
`KacMoody.ZlunitA_ZlcounitA'`. The two pitchforks are tested against the inverted maps; the
tests are rotations under the first duality of the pitchforks through an upward strand
(`KacMoody.ZlunitA_ZcrossF_Zsigma`, `KacMoody.Zsigma_ZcrossF_ZlcounitA`).

Hence the substitution along `KacMoody.imgUA` sends the cyclicity relation of the 2-category of
Khovanov and Lauda for the crossing of one colour to a relation of Rouquier's 2-category
(`KacMoody.subst_imgUA_cyclic_cross_mem_rel_self`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- The operator of the crossing of two strands `F_i F_j` is concentrated in the entries at the
word where it starts. -/
theorem P_ZcrossF (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: (-1, j) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    P a ur' w' (ZcrossF a ur i j v f) = ZcrossF a ur i j v f := by
  rw [ZcrossF_apply, P_Zunit a _ _ _ _ _ (by simpa using hw)]

/-- The operator of the crossing of two strands `F_i F_j` only sees the entries at the word
where it ends. -/
theorem ZcrossF_P (a : X) (ur ur' : List (Letter I)) (i j : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, j) :: (-1, i) :: v)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZcrossF a ur i j v (P a ur' w' f) = ZcrossF a ur i j v f := by
  rw [ZcrossF_apply, ZcrossF_apply, Zcounit_P a _ _ _ _ _ (by simpa using hw)]

/-- Rotation of a pitchfork: if the image `ε'` of the cap of the second duality slides through
a strand `E_i` on its left up to a scalar `s`, in the form
`(σ E) ; (F τ) ; (ε' E) = s (E ε')` between a strand `F_i` on each side, then
`(F σ) ; (τ' E) ; (F ε') = s (ε' F)`. -/
theorem Zsigma_ZcrossF_ZlcounitA [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (s : k)
    (H : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a,
      Zsigma a ((-1, i) :: ur) i i ((1, i) :: (-1, i) :: v)
          (Zcross a ((-1, i) :: (-1, i) :: ur) i i ((-1, i) :: v)
            (ZlcounitA c a ((-1, i) :: ur) i ((1, i) :: (-1, i) :: v) f)) =
        s • ZlcounitA c a ((1, i) :: (-1, i) :: ur) i ((-1, i) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ((-1, i) :: ur) i i v
        (ZcrossF a ur i i ((1, i) :: v) (ZlcounitA c a ((-1, i) :: ur) i v f)) =
      s • ZlcounitA c a ur i ((-1, i) :: v) f := by
  have e1 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zsigma a ((-1, i) :: ur) i i v (Zunit a ur i ((-1, i) :: (-1, i) :: (1, i) :: v) g) =
      Zunit a ur i ((-1, i) :: (1, i) :: (-1, i) :: v)
        (Zsigma a ((-1, i) :: (1, i) :: (-1, i) :: ur) i i v g) := fun g =>
    ((isCellOp_unit a i).exch (isCellOp_sigma a i i) ur [(-1, i)] v g).symm
  have e2 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zsigma a ((-1, i) :: (1, i) :: (-1, i) :: ur) i i v
        (Zsigma a ((-1, i) :: ur) i i ((-1, i) :: (1, i) :: v) g) =
      Zsigma a ((-1, i) :: ur) i i ((1, i) :: (-1, i) :: v)
        (Zsigma a ((1, i) :: (-1, i) :: (-1, i) :: ur) i i v g) := fun g =>
    ((isCellOp_sigma a i i).exch (isCellOp_sigma a i i) ((-1, i) :: ur) [] v g).symm
  have e4 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zcounit a ((1, i) :: (-1, i) :: (-1, i) :: ur) i v
        (ZlcounitA c a ((-1, i) :: ur) i v g) =
      ZlcounitA c a ((-1, i) :: ur) i ((1, i) :: (-1, i) :: v)
        (Zcounit a ((-1, i) :: ur) i v g) := fun g =>
    ((isCellOp_lcounitA c a i).exch (isCellOp_counit a i) ((-1, i) :: ur) [] v g).symm
  have e6 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zunit a ur i ((-1, i) :: (1, i) :: (-1, i) :: v)
        (ZlcounitA c a ((1, i) :: (-1, i) :: ur) i ((-1, i) :: v) g) =
      ZlcounitA c a ur i ((-1, i) :: v) (Zunit a ur i ((-1, i) :: v) g) := fun g =>
    (isCellOp_unit a i).exch (isCellOp_lcounitA c a i) ur [] ((-1, i) :: v) g
  rw [ZcrossF_apply, e1, e2, Zsigma_Zcounit, e4, H, map_smul, e6, Zunit_Zcounit',
    ZlcounitA_P a _ _ _ _ _ rfl]

/-- A pitchfork for the cup of the second duality and a downward strand: over a weight `λ`
with `⟨h_i, λ⟩ ≥ 2`, `(η' F) ; (E τ') = -(F η') ; (ψ F)` on `F_i 1_λ`. -/
theorem ZlunitA_ZcrossF [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : 0 ≤ h i (wordAct (act α) ((-1, i) :: v) a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i ((-1, i) :: v) (ZcrossF a ((1, i) :: ur) i i v f) =
      -(ZlunitA c a ((-1, i) :: ur) i v (Zpsi a ur i i ((-1, i) :: v) f)) := by
  refine eq_of_Zsigma_of_Zcounit a ur i ((-1, i) :: v)
    (ZlunitA c a ur i ((-1, i) :: v) * ZcrossF a ((1, i) :: ur) i i v)
    (-(ZlunitA c a ((-1, i) :: ur) i v * Zpsi a ur i i ((-1, i) :: v))) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [ZcrossF_P a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    rw [Zpsi_P a _ _ _ _ _ _ rfl]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    have e := Zpsi_Zsigma a ur i ((-1, i) :: v) g
    rw [Int.toNat_of_nonpos (by omega), Finset.range_zero, Finset.sum_empty, add_zero] at e
    rw [ZlunitA_ZcrossF_Zsigma a ur i i v (-1) (fun g' => by
        rw [ZlunitA_Zcross_Zsigma_self hQ₀ hα hc a ((-1, i) :: ur) ((-1, i) :: v) hd, neg_smul,
          one_smul]), e, neg_smul, one_smul, ZlunitA_P a _ _ _ _ _ (by simp)]
  · intro n hn g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    have sw : ∀ g' : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a, ZcrossF a ((1, i) :: ur) i i v
          (Zdot a ur i ((-1, i) :: (-1, i) :: v) g') =
        Zdot a ur i ((-1, i) :: (-1, i) :: v) (ZcrossF a ((1, i) :: ur) i i v g') := fun g' =>
      ((isCellOp_dot a i).exch (isCellOp_crossF a i i) ur [] v g').symm
    have e := pow_apply_comm_right sw n (Zcounit a ur i ((-1, i) :: v) g)
    rw [Zpsi_Zdot_Zcounit a ur i ((-1, i) :: v) hn, map_zero, neg_zero, e, ← Zsigma_Zcounit',
      ZlunitA_of_pos a ur i ((-1, i) :: v) (by omega),
      Zphi_Zdots_Zsigma_of_le a ur i ((-1, i) :: v) (by omega) (by omega), smul_zero]

/-- A pitchfork for the cap of the second duality and a downward strand: over a weight `μ`
with `⟨h_i, μ⟩ ≤ 0`, `(τ' E) ; (F ε') = -(F ψ) ; (ε' F)` on `F_i F_i E_i 1_μ`. -/
theorem ZcrossF_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : h i (wordAct (act α) v a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZcrossF a ur i i ((1, i) :: v) (ZlcounitA c a ((-1, i) :: ur) i v f) =
      -(Zpsi a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((-1, i) :: v) f)) := by
  have hd' : h i (wordAct (act α) ((1, i) :: (-1, i) :: v) a) ≤ 0 := by
    rw [coroot_wordAct_cons_E_cons_F hα]
    exact hd
  refine eq_of_Zsigma_of_Zunit a ((-1, i) :: ur) i v
    (ZcrossF a ur i i ((1, i) :: v) * ZlcounitA c a ((-1, i) :: ur) i v)
    (-(Zpsi a ((-1, i) :: ur) i i v * ZlcounitA c a ur i ((-1, i) :: v))) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_ZcrossF a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    rw [map_neg, P_Zpsi a _ _ _ _ _ _ rfl]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    have e := Zsigma_Zpsi a ((-1, i) :: ur) i v (ZlcounitA c a ur i ((-1, i) :: v) g)
    rw [Int.toNat_of_nonpos hd, Finset.range_zero, Finset.sum_empty, add_zero,
      P_ZlcounitA a _ _ _ _ _ (by simp)] at e
    rw [Zsigma_ZcrossF_ZlcounitA a ur i v (-1) (fun g' => by
        rw [Zsigma_Zcross_ZlcounitA_self hQ₀ hα hc a ((-1, i) :: ur) ((-1, i) :: v) hd',
          neg_smul, one_smul]), map_neg, e, neg_smul, one_smul]
  · intro n hn g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    have sw : ∀ g' : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a, Zdot a ((-1, i) :: (-1, i) :: ur) i v
          (ZcrossF a ur i i ((1, i) :: v) g') =
        ZcrossF a ur i i ((1, i) :: v) (Zdot a ((-1, i) :: (-1, i) :: ur) i v g') := fun g' =>
      ((isCellOp_crossF a i i).exch (isCellOp_dot a i) ur [] v g').symm
    have e := pow_apply_comm_left sw n (ZlcounitA c a ((-1, i) :: ur) i v g)
    rw [map_neg, map_neg, Zunit_Zdot_Zpsi a ((-1, i) :: ur) i v hn, neg_zero, e, Zunit_ZcrossF,
      ZlcounitA_of_neg a ((-1, i) :: ur) i v (by omega), map_smul, map_smul,
      Zsigma_Zdots_Zchi_of_le a ((-1, i) :: ur) i v (by omega) (by omega), smul_zero, map_zero]

/-- The crossing of two strands `F_i` is cyclic: its mate `(F F η') ; (F ψ F) ; (ε' F F)` under
the second duality, written with `-ψ` for the image of the leftward crossing, is the negative
of the crossing `τ'` defined by the first duality. -/
theorem ZlunitA_Zpsi_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((-1, i) :: (-1, i) :: ur) i v (Zpsi a ((-1, i) :: ur) i i ((-1, i) :: v)
      (ZlcounitA c a ur i ((-1, i) :: (-1, i) :: v) f)) = -(ZcrossF a ur i i v f) := by
  have hF := coroot_wordAct_cons_F hα v a
  by_cases hd : 2 ≤ h i (wordAct (act α) v a)
  · have e := ZlunitA_ZcrossF hQ₀ hα hc a ((-1, i) :: ur) v (by omega)
      (ZlcounitA c a ur i ((-1, i) :: (-1, i) :: v) f)
    have e1 : ZcrossF a ((1, i) :: (-1, i) :: ur) i i v
        (ZlcounitA c a ur i ((-1, i) :: (-1, i) :: v) f) =
          ZlcounitA c a ur i ((-1, i) :: (-1, i) :: v) (ZcrossF a ur i i v f) :=
      ((isCellOp_lcounitA c a i).exch (isCellOp_crossF a i i) ur [] v f).symm
    rw [e1, ZlunitA_ZlcounitA' hQ₀ hα hc a ur ((-1, i) :: v),
      P_ZcrossF a _ _ _ _ _ _ rfl] at e
    rw [e, neg_neg]
  · have e := ZcrossF_ZlcounitA hQ₀ hα hc a ur ((-1, i) :: v) (by omega) f
    rw [← neg_eq_iff_eq_neg] at e
    have e1 : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a, ZlunitA c a ((-1, i) :: (-1, i) :: ur) i v
          (ZcrossF a ur i i ((1, i) :: (-1, i) :: v) g) =
        ZcrossF a ur i i v (ZlunitA c a ((-1, i) :: (-1, i) :: ur) i v g) := fun g =>
      ((isCellOp_crossF a i i).exch (isCellOp_lunitA c a i) ur [] v g).symm
    rw [← e, map_neg, e1, ZlunitA_ZlcounitA' hQ₀ hα hc a ((-1, i) :: ur) v,
      ZcrossF_P a _ _ _ _ _ _ (by simp)]

/-- The cyclicity of the crossing of one colour: the substitution along `imgUA` sends the
difference of the two mates of `τ_ii` on `F_i F_i 1_λ` to a relation of Rouquier's
2-category. -/
theorem subst_imgUA_cyclic_cross_mem_rel_self (hQ₀ : ∀ i, Q i i = 0) {i : I}
    (hα : h i (α i) = 2) (c : X → I → kˣ) (hc : ∀ lam, c (lam + α i) i = c lam i) (lam : X) :
    subst (imgUA k α h c)
        (gen k α lam [] (Gen.unit i) [(-1, i), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.unit i) [(1, i), (-1, i), (-1, i)] *
            gen k α lam [(-1, i), (-1, i)] (Gen.cross i i) [(-1, i), (-1, i)] *
            gen k α lam [(-1, i), (-1, i), (1, i)] (Gen.counit i) [(-1, i)] *
            gen k α lam [(-1, i), (-1, i)] (Gen.counit i) [] -
          gen k α lam [(-1, i), (-1, i)] (Gen.lunit i) [] *
            gen k α lam [(-1, i), (-1, i), (1, i)] (Gen.lunit i) [(-1, i)] *
            gen k α lam [(-1, i), (-1, i)] (Gen.cross i i) [(-1, i), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.lcounit i) [(1, i), (-1, i), (-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, i), (-1, i)]) ∈
      A.rel α h k Q lam [(-1, i), (-1, i)] [(-1, i), (-1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep (extendedRel_subset_cells h c lam _ _
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩))))) fun f => ?_
  simp only [map_sub, map_mul, rep_subst_imgUA_gen_unit, rep_subst_imgUA_gen_cross,
    rep_subst_imgUA_gen_counit, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_lcounit,
    LinearMap.sub_apply, Module.End.mul_apply, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  rw [ZlunitA_Zcross_ZlcounitA_self hQ₀ hα hc lam [(-1, i)] [(-1, i)], map_neg,
    ZlunitA_Zpsi_ZlcounitA hQ₀ hα hc lam [] [], neg_neg, ZcrossF_apply, Zsigma_apply, sub_self]

end KacMoody
