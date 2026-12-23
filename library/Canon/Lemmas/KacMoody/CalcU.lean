/-
Operators of the cups and caps of the second duality in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.CalcSpan
import Canon.Lemmas.KacMoody.Brundan.Pitchfork
import Canon.Lemmas.KacMoody.Brundan.InvSeries

/-!
# The relations of Khovanov and Lauda as equalities of operators

In a 2-category presented with the generators of the 2-category `KacMoody.U` of Khovanov and
Lauda whose relations contain `KacMoody.extendedRel` (`KacMoody.HasLeftRel`), the relations of the
second duality hold between the operators of the calculus of `Canon.Lemmas.KacMoody.Calc`,
with arbitrary words on both sides.

* `KacMoody.Zlunit`, `KacMoody.Zlcounit`: the operators of the cup `η'_i` from the empty word
  to `E_i F_i` and of the cap `ε'_i` from `F_i E_i` to the empty word.
* `KacMoody.Zsigma'`: the operator of the sideways crossing `σ'_ij` from `F_j E_i` to
  `E_i F_j`.
* `KacMoody.ZbubCW`, `KacMoody.ZbubCCW`: the bubbles with a given number of dots;
  `KacMoody.ZcwBub`, `KacMoody.ZccwBub`: the bubbles of a given degree, real or fake, projected
  onto the entries at their word (`KacMoody.isSpanOp_cwBub`, `KacMoody.isSpanOp_ccwBub`).
* `KacMoody.Zlunit_Zlcounit`, `KacMoody.Zlunit_Zlcounit'`: the zigzag relations of the second
  duality.
* `KacMoody.Zunit_Zdot_Zcounit_eq_Zlunit_Zdot_Zlcounit`,
  `KacMoody.Zunit_Zunit_Zcross_Zcounit_Zcounit`: cyclicity of the dot and of the crossing.
* `KacMoody.ZbubCW_of_lt`, `KacMoody.ZbubCW_of_eq`, `KacMoody.ZbubCCW_of_lt`,
  `KacMoody.ZbubCCW_of_eq`: the bubbles of negative degree vanish and those of degree zero are
  the scalars `c`, `c⁻¹`.
* `KacMoody.Zsigma_Zsigma'_of_ne`, `KacMoody.Zsigma'_Zsigma_of_ne`: the two sideways crossings
  of strands of different colours are inverse to each other.
* `KacMoody.Zlunit_Zcross_Zcounit`, `KacMoody.Zunit_Zcross_Zlcounit`: the two curls.
* `KacMoody.P_add_Zsigma_Zsigma'`, `KacMoody.P_add_Zsigma'_Zsigma`: the decompositions of
  `E_i F_i` and of `F_i E_i`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- The families of 2-morphisms with source `a` of a 2-category presented with the generators
of Khovanov and Lauda and the relations `R`. -/
abbrev UFam (k : Type w) [CommRing k] (α : I → X)
    (R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))) (a : X) : Type (max u v w) :=
  Fam k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a

/-- The cups `η'_i` form a family of generators from the empty word to `E_i F_i`. -/
theorem isGenFam_lunit (i : I) :
    IsGenFam α leftReg leftDom leftCod (fun μ => some (Gen.lunit i μ)) [] [(1, i), (-1, i)] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct, act]⟩

/-- The caps `ε'_i` form a family of generators from `F_i E_i` to the empty word. -/
theorem isGenFam_lcounit (i : I) :
    IsGenFam α leftReg leftDom leftCod (fun μ => some (Gen.lcounit i μ)) [(-1, i), (1, i)] [] :=
  ⟨fun μ g hg => by cases hg; rfl, fun μ g hg => by cases hg; rfl,
    fun μ g hg => by cases hg; rfl, fun μ => by simp [wordAct, act]⟩

/-- The operator of the cup `η'_i`, creating `E_i F_i` between the words `ur.reverse` and
`v`. -/
noncomputable def Zlunit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zgen a ur (fun μ => some (Gen.lunit i μ)) v

/-- The operator of the cap `ε'_i`, removing `F_i E_i` between the words `ur.reverse` and
`v`. -/
noncomputable def Zlcounit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zgen a ur (fun μ => some (Gen.lcounit i μ)) v

/-- The operator of the family of the cups `η'_i` is `Zlunit`. -/
theorem Zgen_lunit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.lunit i μ)) v : Module.End k (UFam k α R a)) =
      Zlunit a ur i v :=
  rfl

/-- The operator of the family of the caps `ε'_i` is `Zlcounit`. -/
theorem Zgen_lcounit (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (Zgen a ur (fun μ => some (Gen.lcounit i μ)) v : Module.End k (UFam k α R a)) =
      Zlcounit a ur i v :=
  rfl

/-- The operator of a cup `η'` is concentrated in the entries at the word where it starts. -/
theorem P_Zlunit (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    P a ur' w' (Zlunit a ur i v f) = Zlunit a ur i v f :=
  P_Zgen (isGenFam_lunit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a cup `η'` only sees the entries at the word where it ends. -/
theorem Zlunit_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (1, i) :: (-1, i) :: v) (f : UFam k α R a) :
    Zlunit a ur i v (P a ur' w' f) = Zlunit a ur i v f :=
  Zgen_P (isGenFam_lunit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a cap `ε'` is concentrated in the entries at the word where it starts. -/
theorem P_Zlcounit (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ (-1, i) :: (1, i) :: v) (f : UFam k α R a) :
    P a ur' w' (Zlcounit a ur i v f) = Zlcounit a ur i v f :=
  P_Zgen (isGenFam_lcounit i) a ur ur' v w' (by simpa using hw) f

/-- The operator of a cap `ε'` only sees the entries at the word where it ends. -/
theorem Zlcounit_P (a : X) (ur ur' : List (Letter I)) (i : I) (v w' : List (Letter I))
    (hw : ur'.reverse ++ w' = ur.reverse ++ v) (f : UFam k α R a) :
    Zlcounit a ur i v (P a ur' w' f) = Zlcounit a ur i v f :=
  Zgen_P (isGenFam_lcounit i) a ur ur' v w' (by simpa using hw) f

/-- The cups `η'` are operators of one-layer diagrams. -/
theorem isCellOp_lunit (a : X) (i : I) :
    IsCellOp (α := α) (R := R) a (fun ur v => Zlunit a ur i v) [] [(1, i), (-1, i)] :=
  isCellOp_gen (isGenFam_lunit i) a

/-- The caps `ε'` are operators of one-layer diagrams. -/
theorem isCellOp_lcounit (a : X) (i : I) :
    IsCellOp (α := α) (R := R) a (fun ur v => Zlcounit a ur i v) [(-1, i), (1, i)] [] :=
  isCellOp_gen (isGenFam_lcounit i) a

/-- The operator of the sideways crossing `σ'_ij` from `F_j E_i` to `E_i F_j` between the words
`ur.reverse` and `v`: a cup `η'_j` on the right, the crossing `τ_ij`, and a cap `ε'_j` on the
left. -/
noncomputable def Zsigma' (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zlunit a ((1, i) :: (-1, j) :: ur) j v * Zcross a ((-1, j) :: ur) i j ((-1, j) :: v) *
    Zlcounit a ur j ((1, i) :: (-1, j) :: v)

/-- The operator of the sideways crossing `σ'`, applied to a family. -/
theorem Zsigma'_apply (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (f : UFam k α R a) :
    Zsigma' a ur i j v f =
      Zlunit a ((1, i) :: (-1, j) :: ur) j v (Zcross a ((-1, j) :: ur) i j ((-1, j) :: v)
        (Zlcounit a ur j ((1, i) :: (-1, j) :: v) f)) :=
  rfl

variable (k α) in
/-- The operator of the sideways crossing `σ'` over the weight `v · a` with the words `u` and
`v` written around it. -/
theorem rep_whisk_sigma' (a lam : X) (u v : List (Letter I)) (i j : I)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k u v (sigma' k α lam i j)) = Zsigma' a u.reverse i j v := by
  rw [sigma', map_mul, map_mul, map_mul, map_mul, rep_whisk_gen k α a lam u v _ _ _ hlam,
    rep_whisk_gen k α a lam u v _ _ _ hlam, rep_whisk_gen k α a lam u v _ _ _ hlam]
  rfl

/-- The sideways crossings `σ'` are operators of spans of diagrams. -/
theorem isCellOp_sigma' (a : X) (i j : I) :
    IsCellOp (α := α) (R := R) a (fun ur v => Zsigma' a ur i j v) [(-1, j), (1, i)]
      [(1, i), (-1, j)] :=
  (((isCellOp_lunit a j).whisk [(-1, j), (1, i)] []).comp
    ((isCellOp_cross a i j).whisk [(-1, j)] [(-1, j)])).comp
      ((isCellOp_lcounit a j).whisk [] [(1, i), (-1, j)])

/-- The relations `R` contain the relations of Khovanov and Lauda beyond the common ones. -/
class HasLeftRel (α : I → X) (h : outParam (I → X →+ ℤ))
    (Q : outParam (I → I → MvPolynomial (Fin 2) k)) (c : outParam (X → I → kˣ))
    (R : X → List (Letter I) → List (Letter I) →
      Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))) : Prop where
  /-- Every relation of `KacMoody.extendedRel` is a relation of `R`. -/
  sub : ∀ lam x y, extendedRel k α h c lam x y ⊆ R lam x y

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A relation of `KacMoody.extendedRel` between the words `x` and `y` over the weight `v · a`,
with the words `ur.reverse` and `v` written around it, acts by zero on the entries at its first
word. -/
theorem P_rep_whisk_extendedRel [HasLeftRel α h Q c R] (a : X) (ur v x y : List (Letter I))
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ extendedRel k α h c (wordAct (act α) v a) x y) (f : UFam k α R a) :
    P a ur (x ++ v) (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (whisk k ur.reverse v ρ) f) = 0 := by
  have h1 := wordProj_rep_whisk_eq_zero ur.reverse v rfl
    (mem_ideal_of_mem (HasLeftRel.sub _ _ _ hρ) (extendedRel_subset_cells h c _ _ _ hρ)) f
  rw [P]
  simpa only [List.append_assoc] using h1

/-- The first zigzag relation of the second duality: a cup `η'_i` on the left of a strand `E_i`
followed by the cap `ε'_i` on the right is the identity of `E_i`. -/
theorem Zlunit_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i ((1, i) :: v) (Zlcounit a ((1, i) :: ur) i v f) = P a ur ((1, i) :: v) f := by
  have h1 := P_rep_whisk_extendedRel a ur v [(1, i)] [(1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.lunit i) [(1, i)] *
      gen k α (wordAct (act α) v a) [(1, i)] (Gen.lcounit i) [] - 1)
    (Or.inl ⟨i, rfl, rfl, rfl⟩) f
  simp only [map_sub, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_lcounit, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.one_apply, sub_eq_zero] at h1
  rw [← h1]
  exact (P_Zlunit a _ _ _ _ _ (by simp) _).symm

/-- The second zigzag relation of the second duality: a cup `η'_i` on the right of a strand
`F_i` followed by the cap `ε'_i` on the left is the identity of `F_i`. -/
theorem Zlunit_Zlcounit' [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ((-1, i) :: ur) i v (Zlcounit a ur i ((-1, i) :: v) f) =
      P a ur ((-1, i) :: v) f := by
  have h1 := P_rep_whisk_extendedRel a ur v [(-1, i)] [(-1, i)]
    (ρ := gen k α (wordAct (act α) v a) [(-1, i)] (Gen.lunit i) [] *
      gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [(-1, i)] - 1)
    (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)) f
  simp only [map_sub, map_mul, map_one, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_lcounit, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.one_apply, sub_eq_zero] at h1
  rw [← h1]
  exact (P_Zlunit a _ _ _ _ _ (by simp) _).symm


/-- The operator of the clockwise bubble of colour `i` with `m` dots in the region between the
words `ur.reverse` and `v`: the cup `η'_i`, then `m` dots, then the cap `ε_i`. -/
noncomputable def ZbubCW (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zlunit a ur i v * Zdot a ur i ((-1, i) :: v) ^ m * Zcounit a ur i v

/-- The operator of the counterclockwise bubble of colour `i` with `m` dots in the region
between the words `ur.reverse` and `v`: the cup `η_i`, then `m` dots, then the cap `ε'_i`. -/
noncomputable def ZbubCCW (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I)) :
    Module.End k (UFam k α R a) :=
  Zunit a ur i v * Zdot a ((-1, i) :: ur) i v ^ m * Zlcounit a ur i v

/-- The operator of a clockwise bubble, applied to a family. -/
theorem ZbubCW_apply (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ZbubCW a ur i m v f = Zlunit a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) :=
  rfl

/-- The operator of a counterclockwise bubble, applied to a family. -/
theorem ZbubCCW_apply (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ZbubCCW a ur i m v f =
      Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (Zlcounit a ur i v f)) :=
  rfl

/-- The operator of the clockwise bubble of colour `i` and degree `n` in the region
`μ = v · a` between the words `ur.reverse` and `v`, projected onto the entries at its word: the
bubble with `⟨h_i, μ⟩ - 1 + n` dots, or the fake bubble `KacMoody.cwBubble` when this number is
negative. -/
noncomputable def ZcwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I)
    (n : ℕ) (v : List (Letter I)) : Module.End k (UFam k α R a) :=
  P a ur v * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (whisk k ur.reverse v (cwBubble k α h c (wordAct (act α) v a) i n))

/-- The operator of the counterclockwise bubble of colour `i` and degree `n` in the region
`μ = v · a` between the words `ur.reverse` and `v`, projected onto the entries at its word: the
bubble with `-⟨h_i, μ⟩ - 1 + n` dots, or the fake bubble `KacMoody.ccwBubble` when this number
is negative. -/
noncomputable def ZccwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I)
    (n : ℕ) (v : List (Letter I)) : Module.End k (UFam k α R a) :=
  P a ur v * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (whisk k ur.reverse v (ccwBubble k α h c (wordAct (act α) v a) i n))

/-- The clockwise bubbles of a given degree are projected operators of spans of diagrams. -/
theorem isSpanOp_cwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (i : I) (n : ℕ) :
    IsSpanOp (α := α) (R := R) a (fun ur v => ZcwBub h c a ur i n v) [] [] :=
  ⟨fun _ => rfl, ⟨fun μ => cwBubble k α h c μ i n, fun μ => cwBubble_mem_cells h c μ i n,
    fun _ _ => rfl⟩⟩

/-- The counterclockwise bubbles of a given degree are projected operators of spans of
diagrams. -/
theorem isSpanOp_ccwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (i : I) (n : ℕ) :
    IsSpanOp (α := α) (R := R) a (fun ur v => ZccwBub h c a ur i n v) [] [] :=
  ⟨fun _ => rfl, ⟨fun μ => ccwBubble k α h c μ i n, fun μ => ccwBubble_mem_cells h c μ i n,
    fun _ _ => rfl⟩⟩

section Rep

variable (k α)

/-- The operator of a clockwise bubble over the weight `v · a`, with the words `u` and `v`
written around it. -/
theorem rep_whisk_bubbleCW (a lam : X) (u v : List (Letter I)) (i : I) (m : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k u v (bubbleCW k α lam i m)) = ZbubCW a u.reverse i m v := by
  simp only [bubbleCW, map_mul, map_pow, rep_whisk_gen k α a lam u v _ _ _ hlam]
  rfl

/-- The operator of a counterclockwise bubble over the weight `v · a`, with the words `u` and
`v` written around it. -/
theorem rep_whisk_bubbleCCW (a lam : X) (u v : List (Letter I)) (i : I) (m : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k u v (bubbleCCW k α lam i m)) = ZbubCCW a u.reverse i m v := by
  simp only [bubbleCCW, map_mul, map_pow, rep_whisk_gen k α a lam u v _ _ _ hlam]
  rfl

end Rep

/-- The projected operator of the span `KacMoody.cwBubble`, with the words `u` and `v` written
around it, is `KacMoody.ZcwBub`. -/
theorem P_rep_whisk_cwBubble (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ)
    (u v w' : List (Letter I)) (hu : u = ur.reverse) (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : UFam k α R a) :
    P a ur' w' (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (whisk k u v (cwBubble k α h c (wordAct (act α) v a) i n)) f) = ZcwBub h c a ur i n v f := by
  subst hu
  rw [ZcwBub, Module.End.mul_apply, P, P, hw]

/-- The projected operator of the span `KacMoody.ccwBubble`, with the words `u` and `v` written
around it, is `KacMoody.ZccwBub`. -/
theorem P_rep_whisk_ccwBubble (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ)
    (u v w' : List (Letter I)) (hu : u = ur.reverse) (hw : ur'.reverse ++ w' = ur.reverse ++ v)
    (f : UFam k α R a) :
    P a ur' w' (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (whisk k u v (ccwBubble k α h c (wordAct
          (act α) v a) i n)) f) = ZccwBub h c a ur i n v f := by
  subst hu
  rw [ZccwBub, Module.End.mul_apply, P, P, hw]

/-- A clockwise bubble of nonnegative number of dots `⟨h_i, μ⟩ - 1 + n` is the real bubble. -/
theorem ZcwBub_of_nonneg (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (hn : 0 ≤ h i (wordAct (act α) v a) - 1 + n) :
    (ZcwBub h c a ur i n v : Module.End k (UFam k α R a)) =
      ZbubCW a ur i (h i (wordAct (act α) v a) - 1 + n).toNat v := by
  ext f : 1
  rw [ZcwBub, Module.End.mul_apply, cwBubble, if_pos hn, rep_whisk_bubbleCW k α a _ _ _ _ _ rfl,
    List.reverse_reverse, ZbubCW_apply, P_Zlunit a _ _ _ _ _ rfl]

/-- A counterclockwise bubble of nonnegative number of dots `-⟨h_i, μ⟩ - 1 + n` is the real
bubble. -/
theorem ZccwBub_of_nonneg (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (hn : 0 ≤ -h i (wordAct (act α) v a) - 1 + n) :
    (ZccwBub h c a ur i n v : Module.End k (UFam k α R a)) =
      ZbubCCW a ur i (-h i (wordAct (act α) v a) - 1 + n).toNat v := by
  ext f : 1
  rw [ZccwBub, Module.End.mul_apply, ccwBubble, if_pos hn,
    rep_whisk_bubbleCCW k α a _ _ _ _ _ rfl, List.reverse_reverse, ZbubCCW_apply,
    P_Zunit a _ _ _ _ _ rfl]

/-- A fake clockwise bubble is the projection of a coefficient of the inverse series of the
counterclockwise bubbles. -/
theorem ZcwBub_of_neg (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (hn : h i (wordAct (act α) v a) - 1 + n < 0) :
    (ZcwBub h c a ur i n v : Module.End k (UFam k α R a)) =
      P a ur v * invSeries k (c (wordAct (act α) v a) i : k)
        (fun b => ZbubCCW a ur i (-h i (wordAct (act α) v a) - 1 + b).toNat v) (n + 1) n := by
  rw [ZcwBub, cwBubble, if_neg (not_le.2 hn), map_invSeries, map_invSeries]
  congr 2
  funext b
  rw [rep_whisk_bubbleCCW k α a _ _ _ _ _ rfl, List.reverse_reverse]

/-- A fake counterclockwise bubble is the projection of a coefficient of the inverse series of
the clockwise bubbles. -/
theorem ZccwBub_of_neg (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (hn : -h i (wordAct (act α) v a) - 1 + n < 0) :
    (ZccwBub h c a ur i n v : Module.End k (UFam k α R a)) =
      P a ur v * invSeries k (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
        (fun b => ZbubCW a ur i (h i (wordAct (act α) v a) - 1 + b).toNat v) (n + 1) n := by
  rw [ZccwBub, ccwBubble, if_neg (not_le.2 hn), map_invSeries, map_invSeries]
  congr 2
  funext b
  rw [rep_whisk_bubbleCW k α a _ _ _ _ _ rfl, List.reverse_reverse]

section Relations

/-- Cyclicity of the dot: the mates of a dot under the two dualities are the same endomorphism
of `F_i`. -/
theorem Zunit_Zdot_Zcounit_eq_Zlunit_Zdot_Zlcounit [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zunit a ur i ((-1, i) :: v) (Zdot a ((-1, i) :: ur) i ((-1, i) :: v)
        (Zcounit a ((-1, i) :: ur) i v f)) =
      Zlunit a ((-1, i) :: ur) i v (Zdot a ((-1, i) :: ur) i ((-1, i) :: v)
        (Zlcounit a ur i ((-1, i) :: v) f)) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(-1, i)] [(-1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit i) [(-1, i)] *
        gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α (wordAct (act α) v a) [(-1, i)] (Gen.counit i) [] -
      gen k α (wordAct (act α) v a) [(-1, i)] (Gen.lunit i) [] *
        gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [(-1, i)])
    (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))) f
  simp only [map_sub, map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_lcounit, Zgen_unit, Zgen_counit, Zgen_dot, List.reverse_reverse,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, LinearMap.sub_apply,
    Module.End.mul_apply, sub_eq_zero] at h1
  rw [P_Zunit a _ _ _ _ _ (by simp), P_Zlunit a _ _ _ _ _ (by simp)] at h1
  exact h1

/-- Cyclicity of the crossing: the mates of a crossing `τ_ij` under the two dualities are the
same 2-morphism from `F_i F_j` to `F_j F_i`. -/
theorem Zunit_Zunit_Zcross_Zcounit_Zcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I))
    (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zunit a ur j ((-1, i) :: (-1, j) :: v)
        (Zunit a ((-1, j) :: ur) i ((1, j) :: (-1, i) :: (-1, j) :: v)
          (Zcross a ((-1, i) :: (-1, j) :: ur) i j ((-1, i) :: (-1, j) :: v)
            (Zcounit a ((1, j) :: (-1, i) :: (-1, j) :: ur) i ((-1, j) :: v)
              (Zcounit a ((-1, i) :: (-1, j) :: ur) j v f)))) =
      Zlunit a ((-1, j) :: (-1, i) :: ur) i v
        (Zlunit a ((1, i) :: (-1, j) :: (-1, i) :: ur) j ((-1, i) :: v)
          (Zcross a ((-1, j) :: (-1, i) :: ur) i j ((-1, j) :: (-1, i) :: v)
            (Zlcounit a ((-1, i) :: ur) j ((1, i) :: (-1, j) :: (-1, i) :: v)
              (Zlcounit a ur i ((-1, j) :: (-1, i) :: v) f)))) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(-1, i), (-1, j)] [(-1, j), (-1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit j) [(-1, i), (-1, j)] *
          gen k α (wordAct (act α) v a) [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          gen k α (wordAct (act α) v a) [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          gen k α (wordAct (act α) v a) [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          gen k α (wordAct (act α) v a) [(-1, j), (-1, i)] (Gen.counit j) [] -
        gen k α (wordAct (act α) v a) [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k α (wordAct (act α) v a) [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k α (wordAct (act α) v a) [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k α (wordAct (act α) v a) [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [(-1, j), (-1, i)])
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))) f
  simp only [map_sub, map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_lcounit, Zgen_unit, Zgen_counit, Zgen_cross, List.reverse_reverse,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, LinearMap.sub_apply,
    Module.End.mul_apply, sub_eq_zero] at h1
  rw [P_Zunit a _ _ _ _ _ (by simp), P_Zlunit a _ _ _ _ _ (by simp)] at h1
  exact h1

/-- A clockwise bubble with fewer than `⟨h_i, μ⟩ - 1` dots in a region `μ` is zero. -/
theorem ZbubCW_of_lt [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I) {m : ℕ}
    (v : List (Letter I)) (hm : (m : ℤ) < h i (wordAct (act α) v a) - 1) (f : UFam k α R a) :
    ZbubCW a ur i m v f = 0 := by
  have h1 := P_rep_whisk_extendedRel a ur v [] []
    (ρ := bubbleCW k α (wordAct (act α) v a) i m)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))) f
  rw [rep_whisk_bubbleCW k α a _ _ _ _ _ rfl, List.reverse_reverse, ZbubCW_apply,
    List.nil_append, P_Zlunit a _ _ _ _ _ rfl] at h1
  exact h1

/-- A clockwise bubble with `⟨h_i, μ⟩ - 1` dots in a region `μ` is the scalar `c μ i`. -/
theorem ZbubCW_of_eq [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I) {m : ℕ}
    (v : List (Letter I)) (hm : (m : ℤ) = h i (wordAct (act α) v a) - 1) (f : UFam k α R a) :
    ZbubCW a ur i m v f = (c (wordAct (act α) v a) i : k) • P a ur v f := by
  have h1 := P_rep_whisk_extendedRel a ur v [] []
    (ρ := bubbleCW k α (wordAct (act α) v a) i m -
      algebraMap k _ (c (wordAct (act α) v a) i : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))) f
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, rep_whisk_bubbleCW k α a _ _ _ _ _ rfl,
    List.reverse_reverse, LinearMap.sub_apply, map_sub, sub_eq_zero, ZbubCW_apply,
    List.nil_append, P_Zlunit a _ _ _ _ _ rfl, Module.algebraMap_end_apply, map_smul] at h1
  exact h1

/-- A counterclockwise bubble with fewer than `-⟨h_i, μ⟩ - 1` dots in a region `μ` is zero. -/
theorem ZbubCCW_of_lt [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I) {m : ℕ}
    (v : List (Letter I)) (hm : (m : ℤ) < -h i (wordAct (act α) v a) - 1) (f : UFam k α R a) :
    ZbubCCW a ur i m v f = 0 := by
  have h1 := P_rep_whisk_extendedRel a ur v [] []
    (ρ := bubbleCCW k α (wordAct (act α) v a) i m)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))) f
  rw [rep_whisk_bubbleCCW k α a _ _ _ _ _ rfl, List.reverse_reverse, ZbubCCW_apply,
    List.nil_append, P_Zunit a _ _ _ _ _ rfl] at h1
  exact h1

/-- A counterclockwise bubble with `-⟨h_i, μ⟩ - 1` dots in a region `μ` is the scalar
`(c μ i)⁻¹`. -/
theorem ZbubCCW_of_eq [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I) {m : ℕ}
    (v : List (Letter I)) (hm : (m : ℤ) = -h i (wordAct (act α) v a) - 1) (f : UFam k α R a) :
    ZbubCCW a ur i m v f = (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • P a ur v f := by
  have h1 := P_rep_whisk_extendedRel a ur v [] []
    (ρ := bubbleCCW k α (wordAct (act α) v a) i m -
      algebraMap k _ (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))))) f
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes,
    rep_whisk_bubbleCCW k α a _ _ _ _ _ rfl,
    List.reverse_reverse, LinearMap.sub_apply, map_sub, sub_eq_zero, ZbubCCW_apply,
    List.nil_append, P_Zunit a _ _ _ _ _ rfl, Module.algebraMap_end_apply, map_smul] at h1
  exact h1

/-- For `i ≠ j` the sideways crossing `σ'_ij` followed by `σ_ij` is the identity of
`E_i F_j`. -/
theorem Zsigma_Zsigma'_of_ne [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma a ur i j v (Zsigma' a ur i j v f) = P a ur ((1, i) :: (-1, j) :: v) f := by
  have h1 := P_rep_whisk_extendedRel a ur v [(1, i), (-1, j)] [(1, i), (-1, j)]
    (ρ := sigma k α (wordAct (act α) v a) i j * sigma' k α (wordAct (act α) v a) i j - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))) f
  simp only [map_sub, map_mul, map_one, rep_whisk_sigma k α a _ ur.reverse v _ _ rfl,
    rep_whisk_sigma' k α a _ ur.reverse v _ _ rfl, List.reverse_reverse, List.cons_append,
    List.nil_append, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [← h1, P_Zsigma a _ _ _ _ _ _ (by simp)]

/-- For `i ≠ j` the sideways crossing `σ_ij` followed by `σ'_ij` is the identity of
`F_j E_i`. -/
theorem Zsigma'_Zsigma_of_ne [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) {i j : I}
    (hij : i ≠ j)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ur i j v (Zsigma a ur i j v f) = P a ur ((-1, j) :: (1, i) :: v) f := by
  have h1 := P_rep_whisk_extendedRel a ur v [(-1, j), (1, i)] [(-1, j), (1, i)]
    (ρ := sigma' k α (wordAct (act α) v a) i j * sigma k α (wordAct (act α) v a) i j - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))) f
  simp only [map_sub, map_mul, map_one, rep_whisk_sigma k α a _ ur.reverse v _ _ rfl,
    rep_whisk_sigma' k α a _ ur.reverse v _ _ rfl, List.reverse_reverse, List.cons_append,
    List.nil_append, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
    sub_eq_zero] at h1
  rw [← h1, Zsigma'_apply, P_Zlunit a _ _ _ _ _ (by simp)]

/-- The right curl on a strand `E_i` with the weight `μ` on its right:
`(E_i η') ; (τ_ii F_i) ; (E_i ε) = -∑_f x^(-⟨h_i, μ⟩ - f) ; (E_i [f]⁺)`, the sum over the
degrees `f ≤ -⟨h_i, μ⟩` of the clockwise bubbles on the right of the strand. -/
theorem Zlunit_Zcross_Zcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
        (Zcounit a ((1, i) :: ur) i v f)) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
        (Zdot a ur i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - g))
          (ZcwBub h c a ((1, i) :: ur) i g v f) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(1, i)] [(1, i)]
    (ρ := gen k α (wordAct (act α) v a) [(1, i)] (Gen.lunit i) [] *
          gen k α (wordAct (act α) v a) [] (Gen.cross i i) [(-1, i)] *
          gen k α (wordAct (act α) v a) [(1, i)] (Gen.counit i) [] +
        ∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
          gen k α (wordAct (act α) v a) [] (Gen.dot i) [] ^
              ((1 - h i (wordAct (act α) v a)).toNat - 1 - g) *
            whisk k [(1, i)] [] (cwBubble k α h c (wordAct (act α) v a) i g))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))) f
  simp only [map_add, map_mul, map_sum, map_pow, whisk_whisk,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_counit, Zgen_cross, Zgen_dot, List.reverse_reverse,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, LinearMap.add_apply,
    LinearMap.sum_apply, Module.End.mul_apply] at h1
  have e : ∀ g : ℕ, P a ur ((1, i) :: v)
      ((Zdot a ur i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - g))
        (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
          (whisk k (ur.reverse ++ [(1, i)]) v (cwBubble k α h c (wordAct (act α) v a) i g)) f)) =
      (Zdot a ur i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - g))
        (ZcwBub h c a ((1, i) :: ur) i g v f) := fun g => by
    rw [P_Zdot_pow a _ _ _ _ _ (by simp),
      P_rep_whisk_cwBubble a ((1, i) :: ur) ur i g _ v _ (by simp) (by simp)]
  rw [P_Zlunit a _ _ _ _ _ (by simp)] at h1
  simp only [e] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The left curl on a strand `E_i` with the weight `μ` on its right and `μ' = μ + α_i` on its
left: `(η E_i) ; (F_i τ_ii) ; (ε' E_i) = ∑_g ([g]⁻ E_i) ; x^(⟨h_i, μ'⟩ - g)`, the sum over the
degrees `g ≤ ⟨h_i, μ'⟩` of the counterclockwise bubbles on the left of the strand. -/
theorem Zunit_Zcross_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zunit a ur i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
        (Zlcounit a ur i ((1, i) :: v) f)) =
      ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
        ZccwBub h c a ur i g ((1, i) :: v)
          ((Zdot a ur i v ^ ((h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 1 - g)) f) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(1, i)] [(1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.unit i) [(1, i)] *
          gen k α (wordAct (act α) v a) [(-1, i)] (Gen.cross i i) [] *
          gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) (wordAct (act α) v a)) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) (wordAct (act α) v a)) i g) *
            gen k α (wordAct (act α) v a) [] (Gen.dot i) [] ^
              ((h i (act α (1, i) (wordAct (act α) v a)) + 1).toNat - 1 - g))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))) f
  simp only [map_sub, map_mul, map_sum, map_pow, whisk_whisk,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_unit, Zgen_lcounit, Zgen_cross, Zgen_dot, List.reverse_reverse,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, sub_eq_zero] at h1
  rw [P_Zunit a _ _ _ _ _ (by simp)] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun g _ =>
    P_rep_whisk_ccwBubble a ur ur i g _ ((1, i) :: v) _ rfl rfl _

/-- The decomposition of `E_i F_i` over a weight `μ` with `d = ⟨h_i, μ⟩`:
`1 + σ_ii ; σ'_ii = ∑_{f₁ + f₂ + f₃ = d - 1} x^f₁ ; ε ; [f₂]⁻ ; η' ; x^f₃`. -/
theorem P_add_Zsigma_Zsigma' [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    P a ur ((1, i) :: (-1, i) :: v) f + Zsigma a ur i i v (Zsigma' a ur i i v f) =
      ∑ f₁ ∈ Finset.range (h i (wordAct (act α) v a)).toNat,
        ∑ f₂ ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - f₁),
          (Zdot a ur i ((-1, i) :: v) ^ f₁) (Zcounit a ur i v (ZccwBub h c a ur i f₂ v
            (Zlunit a ur i v ((Zdot a ur i ((-1, i) :: v) ^
              ((h i (wordAct (act α) v a)).toNat - 1 - f₁ - f₂)) f)))) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(1, i), (-1, i)] [(1, i), (-1, i)]
    (ρ := 1 + sigma k α (wordAct (act α) v a) i i * sigma' k α (wordAct (act α) v a) i i -
        ∑ f₁ ∈ Finset.range (h i (wordAct (act α) v a)).toNat,
          ∑ f₂ ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - f₁),
            gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^ f₁ *
              gen k α (wordAct (act α) v a) [] (Gen.counit i) [] *
              ccwBubble k α h c (wordAct (act α) v a) i f₂ *
              gen k α (wordAct (act α) v a) [] (Gen.lunit i) [] *
              gen k α (wordAct (act α) v a) [] (Gen.dot i) [(-1, i)] ^
                ((h i (wordAct (act α) v a)).toNat - 1 - f₁ - f₂))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))) f
  simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow,
    rep_whisk_sigma k α a _ ur.reverse v _ _ rfl, rep_whisk_sigma' k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_lunit, Zgen_counit, Zgen_dot, List.reverse_reverse,
    List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, sub_eq_zero] at h1
  rw [P_Zsigma a _ _ _ _ _ _ (by simp)] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ => ?_
  rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zcounit a _ _ _ _ _ (by simp),
    ← Zcounit_P a ur ur i v v rfl, P_rep_whisk_ccwBubble a ur ur i f₂ _ v v rfl rfl]

/-- The decomposition of `F_i E_i` over a weight `μ` with `d = ⟨h_i, μ⟩`:
`1 + σ'_ii ; σ_ii = ∑_{g₁ + g₂ + g₃ = -d - 1} x^g₁ ; ε' ; [g₂]⁺ ; η ; x^g₃`. -/
theorem P_add_Zsigma'_Zsigma [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    P a ur ((-1, i) :: (1, i) :: v) f + Zsigma' a ur i i v (Zsigma a ur i i v f) =
      ∑ g₁ ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
        ∑ g₂ ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - g₁),
          (Zdot a ((-1, i) :: ur) i v ^ g₁) (Zlcounit a ur i v (ZcwBub h c a ur i g₂ v
            (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^
              ((-h i (wordAct (act α) v a)).toNat - 1 - g₁ - g₂)) f)))) := by
  have h1 := P_rep_whisk_extendedRel a ur v [(-1, i), (1, i)] [(-1, i), (1, i)]
    (ρ := 1 + sigma' k α (wordAct (act α) v a) i i * sigma k α (wordAct (act α) v a) i i -
        ∑ g₁ ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
          ∑ g₂ ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - g₁),
            gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^ g₁ *
              gen k α (wordAct (act α) v a) [] (Gen.lcounit i) [] *
              cwBubble k α h c (wordAct (act α) v a) i g₂ *
              gen k α (wordAct (act α) v a) [] (Gen.unit i) [] *
              gen k α (wordAct (act α) v a) [(-1, i)] (Gen.dot i) [] ^
                ((-h i (wordAct (act α) v a)).toNat - 1 - g₁ - g₂))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (⟨i, rfl, rfl, rfl⟩)))))))))))))) f
  simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow,
    rep_whisk_sigma k α a _ ur.reverse v _ _ rfl, rep_whisk_sigma' k α a _ ur.reverse v _ _ rfl,
    rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl,
    Zgen_unit, Zgen_lcounit, Zgen_dot, List.reverse_reverse, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Module.End.one_apply, sub_eq_zero] at h1
  rw [Zsigma'_apply, P_Zlunit a _ _ _ _ _ (by simp), ← Zsigma'_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
  rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zlcounit a _ _ _ _ _ (by simp),
    ← Zlcounit_P a ur ur i v v rfl, P_rep_whisk_cwBubble a ur ur i g₂ _ v v rfl rfl]

end Relations

end KacMoody
