/-
The contraction of the string next to a Rickard complex, as 2-morphisms.
-/
import Canon.Lemmas.FoamCategories.Invariance.StringCalculus
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Composites of cups and caps between two blocks, as operators

A cup between two blocks of strands composed with a cap is the idempotent of the divided powers as
soon as the operators of the two diagrams say so (`FoamCat.cupCell_capCell_eq_divIdem`,
`FoamCat.cupCell_capCell_add_eq_divIdem`).  In these operators the idempotents and the cup are
those of `FoamCat.StringData`.

## Main results

* `FoamCat.diagOp_cupDiagram`, `FoamCat.cupCell_capCell_eq_divIdem`,
  `FoamCat.cupCell_capCell_add_eq_divIdem`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

section Words

variable {A : Type*} [Ring A] {k : Type*} [CommRing k] [Algebra k A]

/-- The word that drags the first strand away, as a product of a list. -/
theorem prod_map_range_eq_nilCycUp (T : ℕ → A) (j : ℕ) :
    ((List.range j).map T).prod = nilCycUp T j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, nilCycUp_succ]
    simp

/-- The word that drags the first strand away, for rescaled crossings. -/
theorem nilCycUp_smul (r : k) (T : ℕ → A) (j : ℕ) :
    nilCycUp (fun a => r • T a) j = r ^ j • nilCycUp T j := by
  induction j with
  | zero => simp [nilCycUp]
  | succ j ih => rw [nilCycUp_succ, nilCycUp_succ, ih, smul_mul_smul_comm, pow_succ]

/-- The longest word read as the descending list of the words that drag first strands away, with
rescaled crossings, is the longest word of the nilHecke relations up to the idempotent. -/
theorem mul_listLong_eq {e : A} {X T Z : ℕ → A} {n : ℕ} (h : IsNilHeckeAt e X T n) (r : k)
    (hZ : ∀ a, T a = r • Z a) {m : ℕ} (hm : m ≤ n) :
    e * (r ^ m.choose 2 • ((List.range m).reverse.map fun j =>
      ((List.range j).map Z).prod).prod) = e * nilLong T m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nilLong_succ_eq_cycUp_mul h hm]
    have hT : T = fun a => r • Z a := funext hZ
    have hc : e * nilCycUp T m = nilCycUp T m * e := (h.isCut_nilCycUp (by omega)).comm
    have e1 : r ^ (m + 1).choose 2 • ((List.range (m + 1)).reverse.map fun j =>
        ((List.range j).map Z).prod).prod =
        nilCycUp T m * (r ^ m.choose 2 • ((List.range m).reverse.map fun j =>
          ((List.range j).map Z).prod).prod) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, prod_map_range_eq_nilCycUp, hT, nilCycUp_smul,
        smul_mul_smul_comm, Nat.choose_succ_succ', Nat.choose_one_right, pow_add]
    rw [e1, ← mul_assoc, hc, mul_assoc, ih (by omega), ← mul_assoc, ← hc, mul_assoc]

/-- The staircase as the product of a list of powers of the dots. -/
theorem listStair_eq {e : A} {X T : ℕ → A} {n : ℕ} (h : IsNilHeckeAt e X T n) :
    ((List.range n).map fun r => X r ^ (n - 1 - r)).prod = nilStair X n :=
  (nilStair_eq_prod X n h.dot_comm n le_rfl).symm

end Words

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The operator of a product of diagrams of blocks. -/
theorem blockOp_list_prod (a : X) (ur v : List (Letter I))
    (l : List (PreCell k (Letter I) (Gen I X (LeftGen I X)))) :
    blockOp α R a ur v l.prod = (l.map (blockOp α R a ur v)).prod :=
  map_list_prod ((rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a).comp
    (whisk k ur.reverse v)) l

/-- The operator of a power of the diagram of a block. -/
theorem blockOp_pow (a : X) (ur v : List (Letter I))
    (p : PreCell k (Letter I) (Gen I X (LeftGen I X))) (m : ℕ) :
    blockOp α R a ur v (p ^ m) = blockOp α R a ur v p ^ m :=
  map_pow ((rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a).comp
    (whisk k ur.reverse v)) p m

variable (α R) in
/-- The operator of a diagram. -/
noncomputable def diagOp (a : X) (p : PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    Module.End k (UFam k α R a) :=
  rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p

variable (a : X) (i : I) (l r q : ℕ)

/-- The operator of the signed longest crossing of the strands `F_i`. -/
theorem P_mul_diagOp_signedLong_left [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (stringOps α R a i l r).P q *
        diagOp α R a (signedLong k α a (-1) i (l + q) [] (List.replicate (r + q) (1, i))) =
      (stringOps α R a i l r).P q * nilLong ((stringOps α R a i l r).T q) (l + q) := by
  have hS := (isStringData_stringOps R (α := α) a i l r hQ0).left q
  have hop : diagOp α R a (signedLong k α a (-1) i (l + q) [] (List.replicate (r + q) (1, i))) =
      (-1 : k) ^ (l + q).choose 2 • ((List.range (l + q)).reverse.map fun j =>
        ((List.range j).map fun x => ZcrossF a (List.replicate x (-1, i)) i i
          (List.replicate (l + q - 2 - x) (-1, i) ++
            List.replicate (r + q) (1, i))).prod).prod := by
    have e := whisk_longCross (k := k) (α := α) (Ex := LeftGen I X) (lam := a) (-1) i (l + q) []
      (List.replicate (r + q) (1, i)) [] [] rfl
    simp only [List.nil_append] at e
    rw [diagOp, signedLong, if_neg (by decide), map_smul, ← e]
    change _ • blockOp α R a [] (List.replicate (r + q) (1, i))
      (KacMoody.longCross k α _ (-1) i (l + q) [] []) = _
    rw [KacMoody.longCross, blockOp_list_prod, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [Function.comp_apply, blockOp_strandCross_down]
    simp
  rw [hop]
  exact mul_listLong_eq hS (-1 : k) (fun r => by
    ext f : 1
    simp [stringOps]) le_rfl

/-- The operator of the longest crossing of the strands `E_i`. -/
theorem P_mul_diagOp_signedLong_right [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (stringOps α R a i l r).P q *
        diagOp α R a (signedLong k α a 1 i (r + q) (List.replicate (l + q) (-1, i)) []) =
      (stringOps α R a i l r).P q * nilLong ((stringOps α R a i l r).U q) (r + q) := by
  have hS := (isStringData_stringOps R (α := α) a i l r hQ0).right q
  have hop : diagOp α R a (signedLong k α a 1 i (r + q) (List.replicate (l + q) (-1, i)) []) =
      (1 : k) ^ (r + q).choose 2 • ((List.range (r + q)).reverse.map fun j =>
        ((List.range j).map ((stringOps α R a i l r).U q)).prod).prod := by
    have e := whisk_longCross (k := k) (α := α) (Ex := LeftGen I X) (lam := a) 1 i (r + q)
      (List.replicate (l + q) (-1, i)) [] [] [] rfl
    simp only [List.append_nil] at e
    rw [diagOp, signedLong, if_pos rfl, one_smul, one_pow, one_smul, ← e]
    rw [show List.replicate (l + q) ((-1 : ℤˣ), i) =
      (List.replicate (l + q) ((-1 : ℤˣ), i)).reverse from List.reverse_replicate.symm]
    change blockOp α R a (List.replicate (l + q) (-1, i)) []
      (KacMoody.longCross k α _ 1 i (r + q) [] []) = _
    rw [KacMoody.longCross, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, blockOp_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    rw [Function.comp_apply, blockOp_strandCross_up]
    simp [stringOps]
  rw [hop]
  exact mul_listLong_eq hS (1 : k) (fun r => (one_smul k _).symm) le_rfl

/-- The operator of the staircase of the strands `F_i`. -/
theorem diagOp_stairDots_left [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    diagOp α R a (KacMoody.stairDots k α a (-1) i (l + q) [] (List.replicate (r + q) (1, i))) =
      nilStair ((stringOps α R a i l r).X q) (l + q) := by
  rw [← listStair_eq ((isStringData_stringOps R (α := α) a i l r hQ0).left q)]
  have e := whisk_stairDots (k := k) (α := α) (Ex := LeftGen I X) (lam := a) (-1) i (l + q) []
    (List.replicate (r + q) (1, i)) [] [] rfl
  simp only [List.nil_append] at e
  rw [diagOp, ← e]
  change blockOp α R a [] (List.replicate (r + q) (1, i))
    (KacMoody.stairDots k α _ (-1) i (l + q) [] []) = _
  rw [KacMoody.stairDots, blockOp_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [Function.comp_apply, blockOp_pow, blockOp_strandDot_down]
  simp [stringOps]

/-- The operator of the staircase of the strands `E_i`. -/
theorem diagOp_stairDots_right [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    diagOp α R a (KacMoody.stairDots k α a 1 i (r + q) (List.replicate (l + q) (-1, i)) []) =
      nilStair ((stringOps α R a i l r).Y q) (r + q) := by
  rw [← listStair_eq ((isStringData_stringOps R (α := α) a i l r hQ0).right q)]
  have e := whisk_stairDots (k := k) (α := α) (Ex := LeftGen I X) (lam := a) 1 i (r + q)
    (List.replicate (l + q) (-1, i)) [] [] [] rfl
  simp only [List.append_nil] at e
  rw [diagOp, ← e]
  rw [show List.replicate (l + q) ((-1 : ℤˣ), i) =
    (List.replicate (l + q) ((-1 : ℤˣ), i)).reverse from List.reverse_replicate.symm]
  change blockOp α R a (List.replicate (l + q) (-1, i)) []
    (KacMoody.stairDots k α _ 1 i (r + q) [] []) = _
  rw [KacMoody.stairDots, blockOp_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [Function.comp_apply, blockOp_pow, blockOp_strandDot_up]
  simp [stringOps]

/-- The operator of the idempotent of two blocks. -/
theorem P_mul_diagOp_seqIdem [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    (stringOps α R a i l r).P q *
        diagOp α R a (seqIdem k α a (twoBlock (-1) i (l + q) (r + q)) []) =
      (stringOps α R a i l r).idem l r q := by
  have hS := isStringData_stringOps R (α := α) a i l r hQ0
  have cT : Commute ((stringOps α R a i l r).P q)
      (nilLong ((stringOps α R a i l r).T q) (l + q)) :=
    (hS.left q).nilLong_comm le_rfl
  have cX : Commute ((stringOps α R a i l r).P q)
      (nilStair ((stringOps α R a i l r).X q) (l + q)) :=
    ((hS.left q).isCut_nilStair le_rfl).comm
  rw [seqIdem_twoBlock, blockIdem_eq_signedLong_mul, blockIdem_eq_signedLong_mul, neg_neg,
    StringData.idem, StringData.long, StringData.stair]
  have eX := diagOp_stairDots_left (R := R) (α := α) a i l r q hQ0
  have eY := diagOp_stairDots_right (R := R) (α := α) a i l r q hQ0
  have eT := P_mul_diagOp_signedLong_left (R := R) (α := α) a i l r q hQ0
  have eU := P_mul_diagOp_signedLong_right (R := R) (α := α) a i l r q hQ0
  simp only [diagOp, map_mul] at eX eY eT eU ⊢
  rw [eX, eY]
  generalize rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (signedLong k α a (-1) i (l + q) [] (List.replicate (r + q) (1, i))) = L at eT ⊢
  generalize rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (signedLong k α a 1 i (r + q) (List.replicate (l + q) (-1, i)) []) = M at eU ⊢
  simp only [← mul_assoc]
  rw [eT, cT.eq, mul_assoc (nilLong _ _) _ (nilStair _ _), cX.eq, ← mul_assoc,
    mul_assoc _ ((stringOps α R a i l r).P q) M, eU]
  simp only [mul_assoc, cX.symm.left_comm, cT.symm.left_comm, (hS.commute_long_stair q).left_comm]

/-- The operator of the cup between the two blocks. -/
theorem diagOp_cupDiagram :
    diagOp α R a (cupDiagram k α a (-1) i (l + q) (r + q)) = (stringOps α R a i l r).cup q := by
  have e := rep_whisk_gen (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a a [] [] (List.replicate (l + q) ((-1 : ℤˣ), i))
    (List.replicate (r + q) ((1 : ℤˣ), i)) (Gen.unit i) rfl
  simp only [whisk_nil, List.reverse_nil, List.append_nil, List.reverse_replicate] at e
  simp only [diagOp, cupDiagram, cupGen, neg_neg, show ¬((-1 : ℤˣ) = 1) by decide, if_false]
  exact e

/-- The idempotent of the divided powers only sees its word. -/
theorem idem_mul_proj {A : Type*} [Ring A] {S : StringData A} {l r : ℕ} (hS : IsStringData S l r)
    (q : ℕ) : S.idem l r q * S.P q = S.idem l r q := by
  have c₁ : Commute (S.P q) (nilLong (S.T q) (l + q)) := (hS.left q).nilLong_comm le_rfl
  have c₂ : Commute (S.P q) (nilLong (S.U q) (r + q)) := (hS.right q).nilLong_comm le_rfl
  have c₃ : Commute (S.P q) (nilStair (S.X q) (l + q)) := ((hS.left q).isCut_nilStair le_rfl).comm
  have c₄ : Commute (S.P q) (nilStair (S.Y q) (r + q)) :=
    ((hS.right q).isCut_nilStair le_rfl).comm
  rw [StringData.idem, StringData.long, StringData.stair]
  simp only [mul_assoc, ← c₄.eq, c₃.symm.left_comm, c₂.symm.left_comm, c₁.symm.left_comm]
  rw [← mul_assoc (S.P q) (S.P q), (hS.left q).idem]

/-- The map back only sees the word of the smaller blocks. -/
theorem fall_mul_proj {A : Type*} [Ring A] {S : StringData A} {l r : ℕ} (hS : IsStringData S l r)
    (q : ℕ) : S.fall l r q * S.P q = S.fall l r q := by
  conv_lhs => rw [← hS.fall_mul_idem q, mul_assoc, idem_mul_proj hS q, hS.fall_mul_idem q]

/-- Operators that give the idempotents, the cup and the map back after the projections compose to
the differential followed by the map back. -/
theorem proj_mul_eq_rise_mul_fall {A : Type*} [Ring A] {S : StringData A} {l r : ℕ}
    (hS : IsStringData S l r) (q : ℕ) {e e' u d : A} (he : S.P q * e = S.idem l r q)
    (he' : S.P (q + 1) * e' = S.idem l r (q + 1)) (hu : u = S.cup q)
    (hd : S.P (q + 1) * d = S.fall l r q) :
    S.P q * (e * (u * (e' * (d * e)))) = S.rise l r q * S.fall l r q := by
  have eF : S.fall l r q * e = S.fall l r q := by
    conv_lhs => rw [← fall_mul_proj hS q, mul_assoc, he, hS.fall_mul_idem q]
  rw [← mul_assoc (S.P q), he, hu]
  conv_lhs => rw [← hS.cup_proj q, mul_assoc (S.cup q), ← mul_assoc (S.P (q + 1)), he',
    ← idem_mul_proj hS (q + 1), mul_assoc _ (S.P (q + 1)), ← mul_assoc (S.P (q + 1)), hd, eF]
  rw [StringData.rise, mul_assoc, mul_assoc]

/-- Operators that give the idempotents, the cup and the map back after the projections compose to
the map back followed by the differential. -/
theorem proj_mul_eq_fall_mul_rise {A : Type*} [Ring A] {S : StringData A} {l r : ℕ}
    (hS : IsStringData S l r) (q : ℕ) {e e' u d : A} (he : S.P q * e = S.idem l r q)
    (he' : S.P (q + 1) * e' = S.idem l r (q + 1)) (hu : u = S.cup q)
    (hd : S.P (q + 1) * d = S.fall l r q) :
    S.P (q + 1) * (e' * (d * (e * (u * e')))) = S.fall l r q * S.rise l r q := by
  rw [← mul_assoc (S.P (q + 1)), he', hu]
  conv_lhs => rw [← idem_mul_proj hS (q + 1), mul_assoc _ (S.P (q + 1)),
    ← mul_assoc (S.P (q + 1)), hd, ← mul_assoc, hS.idem_mul_fall q,
    ← fall_mul_proj hS q, mul_assoc _ (S.P q), ← mul_assoc (S.P q), he, ← hS.cup_proj q,
    mul_assoc (S.cup q), he', ← mul_assoc, hS.fall_mul_idem q]
  rw [StringData.rise]
  simp only [← mul_assoc]
  rw [hS.fall_mul_idem q]

/-- A span of diagrams whose operator, projected onto the word where it starts, vanishes is a
relation. -/
theorem mem_ideal_of_P_mul_diagOp {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y)
    (hzero : (P a [] x * diagOp α R a m : Module.End k (UFam k α R a)) = 0) :
    m ∈ ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a x y :=
  (mem_ideal_iff_wordProj_rep hm).2 fun f => LinearMap.congr_fun hzero f

section Criterion

variable {mu : X} (ε : ℤˣ) {j : I}

/-- The cap diagrams times a scalar, in the spans between the words of the blocks. -/
theorem smul_capDiagram_mem_cells_twoBlock (m m' : ℕ) (z : k) :
    z • capDiagram k α a ε j m m' ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a (plainWord (twoBlock ε j (m + 1) (m' + 1)))
      (plainWord (twoBlock ε j m m')) := by
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact Submodule.smul_mem _ _ (capDiagram_mem_cells a ε j m m')

/-- The cup diagrams, in the spans between the words of the blocks. -/
theorem cupDiagram_mem_cells_twoBlock (m m' : ℕ) :
    cupDiagram k α a ε j m m' ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a (plainWord (twoBlock ε j m m'))
      (plainWord (twoBlock ε j (m + 1) (m' + 1))) := by
  rw [plainWord_twoBlock, plainWord_twoBlock]
  exact cupDiagram_mem_cells a ε j m m'

/-- The idempotent of two blocks, in the spans at the word of the blocks. -/
theorem seqIdem_mem_cells_twoBlock (m m' : ℕ) :
    seqIdem k α a (twoBlock ε j m m') [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a (plainWord (twoBlock ε j m m'))
      (plainWord (twoBlock ε j m m')) := by
  simpa using seqIdem_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a (twoBlock ε j m m') []

/-- A cup and a cap between divided powers compose to the identity of the divided powers as soon
as their operators do. -/
theorem cupCell_capCell_eq_divIdem {m m' : ℕ} (z : k)
    (hw₀ : a + QuantumGroup.Udot.wtDiv α (twoBlock ε j m m') = mu)
    (hw₁ : a + QuantumGroup.Udot.wtDiv α (twoBlock ε j (m + 1) (m' + 1)) = mu)
    (key : (P a [] (plainWord (twoBlock ε j m m')) *
        (diagOp α R a (seqIdem k α a (twoBlock ε j m m') []) *
          (diagOp α R a (cupDiagram k α a ε j m m') *
          (diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) []) *
          (z • diagOp α R a (capDiagram k α a ε j m m') *
          diagOp α R a (seqIdem k α a (twoBlock ε j m m') []))))) :
          Module.End k (UFam k α R a)) =
      P a [] (plainWord (twoBlock ε j m m')) *
        diagOp α R a (seqIdem k α a (twoBlock ε j m m') [])) :
    divIdem _ a mu hw₀ ≫
      (cupCell (R := R) (k := k) (a := m) (b := m') hw₀ hw₁ ≫ divIdem _ a mu hw₁ ≫
        (z • capCell (R := R) (k := k) (a := m) (b := m') hw₁ hw₀) ≫ divIdem _ a mu hw₀) =
      divIdem _ a mu hw₀ := by
  unfold KacMoody.divIdem cupCell capCell
  simp only [← cell_smul, cell_comp_cell]
  refine cell_eq_cell_iff.2 (mem_ideal_of_P_mul_diagOp a
    (x := plainWord (twoBlock ε j m m')) (y := plainWord (twoBlock ε j m m'))
    (sub_mem (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε m m')
      (mul_mem_cells (cupDiagram_mem_cells_twoBlock a ε m m')
        (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1))
          (mul_mem_cells (smul_capDiagram_mem_cells_twoBlock a ε m m' z)
            (seqIdem_mem_cells_twoBlock a ε m m')))))
      (seqIdem_mem_cells_twoBlock a ε m m')) ?_)
  simp only [diagOp] at key ⊢
  simp only [map_sub, map_mul, map_smul, mul_sub, key, sub_self]

/-- Cups and caps around divided powers contract them as soon as their operators do. -/
theorem cupCell_capCell_add_eq_divIdem {m m' : ℕ} (z z' : k)
    (hw₀ : a + QuantumGroup.Udot.wtDiv α (twoBlock ε j m m') = mu)
    (hw₁ : a + QuantumGroup.Udot.wtDiv α (twoBlock ε j (m + 1) (m' + 1)) = mu)
    (hw₂ : a + QuantumGroup.Udot.wtDiv α (twoBlock ε j (m + 1 + 1) (m' + 1 + 1)) = mu)
    (key : (P a [] (plainWord (twoBlock ε j (m + 1) (m' + 1))) *
        (diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) []) *
          (diagOp α R a (cupDiagram k α a ε j (m + 1) (m' + 1)) *
          (diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1 + 1) (m' + 1 + 1)) []) *
          (z' • diagOp α R a (capDiagram k α a ε j (m + 1) (m' + 1)) *
          diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) []))))) +
        P a [] (plainWord (twoBlock ε j (m + 1) (m' + 1))) *
        (diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) []) *
          (z • diagOp α R a (capDiagram k α a ε j m m') *
          (diagOp α R a (seqIdem k α a (twoBlock ε j m m') []) *
          (diagOp α R a (cupDiagram k α a ε j m m') *
          diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) []))))) :
          Module.End k (UFam k α R a)) =
      P a [] (plainWord (twoBlock ε j (m + 1) (m' + 1))) *
        diagOp α R a (seqIdem k α a (twoBlock ε j (m + 1) (m' + 1)) [])) :
    divIdem _ a mu hw₁ ≫
        (cupCell (R := R) (k := k) (a := m + 1) (b := m' + 1) hw₁ hw₂ ≫ divIdem _ a mu hw₂ ≫
          (z' • capCell (R := R) (k := k) (a := m + 1) (b := m' + 1) hw₂ hw₁) ≫
            divIdem _ a mu hw₁) +
      divIdem _ a mu hw₁ ≫
        ((z • capCell (R := R) (k := k) (a := m) (b := m') hw₁ hw₀) ≫
          divIdem _ a mu hw₀ ≫ cupCell (R := R) (k := k) (a := m) (b := m') hw₀ hw₁ ≫
            divIdem _ a mu hw₁) =
      divIdem _ a mu hw₁ := by
  unfold KacMoody.divIdem cupCell capCell
  simp only [← cell_smul, cell_comp_cell, ← cell_add]
  refine cell_eq_cell_iff.2 (mem_ideal_of_P_mul_diagOp a
    (x := plainWord (twoBlock ε j (m + 1) (m' + 1)))
    (y := plainWord (twoBlock ε j (m + 1) (m' + 1)))
    (sub_mem (add_mem
      (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1))
        (mul_mem_cells (cupDiagram_mem_cells_twoBlock a ε (m + 1) (m' + 1))
          (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε (m + 1 + 1) (m' + 1 + 1))
            (mul_mem_cells (smul_capDiagram_mem_cells_twoBlock a ε (m + 1) (m' + 1) z')
              (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1))))))
      (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1))
        (mul_mem_cells (smul_capDiagram_mem_cells_twoBlock a ε m m' z)
          (mul_mem_cells (seqIdem_mem_cells_twoBlock a ε m m')
            (mul_mem_cells (cupDiagram_mem_cells_twoBlock a ε m m')
              (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1)))))))
      (seqIdem_mem_cells_twoBlock a ε (m + 1) (m' + 1))) ?_)
  simp only [diagOp] at key ⊢
  simp only [map_sub, map_add, map_mul, map_smul, mul_sub, mul_add, key, sub_self]

end Criterion

section Cells

variable [HasCoreRel α Q R] [HasLeftRel α h Q c R] {mu : X}

end Cells

end FoamCat
