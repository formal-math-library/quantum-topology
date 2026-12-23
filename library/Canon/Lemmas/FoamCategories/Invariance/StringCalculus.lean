/-
Blocks of parallel strands in the operator calculus of the Kac–Moody 2-categories.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedLcounit
import Canon.Lemmas.FoamCategories.Invariance.LoopNilHecke
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# Blocks of parallel strands as operators

The relations that hold between 2-endomorphisms of a 1-morphism hold between the operators of
their diagrams with words written around them, up to the projection onto the word of the
1-morphism (`FoamCat.P_mul_rep_whisk_eq`).  In particular the dots and crossings of a block of
parallel strands of one sign and colour satisfy, as operators, the nilHecke relations up to that
projection (`FoamCat.isNilHeckeAt_blockDown`, `FoamCat.isNilHeckeAt_blockUp`).  The operators of
the strands `F_i ^ (l + q)` and
`E_i ^ (r + q)` side by side, with the cups and caps between the two blocks, form a string in the
sense
of `FoamCat.IsStringData` (`FoamCat.isStringData_stringOps`).

## Main results

* `FoamCat.P_mul_rep_whisk_eq`, `FoamCat.isNilHeckeAt_blockDown`,
  `FoamCat.isNilHeckeAt_blockUp`, `FoamCat.isStringData_stringOps`.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- Two spans of diagrams with the same 2-endomorphism have, with words written around them, the
same operator after the projection onto their word. -/
theorem P_mul_rep_whisk_eq {b d : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R} (f : b ⟶ d) (a : X) (ur v w : List (Letter I))
    (hv : wordAct (act α) v a = b.as) (hw : f.1 = w)
    {m m' : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as f.1 f.1)
    (hm' : m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      b.as f.1 f.1)
    (e : toEnd f m = toEnd f m') :
    (P a ur (w ++ v) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v m) : Module.End k (UFam k α R a)) =
      P a ur (w ++ v) * rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v m') := by
  rw [toEnd_of_mem f hm, toEnd_of_mem f hm'] at e
  ext g : 1
  have h0 := wordProj_rep_whisk_eq_zero ur.reverse v hv (cell_eq_cell_iff.1 e) g
  rw [map_sub, map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero, List.append_assoc, hw] at h0
  exact h0

variable (α R) in
/-- The operator of the diagram `m` of a block with the words `ur.reverse` and `v` written around
it. -/
noncomputable def blockOp (a : X) (ur v : List (Letter I))
    (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) : Module.End k (UFam k α R a) :=
  rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
    (whisk k ur.reverse v m)

/-- The nilHecke relations between 2-endomorphisms given by spans of diagrams hold, up to the
projection, between the operators of these spans that see only their word. -/
theorem isNilHeckeAt_of_toEnd {b d : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R} (f : b ⟶ d) (a : X) (ur v w : List (Letter I))
    (hv : wordAct (act α) v a = b.as) (hw : f.1 = w) (m : ℕ)
    (x t : ℕ → PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hx : ∀ r, r < m → x r ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) b.as f.1 f.1)
    (ht : ∀ r, r + 1 < m → t r ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) b.as f.1 f.1)
    (hN : IsNilHecke (fun r => toEnd f (x r)) (fun r => toEnd f (t r)) m)
    (hxP : ∀ r, r < m → P a ur (w ++ v) * blockOp α R a ur v (x r) = blockOp α R a ur v (x r))
    (hPx : ∀ r, r < m → blockOp α R a ur v (x r) * P a ur (w ++ v) = blockOp α R a ur v (x r))
    (htP : ∀ r, r + 1 < m →
      P a ur (w ++ v) * blockOp α R a ur v (t r) = blockOp α R a ur v (t r))
    (hPt : ∀ r, r + 1 < m →
      blockOp α R a ur v (t r) * P a ur (w ++ v) = blockOp α R a ur v (t r)) :
    IsNilHeckeAt (P a ur (w ++ v) : Module.End k (UFam k α R a))
      (fun r => blockOp α R a ur v (x r)) (fun r => blockOp α R a ur v (t r)) m := by
  have hone : (1 : PreCell k (Letter I) (Gen I X (LeftGen I X))) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as f.1 f.1 := one_mem_cells _ _
  have hop : ∀ p p', blockOp α R a ur v (p * p') =
      blockOp α R a ur v p * blockOp α R a ur v p' :=
    fun p p' => by rw [blockOp, map_mul, map_mul]; rfl
  have rel : ∀ p p', p ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) b.as f.1 f.1 →
      p' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as f.1 f.1 →
      toEnd f p = toEnd f p' →
      P a ur (w ++ v) * blockOp α R a ur v p = P a ur (w ++ v) * blockOp α R a ur v p' :=
    fun p p' hp hp' e => P_mul_rep_whisk_eq f a ur v w hv hw hp hp' e
  have cut : ∀ (p q p' q' : PreCell k (Letter I) (Gen I X (LeftGen I X))),
      P a ur (w ++ v) * blockOp α R a ur v p = blockOp α R a ur v p →
      P a ur (w ++ v) * blockOp α R a ur v p' = blockOp α R a ur v p' →
      P a ur (w ++ v) * blockOp α R a ur v (p * q) =
        P a ur (w ++ v) * blockOp α R a ur v (p' * q') →
      blockOp α R a ur v p * blockOp α R a ur v q =
        blockOp α R a ur v p' * blockOp α R a ur v q' := by
    intro p q p' q' hp hp' e
    rwa [hop, hop, ← mul_assoc, ← mul_assoc, hp, hp'] at e
  refine
    { idem := by ext g : 1; exact P_P a ur (w ++ v) g
      dot_idem := fun r hr => (hxP r hr).trans (hPx r hr).symm
      cross_idem := fun r hr => (htP r hr).trans (hPt r hr).symm
      dot_comm := fun r s hr hs => cut _ _ _ _ (hxP r hr) (hxP s hs) ?_
      cross_sq := fun r hr => ?_
      cross_comm := fun r s hrs hs => cut _ _ _ _ (htP r (by omega)) (htP s hs) ?_
      cross_dot := fun r s hr hs h1 h2 => cut _ _ _ _ (htP r hr) (hxP s hs) ?_
      cross_dot_lo := fun r hr => ?_
      dot_cross_lo := fun r hr => ?_
      braid := fun r hr => ?_ }
  · refine rel _ _ (mul_mem_cells (hx r hr) (hx s hs)) (mul_mem_cells (hx s hs) (hx r hr)) ?_
    rw [toEnd_mul f (hx r hr) (hx s hs), toEnd_mul f (hx s hs) (hx r hr)]
    exact hN.dot_comm s r hs hr
  · have e := rel _ _ (mul_mem_cells (ht r hr) (ht r hr)) (zero_mem _) (by
      rw [toEnd_mul f (ht r hr) (ht r hr), toEnd_eq_zero_of_mem f (zero_mem _)]
      exact hN.cross_sq r hr)
    rw [hop] at e
    rw [e, blockOp, map_zero, map_zero, mul_zero]
  · refine rel _ _ (mul_mem_cells (ht r (by omega)) (ht s hs))
      (mul_mem_cells (ht s hs) (ht r (by omega))) ?_
    rw [toEnd_mul f (ht r (by omega)) (ht s hs), toEnd_mul f (ht s hs) (ht r (by omega))]
    exact (hN.cross_comm r s hrs hs).symm
  · refine rel _ _ (mul_mem_cells (ht r hr) (hx s hs)) (mul_mem_cells (hx s hs) (ht r hr)) ?_
    rw [toEnd_mul f (ht r hr) (hx s hs), toEnd_mul f (hx s hs) (ht r hr)]
    exact (hN.cross_dot r s hr hs h1 h2).symm
  · have hs : r + 1 < m := hr
    have e := rel _ _ (mul_mem_cells (ht r hr) (hx r (by omega)))
      (add_mem (mul_mem_cells (hx (r + 1) hs) (ht r hr)) hone) (by
        rw [toEnd_mul f (ht r hr) (hx r (by omega)),
          toEnd_add f (mul_mem_cells (hx (r + 1) hs) (ht r hr)) hone,
          toEnd_mul f (hx (r + 1) hs) (ht r hr), toEnd_one]
        exact hN.dot_cross_lo r hr)
    have h1 : blockOp α R a ur v (x (r + 1) * t r + 1) =
        blockOp α R a ur v (x (r + 1)) * blockOp α R a ur v (t r) + 1 := by
      rw [blockOp, map_add, map_add, map_mul, map_mul, map_one, map_one]; rfl
    rwa [hop, h1] at e
  · have hs : r + 1 < m := hr
    have e := rel _ _ (mul_mem_cells (hx r (by omega)) (ht r hr))
      (add_mem (mul_mem_cells (ht r hr) (hx (r + 1) hs)) hone) (by
        rw [toEnd_mul f (hx r (by omega)) (ht r hr),
          toEnd_add f (mul_mem_cells (ht r hr) (hx (r + 1) hs)) hone,
          toEnd_mul f (ht r hr) (hx (r + 1) hs), toEnd_one]
        exact hN.cross_dot_lo r hr)
    have h1 : blockOp α R a ur v (t r * x (r + 1) + 1) =
        blockOp α R a ur v (t r) * blockOp α R a ur v (x (r + 1)) + 1 := by
      rw [blockOp, map_add, map_add, map_mul, map_mul, map_one, map_one]; rfl
    rwa [hop, h1] at e
  · have h₁ : r + 1 < m := by omega
    have e := rel _ _ (mul_mem_cells (mul_mem_cells (ht r h₁) (ht (r + 1) hr)) (ht r h₁))
      (mul_mem_cells (mul_mem_cells (ht (r + 1) hr) (ht r h₁)) (ht (r + 1) hr)) (by
        rw [toEnd_mul f (mul_mem_cells (ht r h₁) (ht (r + 1) hr)) (ht r h₁),
          toEnd_mul f (mul_mem_cells (ht (r + 1) hr) (ht r h₁)) (ht (r + 1) hr),
          toEnd_mul f (ht r h₁) (ht (r + 1) hr), toEnd_mul f (ht (r + 1) hr) (ht r h₁),
          ← mul_assoc, ← mul_assoc]
        exact hN.braid r hr)
    simpa only [hop] using e

section Blocks

variable (a : X) (ur v : List (Letter I)) (i : I)

/-- The operator of a dot on a strand of a block of downward strands. -/
theorem blockOp_strandDot_down (u u' : List (Letter I)) :
    blockOp α R a ur v (strandDot k α (wordAct (act α) v a) (-1) i u u') =
      ZdotF a (u.reverse ++ ur) i (u' ++ v) := by
  rw [strandDot, if_neg (by decide), blockOp]
  simp only [map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.nil_append, List.cons_append, Zgen_unit, Zgen_dot, Zgen_counit]
  rfl

/-- The operator of a crossing of two strands of a block of downward strands. -/
theorem blockOp_strandCross_down (u u' : List (Letter I)) :
    blockOp α R a ur v (strandCross k α (wordAct (act α) v a) (-1) i u u') =
      ZcrossF a (u.reverse ++ ur) i i (u' ++ v) := by
  rw [strandCross, if_neg (by decide), blockOp]
  simp only [map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.nil_append, List.cons_append, Zgen_unit, Zgen_cross, Zgen_counit, ZcrossF, Zsigma,
    mul_assoc]

/-- The operator of a dot on a strand of a block of upward strands. -/
theorem blockOp_strandDot_up (u u' : List (Letter I)) :
    blockOp α R a ur v (strandDot k α (wordAct (act α) v a) 1 i u u') =
      Zdot a (u.reverse ++ ur) i (u' ++ v) := by
  rw [strandDot, if_pos rfl, blockOp, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_dot,
    List.reverse_reverse]

/-- The operator of a crossing of two strands of a block of upward strands. -/
theorem blockOp_strandCross_up (u u' : List (Letter I)) :
    blockOp α R a ur v (strandCross k α (wordAct (act α) v a) 1 i u u') =
      Zcross a (u.reverse ++ ur) i i (u' ++ v) := by
  rw [strandCross, if_pos rfl, blockOp, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_cross,
    List.reverse_reverse]

omit [AddCommGroup X] in
/-- A letter inside a constant word. -/
theorem replicate_split {m r : ℕ} (hr : r < m) (l : Letter I) (v : List (Letter I)) :
    List.replicate m l ++ v = List.replicate r l ++ l :: (List.replicate (m - 1 - r) l ++ v) := by
  rw [← List.cons_append, ← List.replicate_succ, ← List.append_assoc,
    List.replicate_append_replicate]
  congr 2
  omega

omit [AddCommGroup X] in
/-- Two neighbouring letters inside a constant word. -/
theorem replicate_split₂ {m r : ℕ} (hr : r + 1 < m) (l : Letter I) (v : List (Letter I)) :
    List.replicate m l ++ v =
      List.replicate r l ++ l :: l :: (List.replicate (m - 2 - r) l ++ v) := by
  rw [← List.cons_append, ← List.cons_append, ← List.replicate_succ, ← List.replicate_succ,
    ← List.append_assoc, List.replicate_append_replicate]
  congr 2
  omega

variable (R) in
/-- **A block of downward strands**: its dots and the opposites of its crossings satisfy the
nilHecke relations up to the projection onto its word. -/
theorem isNilHeckeAt_blockDown [HasCoreRel α Q R] (hQ0 : Q i i = 0) (m : ℕ) :
    IsNilHeckeAt (P a ur (List.replicate m (-1, i) ++ v) : Module.End k (UFam k α R a))
      (fun r => ZdotF a (List.replicate r (-1, i) ++ ur) i
        (List.replicate (m - 1 - r) (-1, i) ++ v))
      (fun r => -ZcrossF a (List.replicate r (-1, i) ++ ur) i i
        (List.replicate (m - 2 - r) (-1, i) ++ v)) m := by
  obtain ⟨lam, hlam⟩ : ∃ lam, wtUp α i lam m = wordAct (act α) v a :=
    ⟨wordAct (act α) v a - m • α i, by rw [wtUp_eq]; abel⟩
  set f := Fb α leftReg leftDom leftCod R i lam m with hf
  have hw : f.1 = List.replicate m (-1, i) := Fb_val α leftReg leftDom leftCod R i lam m
  have hN := isNilHecke_Fb (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
    Q (HasCoreRel.sub (α := α) (Q := Q) (R := R)) i lam m hQ0
  have hdot : ∀ r, blockOp α R a ur v (strandDot k α (wtUp α i lam m) (-1) i
      (List.replicate r (-1, i)) (List.replicate (m - 1 - r) (-1, i))) =
      ZdotF a (List.replicate r (-1, i) ++ ur) i (List.replicate (m - 1 - r) (-1, i) ++ v) :=
    fun r => by rw [hlam, blockOp_strandDot_down, List.reverse_replicate]
  have hcross : ∀ r, blockOp α R a ur v ((-1 : k) • strandCross k α (wtUp α i lam m) (-1) i
      (List.replicate r (-1, i)) (List.replicate (m - 2 - r) (-1, i))) =
      -ZcrossF a (List.replicate r (-1, i) ++ ur) i i
        (List.replicate (m - 2 - r) (-1, i) ++ v) :=
    fun r => by
      rw [blockOp, map_smul, map_smul, ← blockOp, hlam, blockOp_strandCross_down,
        List.reverse_replicate]
      ext g : 1
      simp
  have key := isNilHeckeAt_of_toEnd f a ur v (List.replicate m (-1, i)) hlam.symm hw m
    (fun r => strandDot k α (wtUp α i lam m) (-1) i (List.replicate r (-1, i))
      (List.replicate (m - 1 - r) (-1, i)))
    (fun r => (-1 : k) • strandCross k α (wtUp α i lam m) (-1) i (List.replicate r (-1, i))
      (List.replicate (m - 2 - r) (-1, i)))
    (fun r hr => by
      have h := strandDot_mem_of_eq f (-1) i [] [] m (Fb_val' ..) hr
      simpa using h)
    (fun r hr => by
      have h := strandCross_mem_of_eq f (-1) i [] [] m (Fb_val' ..) hr
      refine Submodule.smul_mem _ _ ?_
      simpa using h)
    (KacMoody.isNilHecke_congr hN (fun r hr => by simp [blockDot, f]) fun r hr => by
      have h := strandCross_mem_of_eq f (-1) i [] [] m (Fb_val' ..) hr
      simp only [List.nil_append, List.append_nil] at h
      rw [toEnd_smul f _ h, neg_one_smul]
      simp [blockCross, f])
    (fun r hr => by
      rw [hdot]; ext g : 1
      exact P_ZdotF a _ _ _ _ _ (by simp [replicate_split hr]) g)
    (fun r hr => by
      rw [hdot]; ext g : 1
      exact ZdotF_P a _ _ _ _ _ (by simp [replicate_split hr]) g)
    (fun r hr => by
      rw [hcross]; ext g : 1
      simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]; congr 1
      have e := (isCellOp_crossF (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) a i i).proj (List.replicate r (-1, i) ++ ur)
        (List.replicate (m - 2 - r) (-1, i) ++ v) g
      rw [P, List.reverse_append, List.reverse_replicate, List.append_assoc] at e
      rw [P, replicate_split₂ hr]
      exact e)
    (fun r hr => by
      rw [hcross]; ext g : 1
      simp only [Module.End.mul_apply, LinearMap.neg_apply]; congr 1
      have e := (isCellOp_crossF (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) a i i).sees (List.replicate r (-1, i) ++ ur)
        (List.replicate (m - 2 - r) (-1, i) ++ v) g
      rw [P, List.reverse_append, List.reverse_replicate, List.append_assoc] at e
      rw [P, replicate_split₂ hr]
      exact e)
  simpa only [hdot, hcross] using key

variable (R) in
/-- **A block of upward strands**: its dots and crossings satisfy the nilHecke relations up to the
projection onto its word. -/
theorem isNilHeckeAt_blockUp [HasCoreRel α Q R] (hQ0 : Q i i = 0) (m : ℕ) :
    IsNilHeckeAt (P a ur (List.replicate m (1, i) ++ v) : Module.End k (UFam k α R a))
      (fun r => Zdot a (List.replicate r (1, i) ++ ur) i (List.replicate (m - 1 - r) (1, i) ++ v))
      (fun r => Zcross a (List.replicate r (1, i) ++ ur) i i
        (List.replicate (m - 2 - r) (1, i) ++ v)) m := by
  set f := Eb α leftReg leftDom leftCod R i (wordAct (act α) v a) m with hf
  have hw : f.1 = List.replicate m (1, i) :=
    Eb_val α leftReg leftDom leftCod R i (wordAct (act α) v a) m
  have hN := isNilHecke_blockUp f i [] [] m Q (HasCoreRel.sub (α := α) (Q := Q) (R := R)) hQ0
    (Eb_val' ..)
  have hdot : ∀ r, blockOp α R a ur v (strandDot k α (wordAct (act α) v a) 1 i
      (List.replicate r (1, i)) (List.replicate (m - 1 - r) (1, i))) =
      Zdot a (List.replicate r (1, i) ++ ur) i (List.replicate (m - 1 - r) (1, i) ++ v) :=
    fun r => by rw [blockOp_strandDot_up, List.reverse_replicate]
  have hcross : ∀ r, blockOp α R a ur v (strandCross k α (wordAct (act α) v a) 1 i
      (List.replicate r (1, i)) (List.replicate (m - 2 - r) (1, i))) =
      Zcross a (List.replicate r (1, i) ++ ur) i i (List.replicate (m - 2 - r) (1, i) ++ v) :=
    fun r => by rw [blockOp_strandCross_up, List.reverse_replicate]
  have key := isNilHeckeAt_of_toEnd f a ur v (List.replicate m (1, i)) rfl hw m
    (fun r => strandDot k α (wordAct (act α) v a) 1 i (List.replicate r (1, i))
      (List.replicate (m - 1 - r) (1, i)))
    (fun r => strandCross k α (wordAct (act α) v a) 1 i (List.replicate r (1, i))
      (List.replicate (m - 2 - r) (1, i)))
    (fun r hr => by simpa using strandDot_mem_of_eq f 1 i [] [] m (Eb_val' ..) hr)
    (fun r hr => by simpa using strandCross_mem_of_eq f 1 i [] [] m (Eb_val' ..) hr)
    (KacMoody.isNilHecke_congr hN (fun r hr => by simp [blockDot]) fun r hr => by simp [blockCross])
    (fun r hr => by
      rw [hdot]; ext g : 1
      exact P_Zdot a _ _ _ _ _ (by simp [replicate_split hr]) g)
    (fun r hr => by
      rw [hdot]; ext g : 1
      exact Zdot_P a _ _ _ _ _ (by simp [replicate_split hr]) g)
    (fun r hr => by
      rw [hcross]; ext g : 1
      exact P_Zcross a _ _ _ _ _ _ (by simp [replicate_split₂ hr]) g)
    (fun r hr => by
      rw [hcross]; ext g : 1
      exact Zcross_P a _ _ _ _ _ _ (by simp [replicate_split₂ hr]) g)
  simpa only [hdot, hcross] using key

end Blocks

section Strands

variable (a : X) (i : I) (l r : ℕ)

variable (α R) in
/-- The operators of the string `F_i ^ (l + q) E_i ^ q` over the weight `a`: the projection, the
dots and the opposites of the crossings of the strands `F_i`, the dots and the crossings of the
strands `E_i`, and the cup `η` and the cap `ε'` between the two blocks. -/
noncomputable def stringOps : StringData (Module.End k (UFam k α R a)) where
  P q := P a [] (List.replicate (l + q) (-1, i) ++ List.replicate (r + q) (1, i))
  X q s := ZdotF a (List.replicate s (-1, i)) i
    (List.replicate (l + q - 1 - s) (-1, i) ++ List.replicate (r + q) (1, i))
  T q s := -ZcrossF a (List.replicate s (-1, i)) i i
    (List.replicate (l + q - 2 - s) (-1, i) ++ List.replicate (r + q) (1, i))
  Y q s := Zdot a (List.replicate s (1, i) ++ List.replicate (l + q) (-1, i)) i
    (List.replicate (r + q - 1 - s) (1, i))
  U q s := Zcross a (List.replicate s (1, i) ++ List.replicate (l + q) (-1, i)) i i
    (List.replicate (r + q - 2 - s) (1, i))
  cup q := Zunit a (List.replicate (l + q) (-1, i)) i (List.replicate (r + q) (1, i))
  cap q := Zlcounit a (List.replicate (l + q) (-1, i)) i (List.replicate (r + q) (1, i))

omit [AddCommGroup X] in
/-- A letter between constant words of that letter joins them. -/
theorem replicate_cons (m : ℕ) (l : Letter I) (v : List (Letter I)) :
    List.replicate m l ++ l :: v = List.replicate (m + 1) l ++ v := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

omit [AddCommGroup X] in
/-- A letter at the front of a constant word joins it. -/
theorem cons_replicate (m : ℕ) (l : Letter I) (v : List (Letter I)) :
    l :: (List.replicate m l ++ v) = List.replicate (m + 1) l ++ v := by
  rw [List.replicate_succ, List.cons_append]

omit [AddCommGroup X] in
/-- Neighbouring constant words of one letter join. -/
theorem replicate_replicate (j m : ℕ) (l : Letter I) (v : List (Letter I)) :
    List.replicate j l ++ (List.replicate m l ++ v) = List.replicate (j + m) l ++ v := by
  rw [← List.append_assoc, List.replicate_append_replicate]

/-- Interchange of operators of spans, as an equation of operators with the words given. -/
theorem exch_mul {T T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c d' c' : List (Letter I)} (hT : IsSpanOp (α := α) (R := R) (regEx := leftReg)
      (domEx := leftDom) (codEx := leftCod) a T d c)
    (hT' : IsSpanOp (α := α) (R := R) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod)
      a T' d' c') {ur ur₁ ur₂ r v₁ v₂ : List (Letter I)} (q : List (Letter I))
    (h₁ : v₁ = q ++ d' ++ r) (h₂ : ur₁ = q.reverse ++ c.reverse ++ ur)
    (h₃ : ur₂ = q.reverse ++ d.reverse ++ ur) (h₄ : v₂ = q ++ c' ++ r) :
    T ur v₁ * T' ur₁ r = T' ur₂ r * T ur v₂ := by
  subst h₁ h₂ h₃ h₄
  ext f : 1
  exact hT.exch hT' ur q r f

variable (R) in
/-- **The string**: its operators satisfy the relations of `FoamCat.IsStringData`. -/
theorem isStringData_stringOps [HasCoreRel α Q R] (hQ0 : Q i i = 0) :
    IsStringData (stringOps α R a i l r) l r := by
  have hdF := (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp
  have hd := (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hxF := (isCellOp_crossF (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hx := (isCellOp_cross (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i i).isSpanOp
  have hu := (isCellOp_unit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hl := (isCellOp_lcounit (α := α) (R := R) a i).isSpanOp
  have hneg : ∀ {A B A' B' : Module.End k (UFam k α R a)}, A * B = B' * A' →
      -A * B = B' * -A' := fun e => by
    ext g : 1
    have e' := LinearMap.congr_fun e g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg] at e' ⊢
    rw [e']
  refine
    { left := fun q => ?_
      right := fun q => ?_
      dot_dot := fun q x y hr hs => ?_
      dot_cross := fun q x y hr hs => ?_
      cross_dot := fun q x y hr hs => ?_
      cross_cross := fun q x y hr hs => ?_
      proj_cup := fun q => ?_
      cup_proj := fun q => ?_
      cap_proj := fun q => ?_
      cup_left := fun q x hr => ?_
      cup_right := fun q x hr => ?_
      cap_left := fun q x hr => ?_
      cap_right := fun q x hr => ?_ }
  · have key := isNilHeckeAt_blockDown R (α := α) a [] (List.replicate (r + q) (1, i))
      i hQ0 (l + q)
    simp only [List.append_nil] at key
    exact key
  · have key := isNilHeckeAt_blockUp R (α := α) a (List.replicate (l + q) (-1, i)) []
      i hQ0 (r + q)
    simp only [List.append_nil, P, List.reverse_replicate] at key
    exact key
  · refine exch_mul a hdF hd
      (List.replicate (l + q - 1 - x) (-1, i) ++ List.replicate y (1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons] <;>
      omega
  · refine exch_mul a hdF hx
      (List.replicate (l + q - 1 - x) (-1, i) ++ List.replicate y (1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons] <;>
      omega
  · refine hneg (exch_mul a hxF hd
      (List.replicate (l + q - 2 - x) (-1, i) ++ List.replicate y (1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons] <;>
      omega
  · refine hneg (exch_mul a hxF hx
      (List.replicate (l + q - 2 - x) (-1, i) ++ List.replicate y (1, i))
      ?_ ?_ ?_ ?_) <;>
      simp [replicate_cons] <;>
      omega
  · ext f : 1
    refine P_Zunit a _ _ _ _ _ ?_ f
    simp
  · ext f : 1
    refine Zunit_P a _ _ _ _ _ ?_ f
    simp [replicate_cons, ← List.replicate_succ]
    congr 2
  · ext f : 1
    refine Zlcounit_P a _ _ _ _ _ ?_ f
    simp
  · refine (hneg (exch_mul a hxF hu (List.replicate (l + q - 2 - x) (-1, i))
      ?_ ?_ ?_ ?_)).symm <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · simp only [stringOps, SemiconjBy, show r + (q + 1) - 2 - (1 + x) = r + q - 2 - x by omega]
    refine exch_mul a hu hx (List.replicate x (1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · refine (hneg (exch_mul a hxF hl (List.replicate (l + q - 2 - x) (-1, i))
      ?_ ?_ ?_ ?_)).symm <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)
  · simp only [stringOps, SemiconjBy, show r + (q + 1) - 2 - (1 + x) = r + q - 2 - x by omega]
    refine exch_mul a hl hx (List.replicate x (1, i))
      ?_ ?_ ?_ ?_ <;>
      simp [replicate_cons, ← List.replicate_succ] <;>
      first | omega | (congr 2; omega)

end Strands

end FoamCat
