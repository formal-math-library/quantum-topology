/-
Diagrams of one block pass strands of distant colours.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarRect
import Canon.Lemmas.FoamCategories.Invariance.WindowExchange
import Canon.Lemmas.FoamCategories.Rickard.Diagrams

/-!
# Diagrams of one block pass strands of distant colours

A family of spans of diagrams, one over each weight, passes a strand when the operators of the
spans do (`FoamCat.CellPasses`).  The families of generators do for distant colours, and passing is
kept by products, multiples and powers, so the idempotents of products of divided powers and the
cups and caps between two blocks pass too (`FoamCat.cellPasses_seqIdem`,
`FoamCat.cellPasses_cupDiagram`, `FoamCat.cellPasses_capDiagram`).  The idempotent of one block
also passes a strand `E` of any other colour (`FoamCat.cellPasses_blockIdem`).
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} (a : X)

variable (α R) in
/-- The spans of diagrams `M μ` from `d` to `e` pass the strand `l`. -/
structure CellPasses (M : X → PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (d e : List (Letter I)) (l : Letter I) : Prop where
  /-- They are spans of diagrams. -/
  mem : ∀ μ, M μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ d e
  /-- The two words have the same target. -/
  target : ∀ μ, wordAct (act α) d μ = wordAct (act α) e μ
  /-- Their operators pass the strand. -/
  passes : PassesRight (α := α) (R := R) a (spanOp α R a M d) d e l

variable {a} {M M' : X → PreCell k (Letter I) (Gen I X (LeftGen I X))} {d d' e : List (Letter I)}
  {l : Letter I}

variable (d l) in
/-- The identities pass. -/
theorem CellPasses.one : CellPasses α R a (fun _ => 1) d d l := by
  refine ⟨fun μ => one_mem_cells _ _, fun μ => rfl, fun ur v => ?_⟩
  simpa [spanOp] using passesRight_P (α := α) (R := R) (a := a) d l ur v

/-- Products pass. -/
theorem CellPasses.mul (hM : CellPasses α R a M d d' l) (hM' : CellPasses α R a M' d' e l) :
    CellPasses α R a (fun μ => M μ * M' μ) d e l := by
  refine ⟨fun μ => mul_mem_cells (hM.mem μ) (hM'.mem μ),
    fun μ => (hM.target μ).trans (hM'.target μ), ?_⟩
  have e₁ : spanOp α R a (fun μ => M μ * M' μ) d =
      fun ur v =>
        (spanOp α R a M d ur v * spanOp α R a M' d' ur v : Module.End k (UFam k α R a)) := by
    funext ur v
    ext f : 1
    simp only [spanOp, map_mul, Module.End.mul_apply]
    exact (P_rep_whisk_P ur v (hM.mem _) _).symm
  rw [e₁]
  exact hM.passes.comp hM'.passes

/-- Multiples pass. -/
theorem CellPasses.smul (hM : CellPasses α R a M d e l) (r : k) :
    CellPasses α R a (fun μ => r • M μ) d e l := by
  refine ⟨fun μ => Submodule.smul_mem _ r (hM.mem μ), hM.target, ?_⟩
  have e₁ : spanOp α R a (fun μ => r • M μ) d =
      fun ur v => (r • spanOp α R a M d ur v : Module.End k (UFam k α R a)) := by
    funext ur v
    simp only [spanOp, map_smul, mul_smul_comm]
  rw [e₁]
  exact hM.passes.smul r

/-- Powers pass. -/
theorem CellPasses.pow (hM : CellPasses α R a M d d l) :
    ∀ n : ℕ, CellPasses α R a (fun μ => M μ ^ n) d d l
  | 0 => by simpa using CellPasses.one d l
  | n + 1 => by simpa [pow_succ] using (hM.pow n).mul hM

/-- Products of lists pass. -/
theorem CellPasses.list_prod {ι : Type*}
    (F : ι → X → PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    ∀ L : List ι, (∀ x ∈ L, CellPasses α R a (F x) d d l) →
      CellPasses α R a (fun μ => (L.map fun x => F x μ).prod) d d l
  | [], _ => by simpa using CellPasses.one d l
  | x :: L, hL => by
    simpa [List.prod_cons] using
      (hL x (by simp)).mul (CellPasses.list_prod F L fun y hy => hL y (by simp [hy]))

/-- A family of generators between two words passes when its operators do. -/
theorem cellPasses_gen {g : X → Gen I X (LeftGen I X)} {d₀ e₀ : List (Letter I)}
    (hγ : IsGenFam α leftReg leftDom leftCod (fun μ => some (g μ)) d₀ e₀)
    (hg : PassesRight (α := α) (R := R) a (fun ur v => Zgen a ur (fun μ => some (g μ)) v)
      d₀ e₀ l)
    (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => gen k α μ u g v') (u ++ d₀ ++ v') (u ++ e₀ ++ v') l := by
  refine ⟨fun μ => ?_, fun μ => ?_, ?_⟩
  · refine ι_mem_cells ⟨hγ.reg _ _ rfl, ?_, ?_, ?_⟩
    · rw [hγ.dom _ _ rfl, hγ.cod _ _ rfl]
      exact hγ.target _
    · simp [hγ.dom _ _ rfl]
    · rw [isDiag_nil_iff]
      simp [hγ.cod _ _ rfl]
  · simp only [wordAct_append, hγ.target]
  have hS := (isCellOp_gen (R := R) (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (k := k) hγ a).isSpanOp
  have e₁ : spanOp α R a (fun μ => gen k α μ u g v') (u ++ d₀ ++ v') =
      fun ur v => (Zgen a (u.reverse ++ ur) (fun μ => some (g μ)) (v' ++ v) :
        Module.End k (UFam k α R a)) := by
    funext ur v
    ext f : 1
    rw [spanOp, Module.End.mul_apply, rep_whisk_gen k α a _ ur.reverse v u v' g rfl,
      List.reverse_reverse]
    exact P_Zgen hγ a _ _ _ _ (by simp) f
  rw [e₁]
  exact PassesRight.whisk hS hg u v'

/-- The crossing of two words in a family passes after a change of the words. -/
theorem CellPasses.congr (hM : CellPasses α R a M d e l) {d₁ e₁ : List (Letter I)}
    (hd : d = d₁) (he : e = e₁) : CellPasses α R a M d₁ e₁ l := by
  subst hd he
  exact hM

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R] {i : I}
  (hne : i ≠ l.2) (hle : l.1 = 1 ∨ IsFarPair Q i l.2) (hl : IsFarPair Q i l.2)

include hcore hleft hne hle

/-- A dot on a strand passes strands `E` of other colours and all strands of distant colours. -/
theorem cellPasses_strandDot (ε : ℤˣ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => strandDot k α μ ε i u v') (u ++ (ε, i) :: v')
      (u ++ (ε, i) :: v') l := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [strandDot, if_true]
    exact (cellPasses_gen (isGenFam_dot i) (passesRight_dot a hne) u v').congr (by simp) (by simp)
  · simp only [strandDot, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
    exact (((cellPasses_gen (isGenFam_unit i) (passesRight_unit (h := h) (c := c) a hne hle) u
      ((-1, i) :: v')).congr (e₁ := u ++ (-1, i) :: (1, i) :: (-1, i) :: v')
        (by simp) (by simp)).mul
      ((cellPasses_gen (isGenFam_dot i) (passesRight_dot a hne) (u ++ [(-1, i)])
        ((-1, i) :: v')).congr (e₁ := u ++ (-1, i) :: (1, i) :: (-1, i) :: v')
          (by simp) (by simp))).mul
      ((cellPasses_gen (isGenFam_counit i) (passesRight_counit (h := h) (c := c) a hne hle)
        (u ++ [(-1, i)]) v').congr (by simp) (by simp))

/-- A crossing of two strands of one colour passes the same strands. -/
theorem cellPasses_strandCross (ε : ℤˣ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => strandCross k α μ ε i u v') (u ++ (ε, i) :: (ε, i) :: v')
      (u ++ (ε, i) :: (ε, i) :: v') l := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [strandCross, if_true]
    exact (cellPasses_gen (isGenFam_cross i i) (passesRight_cross a hne) u v').congr
      (by simp) (by simp)
  · simp only [strandCross, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
    exact (((((cellPasses_gen (isGenFam_unit i) (passesRight_unit (h := h) (c := c) a hne hle) u
      ((-1, i) :: (-1, i) :: v')).congr
        (e₁ := u ++ (-1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v') (by simp) (by simp)).mul
      ((cellPasses_gen (isGenFam_unit i) (passesRight_unit (h := h) (c := c) a hne hle)
        (u ++ [(-1, i)]) ((1, i) :: (-1, i) :: (-1, i) :: v')).congr
          (e₁ := u ++ (-1, i) :: (-1, i) :: (1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v')
          (by simp) (by simp))).mul
      ((cellPasses_gen (isGenFam_cross i i) (passesRight_cross a hne)
        (u ++ [(-1, i), (-1, i)]) ((-1, i) :: (-1, i) :: v')).congr
          (e₁ := u ++ (-1, i) :: (-1, i) :: (1, i) :: (1, i) :: (-1, i) :: (-1, i) :: v')
          (by simp) (by simp))).mul
      ((cellPasses_gen (isGenFam_counit i) (passesRight_counit (h := h) (c := c) a hne hle)
        (u ++ [(-1, i), (-1, i), (1, i)]) ((-1, i) :: v')).congr
          (e₁ := u ++ (-1, i) :: (-1, i) :: (1, i) :: (-1, i) :: v') (by simp) (by simp))).mul
      ((cellPasses_gen (isGenFam_counit i) (passesRight_counit (h := h) (c := c) a hne hle)
        (u ++ [(-1, i), (-1, i)]) v').congr (by simp) (by simp))

/-- The staircase of a block passes the same strands. -/
theorem cellPasses_stairDots (ε : ℤˣ) (m : ℕ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => stairDots k α μ ε i m u v') (u ++ List.replicate m (ε, i) ++ v')
      (u ++ List.replicate m (ε, i) ++ v') l := by
  unfold stairDots
  refine CellPasses.list_prod (fun r μ => strandDot k α μ ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 1 - r) (ε, i) ++ v') ^ (m - 1 - r)) (List.range m) fun r hr => ?_
  have e := replicate_append_cons_append (ε, i) u v' (List.mem_range.1 hr)
  exact ((cellPasses_strandDot (h := h) (c := c) hne hle ε _ _).congr e e).pow _

/-- The crossing of a block passes the same strands. -/
theorem cellPasses_longCross (ε : ℤˣ) (m : ℕ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => longCross k α μ ε i m u v') (u ++ List.replicate m (ε, i) ++ v')
      (u ++ List.replicate m (ε, i) ++ v') l := by
  unfold longCross
  refine CellPasses.list_prod (fun j μ => ((List.range j).map fun r =>
      strandCross k α μ ε i (u ++ List.replicate r (ε, i))
        (List.replicate (m - 2 - r) (ε, i) ++ v')).prod) _ fun j hj => ?_
  refine CellPasses.list_prod (fun r μ => strandCross k α μ ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 2 - r) (ε, i) ++ v')) (List.range j) fun r hr => ?_
  have e := replicate_append_cons_cons_append (ε, i) u v' (r := r) (m := m)
    (by have := List.mem_range.1 (List.mem_reverse.1 hj); have := List.mem_range.1 hr; omega)
  exact (cellPasses_strandCross (h := h) (c := c) hne hle ε _ _).congr e e

/-- The idempotent of a block passes the same strands. -/
theorem cellPasses_blockIdem (ε : ℤˣ) (m : ℕ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => blockIdem k α μ ε i m u v') (u ++ List.replicate m (ε, i) ++ v')
      (u ++ List.replicate m (ε, i) ++ v') l :=
  ((cellPasses_longCross (h := h) (c := c) hne hle ε m u v').mul
    (cellPasses_stairDots (h := h) (c := c) hne hle ε m u v')).smul _

/-- The signed crossing of a block passes the same strands. -/
theorem cellPasses_signedLong (ε : ℤˣ) (m : ℕ) (u v' : List (Letter I)) :
    CellPasses α R a (fun μ => signedLong k α μ ε i m u v') (u ++ List.replicate m (ε, i) ++ v')
      (u ++ List.replicate m (ε, i) ++ v') l :=
  (cellPasses_longCross (h := h) (c := c) hne hle ε m u v').smul _

omit hne hle

include hl

/-- The cup between two blocks passes strands of distant colours. -/
theorem cellPasses_cupDiagram (ε : ℤˣ) (p q : ℕ) :
    CellPasses α R a (fun μ => cupDiagram k α μ ε i p q)
      (List.replicate p (ε, i) ++ List.replicate q (-ε, i))
      (List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i)) l := by
  rw [← replicate_pair]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [cupDiagram, cupGen, if_true]
    exact (cellPasses_gen (isGenFam_lunit i) (passesRight_lunit (h := h) (c := c) a hl) _ _).congr
      (by simp) (by simp)
  · simp only [cupDiagram, cupGen, (by decide : ((-1 : ℤˣ) = 1) = False), if_false, neg_neg]
    exact (cellPasses_gen (isGenFam_unit i) (passesRight_unit (h := h) (c := c) a hl.ne
        (Or.inr hl)) _ _).congr
      (by simp) (by simp)

/-- The cap between two blocks passes strands of distant colours. -/
theorem cellPasses_capDiagram (ε : ℤˣ) (p q : ℕ) :
    CellPasses α R a (fun μ => capDiagram k α μ ε i p q)
      (List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
      (List.replicate p (ε, i) ++ List.replicate q (-ε, i)) l := by
  have hc : CellPasses α R a
      (fun μ => gen k α μ (List.replicate p (ε, i)) (capGen ε i) (List.replicate q (-ε, i)))
      (List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
      (List.replicate p (ε, i) ++ List.replicate q (-ε, i)) l := by
    rw [← replicate_pair]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [capGen, if_true]
      exact (cellPasses_gen (isGenFam_counit i) (passesRight_counit (h := h) (c := c) a hl.ne
          (Or.inr hl)) _
        _).congr (by simp) (by simp)
    · simp only [capGen, (by decide : ((-1 : ℤˣ) = 1) = False), if_false, neg_neg]
      exact (cellPasses_gen (isGenFam_lcounit i) (passesRight_lcounit (h := h) (c := c) a hl) _
        _).congr (by simp) (by simp)
  unfold capDiagram
  exact ((((cellPasses_signedLong (h := h) (c := c) hl.ne (Or.inr hl) ε (p + 1) []
    (List.replicate (q + 1) (-ε, i))).congr
      (e₁ := List.replicate (p + 1) (ε, i) ++ List.replicate (q + 1) (-ε, i))
      (by simp) (by simp)).mul
    ((cellPasses_signedLong (h := h) (c := c) hl.ne (Or.inr hl) (-ε) (q + 1)
        (List.replicate (p + 1) (ε, i))
      []).congr (by simp) (by simp))).mul hc).mul
    (((cellPasses_stairDots (h := h) (c := c) hl.ne (Or.inr hl) ε p []
        (List.replicate q (-ε, i))).congr
      (e₁ := List.replicate p (ε, i) ++ List.replicate q (-ε, i)) (by simp) (by simp)).mul
      ((cellPasses_stairDots (h := h) (c := c) hl.ne (Or.inr hl) (-ε) q
          (List.replicate p (ε, i)) []).congr
        (by simp) (by simp)))

omit hl in
/-- The idempotent of a product of divided powers passes strands of distant colours. -/
theorem cellPasses_seqIdem : ∀ (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)),
    (∀ s ∈ w, IsFarPair Q s.2.1 l.2) →
      CellPasses α R a (fun μ => seqIdem k α μ w u) (u ++ plainWord w) (u ++ plainWord w) l
  | [], u, _ => by simpa [seqIdem, plainWord] using CellPasses.one u l
  | s :: w, u, hw => by
    have h₁ := cellPasses_blockIdem (α := α) (R := R) (a := a) (h := h) (c := c) (hw s (by simp)).ne
      (Or.inr (hw s (by simp))) s.1 s.2.2
      u (plainWord w)
    have h₂ := cellPasses_seqIdem w (u ++ List.replicate s.2.2 (s.1, s.2.1))
      fun t ht => hw t (by simp [ht])
    have e : u ++ plainWord (s :: w) = u ++ List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [e]
    exact h₁.mul h₂

end FoamCat

end
