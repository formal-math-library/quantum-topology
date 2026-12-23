/-
Crossings of blocks of distant colours as homogeneous diagrams.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.PresentedGraded
import Canon.Lemmas.FoamCategories.Invariance.FarRect

/-!
# Crossings of distant blocks as homogeneous diagrams

A family of operators is graded of degree `n` when it is the family of projected operators of
spans of diagrams that are homogeneous of degree `n μ` over the weight `μ`
(`FoamCat.IsGradedOp`).  The crossing of two blocks of colours with vanishing Cartan entries is
graded of degree `0` (`FoamCat.isGradedOp_farRect`).
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ) (a : X)

/-- The operators `T` are projected operators of spans of diagrams from `d` to `e` that are
homogeneous of degree `n μ` over the weight `μ`. -/
structure IsGradedOp (T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a))
    (d e : List (Letter I)) (n : X → ℤ) : Prop where
  /-- The two words have the same target. -/
  target : ∀ μ, wordAct (act α) d μ = wordAct (act α) e μ
  /-- The operators are those of homogeneous spans of diagrams. -/
  exists_cell : ∃ m : X → PreCell k (Letter I) (Gen I X (LeftGen I X)),
    (∀ μ, m μ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) μ d e ∧
      m μ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (n μ)) ∧
    ∀ ur v, T ur v = P a ur (d ++ v) *
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k ur.reverse v (m (wordAct (act α) v a)))

variable {C h a} {T T' : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
  {d d' e : List (Letter I)} {n n' : X → ℤ}

/-- Being graded only depends on the values of the degree. -/
theorem IsGradedOp.congr (hT : IsGradedOp C h a T d e n) {d₁ e₁ : List (Letter I)} (hd : d = d₁)
    (he : e = e₁) (hn : ∀ μ, n μ = n' μ) : IsGradedOp C h a T d₁ e₁ n' := by
  subst hd he
  exact (funext hn : n = n') ▸ hT

/-- The projection is graded of degree `0`. -/
theorem isGradedOp_P (d : List (Letter I)) :
    IsGradedOp (α := α) (R := R) C h a (fun ur v => P a ur (d ++ v)) d d (fun _ => 0) :=
  ⟨fun _ => rfl, fun _ => 1, fun _ => ⟨one_mem_cells _ _, one_mem_homogeneousPart⟩,
    fun ur v => by rw [map_one, map_one, mul_one]⟩

/-- Degrees add under composition. -/
theorem IsGradedOp.comp (hT : IsGradedOp C h a T d d' n) (hT' : IsGradedOp C h a T' d' e n') :
    IsGradedOp C h a (fun ur v => T ur v * T' ur v) d e (fun μ => n μ + n' μ) := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  obtain ⟨m', hm', hTm'⟩ := hT'.exists_cell
  refine ⟨fun μ => (hT.target μ).trans (hT'.target μ), fun μ => m μ * m' μ, fun μ =>
    ⟨mul_mem_cells (hm μ).1 (hm' μ).1, mul_mem_homogeneousPart (hm μ).2 (hm' μ).2⟩,
    fun ur v => ?_⟩
  ext f : 1
  rw [hTm, hTm', map_mul, map_mul]
  simp only [Module.End.mul_apply]
  rw [P_rep_whisk_P ur v (hm _).1]

/-- Words may be written around. -/
theorem IsGradedOp.whisk (hT : IsGradedOp C h a T d e n) (p q : List (Letter I)) :
    IsGradedOp C h a (fun ur v => T (p.reverse ++ ur) (q ++ v)) (p ++ d ++ q) (p ++ e ++ q)
      (fun μ => n (wordAct (act α) q μ)) := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  refine ⟨fun μ => ?_, fun μ => PresentedBicategory.whisk k p q (m (wordAct (act α) q μ)),
    fun μ => ⟨whisk_mem_cells p q (hm _).1, whisk_mem_homogeneousPart p q (hm _).2⟩,
    fun ur v => ?_⟩
  · rw [wordAct_append, wordAct_append, wordAct_append, wordAct_append, hT.target]
  · rw [hTm, whisk_whisk, wordAct_append, List.reverse_append, List.reverse_reverse]
    simp [P, List.append_assoc]

/-- A graded family has a homogeneous span at the empty words. -/
theorem IsGradedOp.exists_cell_nil (hT : IsGradedOp C h a T d e n) :
    ∃ m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a d e,
      m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (n a) ∧
        T [] [] = P a [] d *
          rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a m := by
  obtain ⟨m, hm, hTm⟩ := hT.exists_cell
  exact ⟨m a, (hm a).1, (hm a).2, by simpa using hTm [] []⟩

variable (C h a)

/-- A family of generators is graded by the degrees of the generators. -/
theorem isGradedOp_gen {g : X → Gen I X (LeftGen I X)}
    (hγ : IsGenFam α leftReg leftDom leftCod (fun μ => some (g μ)) d e) :
    IsGradedOp (α := α) (R := R) C h a (fun ur v => Zgen a ur (fun μ => some (g μ)) v) d e
      (fun μ => Gen.deg C h (leftDeg C h) (g μ)) := by
  refine ⟨hγ.target, fun μ => FreeAlgebra.ι k ([], g μ, []), fun μ => ⟨?_,
    ι_mem_homogeneousPart (gdeg := Gen.deg C h (leftDeg C h)) (([] : List (Letter I)), g μ, [])⟩,
    fun ur v => ?_⟩
  · refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
    · simpa using hγ.reg _ _ rfl
    · rw [hγ.dom _ _ rfl, hγ.cod _ _ rfl]
      exact hγ.target _
    · simp [hγ.dom _ _ rfl]
    · rw [isDiag_nil_iff]
      simp [hγ.cod _ _ rfl]
  · ext f : 1
    rw [whisk_ι, rep_ι, Module.End.mul_apply]
    simpa [Zgen] using (P_Zgen hγ a ur ur v (d ++ v) (by simp) f).symm

variable {C h} (hα : ∀ i j, h i (α j) = C.cartan i j)

include hα

/-- The crossing of two strands of colours with vanishing Cartan entries has degree `0`. -/
theorem isGradedOp_farSwap (l l' : Letter I) (hl : C.cartan l.2 l'.2 = 0)
    (hl' : C.cartan l'.2 l.2 = 0) :
    IsGradedOp (α := α) (R := R) C h a (fun ur v => farSwap a ur l l' v) [l, l'] [l', l]
      (fun _ => 0) := by
  obtain ⟨s, i⟩ := l
  obtain ⟨t, j⟩ := l'
  have hx : ∀ i j : I, C.cartan i j = 0 → IsGradedOp (α := α) (R := R) C h a
      (fun ur v => Zcross a ur i j v) [(1, i), (1, j)] [(1, j), (1, i)] (fun _ => 0) :=
    fun i j hij => (isGradedOp_gen C h a (isGenFam_cross i j)).congr rfl rfl fun μ => by
      simp [Gen.cross, Gen.deg, hij]
  have hσ : ∀ i j : I, C.cartan j i = 0 → IsGradedOp (α := α) (R := R) C h a
      (fun ur v => Zsigma a ur i j v) [(1, i), (-1, j)] [(-1, j), (1, i)] (fun _ => 0) := by
    intro i j hij
    refine ((((isGradedOp_gen C h a (isGenFam_unit j)).whisk [] [(1, i), (-1, j)]).comp
      ((hx j i hij).whisk [(-1, j)] [(-1, j)])).comp
        ((isGradedOp_gen C h a (isGenFam_counit j)).whisk [(-1, j), (1, i)] [])).congr
          (by simp) (by simp) fun μ => ?_
    simp [Gen.unit, Gen.counit, Gen.deg, wordAct, act, hα, hij, C.cartan_diag]
    ring
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [farSwap, if_true, (by decide : ((-1 : ℤˣ) = 1) = False), if_false]
  · exact hx i j hl
  · exact hσ i j hl'
  · refine ((((isGradedOp_gen C h a (isGenFam_lunit i)).whisk [(-1, i), (1, j)] []).comp
      ((hx j i hl').whisk [(-1, i)] [(-1, i)])).comp
        ((isGradedOp_gen C h a (isGenFam_lcounit i)).whisk [] [(1, j), (-1, i)])).congr
          (by simp) (by simp) fun μ => ?_
    simp [Gen.lunit, Gen.lcounit, Gen.extra, Gen.deg, leftDeg, wordAct, act, hα, hl,
      C.cartan_diag]
    ring
  · refine ((((isGradedOp_gen C h a (isGenFam_unit j)).whisk [] [(-1, i), (-1, j)]).comp
      ((hσ j i hl).whisk [(-1, j)] [(-1, j)])).comp
        ((isGradedOp_gen C h a (isGenFam_counit j)).whisk [(-1, j), (-1, i)] [])).congr
          (by simp) (by simp) fun μ => ?_
    simp [Gen.unit, Gen.counit, Gen.deg, wordAct, act, hα, hl', C.cartan_diag]
    ring

/-- A row of crossings of such colours has degree `0`. -/
theorem isGradedOp_passRow (l : Letter I) : ∀ W : List (Letter I),
    (∀ x ∈ W, C.cartan x.2 l.2 = 0 ∧ C.cartan l.2 x.2 = 0) →
      IsGradedOp (α := α) (R := R) C h a (fun ur v => passRow a ur W l v) (W ++ [l]) (l :: W)
        (fun _ => 0)
  | [], _ => by simpa [passRow] using isGradedOp_P (α := α) (R := R) (C := C) (h := h) (a := a) [l]
  | x :: W, hW => by
    have h₁ := (isGradedOp_passRow l W fun y hy => hW y (by simp [hy])).whisk [x] []
    have h₂ := (isGradedOp_farSwap (α := α) (R := R) a hα x l (hW x (by simp)).1
      (hW x (by simp)).2).whisk [] W
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons] at h₁ h₂
    simpa [passRow] using h₁.comp h₂

/-- **The crossing of two such blocks has degree `0`.** -/
theorem isGradedOp_farRect : ∀ W V : List (Letter I),
    (∀ x ∈ W, ∀ y ∈ V, C.cartan x.2 y.2 = 0 ∧ C.cartan y.2 x.2 = 0) →
      IsGradedOp (α := α) (R := R) C h a (fun ur v => farRect a ur W V v) (W ++ V) (V ++ W)
        (fun _ => 0)
  | W, [], _ => by
    simpa [farRect] using isGradedOp_P (α := α) (R := R) (C := C) (h := h) (a := a) W
  | W, l :: V, hW => by
    have h₁ := (isGradedOp_passRow (α := α) (R := R) a hα l W
      fun x hx => hW x hx l (by simp)).whisk [] V
    have h₂ := (isGradedOp_farRect W V fun x hx y hy => hW x hx y (by simp [hy])).whisk [l] []
    simp only [List.nil_append, List.append_nil, List.reverse_nil, List.cons_append,
      List.reverse_cons, List.append_assoc] at h₁ h₂
    simpa [farRect] using h₁.comp h₂

end FoamCat

end
