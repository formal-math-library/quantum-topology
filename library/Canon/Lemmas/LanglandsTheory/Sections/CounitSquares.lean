import Canon.Lemmas.LanglandsTheory.Sections.FinalBijections
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Squares of final vertical arrows

An edge of vertical arrows from pulled-back objects, final at both ends, is a square: two triangles
with common long side, from the pulled-back edge of sources to the edge of targets.  Over the base
of the operators both triangles are degenerate.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `LanglandsTheory.Sections.exists_counitTriangles`: the triangles.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat

noncomputable section

namespace LanglandsTheory.Sections

variable {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N} [Quasicategory M] [Quasicategory N]
  (τ : (Δ[1] : SSet.{u}) ⟶ vertArrows q F (𝟙 N))

/-- The component of an edge of vertical arrows at a final vertex factors arrows from values
once. -/
theorem bijective_comp_component (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (hv : IsFinalOver (vertArrows.π₁ q F (𝟙 N)) (τ.app _ v)) {d : N _⦋0⦌}
    (η : Edge (F.app _ ((vertArrows.π₀ q F (𝟙 N)).app _ (τ.app _ v))) d)
    (hη : η.edge = (vertArrows.arrow τ).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]), (Δ[1] : SSet.{u}).σ 0 v)) (x : M _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj M) x ⟶
        HomotopyCategory.mk ((vertArrows.π₀ q F (𝟙 N)).app _ (τ.app _ v)) =>
      (mapHomotopyCategory ((truncation 2).map F)).map g ≫
        HomotopyCategory.homMk η.toTruncated := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const v)
  have hj : j.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) =
      (SSet.yonedaEquiv (𝟙 Δ[1]), (Δ[1] : SSet.{u}).σ 0 v) :=
    Prod.ext rfl (const_app_one_eq_σ (K := (Δ[1] : SSet.{u})) v (SSet.yonedaEquiv (𝟙 Δ[1])))
  refine bijective_comp_of_isFinalOver hv rfl ?_ η ?_ x
  · refine Eq.trans ?_ η.tgt_eq
    rw [hη]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (vertArrows.endIncl_one_arrow τ)
      (op ⦋0⦌)) v
    refine Eq.trans ?_ (δ_naturality_apply _ _ _)
    refine (h.symm.trans (congrArg ((vertArrows.arrow τ).app _) (Prod.ext ?_ ?_)))
    · exact (by ext j; fin_cases j; rfl)
    · exact (δ_comp_σ_self_apply (n := 0) 0 v).symm
  · have e : (SSet.const (X := (Δ[0] : SSet.{u})) (τ.app _ v)) = SSet.const v ≫ τ :=
      (SSet.const_comp _ _).symm
    rw [e, vertArrows.arrow_comp, ← Category.assoc,
      show lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ Δ[1] ◁ SSet.const v = j
        by rw [lift_whiskerLeft, SSet.comp_const]]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hη, ← hj]
    rfl

/-- **The triangles of the square of an edge of final vertical arrows.** -/
theorem exists_counitTriangles {O : SSet.{u}} {ρ : S ⟶ O} {π : N ⟶ O} (hπ : q ≫ ρ = π)
    (hfin : ∀ v, IsFinalOver (vertArrows.π₁ q F (𝟙 N)) (τ.app _ v)) :
    ∃ tA tB : N _⦋2⦌,
      let ε := (vertArrows.π₀ q F (𝟙 N)).app _ (τ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
      π.app _ tA = O.σ 1 (π.app _ (F.app _ ε)) ∧ π.app _ tB = O.σ 0 (π.app _ (F.app _ ε)) ∧
      N.δ 2 tA = F.app _ ε ∧ N.δ 1 tA = N.δ 1 tB ∧
      N.δ 0 tB = (vertArrows.π₁ q F (𝟙 N)).app _ (τ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) ∧
      (∀ (d) (η : Edge (F.app _ (M.δ 1 ε)) d), η.edge = N.δ 2 tB →
        ∀ x, Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj M) x ⟶
            HomotopyCategory.mk (M.δ 1 ε) =>
          (mapHomotopyCategory ((truncation 2).map F)).map g ≫
            HomotopyCategory.homMk η.toTruncated) ∧
      (∀ (d) (η : Edge (F.app _ (M.δ 0 ε)) d), η.edge = N.δ 0 tA →
        ∀ x, Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj M) x ⟶
            HomotopyCategory.mk (M.δ 0 ε) =>
          (mapHomotopyCategory ((truncation 2).map F)).map g ≫
            HomotopyCategory.homMk η.toTruncated) := by
  let D : SSet.{u} := Δ[1]
  let i : D _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let A := vertArrows.arrow τ
  have hchain : ∀ x y : D _⦋2⦌, π.app _ (A.app _ (x, y)) =
      π.app _ (F.app _ ((vertArrows.π₀ q F (𝟙 N)).app _ (τ.app _ y))) := fun x y => by
    subst hπ
    exact congrArg (ρ.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (vertArrows.arrow_comp_proj τ) (op ⦋2⦌)) ((x, y) : (D ⊗ D : SSet.{u}) _⦋2⦌))
  have h₂ : D.δ 2 (D.σ 0 i) = D.σ 0 (D.δ 1 i) :=
    δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) i
  have h₀ : D.δ 0 (D.σ 1 i) = D.σ 0 (D.δ 0 i) :=
    δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl i
  refine ⟨A.app _ (D.σ 0 i, D.σ 1 i), A.app _ (D.σ 1 i, D.σ 0 i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hchain _ _).trans ?_
    rw [σ_naturality_apply τ, σ_naturality_apply, σ_naturality_apply F, σ_naturality_apply π]
  · refine (hchain _ _).trans ?_
    rw [σ_naturality_apply τ, σ_naturality_apply, σ_naturality_apply F, σ_naturality_apply π]
  · refine (δ_naturality_apply _ _ _).symm.trans ?_
    refine Eq.trans (congrArg (A.app _)
      (a₂ := ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : D ⟶ D).app _ i, i))
      (Prod.ext ?_ (by exact δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) i)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (vertArrows.endIncl_zero_arrow τ) _) i)
    refine h₂.trans (Eq.trans ?_ (const_app_one_eq_σ _ _).symm)
    exact congrArg (D.σ 0) ((by ext j; fin_cases j; rfl))
  · refine (δ_naturality_apply _ _ _).symm.trans ((congrArg (A.app _) ?_).trans
      (δ_naturality_apply _ _ _))
    exact Prod.ext ((δ_comp_σ_succ_apply (n := 1) 0 i).trans
        (δ_comp_σ_self_apply (n := 1) (1 : Fin 2) i).symm)
      ((δ_comp_σ_self_apply (n := 1) (1 : Fin 2) i).trans
        (δ_comp_σ_succ_apply (n := 1) 0 i).symm)
  · refine (δ_naturality_apply _ _ _).symm.trans ?_
    refine Eq.trans (congrArg (A.app _)
      (a₂ := ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : D ⟶ D).app _ i, i))
      (Prod.ext ?_ (by exact δ_comp_σ_self_apply (n := 1) (0 : Fin 2) i)))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (vertArrows.endIncl_one_arrow τ) _) i).trans
        rfl)
    refine h₀.trans (Eq.trans ?_ (const_app_one_eq_σ _ _).symm)
    exact congrArg (D.σ 0) ((by ext j; fin_cases j; rfl))
  all_goals
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    intro d η hη
    refine bijective_comp_component τ _ (hfin _) η (hη.trans ?_)
    refine (δ_naturality_apply _ _ _).symm.trans (congrArg (A.app _) ?_)
  · exact Prod.ext (δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) i) h₂
  · exact Prod.ext (δ_comp_σ_self_apply (n := 1) (0 : Fin 2) i) h₀

end LanglandsTheory.Sections

end
