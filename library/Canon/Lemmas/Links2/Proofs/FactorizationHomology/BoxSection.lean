import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CellSection
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.ConstantSection
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting

/-!
# The values of a family of algebras at the boxes of a bordism

Every map into the index of a grid of intervals has boxes over it, so the maps of a family of
algebras along its parameter are equivalences as soon as they are so at boxes.

## Main results

* `Published2.Links.FactorizationHomology.exists_toOver_eq`
* `Published2.Links.FactorizationHomology.forall_invertsPair_boxSection_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open Canon (NerveSection MultiSimplex SymmetricMonoidalQuasicategory BimoduleFamily)
open Canon.Bordism (CutBoxes IntervalGrid)
open InfinityCat.Rectification (boxCells)

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ}

/-- Every map into the index of a grid of intervals has boxes over it. -/
theorem exists_toOver_eq {k : MultiSimplex n} (I : IntervalGrid (fun i ↦ (k i).len) 0)
    (X : (Over k)ᵒᵖ) : ∃ Y, (CutBoxes.toOver k I).obj Y = X := by
  let r : ∀ i, Fin ((X.unop.left i).len + 1) → ℝ := fun i j => (j + 1) / ((X.unop.left i).len + 2)
  have hr₀ : ∀ i j, 0 < r i j := fun i j => by positivity
  have hr₁ : ∀ i j, r i j < 1 := fun i j => by
    rw [div_lt_one (by positivity)]
    have : (j : ℝ) < (X.unop.left i).len + 1 := by exact_mod_cast j.2
    linarith
  let t : ∀ i, Fin ((X.unop.left i).len + 1) → ℝ := fun i j =>
    (I i).lo ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀ +
      r i j * ((I i).hi ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀ -
        (I i).lo ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀)
  have ht : ∀ i, StrictMono (t i) := fun i j j' h => by
    have hr : r i j < r i j' := by
      have : (j : ℝ) < j' := by exact_mod_cast h
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hm := (X.unop.hom i).toOrderHom.monotone h.le
    have h₀ := (I i).monotone_lo Canon.Bordism.point₀ hm
    have h₁ := (I i).monotone_hi Canon.Bordism.point₀ hm
    have h₂ := mul_lt_mul_of_pos_right hr
      (sub_pos.2 ((I i).lo_lt_hi ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀))
    have h₃ := mul_nonneg (hr₀ i j').le (sub_nonneg.2 h₁)
    have h₄ := mul_nonneg (sub_pos.2 (hr₁ i j')).le (sub_nonneg.2 h₀)
    simp only [t]
    linarith
  have hlo : ∀ i j, (I i).lo ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀ < t i j :=
    fun i j => by
      have := (I i).lo_lt_hi ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀
      have := mul_pos (hr₀ i j) (sub_pos.2 this)
      simp only [t]
      linarith
  have hhi : ∀ i j, t i j < (I i).hi ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀ :=
    fun i j => by
      have := (I i).lo_lt_hi ((X.unop.hom i).toOrderHom j) Canon.Bordism.point₀
      have := mul_lt_mul_of_pos_right (hr₁ i j) (sub_pos.2 this)
      simp only [t]
      linarith
  exact ⟨{
    index := X.unop.left
    over := X.unop.hom
    left := fun i e => t i e.castSucc
    right := fun i e => t i e.succ
    left_lt_right := fun i e => ht i e.castSucc_lt_succ
    left_mem := fun i e => ⟨(hlo i _).le, hhi i _⟩
    right_mem := fun i e => ⟨hlo i _, (hhi i _).le⟩
    ordered := fun i e e' h => (ht i).monotone (Fin.succ_le_castSucc_iff.2 h) }, rfl⟩

variable {v : MultiSimplex (n + 1)}

/-- The maps of a family of algebras along its parameter are equivalences. -/
def InvertsParameter {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (s : BimoduleFamily G v) : Prop :=
  ∀ (y : (nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ) _⦋0⦌)
    (e : (SSet.stdSimplex.obj (v (Fin.last n)) : SSet.{0}) _⦋1⦌),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.toSection.app (m := op ⦋1⦌)
      ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y, e, SSet.stdSimplex.const 0 0 _)))

/-- Without parameters there are no maps along them. -/
theorem invertsParameter_of_len_eq_zero {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (s : BimoduleFamily G v) (h : (v (Fin.last n)).len = 0) : InvertsParameter s := fun y e => by
  have : Subsingleton (Fin ((v (Fin.last n)).len + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  refine NerveSection.isEquivalenceEdge_app_congr (s := s.toSection) ?_
    (NerveSection.isEquivalenceEdge_app_degenerate s.toSection
      ((y, SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) :
        (Canon.moritaDomain v ⦋0⦌) _⦋0⦌))
  exact Prod.ext rfl (Prod.ext (SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim _ _) rfl)

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (I : IntervalGrid (fun i ↦ (((MultiSimplex.firstIndices n).obj v) i).len) 0)
  (s : BimoduleFamily ((S.gridDiagram n).obj (Canon.SegalGamma.mk 1)) v)

/-- The values of a family of algebras at boxes. -/
def boxSection : NerveSection (fst (nerve (CutBoxes ((MultiSimplex.firstIndices n).obj v) I))
    (SSet.stdSimplex.obj (v (Fin.last n))) ≫ nerveMap (boxCells (CutBoxes.toOver
      ((MultiSimplex.firstIndices n).obj v) I))) S.diagram :=
  NerveSection.ofComp (G₀ := Canon.SegalGamma.ofSimplices n)
    ((s.toSection.push (S.oneLabel n)).pullback (lift (fst _ _ ≫ nerveMap (CutBoxes.toOver _ I))
      (lift (snd _ _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))))

/-- The maps of a family of algebras along its parameter are equivalences exactly when they are
so at boxes. -/
theorem forall_invertsPair_boxSection_iff :
    (∀ y e, NerveSection.InvertsPair (boxSection I s)
      ((nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) e) ↔ InvertsParameter s := by
  refine ⟨fun h y e => ?_, fun h y e => SSet.isEquivalenceEdge_mk'_app
    (h ((nerveMap (CutBoxes.toOver _ I)).app _ y) e) _⟩
  obtain ⟨Y, hY⟩ := exists_toOver_eq I (ComposableArrows.obj' y 0)
  let Y₀ : (nerve (CutBoxes ((MultiSimplex.firstIndices n).obj v) I)) _⦋0⦌ := ComposableArrows.mk₀ Y
  obtain rfl : (nerveMap (CutBoxes.toOver _ I)).app _ Y₀ = y := ComposableArrows.ext₀ hY
  have hi : ∀ Z, IsIso (Canon.SegalGamma.oneSmash Z) := fun Z =>
    ⟨Canon.SegalGamma.oneSmashInv _, Canon.SegalGamma.oneSmash_inv _,
      Canon.SegalGamma.oneSmashInv_oneSmash _⟩
  exact (@NerveSection.isEquivalenceEdge_map_iff _ _ S.diagram _ _ _ (hi _) _).1 (h Y₀ e)

end Published2.Links.FactorizationHomology
