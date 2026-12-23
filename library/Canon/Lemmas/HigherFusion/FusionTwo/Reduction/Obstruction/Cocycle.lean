/-
The pentagon defects of a weak action form a cocycle.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.MergeData

/-!
# The defects of the pentagon form a cocycle

The orders in which the four products of five letters can be formed are the vertices of the
permutohedron.  Around its eight hexagons, six are pentagons and two are naturality equations,
and its six squares commute, so the scalars of the six pentagons cancel.

* `HigherFusion.Reduction.MergeData.Defect.five`: the equation at five letters.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.MergeData

variable {K : Type} [Mul K] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : MergeData K M}
  {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] [∀ g, (D.T g).IsLinear k] {z : K → K → K → K → k}
  {g h l p q a b c i d e j f t n : K}

/-- **The defects of the pentagon satisfy the cocycle equation at five letters**, provided the
source of the chase is not zero. -/
theorem Defect.five (hz : D.Defect z) (hgh : g * h = a) (hhl : h * l = b) (hlp : l * p = c)
    (hpq : p * q = i) (hal : a * l = d) (hgb : g * b = d) (hbp : b * p = e) (hhc : h * c = e)
    (hcq : c * q = j) (hli : l * i = j) (hdp : d * p = f) (hac : a * c = f) (hge : g * e = f)
    (heq : e * q = t) (hhj : h * j = t) (hbi : b * i = t) (hfq : f * q = n) (hgt : g * t = n)
    (haj : a * j = n) (hdi : d * i = n) (X : M)
    (hX : 𝟙 ((D.T q).map ((D.T p).map ((D.T l).map (D.mApp hgh X))) ≫
      (D.T q).map ((D.T p).map (D.mApp hal X)) ≫
      (D.T q).map (D.mApp hdp X) ≫ D.mApp hfq X) ≠ 0) :
    z g h l p * z g h c q * z a l p q = z h l p q * z g b p q * z g h l i := by
  have H1 := congrArg (fun β ↦ moveHead (mapThree (D.T q) β) (D.mApp hfq X))
    (hz hgh hhl hlp hal hgb hbp hhc hdp hac hge X)
  have H2 := congrArg (fun β ↦ (D.T q).map (D.mApp hlp ((D.T h).obj ((D.T g).obj X))) ◁ β)
    (hz hgh hhc hcq hac hge heq hhj hfq haj hgt X)
  have H4 := congrArg (fun β ↦ (D.T q).map ((D.T p).map ((D.T l).map (D.mApp hgh X))) ◁ β)
    (hz hal hlp hpq hdp hac hcq hli hfq hdi haj X)
  have H5 := congrArg (fun β ↦ D.mApp hpq ((D.T l).obj ((D.T h).obj ((D.T g).obj X))) ◁ β)
    (hz hgh hhl hli hal hgb hbi hhj hdi haj hgt X)
  have H7 := congrArg (fun β ↦
      (D.T q).map ((D.T p).map (D.mApp hhl ((D.T g).obj X))) ◁ β)
    (hz hgb hbp hpq hdp hge heq hbi hfq hdi hgt X)
  have H8 := congrArg (fun β ↦ moveHead β (D.mApp hgt X))
    (hz hhl hlp hpq hbp hhc hcq hli heq hbi hhj ((D.T g).obj X))
  have H3 := congrArg (fun β ↦ moveHead β (D.mApp haj X))
    (D.α_natCell hlp hpq hcq hli (D.mApp hgh X))
  have H6 := congrArg (fun β ↦ moveHead β (D.mApp hdi X))
    (D.natCell_natural hpq (D.assocCell hgh hhl hal hgb X))
  simp only [pentLeft, pentRight, moveHead_smul, mapThree_smul, LocallyLinear.whiskerLeft_smul,
    moveHead_comp, mapThree_comp, mapThree_moveFst, mapThree_whiskerLeft, moveHead_moveFst,
    moveHead_whiskerLeft, whiskerLeft_comp] at H1 H2 H3 H4 H5 H6 H7 H8
  let V :=
    (D.T q).map ((D.T p).map ((D.T l).map (D.mApp hgh X))) ◁
        (D.T q).map ((D.T p).map (D.mApp hal X)) ◁ (D.assocCell hdp hpq hfq hdi X) ≫
    (D.T q).map ((D.T p).map ((D.T l).map (D.mApp hgh X))) ◁
        moveFst (D.natCell hpq (D.mApp hal X)) (D.mApp hdi X) ≫
    moveFst (D.natCell hpq ((D.T l).map (D.mApp hgh X)))
        ((D.T i).map (D.mApp hal X) ≫ D.mApp hdi X) ≫
    D.mApp hpq ((D.T l).obj ((D.T h).obj ((D.T g).obj X))) ◁
        (D.T i).map ((D.T l).map (D.mApp hgh X)) ◁ (D.assocCell hal hli hdi haj X) ≫
    D.mApp hpq ((D.T l).obj ((D.T h).obj ((D.T g).obj X))) ◁
        moveFst (D.natCell hli (D.mApp hgh X)) (D.mApp haj X) ≫
    D.mApp hpq ((D.T l).obj ((D.T h).obj ((D.T g).obj X))) ◁
        D.mApp hli ((D.T h).obj ((D.T g).obj X)) ◁ (D.assocCell hgh hhj haj hgt X)
  let W :=
    moveFst (mapTwo (D.T q) (mapTwo (D.T p) (D.assocCell hgh hhl hal hgb X)))
        ((D.T q).map (D.mApp hdp X) ≫ D.mApp hfq X) ≫
    (D.T q).map ((D.T p).map (D.mApp hhl ((D.T g).obj X))) ◁
        moveFst (mapTwo (D.T q) (D.assocCell hgb hbp hdp hge X)) (D.mApp hfq X) ≫
    moveFst (mapTwo (D.T q) (D.assocCell hhl hlp hbp hhc ((D.T g).obj X)))
        ((D.T q).map (D.mApp hge X) ≫ D.mApp hfq X) ≫
    (D.T q).map (D.mApp hlp ((D.T h).obj ((D.T g).obj X))) ◁
        (D.T q).map (D.mApp hhc ((D.T g).obj X)) ◁ (D.assocCell hge heq hfq hgt X) ≫
    (D.T q).map (D.mApp hlp ((D.T h).obj ((D.T g).obj X))) ◁
        moveFst (D.assocCell hhc hcq heq hhj ((D.T g).obj X)) (D.mApp hgt X) ≫
    moveFst (D.assocCell hlp hpq hcq hli ((D.T h).obj ((D.T g).obj X)))
        (D.mApp hhj ((D.T g).obj X) ≫ D.mApp hgt X)
  have hforward : W = (z g h l p * z g h c q * z a l p q) • V := by
    dsimp only [W, V]
    simp only [mul_smul]
    rw [reassoc_of% H1]
    simp only [Linear.smul_comp, Category.assoc]
    congr 1
    rw [reassoc_of% H2]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    congr 1
    rw [reassoc_of% moveFst_comm]
    rw [← moveFst_comm, reassoc_of% H3, reassoc_of% H4]
    simp only [Linear.smul_comp, Category.assoc]
    congr 1
    rw [← reassoc_of% moveFst_comm]
  have hbackward : W = (z h l p q * z g b p q * z g h l i) • V := by
    dsimp only [W, V]
    simp only [mul_smul]
    rw [reassoc_of% moveFst_comm, H8]
    simp only [Linear.comp_smul]
    congr 1
    rw [reassoc_of% H7]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    congr 1
    rw [reassoc_of% moveFst_comm,
      ← reassoc_of% (moveFst_comm (D.natCell hpq (D.mApp hhl ((D.T g).obj X)))),
      reassoc_of% H6, H5]
    simp only [Linear.comp_smul]
  have hV : V ≠ 0 := fun h0 ↦ by
    have : IsIso V := by dsimp only [V]; infer_instance
    exact hX ((cancel_mono V).1 (by simp [h0]))
  exact (smul_left_injective k hV (hforward.symm.trans hbackward) :)

end HigherFusion.Reduction.MergeData
