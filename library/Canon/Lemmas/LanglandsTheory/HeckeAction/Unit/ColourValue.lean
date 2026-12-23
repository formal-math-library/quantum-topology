import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionUnit
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PartLifts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints

/-!
# The value at a kept position of tuples with a given restriction

A point over a tuple with one kept position gives, through the kept points over its operation, a
value on all points over that operation, and the tuples that restrict to degeneracies of the
point have this value there.

## Main results

* `LanglandsTheory.keptValue`: the value, with `LanglandsTheory.keptValue_proj`,
  `LanglandsTheory.isCoCartesianEdge_keptValue` and `LanglandsTheory.comp_eq_keptValue`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (operationPoints)

noncomputable section

namespace LanglandsTheory

variable {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}}
  {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'}

/-- Points over parts with a single part agree when their points do. -/
theorem comp_partPoints_ext {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {n : ℕ}
    {σ : ComposableArrows O n} {x₀ : SubOperation π σ} (hall : ∀ x, x = x₀) {Y : SSet.{u + 1}}
    {a b : Y ⟶ partPoints ω σ} (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) : a = b :=
  pullback.hom_ext (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => (hall _).trans (hall _).symm) fun _ _ _ =>
      Subsingleton.elim (α := SubOperation.Hom _ _) _ _) h

/-- A part over the operation of a kept position is a kept part. -/
theorem exists_keep_of_toOperation_eq (ι : PositionEmbedding Φ π π') {n : ℕ}
    {σ : ComposableArrows O n} {κ : KeptOperation ι} (x : SubOperation π σ)
    (hx : (SubOperation.toOperation σ).obj x = (KeptOperation.toWhole ι).obj κ) :
    ∃ x', (SubOperation.keep ι σ).obj x' = x := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain ⟨-, ht, -, hr⟩ := (Operation.mk.injEq ..).mp hx
  suffices H : ∀ (a : O), a = κ.tgt → ∀ r : Fin (π.obj a).card, HEq r (ι.toFun _ κ.root) →
      ∃ r', ι.toFun a r' = r by
    obtain ⟨r', hr'⟩ := H _ ht r hr
    exact ⟨⟨f, l, la, h₁, h₂, r'⟩, congrArg (SubOperation.mk f l la h₁ h₂) hr'⟩
  rintro _ rfl r hr
  exact ⟨κ.root, (eq_of_heq hr).symm⟩

section

variable (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{u + 1}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (κ : KeptOperation ι)
  [IsIso (keptPointsAt ι α hω κ)]
  (y₀ : CorrespondenceSimplex ω' β' p (op ⦋0⦌)) (x₀ : SubOperation π' y₀.1)
  (hx₀ : (SubOperation.toOperation y₀.1).obj x₀ = (KeptOperation.toKept ι).obj κ)

/-- The points over the kept image of an operation as points over a part of that operation. -/
def partOfOperation : operationPoints ω' ((KeptOperation.toKept ι).obj κ) ⟶ partPoints ω' y₀.1 :=
  pullback.lift (SSet.const (nerveEquiv.symm x₀)) (pullback.snd _ _)
    (((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ hx₀))).trans
      ((SSet.comp_const _ _).symm.trans pullback.condition))

/-- The value of a point at a part, on all points over the kept operation of the part. -/
def keptValue : operationPoints ω ((KeptOperation.toWhole ι).obj κ) ⟶ E :=
  inv (keptPointsAt ι α hω κ) ≫ partOfOperation ι p κ y₀ x₀ hx₀ ≫ y₀.2.1

include hβ in
/-- The value at a part with one position lies over one point. -/
theorem keptValue_proj (hone : (SubOperation.toFinPtd y₀.1).obj x₀ = FinPtd.of 1) :
    keptValue ι p α hω κ y₀ x₀ hx₀ ≫ p =
      lift (pullback.snd _ _ ≫ β) (SSet.const (nerveEquiv.symm (FinPtd.of 1))) := by
  rw [keptValue, Category.assoc, Category.assoc, y₀.2.2.1, IsIso.inv_comp_eq]
  refine (comp_lift _ _ _).trans (Eq.trans (congrArg₂ lift ?_ ?_) (comp_lift _ _ _).symm)
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ β') (pullback.lift_snd _ _ _))).trans (keptPointsAt_base ι α hω hβ κ).symm
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveMap _) (pullback.lift_fst _ _ _))).trans ?_
    exact (SSet.const_comp _ _).trans ((congrArg SSet.const
      (ComposableArrows.ext₀ hone)).trans (SSet.comp_const _ _).symm)

/-- The value has all edges coCartesian. -/
theorem isCoCartesianEdge_keptValue
    (e : (operationPoints ω ((KeptOperation.toWhole ι).obj κ) : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge p ((keptValue ι p α hω κ y₀ x₀ hx₀).app (op ⦋1⦌) e) :=
  y₀.2.2.2 _ (Subsingleton.elim (α := Fin 1) _ _)

/-- **Tuples that restrict to degeneracies of a point with one part have its value there.** -/
theorem comp_eq_keptValue (hinj : Function.Injective (KeptOperation.toWhole ι).obj)
    (hall : ∀ x, x = x₀) {d : SimplexCategoryᵒᵖ} (y : CorrespondenceSimplex ω β p d)
    (φ : op ⦋0⦌ ⟶ d) (hy : (correspondenceFamily.keep ι p α hω hβ).app d y =
      (correspondenceFamily ω' β' p).map φ y₀)
    {Y : SSet.{u + 1}} (c : Y ⟶ partPoints ω y.1)
    (hc : (c ≫ pullback.snd _ _) ≫ ω =
      SSet.const (nerveEquiv.symm ((KeptOperation.toWhole ι).obj κ))) :
    c ≫ y.2.1 = pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (c ≫ pullback.snd _ _) ((SSet.comp_const _ _).trans hc.symm) ≫
        keptValue ι p α hω κ y₀ x₀ hx₀ := by
  have : (KeptOperation.toWhole ι).Faithful := ⟨fun e => e⟩
  obtain ⟨c', hc', hc's⟩ := exists_comp_keep ι α hω hinj c hc
    fun x hx => exists_keep_of_toOperation_eq ι x hx
  have hs : ∀ (z z' : CorrespondenceSimplex ω' β' p d) (_ : z = z')
      (a : Y ⟶ partPoints ω' z.1), ∃ b : Y ⟶ partPoints ω' z'.1,
        b ≫ pullback.snd _ _ = a ≫ pullback.snd _ _ ∧ b ≫ z'.2.1 = a ≫ z.2.1 := by
    rintro z _ rfl a
    exact ⟨a, rfl, rfl⟩
  obtain ⟨b, hb, hb'⟩ := hs _ _ hy c'
  have hb₀ : b ≫ partPoints.restrict ω' y₀.1 φ.unop.toOrderHom =
      pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (c ≫ pullback.snd _ _)
        ((SSet.comp_const _ _).trans hc.symm) ≫ inv (keptPointsAt ι α hω κ) ≫
          partOfOperation ι p κ y₀ x₀ hx₀ := by
    refine comp_partPoints_ext hall ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (b ≫ ·) (pullback.lift_snd _ _ _))).trans (hb.trans (hc's.trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))))).symm
  refine ((congrArg (· ≫ y.2.1) hc').symm.trans (Category.assoc _ _ _)).trans (hb'.symm.trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ y₀.2.1) hb₀)).trans
    (by simp only [keptValue, Category.assoc])

end

end LanglandsTheory

end
