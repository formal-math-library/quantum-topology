import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion

/-!
# Homotopy classes of families in a fibre of a left fibration

A family `m` of points of `W` over one vertex `v` of the base of `p : W ⟶ K` is a map to the
fibre at `v`; its class is the homotopy class of that map.  Homotopies over the vertex give equal
classes, and for a left fibration two families over one edge whose starts have one class have
ends with one class: transport along the edge is well defined on classes.

## Main definitions and results

* `InfinityCat.fibreLift`, `InfinityCat.fibreClass`;
* `InfinityCat.fibreClass_eq_of_homotopy`, `InfinityCat.exists_homotopy_of_fibreClass_eq`;
* `InfinityCat.fibreClass_eq_of_edge`: transport on classes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {W W' K L L' : SSet.{u}} {p : W ⟶ K} {p' : W' ⟶ K} {v : K _⦋0⦌}

/-- A family of points over a vertex, as a map to the fibre. -/
def fibreLift (m : L ⟶ W) (hm : m ≫ p = SSet.const v) :
    L ⟶ pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) :=
  pullback.lift m (SSet.stdSimplex.isTerminalObj₀.from L) (by rw [hm, SSet.comp_const])

/-- The map to the fibre is given by the family. -/
theorem fibreLift_fst (m : L ⟶ W) (hm : m ≫ p = SSet.const v) :
    fibreLift m hm ≫ pullback.fst _ _ = m :=
  pullback.lift_fst _ _ _

/-- The class of a family of points over a vertex. -/
def fibreClass (m : L ⟶ W) (hm : m ≫ p = SSet.const v) :
    HigherCat.HomotopyClass L (pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) :=
  HigherCat.HomotopyClass.mk (fibreLift m hm)

/-- **Homotopic families have one class.** -/
theorem fibreClass_eq_of_homotopy {m m' : L ⟶ W} {hm : m ≫ p = SSet.const v}
    {hm' : m' ≫ p = SSet.const v} (H : L ⊗ Δ[1] ⟶ W) (hH : H ≫ p = SSet.const v)
    (h₀ : ι₀ ≫ H = m) (h₁ : ι₁ ≫ H = m') : fibreClass m hm = fibreClass m' hm' := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder
    (pullback.lift H (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [hH, SSet.comp_const])) ?_ ?_)
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, h₀, fibreLift_fst]
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, h₁, fibreLift_fst]

/-- Homotopic families have one class, the interval first. -/
theorem fibreClass_eq_of_endIncl {m m' : L ⟶ W} {hm : m ≫ p = SSet.const v}
    {hm' : m' ≫ p = SSet.const v} (H : Δ[1] ⊗ L ⟶ W) (hH : H ≫ p = SSet.const v)
    (h₀ : endIncl 0 L ≫ H = m) (h₁ : endIncl 1 L ≫ H = m') :
    fibreClass m hm = fibreClass m' hm' := by
  refine fibreClass_eq_of_homotopy ((β_ L Δ[1]).hom ≫ H)
    (by rw [Category.assoc, hH, SSet.comp_const]) ?_ ?_
  · rw [SSet.ι₀, ← Category.assoc, lift_braiding_hom]
    exact h₀
  · rw [SSet.ι₁, ← Category.assoc, lift_braiding_hom]
    exact h₁

/-- A map over the base acts on classes. -/
theorem fibreClass_map {m m' : L ⟶ W} {hm : m ≫ p = SSet.const v}
    {hm' : m' ≫ p = SSet.const v} (f : W ⟶ W') (hf : f ≫ p' = p)
    (h : fibreClass m hm = fibreClass m' hm') :
    fibreClass (p := p') (v := v) (m ≫ f) (by rw [Category.assoc, hf, hm]) =
      fibreClass (p := p') (v := v) (m' ≫ f) (by rw [Category.assoc, hf, hm']) := by
  let F : pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ⟶
      pullback p' (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) :=
    pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have key : ∀ (n : L ⟶ W) (hn : n ≫ p = SSet.const v),
      fibreLift n hn ≫ F =
        fibreLift (p := p') (v := v) (n ≫ f) (by rw [Category.assoc, hf, hn]) := fun n hn => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, fibreLift_fst, ← Category.assoc, fibreLift_fst]
  show HigherCat.HomotopyClass.mk _ = HigherCat.HomotopyClass.mk _
  rw [← key m hm, ← key m' hm']
  exact congrArg (HigherCat.HomotopyClass.postcomp _ F) h

/-- A map of parameters acts on classes. -/
theorem fibreClass_comp {m m' : L ⟶ W} {hm : m ≫ p = SSet.const v}
    {hm' : m' ≫ p = SSet.const v} (g : L' ⟶ L) (h : fibreClass m hm = fibreClass m' hm') :
    fibreClass (g ≫ m) (by rw [Category.assoc, hm, SSet.comp_const] : (g ≫ m) ≫ p = SSet.const v) =
      fibreClass (g ≫ m') (by rw [Category.assoc, hm', SSet.comp_const]) := by
  have key : ∀ (n : L ⟶ W) (hn : n ≫ p = SSet.const v),
      g ≫ fibreLift n hn = fibreLift (g ≫ n) (by rw [Category.assoc, hn, SSet.comp_const]) :=
    fun n hn => pullback.hom_ext (by rw [Category.assoc, fibreLift_fst, fibreLift_fst])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  show HigherCat.HomotopyClass.mk _ = HigherCat.HomotopyClass.mk _
  rw [← key m hm, ← key m' hm']
  exact congrArg (HigherCat.HomotopyClass.precomp g _) h

section LeftFibration

variable (hp : SSet.leftFibrations p)

include hp

/-- The fibres of a left fibration are Kan complexes. -/
theorem kanComplex_fibre_of_leftFibration (v : K _⦋0⦌) :
    KanComplex (pullback p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) := by
  have h : SSet.leftFibrations (pullback.snd p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hp
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := h.fibration_of_kanComplex
  exact (isFibrant_iff_of_isTerminal (pullback.snd p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K))
    stdSimplex.isTerminalObj₀).2 inferInstance

/-- **Families with one class are homotopic over the vertex.** -/
theorem exists_homotopy_of_fibreClass_eq {m m' : L ⟶ W} {hm : m ≫ p = SSet.const v}
    {hm' : m' ≫ p = SSet.const v} (h : fibreClass m hm = fibreClass m' hm') :
    ∃ H : L ⊗ Δ[1] ⟶ W, H ≫ p = SSet.const v ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' := by
  have := kanComplex_fibre_of_leftFibration hp v
  obtain ⟨G⟩ := HigherCat.nonempty_homotopy_of_mk_eq h
  refine ⟨G.h ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  · rw [← Category.assoc, G.h₀, fibreLift_fst]
  · rw [← Category.assoc, G.h₁, fibreLift_fst]

/-- **Transport is well defined on classes**: two families over one edge whose starts have one
class have ends with one class. -/
theorem fibreClass_eq_of_edge {g : L ⊗ Δ[1] ⟶ K} (F F' : L ⊗ Δ[1] ⟶ W) (hF : F ≫ p = g)
    (hF' : F' ≫ p = g) {v₀ v₁ : K _⦋0⦌} (hg₀ : ι₀ ≫ g = SSet.const v₀)
    (hg₁ : ι₁ ≫ g = SSet.const v₁)
    (h : fibreClass (ι₀ ≫ F) (by rw [Category.assoc, hF, hg₀] :
        (ι₀ ≫ F) ≫ p = SSet.const v₀) =
      fibreClass (ι₀ ≫ F') (by rw [Category.assoc, hF', hg₀])) :
    fibreClass (ι₁ ≫ F) (by rw [Category.assoc, hF, hg₁] : (ι₁ ≫ F) ≫ p = SSet.const v₁) =
      fibreClass (ι₁ ≫ F') (by rw [Category.assoc, hF', hg₁]) := by
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_homotopy_of_fibreClass_eq hp h
  have : Mono (ι₀ : L ⟶ L ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  have := leftAnodyne_ι₀ (L ⊗ Δ[1] : SSet.{u}) p hp
  have sq : CommSq G (ι₀ : (L ⊗ Δ[1] : SSet.{u}) ⟶ (L ⊗ Δ[1]) ⊗ Δ[1]) p
      (fst L Δ[1] ▷ Δ[1] ≫ g) :=
    ⟨by rw [hG, ι₀_comp_assoc, hg₀, SSet.comp_const]⟩
  have hT : sq.lift ≫ p = fst L Δ[1] ▷ Δ[1] ≫ g := sq.fac_right
  have hTG : ι₀ ≫ sq.lift = G := sq.fac_left
  have key : ∀ (e : L ⟶ L ⊗ Δ[1]) (Φ : L ⊗ Δ[1] ⟶ W) (hΦ : Φ ≫ p = g),
      e ≫ fst L Δ[1] = 𝟙 L → e ≫ G = ι₀ ≫ Φ →
      fibreClass (ι₁ ≫ Φ) (by rw [Category.assoc, hΦ, hg₁] : (ι₁ ≫ Φ) ≫ p = SSet.const v₁) =
        fibreClass (e ≫ ι₁ ≫ sq.lift) (by
          rw [Category.assoc, Category.assoc, hT, ι₁_comp_assoc, hg₁, SSet.comp_const,
            SSet.comp_const]) := by
    intro e Φ hΦ he heG
    have h₁ : ι₀ ≫ Φ = ι₀ ≫ e ▷ Δ[1] ≫ sq.lift := by rw [ι₀_comp_assoc, hTG, heG]
    have h₂ : Φ ≫ p = (e ▷ Δ[1] ≫ sq.lift) ≫ p := by
      rw [hΦ, Category.assoc, hT, ← comp_whiskerRight_assoc, he, id_whiskerRight,
        Category.id_comp]
    obtain ⟨H, H₀, H₁, hH, -⟩ := hp.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ L) Φ
      (e ▷ Δ[1] ≫ sq.lift) h₁ h₂
    refine fibreClass_eq_of_homotopy (ι₁ ▷ Δ[1] ≫ H) ?_ ?_ ?_
    · rw [Category.assoc, hH, whiskerRight_fst_assoc, hΦ, hg₁, SSet.comp_const]
    · rw [ι₀_comp_assoc, H₀]
    · rw [ι₁_comp_assoc, H₁, ι₁_comp_assoc]
  refine (key ι₀ F hF (SSet.ι₀_fst _) hG₀).trans
    (Eq.trans ?_ (key ι₁ F' hF' (SSet.ι₁_fst _) hG₁).symm)
  exact fibreClass_eq_of_homotopy (ι₁ ≫ sq.lift)
    (by rw [Category.assoc, hT, ι₁_comp_assoc, hg₁, SSet.comp_const]) rfl rfl

end LeftFibration

end InfinityCat
