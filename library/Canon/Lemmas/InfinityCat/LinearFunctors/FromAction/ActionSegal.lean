import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Points
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The Segal condition of a left action

Under `γ`, the object `([n], 1)` of `Δᵒᵖ × [1]` has the `n` elementary intervals of `[n]` as its
points, and `([n], 0)` has one point more, the module.  So a coCartesian fibration over `Δᵒᵖ × [1]`
satisfies the Segal condition if its fibre over `([n], 1)` is the product of `n` copies of that over
`([1], 1)`, and its fibre over `([n], 0)` is the product of those over `([n], 1)` and `([0], 0)`
(compare Lurie, *Higher algebra*, Definition 4.2.2.2).

## Main results

* `InfinityCat.LeftModuleApproximation.mk₁_eq_of_fibre_eq`: an arrow that selects one point is
  determined by this point.
* `InfinityCat.LeftModuleApproximation.hasSegalFibres_of_action`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension (isEquivalence_pi_lift_equiv)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat

/-- Maps to `n + 1` factors are jointly an equivalence if the first one and the product of the
others are. -/
theorem isEquivalence_pi_lift_succ {A : SSet.{u}} {n : ℕ} {Z : Fin (n + 1) → SSet.{u}}
    {G : ∀ i, A ⟶ Z i} (h : IsEquivalence (lift (G 0) (Pi.lift fun i : Fin n => G i.succ))) :
    IsEquivalence (Pi.lift G) := by
  let e : (Z 0 ⊗ ∏ᶜ fun i : Fin n => Z i.succ) ≅ ∏ᶜ Z :=
    (extendFanIsLimit Z (productIsProduct fun i : Fin n => Z i.succ)
      (tensorProductIsBinaryProduct (Z 0) (∏ᶜ fun i : Fin n => Z i.succ))).conePointUniqueUpToIso
        (productIsProduct Z)
  have he : lift (G 0) (Pi.lift fun i : Fin n => G i.succ) ≫ e.hom = Pi.lift G :=
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π]
      refine (congrArg (lift (G 0) (Pi.lift fun i : Fin n => G i.succ) ≫ ·)
        (IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk i))).trans ?_
      induction i using Fin.cases with
      | zero => exact lift_fst _ _
      | succ i => exact (lift_snd_assoc _ _ _).trans (Pi.lift_π _ _)
  have := h.2.1
  have := quasicategory_of_iso e
  exact he ▸ h.comp (isEquivalence_of_isIso e.hom)

namespace LeftModuleApproximation

/-- The arrows to values of `γ` that select one point are determined by this point. -/
theorem mk₁_eq_of_fibre_eq {s t t' : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)}
    (ht : (lmGamma.obj t).down.n = 1) (ht' : (lmGamma.obj t').down.n = 1) {f : s ⟶ t} {f' : s ⟶ t'}
    {i} (h : ∀ j, (ULift.downFunctor.map (lmGamma.map f)).toAss.fibre j = [i])
    (h' : ∀ j, (ULift.downFunctor.map (lmGamma.map f')).toAss.fibre j = [i]) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' := by
  obtain rfl : t = t' := by
    have hc := (col_eq_of_fibre (h ⟨0, Nat.one_pos.trans_eq ht.symm⟩)).symm.trans
      (col_eq_of_fibre (h' ⟨0, Nat.one_pos.trans_eq ht'.symm⟩))
    have hn := gamma_n t.down
    have hn' := gamma_n t'.down
    change (lcutGammaFunctor.obj t.down).n = 1 at ht
    change (lcutGammaFunctor.obj t'.down).n = 1 at ht'
    have h₀ : 0 = t.down.1.unop.len ↔ 0 = t'.down.1.unop.len := by
      have e := (gamma_col t.down _).symm.trans (hc.trans (gamma_col t'.down _))
      split_ifs at e with h₁ h₂ h₂
      exacts [iff_of_true h₁ h₂, iff_of_false h₁ h₂]
    have h₁ := t.down.2.isLt
    have h₂ := t'.down.2.isLt
    refine ULift.ext _ _ (Prod.ext (congrArg op (SimplexCategory.ext ?_)) (Fin.ext ?_))
    · change (unop t.down.1).len = (unop t'.down.1).len
      omega
    · omega
  exact congrArg ComposableArrows.mk₁ (eq_of_map_eq ht (hom_ext fun j => (h j).trans (h' j).symm) i
    (h _))

/-- A fibre of a value of `γ` that begins one place before the next one. -/
theorem fibre_eq_of_start {s t : SimplexCategoryᵒᵖ × Fin 2} {f : s ⟶ t}
    {i : Fin (lcutGammaFunctor.obj s).n} {j : Fin (lcutGammaFunctor.obj t).n}
    (h₀ : start f j = i) (h₁ : start f (j + 1) = i + 1) :
    (lcutGammaFunctor.map f).toAss.fibre j = [i] := by
  rw [fibre_gamma, h₀, h₁, List.drop_take_succ_eq_cons_getElem _ _ (by simp), List.getElem_finRange]
  simp

/-- The objects of `Δᵒᵖ × [1]`. -/
abbrev level (n : ℕ) (i : Fin 2) : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2) := ULift.up (op ⦋n⦌, i)

/-- The arrows to the elementary intervals. -/
def toCell {n : ℕ} (k : Fin n) {i j : Fin 2} (h : i ≤ j) : level.{u} n i ⟶ level 1 j :=
  ((SimplexCategory.mkOfSucc k).op, homOfLE h)

/-- The arrow to the last vertex. -/
def toLast (n : ℕ) : level.{u} n 0 ⟶ level 0 0 :=
  ((SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op, 𝟙 _)

/-- The arrow that forgets the module. -/
def toAlgebra (n : ℕ) : level.{u} n 0 ⟶ level n 1 :=
  (𝟙 _, homOfLE zero_le_one)

/-- These arrows select one point. -/
theorem fibre_toCell {n : ℕ} (k : Fin n) {i : Fin 2} (h : i ≤ 1)
    (l : Fin (lmGamma.obj (level.{u} n i)).down.n) (hl : (l : ℕ) = k) (j) :
    (ULift.downFunctor.map (lmGamma.map (toCell.{u} k h))).toAss.fibre j = [l] := by
  have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.isLt
  refine fibre_eq_of_start (f := toCell.{u} k h) ?_ ?_
  · rw [hj, start_of_le _ (Nat.zero_le _)]
    exact hl.symm
  · rw [hj, start_of_le _ le_rfl]
    exact congrArg (· + 1) hl.symm

/-- This arrow selects the module. -/
theorem fibre_toLast (n : ℕ) (j) :
    (ULift.downFunctor.map (lmGamma.map (toLast.{u} n))).toAss.fibre j = [Fin.last n] := by
  have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.isLt
  refine fibre_eq_of_start (f := toLast.{u} n) ?_ ?_
  · rw [hj, start_of_le _ (Nat.zero_le _)]
    rfl
  · rw [hj, start_of_lt _ Nat.one_pos]
    rfl

variable {E : SSet.{u}} {P : E ⟶ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))}

/-- **The Segal condition of a left action** gives that of the values of `γ`. -/
theorem hasSegalFibres_of_action (hP : IsCoCartesianFibration P)
    (h₁ : ∀ n, ∃ F : Fin n → ((fibre P (nerveEquiv.symm (level n 1)) : SSet.{u}) ⟶
        fibre P (nerveEquiv.symm (level 1 1))),
      (∀ k, IsAssociatedFunctor P (nerve.edgeMk (toCell k le_rfl)) (F k)) ∧
        IsEquivalence (Pi.lift F))
    (h₀ : ∀ n, ∃ G H, IsAssociatedFunctor P (nerve.edgeMk (toAlgebra n)) G ∧
      IsAssociatedFunctor P (nerve.edgeMk (toLast n)) H ∧ IsEquivalence (lift G H)) :
    HasSegalFibres P := by
  rintro ⟨⟨⟨n⟩, i⟩⟩ t f ht hf
  induction n using SimplexCategory.rec with | _ n => ?_
  obtain ⟨F, hF, hFe⟩ := h₁ n
  fin_cases i
  · let X : Fin (n + 1) → ULift.{u} (SimplexCategoryᵒᵖ × Fin 2) :=
      Fin.cases (level 0 0) fun _ => level 1 1
    let a : ∀ k, level.{u} n 0 ⟶ X k := Fin.cases (toLast.{u} n) fun k => toCell.{u} k zero_le_one
    choose D hD using fun k => IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (nerve.edgeMk (a k))
    obtain ⟨G, H, hG, hH, hE⟩ := h₀ n
    have key : IsEquivalence (Pi.lift D) := by
      refine isEquivalence_pi_lift_succ ?_
      have e₀ : AreNaturallyEquivalent H (D 0) := hH.areNaturallyEquivalent hP rfl (hD 0)
      have e₁ (k : Fin n) : AreNaturallyEquivalent (G ≫ F k) (D k.succ) :=
        hG.areNaturallyEquivalent_comp hP (χ := toCell k zero_le_one)
          (Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)) (hF k) (hD k.succ)
      have := hP.1
      have := hFe.2.1
      have := quasicategory_fibre P (nerveEquiv.symm (level.{u} 0 0))
      have hb {A B C D : SSet.{u}} (g : A ⟶ B) (f : B ⟶ C) (h : A ⟶ D) :
          (lift g h ≫ (f ⊗ₘ 𝟙 D)) ≫ (β_ C D).hom = lift h (g ≫ f) := by ext <;> simp
      have e₂ := hE.comp (LanglandsTheory.isEquivalence_tensorHom hFe (isEquivalence_of_isIso (𝟙 _)))
      have := e₂.2.1
      have := quasicategory_of_iso (β_ (∏ᶜ fun _ : Fin n => (fibre P (nerveEquiv.symm
        (level.{u} 1 1)) : SSet.{u})) (fibre P (nerveEquiv.symm (level.{u} 0 0)) : SSet.{u}))
      have e₃ := e₂.comp (isEquivalence_of_isIso (β_ _ _).hom)
      rw [hb, show G ≫ Pi.lift F = Pi.lift fun k => G ≫ F k from
        Pi.hom_ext _ _ fun k => by simp] at e₃
      refine e₃.of_areNaturallyEquivalent ?_
      exact e₀.prod_lift (AreNaturallyEquivalent.pi_lift e₁)
    refine KanExtension.exists_isEquivalence_pi_lift_congr
      (φ := fun k => nerve.edgeMk (a (finRotate (n + 1) k))) rfl (fun k => ?_)
      ⟨fun k => D (finRotate (n + 1) k), fun k => hD _,
        isEquivalence_pi_lift_equiv (F := D) (finRotate _) key⟩
    induction k using Fin.lastCases with
    | last =>
      exact (congrArg (fun k => ComposableArrows.mk₁ (a k)) finRotate_last).trans
        (mk₁_eq_of_fibre_eq rfl (ht _) (fibre_toLast.{u} n) (hf _))
    | cast k =>
      exact (congrArg (fun k => ComposableArrows.mk₁ (a k)) ((finRotate_apply _).trans
        Fin.coeSucc_eq_succ)).trans (mk₁_eq_of_fibre_eq rfl (ht _)
          (fibre_toCell.{u} k zero_le_one k.castSucc rfl) (hf _))
  · exact KanExtension.exists_isEquivalence_pi_lift_congr
      (φ := fun k => nerve.edgeMk (toCell k le_rfl)) rfl (fun k => mk₁_eq_of_fibre_eq rfl (ht k)
        (fibre_toCell.{u} k le_rfl k rfl) (hf k)) ⟨F, hF, hFe⟩

end LeftModuleApproximation

end InfinityCat
