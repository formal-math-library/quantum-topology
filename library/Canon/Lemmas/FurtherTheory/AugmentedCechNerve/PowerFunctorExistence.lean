import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorUnique
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension

/-!
# Power functors exist where finite products do

In a quasicategory an object with finite powers has a power functor: the right Kan extension of the
object from the point to finite sets (Lurie, *Higher topos theory*, Lemma 4.3.2.13).  So in a
quasicategory with finite products every object has one.

## Main results

* `FurtherTheory.AugmentedCechNerve.exists_isPowerFunctor_of_powers`: objects with finite powers.
* `FurtherTheory.AugmentedCechNerve.exists_isPowerFunctor`: finite products.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FintypeCat InfinityCat InfinityCat.KanExtension InfinityCat.NerveCone

noncomputable section

namespace FurtherTheory.AugmentedCechNerve

section Join

variable {K : Type u} [Category.{v} K] [Quiver.IsThin K] (hK : ∀ {k k' : K}, (k ⟶ k') → k = k')
  {C : SSet.{max u v}}

/-- A cocone on a discrete category is the family of the legs of a cone. -/
theorem exists_comp_eq_cocone {h : nerve K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ C, legs hK 0 ≫ F = h ∧ F.app _ apex = x := by
  rcases isEmpty_or_nonempty K with hK₀ | ⟨⟨k₀⟩⟩
  · refine ⟨SSet.const x, ?_, SSet.const_app_vertex _ _⟩
    ext d ⟨σ, s⟩
    exact isEmptyElim ((σ : ComposableArrows K d.unop.len).obj 0)
  have : Nonempty K := ⟨k₀⟩
  let g : K → ((Δ[0 + 1] : SSet.{max u v}) ⟶ C) := fun k =>
    lift (SSet.const (nerveEquiv.symm k)) (𝟙 Δ[1]) ≫ h
  have hend : ∀ k : K, SSet.stdSimplex.δ 0 ≫ g k = SSet.const x := fun k => by
    have e : SSet.stdSimplex.δ (n := 0) 0 ≫ lift (SSet.const (nerveEquiv.symm k)) (𝟙 Δ[1]) =
        (SSet.const (nerveEquiv.symm k) : Δ[0] ⟶ nerve K) ≫ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ rfl (SSet.hom_ext fun _ =>
        ConcreteCategory.hom_ext _ _ fun z => SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ a : Fin 1, (0 : Fin 2).succAbove a = 1) (stdSimplex.asOrderHom z l))
    rw [reassoc_of% e, hx, comp_const]
  obtain ⟨F, hF⟩ := FreeSections.exists_join_desc hK g fun k k' => (hend k).trans (hend k').symm
  refine ⟨F, ?_, ?_⟩
  · ext d ⟨σ, s⟩
    let k := (σ : ComposableArrows K d.unop.len).obj 0
    have e : (SSet.const (nerveEquiv.symm k) : Δ[1] ⟶ nerve K).app d s = σ :=
      CategoryTheory.Functor.ext (fun i => hK ((σ : ComposableArrows K d.unop.len).map
        (homOfLE (Fin.zero_le i)))) fun _ _ _ => Subsingleton.elim _ _
    exact (congrArg (fun φ : Δ[0 + 1] ⟶ C => φ.app d s) (hF k)).trans
      (congrArg (fun z => h.app d (z, s)) e)
  · have e := congrArg (fun φ : (Δ[0] : SSet.{max u v}) ⟶ C => φ.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) ((congrArg (SSet.stdSimplex.δ 0 ≫ ·) (hF k₀)).trans (hend k₀))
    refine Eq.trans ?_ (e.trans (SSet.const_app_vertex _ _))
    exact congrArg (F.app _) (ComposableArrows.ext₀ rfl)

/-- The base of a cone is the start of its legs. -/
theorem nerveMap_inclLeft_eq : nerveMap (Join.inclLeft K (Fin 1)) = ι₀ ≫ legs hK 0 := by
  ext d σ
  refine join_chain_ext fun i => ?_
  exact congrArg Join.left (hK ((σ : ComposableArrows K d.unop.len).map
    (homOfLE (Fin.zero_le i)))).symm

end Join

variable {E : SSet.{u}}

/-- The cocone of the points of a finite set, as the legs of a cone. -/
theorem whiskerRight_legs_outsideCone (F : nerve Skeleton.{u}ᵒᵖ ⟶ E) (n : ℕ) :
    (pointsNerveIso n).hom ▷ Δ[1] ≫ legs pointsBelow_eq_of_hom 0 ≫
      nerveMap (outsideCone (fun a : Skeleton.{u}ᵒᵖᵒᵖ => IsPoint a.unop)
        (op (op (Skeleton.mk n)))) ≫ dual (𝟭 _) F = pointsCocone F n := by
  refine DiscreteShape.hom_ext fun i => SSet.yonedaEquiv.injective ?_
  refine congrArg (fun z => (opFunctor.map F).app _ z) (opObjEquiv.injective ?_)
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  all_goals rfl

/-- The nerve of one point is a point. -/
def onePointIso : nerve (Discrete (ULift.{u} (Fin 1))) ≅ (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := SSet.const (nerveEquiv.symm ⟨⟨0⟩⟩)
  hom_inv_id := by
    ext d σ i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **An object with finite powers in a quasicategory has a power functor.** -/
theorem exists_isPowerFunctor_of_powers [Quasicategory E] (c : E _⦋0⦌)
    (hc : ∀ n : ℕ, ∃ (h : nerve (Discrete (ULift.{u} (Fin n))) ⊗ Δ[1] ⟶ E.op) (x : E.op _⦋0⦌),
      ι₀ ≫ h = SSet.const (opObjEquiv.symm c) ∧ IsColimitCocone h x) :
    ∃ F, IsPowerFunctor c F := by
  have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
  choose h x h₀ hh using hc
  have hleg : ∀ n, ∃ P : nerve (Join (PointsBelow.{u} n) (Fin 1)) ⟶ E.op,
      legs pointsBelow_eq_of_hom 0 ≫ P = (pointsNerveIso n).inv ▷ Δ[1] ≫ h n ∧
        P.app _ apex = x n := fun n =>
    exists_comp_eq_cocone _ (by rw [ι₁_comp_assoc, (hh n).choose, comp_const])
  choose P hP hPx using hleg
  have hPh : ∀ n, (pointsNerveIso n).hom ▷ Δ[1] ≫ legs pointsBelow_eq_of_hom 0 ≫ P n = h n := by
    intro n
    rw [hP, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  let Y : Skeleton.{u}ᵒᵖᵒᵖ → Prop := fun a => IsPoint a.unop
  obtain ⟨F, hFc, -, hF⟩ := exists_chainsIn_extension (q := terminal.from E) (Y := Y)
    (SSet.const c) (terminal.from _) (terminal.hom_ext _ _) (fun b _ => P b.unop.unop.len)
    (fun _ _ => (IsTerminal.isTerminalObj SSet.opFunctor _ terminalIsTerminal).hom_ext _ _)
    (fun b _ => isColimitOver_of_isColimitCocone_legs pointsBelow_eq_of_hom
      (IsTerminal.isTerminalObj SSet.opFunctor _ terminalIsTerminal) _ (by
        refine (isColimitCocone_whiskerRight_iff (pointsNerveIso b.unop.unop.len) _ _ ?_).1 ?_
        · rw [hP, ι₁_comp_assoc, (hh _).choose, comp_const, hPx]
        · rw [hPh, hPx]
          exact hh _))
    (fun b _ => by
      have e : nerveMap (Join.inclLeft (PointsBelow.{u} b.unop.unop.len) (Fin 1)) ≫
          P b.unop.unop.len = SSet.const (opObjEquiv.symm c) := by
        rw [nerveMap_inclLeft_eq pointsBelow_eq_of_hom, Category.assoc, hP, ι₀_comp_assoc, h₀,
          comp_const]
      refine e.trans ?_
      rw [belowGiven, opFunctor_map_const, comp_const, comp_const]
      rfl)
  have hFx : ∀ {d : SimplexCategoryᵒᵖ} (z : (nerve Skeleton.{u}ᵒᵖ).obj d),
      (∀ i, IsPoint ((z : ComposableArrows _ d.unop.len).obj i)) →
        F.app d z = (SSet.const c : nerve Skeleton.{u}ᵒᵖ ⟶ E).app d z := fun {d} z hz =>
    congrArg (fun φ : (chainsIn Y : SSet.{u}) ⟶ E => φ.app d ⟨z, hz⟩) hFc
  have hpt : F.app (op ⦋0⦌) (nerveEquiv.symm (op (Skeleton.mk 1))) = c :=
    (hFx _ fun _ => rfl).trans (SSet.const_app_vertex _ _)
  refine ⟨F, ⟨⟨(SSet.Edge.id c).ofEq hpt.symm rfl, ?_⟩, fun n => ?_⟩⟩
  · exact isInvertibleEdge_of_edge_eq (f := SSet.Edge.id c) rfl (isInvertibleEdge_id c)
  by_cases hn : n = 1
  · subst hn
    have e : pointsCocone F 1 = onePointIso.hom ▷ Δ[1] ≫ SSet.const (opObjEquiv.symm c) := by
      have key : ∀ a, (transformationFunctor (pointsCofan.{u} 1).ι).obj a = Skeleton.mk 1 := by
        rintro ⟨a, j⟩
        fin_cases a <;> rfl
      rw [comp_const]
      ext d z
      exact congrArg opObjEquiv.symm (hFx _ fun i => congrArg op (key _))
    rw [e, hpt]
    exact (isColimitCocone_whiskerRight_iff onePointIso _ _ (comp_const _ _)).2
      (isColimitCocone_const_stdSimplex_zero _)
  · have hb : ¬ Y (op (op (Skeleton.mk n))) := fun h => hn
      (congrArg (fun a : Skeleton.{u}ᵒᵖ => a.unop.len) h)
    have e : pointsCocone F n = h n := by
      rw [← whiskerRight_legs_outsideCone, hF _ hb]
      exact hPh n
    rw [e]
    convert hh n using 1
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌) apex) (hF _ hb)).trans (hPx n))
    exact congrArg (fun z => opObjEquiv.symm (F.app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)

/-- **In a quasicategory with finite products every object has a power functor.** -/
theorem exists_isPowerFunctor [Quasicategory E]
    (hE : ∀ n : ℕ, InfinityCat.HasColimitsOfShape (nerve (Discrete (ULift.{u} (Fin n)))) E.op)
    (c : E _⦋0⦌) : ∃ F, IsPowerFunctor c F :=
  exists_isPowerFunctor_of_powers c fun n => hE n _

end FurtherTheory.AugmentedCechNerve
