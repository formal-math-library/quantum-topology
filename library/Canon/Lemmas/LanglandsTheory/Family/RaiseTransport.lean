import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Transports along a lift of the raising

A lift of the move that raises levels to `1` gives a transport from the part of each output at the
start to its part at the end, and loops at the spaces of the latter.

## Main results

* `LanglandsTheory.exists_raiseTransport`
* `LanglandsTheory.exists_raiseLoop`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {σ : ComposableArrows O 1}
  {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

include hH

/-- The parts of the moved points of the space of a part. -/
theorem movedSpace_obj {x : SubOperation π σ} (hx : (1 : Fin 2) ≤ x.last) {d : SimplexCategoryᵒᵖ}
    (z : (partSpace ω x ⊗ Δ[1]).obj d) (i : Fin (d.unop.len + 1)) :
    ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d
      ((movedSpace H hx).app d z)).obj i =
        moveObj raiseMap ⟨x, hx⟩ (stdSimplex.asOrderHom z.2 i) := by
  refine (hH.obj_app (((toEndingPoints ω hx ≫ toHighPoints β) ▷ Δ[1]).app d z) i).trans ?_
  exact congrArg (fun y => moveObj raiseMap y _) (Subtype.ext (fst_toPoints_obj x z.1 i))

/-- The moved points stay in place in the base. -/
theorem movedSpace_base {x : SubOperation π σ} (hx : (1 : Fin 2) ≤ x.last) :
    movedSpace H hx ≫ pullback.snd _ _ ≫ β = fst _ _ ≫ partSpace.base ω β x := by
  ext d z
  refine (hH.snd_app (((toEndingPoints ω hx ≫ toHighPoints β) ▷ Δ[1]).app d z)).trans ?_
  exact congrArg (β.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_snd x) d) z.1)

/-- The moved points start at the points. -/
theorem ι₀_movedSpace {x : SubOperation π σ} (hx : (1 : Fin 2) ≤ x.last) :
    ι₀ ≫ movedSpace H hx = toPoints ω σ x := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun v => ?_)
  exact hH.app_zero (((toEndingPoints ω hx ≫ toHighPoints β) ▷ Δ[1]).app d
    ((ι₀ : partSpace ω x ⟶ _).app d v)) fun _ => rfl

/-- **The transport of an output along the raising.** -/
theorem exists_raiseTransport (c : Fin (π.obj (σ.obj 1)).card) :
    ∃ h : PartTransport ω β (pushHom c),
      partsPoints (partEdge (pushHom c)) h.path h.path_toOperation =
        movedSpace H (x := startPart c) le_rfl ∧
      h.target ≫ toPoints ω σ (endPart c) = ι₁ ≫ movedSpace H (x := startPart c) le_rfl := by
  let M := movedSpace H (x := startPart c) le_rfl
  have hM : M ≫ pullback.fst _ _ = snd _ _ ≫ partEdge (pushHom c) := by
    ext d z
    refine chain_ext fun i => (movedSpace_obj hH _ z i).trans ?_
    change _ = (ComposableArrows.mk₁ (pushHom c)).obj (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t
    · rfl
    · rfl
  obtain ⟨t, ht⟩ := exists_factor_toPoints (ι₁ ≫ M) (x := endPart c) fun d v i =>
    (movedSpace_obj hH _ _ i).trans rfl
  let h : PartTransport ω β (pushHom c) :=
    { target := t
      path := M ≫ pullback.snd _ _
      path_toOperation := by
        rw [Category.assoc, ← pullback.condition, reassoc_of% hM]
      path_base := by rw [Category.assoc]; exact movedSpace_base hH _
      ι₀_path := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _)
        (ι₀_movedSpace hH (x := startPart c) le_rfl)).trans (toPoints_snd _))
      ι₁_path := by rw [← reassoc_of% ht, toPoints_snd] }
  refine ⟨h, pullback.hom_ext ?_ (pullback.lift_snd _ _ _), ht⟩
  rw [pullback.lift_fst]
  exact hM.symm

/-- **The loop of an output along the raising.** -/
theorem exists_raiseLoop (c : Fin (π.obj (σ.obj 1)).card) :
    ∃ L : partSpace ω (endPart c) ⊗ Δ[1] ⟶ partSpace ω (endPart (π := π) (σ := σ) c),
      L ≫ toPoints ω σ (endPart c) = movedSpace H (x := endPart c) le_rfl ∧
      L ≫ partSpace.base ω β _ = fst _ _ ≫ partSpace.base ω β _ ∧ ι₀ ≫ L = 𝟙 _ := by
  obtain ⟨L, hL⟩ := exists_factor_toPoints (movedSpace H (x := endPart c) le_rfl)
    (x := endPart c) fun d z i => (movedSpace_obj hH _ z i).trans (by
      generalize stdSimplex.asOrderHom z.2 i = t
      fin_cases t <;> rfl)
  refine ⟨L, hL, ?_, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun v =>
    toPoints_app_injective _ d ?_)⟩
  · rw [← movedSpace_base hH, ← hL, Category.assoc, reassoc_of% (toPoints_snd (ω := ω) (endPart c))]
    rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hL d) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_movedSpace hH _) d) v)

end LanglandsTheory
