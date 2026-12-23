import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.LanglandsSpectral.SL.SmallDiagramPoints

/-!
# Points over small diagrams and filtered colimits

Let `ψ : L ⊗ B ⟶ S` be a family of diagrams with fewer than `κ` cells, `W` a left fibration over
`S` and `h` a cocone in `B` on a `κ`-filtered diagram.  If at each vertex of `L` the left fibration
`W` takes the image of `h` to a colimit, so do the points of `W` over the diagrams take `h`.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_diagramPoints`: the statement.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {S B K L T T' D V X : SSet.{u}}

/-- The base change of a space of lifts is the space of lifts over the new parameters. -/
theorem exists_baseChange_extensionSpace {q : X ⟶ S} {j : D ⟶ V} {z : V ⊗ T ⟶ S} {e : D ⊗ T ⟶ X}
    {z' : V ⊗ T' ⟶ S} {e' : D ⊗ T' ⟶ X} (t : T' ⟶ T) (hz : V ◁ t ≫ z = z')
    (he : D ◁ t ≫ e = e') :
    ∃ (φ : pullback (extensionBase q j z e) t ⟶ extensionSpace q j z' e')
      (φ' : extensionSpace q j z' e' ⟶ pullback (extensionBase q j z e) t), φ ≫ φ' = 𝟙 _ ∧
      φ ≫ extensionBase q j z' e' = pullback.snd _ _ ∧
      φ' ≫ pullback.snd _ _ = extensionBase q j z' e' := by
  subst hz he
  let a := pullback.fst (extensionBase q j z e) t
  let b := pullback.snd (extensionBase q j z e) t
  have hab : a ≫ extensionBase q j z e = b ≫ t := pullback.condition
  let φ : pullback (extensionBase q j z e) t ⟶ extensionSpace q j (V ◁ t ≫ z) (D ◁ t ≫ e) :=
    extensionMk (extensionEval a) b
      (by rw [extensionEval_comp, hab, MonoidalCategory.whiskerLeft_comp, Category.assoc])
      (by rw [extensionEval_restrict, hab, MonoidalCategory.whiskerLeft_comp, Category.assoc])
  let x := extensionEval (𝟙 (extensionSpace q j (V ◁ t ≫ z) (D ◁ t ≫ e)))
  let c := extensionBase q j (V ◁ t ≫ z) (D ◁ t ≫ e)
  let φ' := pullback.lift (f := extensionBase q j z e) (g := t)
    (extensionMk x (c ≫ t)
      (by rw [extensionEval_comp, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc])
      (by rw [extensionEval_restrict, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]))
    c (extensionMk_base _ _ _ _)
  have hb : φ ≫ c = b := extensionMk_base _ _ _ _
  refine ⟨φ, φ', pullback.hom_ext (extension_hom_ext ?_ ?_) ?_, hb, pullback.lift_snd _ _ _⟩
  · rw [Category.assoc, pullback.lift_fst, ← extensionEval_naturality, extensionEval_mk,
      Category.id_comp, extensionEval_naturality, Category.comp_id, extensionEval_mk]
  · have h₁ : φ' ≫ a ≫ extensionBase q j z e = c ≫ t := by
      rw [← Category.assoc, pullback.lift_fst, extensionMk_base]
    simp only [Category.assoc, Category.id_comp]
    rw [show pullback.fst (extensionBase q j z e) t = a from rfl, h₁, ← Category.assoc, hb, hab]
  · rw [Category.assoc, pullback.lift_snd, hb, Category.id_comp]

/-- Moving the interval past a parameter. -/
private abbrev toFamily (L Z : SSet.{u}) : Δ[1] ⊗ (L ⊗ Z) ⟶ L ⊗ (Z ⊗ Δ[1]) :=
  lift (snd _ _ ≫ fst L Z) (lift (snd _ _ ≫ snd L Z) (fst _ _))

/-- Moving the interval to the front. -/
private abbrev ofFamily (L Z : SSet.{u}) : L ⊗ (Z ⊗ Δ[1]) ⟶ Δ[1] ⊗ (L ⊗ Z) :=
  lift (snd _ _ ≫ snd Z Δ[1]) (lift (fst _ _) (snd _ _ ≫ fst Z Δ[1]))

/-- The two moves are inverse. -/
private theorem of_toFamily (Z : SSet.{u}) : ofFamily L Z ≫ toFamily L Z = 𝟙 _ := by
  ext n x <;> rfl

/-- The move is natural. -/
private theorem toFamily_naturality {Z Z' : SSet.{u}} (f : Z' ⟶ Z) :
    Δ[1] ◁ (L ◁ f) ≫ toFamily L Z = toFamily L Z' ≫ L ◁ (f ▷ Δ[1]) := by
  ext n x <;> rfl

/-- The inverse move is natural. -/
private theorem ofFamily_naturality {Z Z' : SSet.{u}} (f : Z' ⟶ Z) :
    L ◁ (f ▷ Δ[1]) ≫ ofFamily L Z = ofFamily L Z' ≫ Δ[1] ◁ (L ◁ f) := by
  ext n x <;> rfl

/-- The end of the interval moves to the end. -/
private theorem delta_toFamily (Z : SSet.{u}) :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (L ⊗ Z) ≫ toFamily L Z =
      snd _ _ ≫ (L ◁ ι₁) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [stdSimplex.δ_zero_eq_const, comp_const]

/-- The end moves to the end of the interval. -/
private theorem ι₁_ofFamily (Z : SSet.{u}) :
    L ◁ (ι₁ : Z ⟶ Z ⊗ Δ[1]) ≫ ofFamily L Z = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (L ⊗ Z) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [stdSimplex.δ_zero_eq_const, comp_const]

variable [Quasicategory K] {ψ : L ⊗ B ⟶ S} {W : Over S} {κ : Cardinal.{w}}

/-- **Points over small diagrams take filtered colimits to colimits** when the values at the
vertices do. -/
theorem isWeakEquivalence_start_diagramPoints (hK : SSet.IsCardinalFiltered κ K) (hκ : κ.IsRegular)
    (hW : leftFibrations W.hom) (hL : HasCardinalLT (Σ n, L.nonDegenerate n) κ)
    {h : K ⊗ Δ[1] ⟶ B} {x : B _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hv : ∀ a : L _⦋0⦌, HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const a) (𝟙 B) ≫ ψ)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramPoints ψ W).hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have hKf : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := fun A _ s => hK.exists_homotopy_const hκ.aleph0_le A s
  refine isWeakEquivalence_start_of_eventuallyTrivial (leftFibrations_diagramPoints hW) hx hKf
    fun y hy => ?_
  -- the diagram of the point `y`, and the paths ending along it over `L ⊗ K`
  let ym : (Δ[0] : SSet.{u}) ⟶ (diagramPoints ψ W).left := const y
  let y' : L ⟶ W.left := lift (𝟙 L) (stdSimplex.isTerminalObj₀.from L) ≫ diagramPointsEval ym
  have hym : ym ≫ (diagramPoints ψ W).hom = const x := by rw [const_comp, hy]
  have hy' : y' ≫ W.hom = lift (𝟙 L) (const x) ≫ ψ := by
    rw [Category.assoc, diagramPointsEval_comp, hym, lift_whiskerLeft_assoc, comp_const]
  let z : Δ[1] ⊗ (L ⊗ K) ⟶ S := toFamily L K ≫ L ◁ h ≫ ψ
  let e : Δ[0] ⊗ (L ⊗ K) ⟶ W.left := snd _ _ ≫ fst L K ≫ y'
  let δ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have : Mono δ :=
    mono_of_mono_fac (show _ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _)
  let E : Over (L ⊗ K) := Over.mk (extensionBase W.hom δ z e)
  have hz₀ : δ ▷ (L ⊗ K) ≫ z = e ≫ W.hom := by
    simp only [z, e, δ, Category.assoc, hy']
    rw [reassoc_of% (delta_toFamily (L := L) K), ← whiskerLeft_comp_assoc, hx]
    simp only [← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp [comp_const]))
  have hE : leftFibrations E.hom := leftFibrations_extensionBase hW hz₀.symm
  have hEv : ∀ a : L _⦋0⦌,
      EventuallyTrivial (pullback.snd E.hom (lift (const a) (𝟙 K) ≫ 𝟙 (L ⊗ K))) (𝟙 K) := fun a => by
    suffices ∀ t : K ⟶ L ⊗ K, t = lift (SSet.const a) (𝟙 K) →
        EventuallyTrivial (pullback.snd E.hom t) (𝟙 K) from this _ (Category.comp_id _)
    rintro _ rfl
    let ha : K ⊗ Δ[1] ⟶ S := h ≫ lift (const a) (𝟙 B) ≫ ψ
    have hya : W.hom.app _ (y'.app _ a) = ψ.app _ (a, x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hy' (op ⦋0⦌)) a).trans (by
        exact congrArg (fun c => ψ.app (op ⦋0⦌) (a, c)) (SSet.const_app_vertex x a))
    have hend : ι₁ ≫ ha = const (W.hom.app _ (y'.app _ a)) := by
      rw [hya, show ι₁ ≫ ha = ι₁ ≫ h ≫ lift (SSet.const a) (𝟙 B) ≫ ψ from rfl, reassoc_of% hx,
        const_comp]
      exact congrArg (fun c => (SSet.const c : K ⟶ S))
        (congrArg (ψ.app (op ⦋0⦌)) (Prod.ext (SSet.const_app_vertex a x) rfl))
    obtain ⟨φ, φ', hφ, hφb, hφ'b⟩ := exists_baseChange_extensionSpace (q := W.hom) (j := δ)
      (z := z) (e := e) (z' := (β_ Δ[1] K).hom ≫ ha)
      (e' := (const (y'.app _ a) : Δ[0] ⊗ K ⟶ W.left)) (lift (const a) (𝟙 K))
      (by
        simp only [z, ha, ← Category.assoc]
        refine congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) ?_)
        simp only [Category.assoc, whiskerLeft_snd, lift_snd, Category.comp_id, lift_snd_assoc]
        rw [comp_lift_assoc]
        exact congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
      (by simp [e, comp_const, const_comp])
    exact eventuallyTrivial_of_retract φ φ' hφ hφb hφ'b
      (eventuallyTrivial_conePointsBase hW hKf (hv a) _ hend)
  -- the paths of diagrams are the diagrams of paths
  let P := conePoints (diagramPoints ψ W).hom h y
  let Φ : P ⟶ (diagramPoints (𝟙 (L ⊗ K)) E).left :=
    diagramPointsLift (extensionMk
      (toFamily L P ≫ diagramPointsEval (conePointsEval (𝟙 P))) (L ◁ conePointsBase _ h y)
      (by
        rw [Category.assoc, diagramPointsEval_comp, conePointsEval_comp, Category.id_comp]
        simp only [z, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% toFamily_naturality])
      (by
        rw [reassoc_of% (delta_toFamily (L := L) P), diagramPointsEval_naturality,
          ι₁_conePointsEval, show (const y : P ⟶ _) = stdSimplex.isTerminalObj₀.from P ≫ ym from
            (comp_const _ _).symm, ← diagramPointsEval_naturality]
        simp only [e, y', ← Category.assoc]
        exact congrArg (· ≫ diagramPointsEval ym) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _))))
      (conePointsBase _ h y) ((extensionMk_base _ _ _ _).trans (Category.comp_id _).symm)
  let q := (diagramPoints (𝟙 (L ⊗ K)) E).hom
  let U := diagramPointsEval (𝟙 (diagramPoints (𝟙 (L ⊗ K)) E).left)
  have hU : U ≫ extensionBase W.hom δ z e = L ◁ q := by
    refine (diagramPointsEval_comp _).trans ?_
    rw [Category.comp_id, Category.id_comp]
  let Ψ : (diagramPoints (𝟙 (L ⊗ K)) E).left ⟶ P :=
    conePointsMk (diagramPointsLift (ofFamily L _ ≫ extensionEval U) (q ▷ Δ[1] ≫ h) (by
        rw [Category.assoc, extensionEval_comp, hU]
        simp only [z, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% toFamily_naturality, reassoc_of% of_toFamily]))
      q (diagramPointsLift_hom _ _ _) (diagramPoints_hom_ext (by
        rw [← diagramPointsEval_naturality, diagramPointsEval_lift,
          show (const y : _ ⟶ _) = stdSimplex.isTerminalObj₀.from _ ≫ ym from
            (comp_const _ _).symm, ← diagramPointsEval_naturality, reassoc_of% ι₁_ofFamily,
          extensionEval_restrict, hU]
        simp only [e, y', ← Category.assoc]
        exact congrArg (· ≫ diagramPointsEval ym) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _))) (by
        rw [Category.assoc, diagramPointsLift_hom, ι₁_comp_assoc, hx, comp_const, const_comp, hy]))
  have hΦ : Φ ≫ (diagramPoints (𝟙 (L ⊗ K)) E).hom = conePointsBase _ h y :=
    diagramPointsLift_hom _ _ _
  have hΨ : Ψ ≫ conePointsBase _ h y = (diagramPoints (𝟙 (L ⊗ K)) E).hom :=
    conePointsMk_base _ _ _ _
  refine eventuallyTrivial_of_retract Φ Ψ (conePoints_hom_ext (diagramPoints_hom_ext ?_ ?_) ?_)
    hΦ hΨ (eventuallyTrivial_diagramPoints hK hκ hE hL hEv)
  · rw [← conePointsEval_naturality, conePointsEval_mk, ← diagramPointsEval_naturality,
      diagramPointsEval_lift, reassoc_of% ofFamily_naturality, extensionEval_naturality,
      diagramPointsEval_naturality, Category.comp_id, diagramPointsEval_lift, extensionEval_mk,
      reassoc_of% of_toFamily]
  · rw [← conePointsEval_naturality, conePointsEval_mk, Category.assoc, diagramPointsLift_hom,
      ← comp_whiskerRight_assoc, hΦ, conePointsEval_comp, Category.id_comp]
  · rw [Category.assoc, hΨ, hΦ, Category.id_comp]

end LanglandsSpectral
