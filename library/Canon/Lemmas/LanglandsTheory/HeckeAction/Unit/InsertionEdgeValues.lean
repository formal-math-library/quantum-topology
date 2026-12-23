import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionFibres
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PartChange

/-!
# Universal values of edges over the stages and of their images

An edge over the stages after the source has universal values when the edge it is pulled back
from has them.  An edge over the map that drops the position has universal values when the edge
of stages it is pulled back from has them.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.isUniversalValue_toBasePoints`
* `LanglandsTheory.InsertionData.SingleInsertion.isUniversalValue_fromForgetPoints`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {n : ℕ}
  {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ E}
  {hs : IsCorrespondenceSection ω β p σ s}

/-- Universality does not depend on the name of the last codomain. -/
theorem isUniversalValue_of_comp_eqToHom {x y : SubOperation π σ} {f : x ⟶ y}
    {c c' : FinPtd.{w}}
    (e : c = c') {ψ : (SubOperation.toFinPtd σ).obj y ⟶ c}
    (h : IsUniversalValue hs f (ψ ≫ eqToHom e)) : IsUniversalValue hs f ψ := by
  subst e
  simpa using h

end

namespace InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}

/-- Chains where nothing is lost have the positions of their images. -/
theorem toBaseParts_toFinPtd {n : ℕ} {τ : ComposableArrows InsertionStage.{w} n}
    (hl : ∀ x : SubOperation D.positions τ, D.IsLossless x) :
    D.toBaseParts τ ⋙ SubOperation.toFinPtd _ = SubOperation.toFinPtd τ :=
  CategoryTheory.Functor.ext (fun x => congrArg (fun s => FinPtd.of (Finset.card s)) (hl x))
    fun _ _ f => CategoryTheory.Functor.congr_hom
      (D.comp_toFinPtd (ComposableArrows.mk₁ f) fun _ => hl _) (homOfLE (Fin.zero_le (1 : Fin 2)))

namespace SingleInsertion

variable (I : SingleInsertion D) {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β) {n : ℕ} (τ : ComposableArrows InsertionStage.{w} n)

/-- The points over parts of stages as points of the given spaces keep the base. -/
theorem toBasePoints_base :
    D.toBasePoints (I.toPoints_ω hW u hu hub) τ ≫ pullback.snd _ _ ≫ β =
      pullback.snd _ _ ≫ I.toPoints hW u hu hub ≫ β :=
  (pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- Pulled back along that map, the spaces of parts change as the fibres. -/
theorem partChange_toBasePoints (x : SubOperation D.positions τ) :
    partChange (D.toBasePoints (I.toPoints_ω hW u hu hub) τ) (D.toBaseParts τ)
        (D.toBasePoints_fst _ τ) x =
      I.fibreToPoints hW u hu hub ((SubOperation.toOperation τ).obj x) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  rw [toBasePoints, pullback.lift_snd]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))

variable (hτ : ∀ i, τ.obj i ≠ .lower true)

/-- The points along the map that drops the position as points over parts of stages keep the
base. -/
theorem fromForgetPoints_base :
    D.fromForgetPoints τ hτ (I.fromForget hW u hu hub) (I.fromForget_toStages hW u hu hub) ≫
        pullback.snd _ _ ≫ I.toPoints hW u hu hub ≫ β = pullback.snd _ _ ≫ β := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (D.toForgetPoints τ hτ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ β) (I.fromForget_toPoints hW u hu hub)).trans hub))).trans ?_
  exact pullback.lift_snd_assoc _ _ _ _

/-- Pulled back along that map, the spaces of parts change as the fibres. -/
theorem partChange_fromForgetPoints (x : SubOperation π (τ ⋙ D.toForget)) :
    partChange (D.fromForgetPoints τ hτ (I.fromForget hW u hu hub)
        (I.fromForget_toStages hW u hu hub)) (D.fromForgetParts τ hτ)
        (D.fromForgetPoints_fst τ hτ _ _) x =
      I.fibreFromForget hW u hu hub ((D.forgetPartsOperation τ hτ).obj x) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  rw [fromForgetPoints, pullback.lift_snd, ← Category.assoc]
  refine congrArg (· ≫ I.fromForget hW u hu hub) (pullback.hom_ext ?_ ?_)
  · refine ((Category.assoc _ _ _).trans ((congrArg (LanglandsTheory.toPoints ω _ x ≫ ·)
      (D.toForgetPoints_fst τ hτ)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap _) (pullback.lift_fst _ _ _)).trans ?_)))).trans
          (pullback.lift_fst _ _ _).symm
    exact const_nerveMap _ _ _
  · exact ((Category.assoc _ _ _).trans ((congrArg (LanglandsTheory.toPoints ω _ x ≫ ·)
      (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).trans
        (pullback.lift_snd _ _ _).symm

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)

include hp in
/-- **The last edge has universal values** when the edge it is pulled back from has them. -/
theorem isUniversalValue_toBasePoints {τ : ComposableArrows InsertionStage.{w} 1}
    (h0 : τ.obj 0 = .lower true) (h1 : τ.obj 1 = .target)
    (hl : ∀ x : SubOperation D.positions τ, D.IsLossless x)
    {v : partPoints ω (τ ⋙ D.toBase) ⟶ E}
    (hv : IsCorrespondenceSection ω β p (τ ⋙ D.toBase) v)
    {s : partPoints (I.toStages hW u hu hub) τ ⟶ E}
    (hs : IsCorrespondenceSection (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) p τ s)
    (hvs : D.toBasePoints (I.toPoints_ω hW u hu hub) τ ≫ v = s)
    (c : Fin (π.obj (D.baseObj (τ.obj 1))).card)
    (h : IsUniversalValue hv (pushHom c) (𝟙 _)) :
    IsUniversalValue hs (pushHom (π := D.positions) c) (𝟙 _) := by
  have hne : ∀ x : SubOperation D.positions τ, (τ.obj x.first ≠ .lower false) := fun x => by
    rcases x with ⟨f, _⟩
    fin_cases f <;> simp [h0, h1]
  have hi : ∀ x : SubOperation D.positions τ, IsIso (partChange
      (D.toBasePoints (I.toPoints_ω hW u hu hub) τ) (D.toBaseParts τ)
        (D.toBasePoints_fst _ τ) x) := fun x => by
    rw [I.partChange_toBasePoints]
    exact I.isIso_fibreToPoints hW u hu hub (fun e => hne x (congrArg Operation.src e))
      fun e => hne x (congrArg Operation.src e)
  have := hi (startPart c)
  have := hi (endPart c)
  refine isUniversalValue_of_partChange _ _ (D.toBasePoints_fst _ τ)
    (I.toBasePoints_base hW u hu hub τ) (toBaseParts_toFinPtd hl) hs hv hvs hp
    (I.leftFibrations_insertionSpace hW u hu hub) hW (pushHom c) (𝟙 _) ?_
  have e : (D.toBaseParts τ).map (pushHom (π := D.positions) c) =
      pushHom (σ := τ ⋙ D.toBase) c :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  rw [e]
  refine isUniversalValue_of_comp_eqToHom
    (CategoryTheory.Functor.congr_obj (toBaseParts_toFinPtd hl) (endPart c)).symm ?_
  rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
  exact h

include hp in
/-- **The long edge along the map that drops the position has universal values** when that of
stages has them. -/
theorem isUniversalValue_fromForgetPoints {τ : ComposableArrows InsertionStage.{w} 1}
    (h0 : τ.obj 0 = .lower false) (h1 : τ.obj 1 = .target) (hτ : ∀ i, τ.obj i ≠ .lower true)
    (hu' : ∀ (d : SimplexCategoryᵒᵖ) (z : (D.forgetPoints ω).obj d),
      (∀ k, (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.src =
        (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.tgt) →
      u.app d z = (pullback.snd _ _ : D.forgetPoints ω ⟶ W).app d z)
    {s : partPoints (I.toStages hW u hu hub) τ ⟶ E}
    (hs : IsCorrespondenceSection (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) p τ s)
    {v : partPoints ω (τ ⋙ D.toForget) ⟶ E}
    (hv : IsCorrespondenceSection ω β p (τ ⋙ D.toForget) v)
    (hvs : D.fromForgetPoints τ hτ (I.fromForget hW u hu hub)
      (I.fromForget_toStages hW u hu hub) ≫ s = v)
    (c : Fin (π.obj (D.baseObj (τ.obj 1))).card)
    (h : IsUniversalValue hs (pushHom (π := D.positions) c) (𝟙 _)) :
    IsUniversalValue hv (pushHom c) (𝟙 _) := by
  have key : ∀ (x y : InsertionStage.{w}) (f : x ⟶ y), x = .lower false → y = .target →
      ∀ (r : Fin (π.obj (D.baseObj y)).card) (a : D.AvoidsInsertion.FullSubcategory),
        a.obj = ⟨x, y, f, r⟩ → IsIso (I.fibreFromForget hW u hu hub a) := by
    rintro x y f rfl rfl r ⟨ρ, hρ⟩ (rfl : ρ = _)
    obtain rfl := I.eq_output r
    exact I.isIso_fibreFromForget_long hW u hu hub
  have hx : IsIso (partChange _ _ (D.fromForgetPoints_fst τ hτ (I.fromForget hW u hu hub)
      (I.fromForget_toStages hW u hu hub)) (startPart c)) := by
    rw [I.partChange_fromForgetPoints]
    exact key _ _ _ h0 h1 c _ rfl
  have hy : IsIso (partChange _ _ (D.fromForgetPoints_fst τ hτ (I.fromForget hW u hu hub)
      (I.fromForget_toStages hW u hu hub)) (endPart c)) := by
    rw [I.partChange_fromForgetPoints]
    refine I.isIso_fibreFromForget hW u hu hub rfl ?_ hu'
    have : ∀ (z : InsertionStage.{w}) (_ : z = .target) (r : Fin (π.obj (D.baseObj z)).card)
        (a : D.AvoidsInsertion.FullSubcategory) (f : z ⟶ z), a.obj = ⟨z, z, f, r⟩ →
        D.toForgetOperation.obj a = D.toBaseOperation.obj a.obj := by
      rintro z rfl r ⟨ρ, hρ⟩ f (rfl : ρ = _)
      rfl
    exact this _ h1 c _ _ rfl
  refine isUniversalValue_of_partChange _ _ (D.fromForgetPoints_fst τ hτ _ _)
    (I.fromForgetPoints_base hW u hu hub τ hτ) (D.fromForgetParts_toFinPtd τ hτ) hv hs hvs hp hW
    (I.leftFibrations_insertionSpace hW u hu hub) (pushHom c) (𝟙 _) ?_
  have e : (D.fromForgetParts τ hτ).map (pushHom c) = pushHom (π := D.positions) c :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  rw [e]
  refine isUniversalValue_of_comp_eqToHom
    (CategoryTheory.Functor.congr_obj (D.fromForgetParts_toFinPtd τ hτ) (endPart c)).symm ?_
  rw [Category.comp_id, eqToHom_trans, eqToHom_refl]
  exact h

end SingleInsertion

end InsertionData

end LanglandsTheory

end
