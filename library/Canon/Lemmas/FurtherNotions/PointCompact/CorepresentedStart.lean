import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.UniversalArrowRestriction
import Canon.Lemmas.FurtherNotions.PointCompact.BaseChangeParts

/-!
# Left fibrations corepresented by compact objects

A left fibration with an initial point over `a` is the fibration of arrows out of `a`, up to weak
equivalence.  So `a` is compact exactly when the left fibration takes colimits of small filtered
diagrams to colimits: over a colimit cocone, which is a diagram on a cylinder, the start of the
total object is all of it, up to weak equivalence.

## Main results

* `FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial`: for a single cocone.
* `FurtherNotions.isCardinalCompact_of_isWeakEquivalence_start`: the criterion for compactness.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace FurtherNotions

variable {A K P : SSet.{u}} [Quasicategory A]

/-- **The start of a cocone in a corepresented left fibration** is a weak equivalence exactly when
the arrows from the corepresenting object to the apex are the colimit of those to the diagram. -/
theorem isWeakEquivalence_start_iff_of_isStronglyInitial {h : K ⊗ Δ[1] ⟶ A}
    (c : (coconeSpace (ι₀ ≫ h)) _⦋0⦌) (hc : coconeCylinder c = h) {q : P ⟶ A}
    (hq : leftFibrations q) {v : P _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q (legMap h)) ι₀) ↔
      SSet.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := (Δ[0] : SSet.{u})) (q.app _ v)) (coconeHomotopy c))
        ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
  have := hq.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration q
  let a := q.app _ v
  let μ : comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 A) ⟶ A := comma.toProd _ _ ≫ snd _ _
  have hμ : leftFibrations μ := leftFibrations_comma_const_snd a (𝟙 A)
  -- the arrows out of the object
  have hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd μ (legMap h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀) := by
    obtain ⟨r, sqr⟩ := exists_isPullback_comma_precomp (const (X := (Δ[0] : SSet.{u})) a) (𝟙 A)
      (legMap h) (q' := legMap h) (Category.comp_id _)
    have : ∀ X : SSet.{u}, IsIso (snd (Δ[0] : SSet.{u}) X) := fun X =>
      ⟨lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X), CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
    have sq : IsPullback r (legProj a h) μ (legMap h) :=
      sqr.paste_vert (IsPullback.of_vert_isIso ⟨whiskerLeft_snd _ _⟩)
    exact isWeakEquivalence_fst_iff_of_isPullback sq (IsPullback.of_hasPullback _ ι₀)
  -- the same in the two models by objects under a vertex
  obtain ⟨σ, hσ, hσe⟩ := exists_isIso_underObjects_to_comma (𝟙 A) a
  have hU : leftFibrations (underObjects.base (𝟙 A) a) := underObjects.leftFibrations_base _ _
  have hUP : leftFibrations (underObjects.base (𝟙 P) v ≫ q) :=
    (underObjects.leftFibrations_base _ _).comp hq
  rw [isWeakEquivalence_legArrows_iff a h c hc, ← hw,
    ← isWeakEquivalence_start_iff_of_rlp hU hμ σ
      (by simp only [μ]; rw [reassoc_of% hσe, lift_snd]) (trivialFibrations_of_isIso σ),
    ← isWeakEquivalence_start_iff_of_rlp hUP hU (underObjects.postcomp q v)
      (underObjects.mk_base _ _ _ _) (underObjects.trivialFibrations_postcomp hq v),
    isWeakEquivalence_start_iff_of_rlp hUP hq (underObjects.base (𝟙 P) v) rfl
      (underObjects.trivialFibrations_base_of_isStronglyInitial hv)]

/-- **An object is compact when the left fibration it corepresents takes filtered colimits to
colimits.** -/
theorem isCardinalCompact_of_isWeakEquivalence_start {κ : Cardinal.{w}} {q : P ⟶ A}
    (hq : leftFibrations q) {v : P _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v)
    (H : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (h : K ⊗ Δ[1] ⟶ A) (x : A _⦋0⦌),
      SSet.IsCardinalFiltered.{w} κ K → InfinityCat.IsColimitCocone h x →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q (legMap h)) ι₀)) :
    SSet.IsCardinalCompact.{w} κ (q.app _ v) := by
  intro K hK p c hf hc
  obtain ⟨h, hh⟩ : ∃ h, coconeCylinder c = h := ⟨_, rfl⟩
  obtain rfl : ι₀ ≫ h = p := by rw [← hh, ι₀_coconeCylinder]
  exact (isWeakEquivalence_start_iff_of_isStronglyInitial c hh hq hv).1
    (H K h (coconeApex c) hf (hh ▸ isColimitCocone_of_sset hc :))

end FurtherNotions

end
