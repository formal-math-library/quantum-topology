import Canon.HigherCat.PointedMorita
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension

/-!
# Sections through a vertex over the empty set

A coCartesian fibration over a nerve has a coCartesian section through every vertex over an initial
object.  The pointed set with the base point alone is initial, and so a section of a symmetric
monoidal infinity-category lifts to the pointed objects.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_section_app_eq_of_isInitial`
* `InfinityCat.IsCoCartesianFibration.exists_section`
* `InfinityCat.IsPointedObjects.exists_lift_section`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A coCartesian fibration over a nerve has a coCartesian section through every vertex over an
initial object. -/
theorem IsCoCartesianFibration.exists_section_app_eq_of_isInitial {D : Type u} [Category.{0} D]
    {X : SSet.{u}} {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) {x₀ : D} (h₀ : IsInitial x₀)
    {o : X _⦋0⦌} (ho : q.app _ o = nerveEquiv.symm x₀) :
    ∃ s : nerve D ⟶ X, s ≫ q = 𝟙 _ ∧ s.app (op ⦋0⦌) (nerveEquiv.symm x₀) = o ∧
      ∀ e, IsCoCartesianEdge q (s.app _ e) := by
  let B : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have hB {Z : SSet.{u}} (f g : nerve D ⊗ (B : SSet.{u}) ⟶ Z) : f = g := by
    ext d x
    exact x.2.2.elim
  obtain ⟨w, hw, -, hv, he⟩ := hq.exists_family_extension (P := D) h₀ B.ι (fst _ _)
    (snd _ _ ≫ Subcomplex.isInitialBot.to X) (SSet.const o) (hB _ _)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const ho).trans (lift_fst _ _).symm))
    (by ext d x; exact x.2.elim)
    fun _ x => x.2.elim
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hz {d : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj d) : a = b :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨lift (𝟙 _) (SSet.const z) ≫ w, (Category.assoc _ _ _).trans
    ((congrArg (lift (𝟙 _) (SSet.const z) ≫ ·) hw).trans (lift_fst _ _)), ?_, fun e => ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun φ => φ.app (op ⦋0⦌) z) hv).trans (const_app_vertex o z))
    have h₀ : (lift (𝟙 (nerve D)) (SSet.const z)).app (op ⦋0⦌) (nerveEquiv.symm x₀) =
        (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 Δ[0])).app (op ⦋0⦌) z :=
      Prod.ext (const_app_vertex (K := nerve D) (nerveEquiv.symm x₀) z).symm (hz _ _)
    exact congrArg (w.app (op ⦋0⦌)) h₀
  · have h₁ : (lift (𝟙 (nerve D)) (SSet.const z)).app (op ⦋1⦌) e = (e, (Δ[0] : SSet.{u}).σ 0 z) :=
      Prod.ext rfl (hz _ _)
    exact (congrArg (fun x => IsCoCartesianEdge q (w.app (op ⦋1⦌) x)) h₁).mpr (he e z)

/-- The pointed set with the base point alone is initial. -/
def finPtdInitial : IsInitial (FinPtd.of.{u} 0) :=
  IsInitial.ofUniqueHom (fun _ i => i.elim0) fun _ _ => funext fun i => i.elim0

/-- A coCartesian fibration over the pointed finite sets has a coCartesian section through every
vertex over the base point alone. -/
theorem IsCoCartesianFibration.exists_section {X : SSet.{u}} {q : X ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) {o : X _⦋0⦌} (ho : q.app _ o = NFin.pt 0) :
    ∃ s : NFin.{u} ⟶ X, s ≫ q = 𝟙 _ ∧ s.app _ (NFin.pt 0) = o ∧
      ∀ e, IsCoCartesianEdge q (s.app _ e) :=
  hq.exists_section_app_eq_of_isInitial (D := FinPtd.{u}) finPtdInitial ho

/-- A section of a symmetric monoidal infinity-category lifts to the pointed objects. -/
theorem IsPointedObjects.exists_lift_section {V V' : SSet.{u}} {q : V ⟶ NFin.{u}}
    {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V} (h : IsPointedObjects q q' U) {s : NFin.{u} ⟶ V}
    (hs : s ≫ q = 𝟙 _) {o : V' _⦋0⦌} (ho : U.app _ o = s.app _ (NFin.pt 0)) :
    ∃ s' : NFin.{u} ⟶ V', s' ≫ U = s ∧ s' ≫ q' = 𝟙 _ ∧
      ∀ e, IsCoCartesianEdge q (s.app _ e) → IsCoCartesianEdge q' (s'.app _ e) := by
  have sq := IsPullback.of_hasPullback U s
  obtain ⟨x, hx₁, hx₂⟩ := sq.exists_lift (SSet.const (X := Δ[0]) o) (SSet.const (NFin.pt 0))
    (by rw [SSet.const_comp, SSet.const_comp, ho])
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  obtain ⟨σ, hσ, -, -⟩ := IsCoCartesianFibration.exists_section
    (IsCoCartesianFibration.of_isPullback sq h.2.2.1) (o := x.app _ z)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) z) hx₂).trans (const_app_vertex _ z))
  have e₁ : (σ ≫ pullback.fst U s) ≫ U = s := by
    rw [Category.assoc, sq.w, reassoc_of% hσ]
  refine ⟨σ ≫ pullback.fst U s, e₁, ?_, fun e he => ?_⟩
  · rw [← h.2.1.1, ← Category.assoc, e₁, hs]
  · have h' := (h.2.2.2.1 ((σ ≫ pullback.fst U s).app _ e)).comp_of_app (q := q)
      ((congrArg (fun φ => IsCoCartesianEdge q (φ.app (op ⦋1⦌) e)) e₁).mpr he)
    exact (congrArg (fun φ => IsCoCartesianEdge φ _) h.2.1.1).mp h'

end InfinityCat
