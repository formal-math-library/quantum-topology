import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesDeduction
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.FibreMapPullback

/-!
# Left fibrations descend along localisations

A coCartesian fibration over a quasicategory whose fibres are Kan complexes is a left fibration.
Let `L : C ⟶ D` be a localisation, surjective on vertices, at edges along which a left fibration
over `C` transports by equivalences.  The descended coCartesian fibration over `D` has Kan
complexes as fibres, so it is a left fibration, and its pullback is equivalent to the given one.

## Main results

* `InfinityCat.leftFibrations_of_kanComplex_fibres`
* `InfinityCat.exists_descended_leftFibration`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite SSet.modelCategoryQuillen

namespace InfinityCat

variable {C D X M : SSet.{u}}

/-- The fibres of a pullback are the fibres of the map pulled back. -/
theorem kanComplex_fibre_of_isPullback {P : SSet.{u}} {q : M ⟶ D} {L : C ⟶ D} {t : P ⟶ M}
    {r : P ⟶ C} (sq : IsPullback t r q L) (c : C _⦋0⦌) [KanComplex (fibre r c : SSet.{u})] :
    KanComplex (fibre q (L.app _ c) : SSet.{u}) := by
  let b : (fibre q (L.app _ c) : SSet.{u}) ⟶ P :=
    sq.lift (fibre q (L.app _ c)).ι (SSet.const c) (by rw [fibre_ι_comp, SSet.const_comp])
  let ψ : (fibre q (L.app _ c) : SSet.{u}) ⟶ (fibre r c : SSet.{u}) :=
    Subcomplex.lift b (range_le_fibre r c b (sq.lift_snd _ _ _))
  let φ : (fibre r c : SSet.{u}) ⟶ (fibre q (L.app _ c) : SSet.{u}) :=
    Subcomplex.lift ((fibre r c).ι ≫ t) (range_le_fibre q _ _ (by
      rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, SSet.const_comp]))
  have : IsIso φ := ⟨ψ, by
    rw [← cancel_mono (fibre r c).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, Subcomplex.lift_ι]
    · rw [Category.assoc, sq.lift_snd, SSet.comp_const, fibre_ι_comp], by
    rw [← cancel_mono (fibre q (L.app _ c)).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp, Subcomplex.lift_ι_assoc, sq.lift_fst]⟩
  exact HigherCat.kanComplex_of_isIso (inv φ)

/-- A coCartesian fibration over a quasicategory whose fibres are Kan complexes is a left
fibration. -/
theorem leftFibrations_of_kanComplex_fibres [Quasicategory D] {q : M ⟶ D}
    (hq : IsCoCartesianFibration q) (h : ∀ d, KanComplex (fibre q d : SSet.{u})) :
    SSet.leftFibrations q := by
  have := hq.1
  refine leftFibrations_of_forall_isCoCartesianEdge hq fun f => ?_
  obtain ⟨e, he₁, heq, he⟩ := hq.2 (M.δ 1 f) (q.app _ f) (δ_naturality_apply q 1 f).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex f he₁.symm (D.σ 1 (q.app _ f))
    ((δ_comp_σ_succ_apply 1 _).trans heq.symm) (δ_comp_σ_self_apply 1 _)
  have hu : q.app _ (M.δ 0 σ) = D.σ 0 (D.δ 0 (q.app _ f)) := by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  let F := fibre q (D.δ 0 (q.app _ f))
  have := h (D.δ 0 (q.app _ f))
  let v : (F : SSet.{u}) _⦋1⦌ := ⟨M.δ 0 σ, mem_fibre_of_app_eq (SimplexCategory.σ 0) hu⟩
  obtain ⟨I⟩ := (isInvertibleEdge_of_kanComplex (Edge.mk' v)).nonempty_invStruct
  have hinv : IsCoCartesianEdge q (M.δ 0 σ) :=
    isCoCartesianEdge_of_invStruct q ⟨(I.map F.ι).ofEq rfl⟩
  exact hσ₁ ▸ IsCoCartesianEdge.long_of_triangle hq.1 σ (hσ₂ ▸ he) hinv

/-- **A left fibration descends along a localisation that is surjective on vertices, at edges
along which it transports by equivalences.** -/
theorem exists_descended_leftFibration [Quasicategory C] [Quasicategory D] {L : C ⟶ D}
    {S : C _⦋1⦌ → Prop} (hL : IsLocalizationAt S L)
    (hsurj : Function.Surjective (L.app (op ⦋0⦌))) {q : X ⟶ C} (hq : SSet.leftFibrations q)
    (hS : ∀ σ, S σ → ∀ F, IsAssociatedFunctor q (Edge.mk' σ) F → IsEquivalence F) :
    ∃ (M : SSet.{u}) (q' : M ⟶ D) (N : SSet.{u}) (t : N ⟶ M) (r : N ⟶ C) (Ψ : N ⟶ X),
      SSet.leftFibrations q' ∧ IsPullback t r q' L ∧ SSet.leftFibrations r ∧
        IsEquivalenceOver r q Ψ := by
  obtain ⟨M, q', N, t, r, Ψ, hq', sq, hΨ⟩ := exists_descended_coCartesianFibration hL
    (SSet.leftFibrations.isCoCartesianFibration hq) hS
  have := hq'.1
  have := (IsCoCartesianFibration.of_isPullback sq hq').1
  have := (SSet.leftFibrations.isCoCartesianFibration hq).1
  have hlq' : SSet.leftFibrations q' := by
    refine leftFibrations_of_kanComplex_fibres hq' fun d => ?_
    obtain ⟨c, rfl⟩ := hsurj d
    have : KanComplex (fibre q c : SSet.{u}) := SSet.leftFibrations.kanComplex_vertexFibre hq c
    have : KanComplex (fibre r c : SSet.{u}) :=
      kanComplex_of_isEquivalence (hΨ.isEquivalence_fibreMap c)
    exact kanComplex_fibre_of_isPullback sq c
  exact ⟨M, q', N, t, r, Ψ, hlq', sq,
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hlq', hΨ⟩

end InfinityCat
