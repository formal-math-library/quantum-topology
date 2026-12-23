import Canon.Lemmas.InfinityCat.Filtered.CommaColimit
import Canon.Lemmas.InfinityCat.LinearFunctors.DetectedFunctors
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration
import Canon.Lemmas.FurtherNotions.ModuleFunctors.SectionTransformations

/-!
# The infinity-category of functors to a family detected by a functor

Let `p : N ⟶ N(O)` be a coCartesian fibration detected by `γ : J ⥤ O` at all objects, and `P` the
base change along `γ` of a coCartesian fibration `q : M ⟶ N(O)`.  Restriction from `M` to `P` is an
equivalence of the infinity-categories of functors to `N` over `N(O)` that keep coCartesian edges.

## Main results

* `InfinityCat.isEquivalence_sectionsPrecomposition_of_isDetectedAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (uncurry)

noncomputable section

namespace InfinityCat

section Families

variable {M N S S' T : SSet.{u}} [Quasicategory T] {q : M ⟶ S} {p : N ⟶ S'} {F : M ⊗ T ⟶ N}

/-- The pair of a coCartesian edge and a vertex is coCartesian. -/
theorem isCoCartesianEdge_fst_comp_σ {e : M _⦋1⦌} (he : IsCoCartesianEdge q e) (t : T _⦋0⦌) :
    IsCoCartesianEdge (fst M T ≫ q) (show (M ⊗ T : SSet.{u}) _⦋1⦌ from (e, T.σ 0 t)) :=
  SectionKan.isCoCartesianEdge_fst_comp he ⟨(Edge.InvStruct.invStructId t).ofEq rfl⟩

/-- A family of functors keeps coCartesian edges if its members do. -/
theorem isCoCartesianEdge_app_of_members [Quasicategory S] [Quasicategory S']
    (hq : IsCoCartesianFibration q) (hp : InnerFibration p)
    (h : ∀ (t : T _⦋0⦌) (e : M _⦋1⦌), IsCoCartesianEdge q e →
      IsCoCartesianEdge p ((lift (𝟙 M) (SSet.const t) ≫ F).app _ e)) {e : (M ⊗ T : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (fst M T ≫ q) e) : IsCoCartesianEdge p (F.app _ e) := by
  obtain ⟨e₀, h₁, h₂, h₀⟩ := hq.2 (M.δ 1 e.1) (q.app _ e.1) (δ_naturality_apply q 1 e.1).symm
  refine IsCoCartesianEdge.app_of_same_source (SectionKan.isCoCartesianFibration_fst_comp hq).1 hp F
    he (isCoCartesianEdge_fst_comp_σ h₀ (T.δ 1 e.2))
    (Prod.ext h₁.symm (δ_comp_σ_succ_apply (i := 0) _).symm) h₂ ?_
  exact (congrArg (fun x => IsCoCartesianEdge p (F.app _ x)) (lift_id_const_app_one _ e₀)).mp
    (h (T.δ 1 e.2) e₀ h₀)

/-- A family of functors that keep coCartesian edges keeps them. -/
theorem isCoCartesianEdge_uncurry_app [Quasicategory S] [Quasicategory S']
    (hq : IsCoCartesianFibration q) (hp : InnerFibration p) {m : M ⟶ S'}
    (g : T ⟶ sectionsWith p m fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e))
    {e : (M ⊗ T : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (fst M T ≫ q) e) :
    IsCoCartesianEdge p ((uncurry (g ≫ Subcomplex.ι _)).app _ e) :=
  isCoCartesianEdge_app_of_members hq hp (fun t e he => by
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (sectionsWith_vertex (g.app _ t)).2 e he) he

/-- The members of a family that keeps coCartesian edges keep them. -/
theorem isCoCartesianEdge_member_app
    (h : ∀ e, IsCoCartesianEdge (fst M T ≫ q) e → IsCoCartesianEdge p (F.app _ e)) (t : T _⦋0⦌)
    {e : M _⦋1⦌} (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge p ((lift (𝟙 M) (SSet.const t) ≫ F).app _ e) :=
  (congrArg (fun x => IsCoCartesianEdge p (F.app _ x)) (lift_id_const_app_one t e)).mpr
    (h _ (isCoCartesianEdge_fst_comp_σ he t))

end Families

variable {O J : Type u} [Category.{0} O] [Category.{0} J] {γ : J ⥤ O} {M N P : SSet.{u}}
  {q : M ⟶ nerve O} {p : N ⟶ nerve O} {a : P ⟶ M} {b : P ⟶ nerve J}

/-- **Functors to a family detected by `γ`**: restriction to the base change along `γ` is an
equivalence of the infinity-categories of functors that keep coCartesian edges. -/
theorem isEquivalence_sectionsPrecomposition_of_isDetectedAt (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p) (h : ∀ x, IsDetectedAt γ p x)
    (sq : IsPullback a b q (nerveMap γ))
    (hPQ : ∀ F : M ⟶ N, F ≫ p = q → (∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) →
      ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p ((a ≫ F).app _ e)) :
    IsEquivalence (sectionsPrecomposition (π := p) (n := q) (m := a ≫ q) (F := a) rfl
      (P := fun G => ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e))
      (Q := fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) hPQ) := by
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  let R := sectionsPrecomposition (π := p) (n := q) (m := a ≫ q) (F := a) rfl
      (P := fun G => ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e))
      (Q := fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) hPQ
  let V := sectionsWith p q fun F => ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)
  let W := sectionsWith p (a ≫ q) fun G =>
    ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e)
  have sq' (T : SSet.{u}) : IsPullback (a ▷ T) (fst P T ≫ b) (fst M T ≫ q) (nerveMap γ) :=
    (isPullback_fst_whiskerRight a T).flip.paste_vert sq
  have hR : uncurry (R ≫ W.ι) = a ▷ (V : SSet.{u}) ≫ uncurry V.ι :=
    (congrArg uncurry (sectionsPrecomposition_ι _ hPQ)).trans (MonoidalClosed.uncurry_pre_app _ _ _)
  have hV (g : (V : SSet.{u}) ⟶ V) : uncurry (g ≫ V.ι) ≫ p = fst M V ≫ q :=
    uncurry_sections_comp (g ≫ Subcomplex.homOfLE inf_le_left)
  have hW : uncurry W.ι ≫ p = (fst P W ≫ b) ≫ nerveMap γ := by
    rw [Category.assoc, ← sq.w]
    exact uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  obtain ⟨F, hF, hFc, hFG⟩ := DetectedFunctors.exists_functor_of_isDetectedAt
    (SectionKan.isCoCartesianFibration_fst_comp hq) hp h (sq' W) (G := uncurry W.ι) hW
    fun e he => isCoCartesianEdge_uncurry_app (hq.of_isPullback sq) hp.1 (𝟙 (W : SSet.{u})) he
  obtain ⟨S, hS⟩ := exists_hom_sectionsWith (P := fun F => ∀ e, IsCoCartesianEdge q e →
    IsCoCartesianEdge p (F.app _ e)) F hF fun t _ he => isCoCartesianEdge_member_app hFc t he
  rw [MonoidalClosed.uncurry_natural_left] at hS
  have hRF : uncurry ((R ≫ S) ≫ V.ι) = M ◁ R ≫ F := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      hS]
  have hSF : uncurry ((S ≫ R) ≫ W.ι) = a ▷ (W : SSet.{u}) ≫ F := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hR, whisker_exchange_assoc, hS]
  have hRS : AreNaturallyEquivalent (R ≫ S) (𝟙 _) := by
    refine FurtherNotions.areNaturallyEquivalent_of_uncurry (F := ![R ≫ S, 𝟙 _]) ?_
    refine DetectedFunctors.areNaturallyEquivalentOver_of_isDetectedAt
      (SectionKan.isCoCartesianFibration_fst_comp hq) hp h (sq' V) (hV _) (hV _)
      (fun _ => isCoCartesianEdge_uncurry_app hq hp.1 _)
      (fun _ => isCoCartesianEdge_uncurry_app hq hp.1 _) ?_
    have e := CatTransfer.areNaturallyEquivalentOver_comp_left (P ◁ R) hFG
    rw [whisker_exchange_assoc, ← hRF, ← MonoidalClosed.uncurry_natural_left, hR] at e
    exact e
  have hSR : AreNaturallyEquivalent (S ≫ R) (𝟙 _) := by
    refine FurtherNotions.areNaturallyEquivalent_of_uncurry (F := ![S ≫ R, 𝟙 _]) ?_
    exact (congrArg (fun f => AreNaturallyEquivalentOver p f (uncurry W.ι)) hSF).mpr hFG
  exact ⟨inferInstanceAs (Quasicategory (V : SSet.{u})),
    inferInstanceAs (Quasicategory (W : SSet.{u})), S, hRS.symm, hSR⟩

end InfinityCat
