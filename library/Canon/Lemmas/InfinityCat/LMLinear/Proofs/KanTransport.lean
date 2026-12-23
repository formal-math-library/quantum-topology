import Canon.Lemmas.InfinityCat.FamilyColimitExistence.BaseIso
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.KanRestriction
import Canon.Lemmas.InfinityCat.LMLinear.Segal
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange

/-!
# Functors over `LM^⊗` and their restriction to `N(Δᵒᵖ × [1])`

Following all maps by isomorphisms of the bases changes neither the maps over the base nor those
that keep coCartesian edges, so restriction along a functor of categories is an equivalence for
any simplicial sets isomorphic to the nerves when it is one for the nerves themselves.  In
particular functors over `LM^⊗` into a left-tensored infinity-category that keep coCartesian edges
are given by their restriction along `lcutGammaNerve`.

## Main results

* `InfinityCat.sectionsWith_comp_of_isIso`
* `InfinityCat.KanRestriction.isEquivalence_restrict_of_iso`
* `InfinityCat.LMLinear.isEquivalence_restrict_lcutGammaNerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {M N E B T : SSet.{u}}

/-- The sections with a property are the same after an isomorphism of the base. -/
theorem sectionsWith_comp_of_isIso (π : E ⟶ B) (m : M ⟶ B) (ψ : B ⟶ T) [IsIso ψ]
    (P : (M ⟶ E) → Prop) : sectionsWith (π ≫ ψ) (m ≫ ψ) P = sectionsWith π m P := by
  have hv : homVertexEquiv M T (m ≫ ψ) = ((ihom M).map ψ).app _ (homVertexEquiv M B m) := by
    apply (homVertexEquiv M T).symm.injective
    rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine congrArg (fun A => A ⊓ fullSubcomplex ((ihom M).obj E) _) ?_
  change fibre ((ihom M).map (π ≫ ψ)) _ = fibre ((ihom M).map π) _
  rw [Functor.map_comp, hv]
  exact fibre_comp_of_isIso _ _ _

/-- Restriction of sections depends only on the sections. -/
theorem isEquivalence_sectionsPrecomposition_of_eq {B' : SSet.{u}} {π : E ⟶ B} {m : M ⟶ B}
    {n : N ⟶ B} {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop} {π' : E ⟶ B'} {m' : M ⟶ B'}
    {n' : N ⟶ B'} {P' : (M ⟶ E) → Prop} {Q' : (N ⟶ E) → Prop} {F : M ⟶ N}
    (hM : sectionsWith π m P = sectionsWith π' m' P')
    (hN : sectionsWith π n Q = sectionsWith π' n' Q') (hF : F ≫ n = m)
    (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G)) (hF' : F ≫ n' = m')
    (hPQ' : ∀ G : N ⟶ E, G ≫ π' = n' → Q' G → P' (F ≫ G))
    (h : IsEquivalence (sectionsPrecomposition hF hPQ)) :
    IsEquivalence (sectionsPrecomposition hF' hPQ') := by
  have key : ∀ (U U' : ((ihom N).obj E).Subcomplex) (V V' : ((ihom M).obj E).Subcomplex)
      (_ : U = U') (_ : V = V') (f : (U : SSet.{u}) ⟶ V) (f' : (U' : SSet.{u}) ⟶ V')
      (_ : f ≫ V.ι = U.ι ≫ (MonoidalClosed.pre F).app E)
      (_ : f' ≫ V'.ι = U'.ι ≫ (MonoidalClosed.pre F).app E), IsEquivalence f →
      IsEquivalence f' := by
    rintro U _ V _ rfl rfl f f' hf hf' h
    rwa [← cancel_mono V.ι |>.1 (hf.trans hf'.symm)]
  exact key _ _ _ _ hN hM _ _ (sectionsPrecomposition_ι hF hPQ)
    (sectionsPrecomposition_ι hF' hPQ') h

namespace KanRestriction

/-- The functors that keep coCartesian edges are the same after isomorphisms of the bases. -/
theorem keepsCoCartesian_comp_iso {A B S T S' T' : SSet.{u}} (p : A ⟶ S) (q : B ⟶ T)
    (φ : S ≅ S') (ψ : T ≅ T') :
    KeepsCoCartesian (p ≫ φ.hom) (q ≫ ψ.hom) = KeepsCoCartesian p q := by
  have key : ∀ {A S S' : SSet.{u}} (p : A ⟶ S) (φ : S ≅ S') (e : A _⦋1⦌),
      IsCoCartesianEdge (p ≫ φ.hom) e ↔ IsCoCartesianEdge p e := fun p φ e =>
    ⟨fun h => by simpa using Monadicity.isCoCartesianEdge_comp_iso φ.inv h,
      Monadicity.isCoCartesianEdge_comp_iso φ.hom⟩
  ext F
  simp only [KeepsCoCartesian, key]

variable {O P : Type u} [Category.{0} O] [Category.{0} P] {G : P ⥤ O} {M M' N S K : SSet.{u}}

/-- **Restriction along a functor, up to isomorphisms with nerves.** -/
theorem isEquivalence_restrict_of_iso (θ : nerve O ≅ S) (κ : nerve P ≅ K)
    {γ : K ⟶ S} (hγ : nerveMap G ≫ θ.hom = κ.hom ≫ γ) {p : M ⟶ S} (hp : IsCoCartesianFibration p)
    {q : N ⟶ S} (hq : IsCoCartesianFibration q) {i : M' ⟶ M} {p' : M' ⟶ K}
    (sq : IsPullback i p' p γ)
    (h : ∀ o : O, MarkedPair.Descends q (nerveMap (Under.forget o) ≫ θ.hom)
      (nerveMap (StructuredArrow.toUnder o G)))
    (hi : ∀ F : M ⟶ N, F ≫ q = p → KeepsCoCartesian p q F → KeepsCoCartesian p' q (i ≫ F)) :
    IsEquivalence (sectionsPrecomposition (P := KeepsCoCartesian p' q)
      (Q := KeepsCoCartesian p q) (E := N) sq.w hi) := by
  have hs := keepsCoCartesian_comp_iso p q θ.symm θ.symm
  have hs' := keepsCoCartesian_comp_iso p' q κ.symm θ.symm
  have hγ' : γ ≫ θ.inv = κ.inv ≫ nerveMap G := by
    rw [← cancel_epi κ.hom, ← cancel_mono θ.hom]
    simp [hγ]
  have sq' : IsPullback i (p' ≫ κ.inv) (p ≫ θ.inv) (nerveMap G) :=
    sq.paste_vert (IsPullback.of_vert_isIso ⟨hγ'⟩)
  have hm : (p' ≫ κ.inv) ≫ nerveMap G = (p' ≫ γ) ≫ θ.inv := by
    rw [Category.assoc, Category.assoc, hγ']
  refine isEquivalence_sectionsPrecomposition_of_eq ?_ ?_ _ _ _ _
    (isEquivalence_restrict (hi := fun F hF hc => ?_)
      (BaseIso.isCoCartesianFibration p θ.symm hp) (BaseIso.isCoCartesianFibration q θ.symm hq)
      sq' fun o => MarkedPair.Descends.of_isPullback
        (IsPullback.of_horiz_isIso (fst := 𝟙 N) (snd := q ≫ θ.inv) (f := q) (g := θ.hom)
          ⟨by simp⟩) hq (h o))
  · rw [hm]
    exact (sectionsWith_comp_of_isIso q (p' ≫ γ) θ.inv _).trans (congrArg _ hs')
  · exact (sectionsWith_comp_of_isIso q p θ.inv _).trans (congrArg _ hs)
  · refine (congrFun hs' _).mpr (hi F ?_ ((congrFun hs F).mp hc))
    rw [← cancel_mono θ.inv, Category.assoc]
    exact hF

end KanRestriction

attribute [local instance] uliftCategory

open KanRestriction

/-- **Functors over `LM^⊗` are given by their restriction to `N(Δᵒᵖ × [1])`**: for a left-tensored
`q'` the functors over `LM^⊗` that keep coCartesian edges restrict along `lcutGammaNerve` by an
equivalence. -/
theorem LMLinear.isEquivalence_restrict_lcutGammaNerve {O O' D : SSet.{u}} {q : O ⟶ lmNerve.{u}}
    {q' : O' ⟶ lmNerve.{u}} (hq : IsCoCartesianFibration q) (hq' : SSet.IsLeftTensored q')
    {i : D ⟶ O} {d : D ⟶ deltaOpArrowNerve.{u}} (sq : IsPullback i d q lcutGammaNerve)
    (hi : ∀ F : O ⟶ O', F ≫ q' = q → KeepsCoCartesian q q' F → KeepsCoCartesian d q' (i ≫ F)) :
    IsEquivalence (sectionsPrecomposition (P := KeepsCoCartesian d q') (Q := KeepsCoCartesian q q')
      (E := O') sq.w hi) :=
  isEquivalence_restrict_of_iso lmNerveIso deltaOpArrowIso deltaOpArrowIso_lcutGammaNerve.symm hq
    (ComplementaryLemmas.TensorFunctor.isCoCartesianFibration (isLeftTensored_iff_isOMonoidal.1 hq')) sq
    (descends_toUnder_gammaFunctor hq') hi

end InfinityCat
