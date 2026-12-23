import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreSections

/-!
# Pushing crystals supported on finitely many sections

Let a scheme be separated and of finite type over a Noetherian scheme, with finitely many
sections.  A crystal bounded at field points and acyclic at the dg points avoiding the sections has
its push to the de Rham prestack of the base bounded in the same degree, as soon as there is one.

## Main results

* `LanglandsTheory.fieldBound_push_of_schemeSections`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack DerivedGeometry.ClosedSupport Kashiwara

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- An injective map of functors of points is bijective on morphisms of their elements. -/
theorem bijective_map_ofFunctorMap {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G)
    (hα : ∀ A, Function.Injective (α.app A)) (z z' : (ClassicalPrestack.ofFunctor F).obj) :
    Function.Bijective ((ClassicalPrestack.ofFunctorMap α).map :
      (z ⟶ z') → ((ClassicalPrestack.ofFunctorMap α).obj z ⟶
        (ClassicalPrestack.ofFunctorMap α).obj z')) :=
  ⟨fun _ _ h => CategoryOfElements.ext _ _ _ (congrArg (·.1) h), fun f =>
    ⟨CategoryOfElements.homMk z z' f.1 (hα _ ((NatTrans.naturality_apply α f.1 z.2).trans f.2)),
      CategoryOfElements.ext _ _ _ rfl⟩⟩

/-- Restriction to a cut-out locus is bijective on the maps out of a crystal supported in it. -/
private theorem bijective_map_of_cutOut {Z W : ClassicalPrestack k} {S O : Set W.obj}
    (h : CutOut W S O) (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hS : ∀ z, _root_.IsReduced (Z.p.obj z) → G.obj z ∈ S)
    (hff : ∀ z z' : Z.obj, _root_.IsReduced (Z.p.obj z') →
      Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hcov : ∀ b ∈ S, _root_.IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))
    {M : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hM : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (d : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj
        a).toDGModule.HomologyVanishes d) (X : qcohHo.obj (op (ClassicalPrestack.deRham W))) :
    Function.Bijective fun φ : M ⟶ X =>
      (sheafPullback (ClassicalPrestack.deRhamMap G)).map φ := by
  have := fun T : Prestack k => (isStableCategory_qcoh T).quasicategory
  obtain ⟨L, hL, hLff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  exact hL.bijective_map_of_mem_essentialImage hLff
    ((himg _).2 (mem_zeroCrystals_of_forall_homologyVanishes _ hM)) X

/-- A push keeps bounds across sections of functors of points with cut-out images. -/
private theorem fieldBound_push_of_functorSections {F G : CommAlgCat.{u} k ⥤ Type u} (π : F ⟶ G)
    (hπ : ∀ M : qcohHo.obj (op (ClassicalPrestack.ofFunctor F).deRham),
      ∃ (N : qcohHo.obj (op (ClassicalPrestack.ofFunctor G).deRham)) (η : M ⟶ (sheafPullback
        (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap π))).obj N), (sheafPullback
          (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap π))).IsUniversalArrowTo η)
    {n : ℕ} (x : Fin n → (G ⟶ F)) (hx : ∀ i, x i ≫ π = 𝟙 G)
    (hinj : ∀ i A, Function.Injective ((x i).app A))
    (S O : Fin n → Set (ClassicalPrestack.ofFunctor F).obj)
    (h : ∀ i, CutOut (ClassicalPrestack.ofFunctor F) (S i) (O i))
    (hS : ∀ i z, (ClassicalPrestack.ofFunctorMap (x i)).obj z ∈ S i)
    (hcov : ∀ i, ∀ b ∈ S i, _root_.IsReduced ((ClassicalPrestack.ofFunctor F).p.obj b) →
      ∃ z, Nonempty ((ClassicalPrestack.ofFunctorMap (x i)).obj z ⟶ b))
    {m : ℤ} {M : qcohHo.obj (op (ClassicalPrestack.ofFunctor F).deRham)}
    (hm : fieldBound (ClassicalPrestack.ofFunctor F).deRham m M)
    (hM : ∀ p, (∀ i, ClassicalPrestack.classicalPointAt p ∈ O i) → ∀ (d : ℤ) a,
      ((valueTuple (ClassicalPrestack.ofFunctor F).deRham M.as.as p).obj
        a).toDGModule.HomologyVanishes d)
    {N : qcohHo.obj (op (ClassicalPrestack.ofFunctor G).deRham)} (η : M ⟶ (sheafPullback
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap π))).obj N)
    (hη : (sheafPullback
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap π))).IsUniversalArrowTo η) :
    fieldBound (ClassicalPrestack.ofFunctor G).deRham m N := by
  refine fieldBound_push_of_sections (W := ClassicalPrestack.ofFunctor F)
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap π)) hπ S O h
    (fun i => ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (x i))) (fun i => ?_)
    (fun i _ hN => ?_) hm hM η hη
  · exact ((functorDeRham k).map_comp (x i) π).symm.trans
      ((congrArg (functorDeRham k).map (hx i)).trans ((functorDeRham k).map_id G))
  · exact bijective_map_of_cutOut (h i) _ (fun z _ => hS i z)
      (fun z z' _ => bijective_map_ofFunctorMap _ (hinj i) z z') (hcov i) hN

/-- **A push keeps bounds across sections of schemes.** -/
theorem fieldBound_push_of_schemeSections {Z B : Over (Spec (CommRingCat.of k))} (π : Z ⟶ B)
    [AlgebraicGeometry.IsNoetherian B.left] [IsSeparated π.left] [LocallyOfFiniteType π.left]
    [QuasiCompact π.left]
    (hπ : ∀ M : qcohHo.obj (op ((schemeDeRham k).obj Z)),
      ∃ (N : qcohHo.obj (op ((schemeDeRham k).obj B)))
        (η : M ⟶ (sheafPullback ((schemeDeRham k).map π)).obj N),
        (sheafPullback ((schemeDeRham k).map π)).IsUniversalArrowTo η)
    {n : ℕ} (x : Fin n → (B ⟶ Z)) (hx : ∀ i, x i ≫ π = 𝟙 B)
    {m : ℤ} {M : qcohHo.obj (op ((schemeDeRham k).obj Z))}
    (hm : fieldBound ((schemeDeRham k).obj Z) m M)
    (hM : ∀ p : (dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj Z))) : SSet.{u + 1}) _⦋0⦌,
      (∀ i, pointRange (ClassicalPrestack.classicalPointAt p) ⊆ (Set.range (x i).left)ᶜ) →
        ∀ (d : ℤ) a, ((valueTuple _ M.as.as p).obj a).toDGModule.HomologyVanishes d)
    {N : qcohHo.obj (op ((schemeDeRham k).obj B))}
    (η : M ⟶ (sheafPullback ((schemeDeRham k).map π)).obj N)
    (hη : (sheafPullback ((schemeDeRham k).map π)).IsUniversalArrowTo η) :
    fieldBound ((schemeDeRham k).obj B) m N := by
  let P := Scheme.schemePoints (CommRingCat.of k)
  have hcl : ∀ i, IsClosedImmersion (x i).left := fun i => by
    have : IsClosedImmersion ((x i).left ≫ π.left) := by
      rw [← Over.comp_left, hx, Over.id_left]
      infer_instance
    exact IsClosedImmersion.of_comp (x i).left π.left
  refine fieldBound_push_of_functorSections (k := k) (P.map π) hπ (fun i => P.map (x i))
    (fun i => (P.map_comp _ _).symm.trans ((congrArg P.map (hx i)).trans (P.map_id B)))
    (fun i A a b h => ?_) (fun i => {z | pointRange z ⊆ Set.range (x i).left})
    (fun i => {z | pointRange z ⊆ (Set.range (x i).left)ᶜ}) (fun i => ?_) (fun i z => ?_)
    (fun i b hb hred => ?_) hm hM η hη
  · have := hcl i
    have : Mono (x i) := Over.mono_of_mono_left _
    exact (cancel_mono (x i)).1 h
  · have := hcl i
    have := cutOut_pointRange π.left (x i).left.isClosedEmbedding.isClosed_range.isOpen_compl
    rwa [compl_compl] at this
  · rintro _ ⟨y, rfl⟩
    exact ⟨(z.2 : _ ⟶ B).left y, rfl⟩
  · have := hcl i
    have : AlgebraicGeometry.IsReduced
        (unop ((algSpec (CommRingCat.of k)).rightOp.obj b.1)).left :=
      have : _root_.IsReduced b.1 := hred
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of b.1)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (x i) b.2 hb
    exact ⟨(P.obj B).elementsMk b.1 t, ⟨eqToHom (Sigma.ext rfl (heq_of_eq ht))⟩⟩

end LanglandsTheory

end
