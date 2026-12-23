import Canon.Lemmas.LanglandsTheory.FibreStages.Proofs.SupportedUniversal
import Canon.Lemmas.LanglandsTheory.FibreStages.ReducedSection
import Canon.Lemmas.LanglandsTheory.FibreStages.StageLocus
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# Proper stages of a classified prestack

Let a prestack in groupoids be classified over reduced algebras by a functor exhausted by schemes
proper over `Y` along closed immersions.  Then its de Rham prestack is exhausted by cut-out loci,
each the image of the de Rham prestack of one of the schemes, and crystals supported on one of them
are pushed from it.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6.

## Main results

* `LanglandsTheory.FibreStages.exists_properStages_of_classified`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsTheory.FibreStages

open DerivedGeometry.Prestack Kashiwara

/-- A functor that is bijective out of an object after a fully faithful one has the identity as a
universal arrow there. -/
theorem isUniversalArrowTo_id_of_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {A : C ⥤ D} {B : D ⥤ E} {F : C ⥤ E} (hF : F = A ⋙ B) [A.Full] [A.Faithful] {M : C}
    (hB : B.IsUniversalArrowTo (𝟙 (B.obj (A.obj M)))) :
    F.IsUniversalArrowTo (𝟙 (F.obj M)) := by
  subst hF
  intro V
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr
    ((hB (A.obj V)).comp ⟨A.map_injective, A.map_surjective⟩)
  simp

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
  {G : CommAlgCat.{u} k ⥤ Type u} {Z : ℕ ⥤ Over (Spec (CommRingCat.of k))}
  (ι : Z ⋙ Scheme.schemePoints (CommRingCat.of k) ⟶ (Functor.const ℕ).obj G)
  (v : ∀ w, G.obj (W.p.obj w))
  (hv : ∀ {w w' : W.obj} (φ : w ⟶ w'), G.map (W.p.map φ) (v w) = v w')
  (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
    G.map (eqToHom e) (v w) = v w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
  (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : G.obj A,
    ∃ (w : W.obj) (e : W.p.obj w = A), G.map (eqToHom e) (v w) = a)
  (hinj : ∀ j A, Function.Injective ((ι.app j).app A))
  (hex : ∀ (A : CommAlgCat.{u} k) (x : G.obj A), ∃ j z, ((ι.app j).app A z : G.obj A) = x)
  [∀ i j (f : i ⟶ j), IsClosedImmersion (Z.map f).left]
  {Y : Over (Spec (CommRingCat.of k))} (hY : IsSeparatedFiniteType Y)
  (π : G ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y)
  (q : ∀ j, Z.obj j ⟶ Y) [∀ j, IsProper (q j).left]
  (hq : ∀ j, ι.app j ≫ π = (Scheme.schemePoints (CommRingCat.of k)).map (q j))
  (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj Y)).toBasedCategory)
  (hP : ∀ w, ClassicalPrestack.valueAt P w = π.app _ (v w))

include hv hiso hsurj hinj hex hY hq hP in
/-- **Proper stages of a classified prestack.**  A prestack classified by a functor exhausted by
schemes proper over `Y` has cut-out loci exhausting it, with maps of the schemes onto them over
`Y` along which crystals supported there are pushed. -/
theorem exists_properStages_of_classified :
    ∃ (S O : ℕ → Set W.obj)
      (g : ∀ j, (schemeDeRham k).obj (Z.obj j) ⟶ ClassicalPrestack.deRham W),
      (∀ j, CutOut W (S j) (O j)) ∧ (∀ j, S j ⊆ S (j + 1)) ∧ (∀ j, O (j + 1) ⊆ O j) ∧
      (∀ p : (dgPoints (ClassicalPrestack.deRham W) : SSet.{u + 1}) _⦋0⦌, ∃ j,
        p ∈ dgPointsIn ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹'
          deRhamSet W (S j))) ∧
      (∀ j, g j ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.toFunctor v hv) =
        (functorDeRham k).map (ι.app j)) ∧
      (∀ j, g j ≫ ClassicalPrestack.deRhamMap P = (schemeDeRham k).map (q j)) ∧
      ∀ (j : ℕ) (M : qcohHo.obj (op (ClassicalPrestack.deRham W))),
        (∀ y ∈ dgPointsIn ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹'
            deRhamSet W (O j)), ∀ n a,
          ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj a).toDGModule.HomologyVanishes
            n) →
        (sheafPullback (g j)).IsUniversalArrowTo (𝟙 ((sheafPullback (g j)).obj M)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hft : ∀ j, IsSeparatedFiniteType (Z.obj j) := fun j =>
    IsSeparatedFiniteType.of_isProper (q j) hY
  have := fun j => (hft j).1
  have := fun j => (hft j).2.1
  have := fun j => (hft j).2.2
  let Ψ := ClassicalPrestack.toFunctor v hv
  obtain ⟨σ, hσ⟩ := exists_section v hv hiso hsurj
  have hcut := cutOut_stageLocus hinj hex
  have hg : ∀ j, ((functorDeRham k).map (ι.app j) ≫ σ) ≫ ClassicalPrestack.deRhamMap Ψ =
      (functorDeRham k).map (ι.app j) := fun j =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσ).trans (Category.comp_id _))
  have hPΨ : P = Ψ.comp (ClassicalPrestack.ofFunctorMap π) := by
    refine ClassicalPrestack.ext_of_valueAt fun w => (hP w).trans ?_
    change _ = ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map (𝟙 _) (π.app _ (v w))
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun j => Ψ.obj ⁻¹' stageLocus ι j, fun j => Ψ.obj ⁻¹' avoiding _ (stageLocus ι j),
    fun j => (functorDeRham k).map (ι.app j) ≫ σ, fun j => (hcut j).preimage Ψ,
    fun j => Set.preimage_mono (stageLocus_mono j.le_succ),
    fun j => Set.preimage_mono (avoiding_stageLocus_anti j.le_succ), fun p => ?_, hg,
    fun j => ?_, fun j M hM => ?_⟩
  · let w := ClassicalPrestack.classicalPointAt p
    obtain ⟨j, z, hz⟩ := hex (W.p.obj w) (v w)
    exact ⟨j, z, hz⟩
  · rw [hPΨ]
    change _ ≫ ClassicalPrestack.deRhamMap Ψ ≫ (functorDeRham k).map π = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hg j)).trans
      (((functorDeRham k).map_comp _ _).symm.trans (congrArg _ (hq j))))
  have : (sheafPullback (ClassicalPrestack.deRhamMap Ψ)).IsEquivalence :=
    IsPointwiseEquivalence.isEquivalence_qcohHo_map
      (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap Ψ
        fun R hR => isEquivalence_inducedFunctor v hv hiso hsurj R hR)
  have : (sheafPullback σ).IsEquivalence := by
    have : (sheafPullback (ClassicalPrestack.deRhamMap Ψ) ⋙ sheafPullback σ).IsEquivalence := by
      rw [← sheafPullback_comp, hσ]
      exact IsPointwiseEquivalence.isEquivalence_qcohHo_map (isPointwiseEquivalence_id _)
    exact Functor.isEquivalence_of_comp_left (sheafPullback (ClassicalPrestack.deRhamMap Ψ)) _
  refine isUniversalArrowTo_id_of_eq (sheafPullback_comp _ σ)
    ((hcut j).isUniversalArrowTo_of_forall_homologyVanishes
      (ClassicalPrestack.ofFunctorMap (ι.app j)) (fun z _ => ⟨z.2, rfl⟩) (fun z z' _ => ?_)
      (fun b hb _ => ?_) fun y hy n a => ?_)
  · refine ⟨fun f f' h => CategoryOfElements.ext _ _ _ (congrArg (fun m => m.1) h :),
      fun f => ⟨CategoryOfElements.homMk _ _ f.1 (hinj j _ ?_), CategoryOfElements.ext _ _ _ rfl⟩⟩
    exact (NatTrans.naturality_apply (ι.app j) f.1 z.2).trans f.2
  · obtain ⟨w, hw⟩ := hb
    exact ⟨⟨b.1, w⟩, ⟨CategoryOfElements.homMk _ _ (𝟙 b.1)
      ((Functor.map_id_apply G b.1 _).trans hw)⟩⟩
  · have hy' : ClassicalPrestack.classicalPointAt
        ((dgPointsMap (σ ≫ ClassicalPrestack.deRhamMap Ψ)).app _ y) ∈
          avoiding (ClassicalPrestack.ofFunctor G) (stageLocus ι j) := by
      refine (congrArg (fun m => ClassicalPrestack.classicalPointAt ((dgPointsMap m).app _ y) ∈
        avoiding (ClassicalPrestack.ofFunctor G) (stageLocus ι j)) hσ).mpr ?_
      have hid : ∀ (U : Prestack k) (x : (dgPoints U : SSet.{u + 1}) _⦋0⦌),
          (dgPointsMap (𝟙 U)).app _ x = x := fun U x => by rw [dgPointsMap_id]; rfl
      exact Set.mem_of_eq_of_mem (congrArg ClassicalPrestack.classicalPointAt (hid _ y)) hy
    exact forall_homologyVanishes_pullback σ M.as.as y n
      (fun a => hM ((dgPointsMap σ).app _ y) hy' n a) a

end LanglandsTheory.FibreStages

end
