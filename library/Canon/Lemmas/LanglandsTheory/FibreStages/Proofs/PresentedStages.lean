import Canon.Lemmas.LanglandsTheory.FibreStages.Proofs.ProperStages
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.IndProjectivePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum

/-!
# Stages of a prestack classified by a presented functor

Let a prestack in groupoids over the points of a reduced algebra of finite type be classified on
reduced algebras by a functor presented by a sequence of schemes projective over the spectrum of
that algebra.  The schemes give cut-out loci exhausting its de Rham prestack, with crystals
supported on each pushed from the scheme.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6.

## Main results

* `LanglandsTheory.FibreStages.exists_properStages_of_presentation`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry DerivedGeometry InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.FibreStages

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}
  {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}
  {D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k))}
  {ι : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{u + 1} ⟶ F}

/-- **Stages of a classified prestack from a presentation.**  Its de Rham prestack is exhausted by
cut-out loci, each the image of the de Rham prestack of a scheme of the presentation, from which
the crystals supported on it are pushed. -/
theorem exists_properStages_of_presentation
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hR : Algebra.FiniteType k R) (hR' : _root_.IsReduced R) (hι : IsIndPresentation D ι)
    (q : ∀ j, D.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op R))
    (hq : ∀ j, IsProjectiveOver (q j))
    (hqι : ∀ j, Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (q j))
      uliftFunctor.{u + 1} = ι j ≫ p)
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hP : ∀ w : W.obj,
      (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), _root_.IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    (hsurj : ∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a) :
    ∃ (S O : ℕ → Set W.obj)
      (g : ∀ j : ℕ, (schemeDeRham k).obj (D.obj ⟨j⟩) ⟶ ClassicalPrestack.deRham W),
      (∀ j, CutOut W (S j) (O j)) ∧ (∀ j, S j ⊆ S (j + 1)) ∧ (∀ j, O (j + 1) ⊆ O j) ∧
      (∀ x : (dgPoints (ClassicalPrestack.deRham W) : SSet.{u + 1}) _⦋0⦌, ∃ j,
        x ∈ dgPointsIn ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹'
          deRhamSet W (S j))) ∧
      (∀ j (y : (dgPoints ((schemeDeRham k).obj (D.obj ⟨j⟩)) : SSet.{u + 1}) _⦋0⦌),
        ∃ e : W.p.obj (ClassicalPrestack.classicalPointAt ((dgPointsMap (g j)).app _ y)) =
          (ClassicalPrestack.classicalPointAt y).1,
        F.map (eqToHom e) (c (ClassicalPrestack.classicalPointAt ((dgPointsMap (g j)).app _ y))) =
          (ι ⟨j⟩).app _ ⟨(ClassicalPrestack.classicalPointAt y).2⟩) ∧
      (∀ j, g j ≫ ClassicalPrestack.deRhamMap P ≫
          (functorDeRham k).map (coyonedaIsoSchemePoints R).hom =
        (schemeDeRham k).map (q ⟨j⟩)) ∧
      ∀ (j : ℕ) (M : qcohHo.obj (op (ClassicalPrestack.deRham W))),
        (∀ y ∈ dgPointsIn ((Hom.points (𝟙 (ClassicalPrestack.deRham W))).app _ ⁻¹'
            deRhamSet W (O j)), ∀ n a,
          ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj a).toDGModule.HomologyVanishes
            n) →
        (sheafPullback (g j)).IsUniversalArrowTo (𝟙 ((sheafPullback (g j)).obj M)) := by
  obtain ⟨G, π, θ, hnat, hπ, -, -⟩ := exists_points_of_isIndProjectiveOnAlgebras hR hR' p
    ⟨ULift.{u} ℕ, inferInstance, inferInstance, D, ι, hι, fun j => ⟨q j, hq j, hqι j⟩⟩
  let Z : ℕ ⥤ Over (Spec (CommRingCat.of k)) :=
    (Monotone.functor (f := (ULift.up : ℕ → ULift.{u} ℕ)) fun _ _ h => h) ⋙ D
  let κ : Z ⋙ Scheme.schemePoints (CommRingCat.of k) ⟶ (Functor.const ℕ).obj G :=
    { app := fun j =>
        { app := fun A => ↾fun z => θ A ((ι ⟨j⟩).app A ⟨z⟩)
          naturality := fun A B g => by
            ext z
            exact (congrArg (θ B) (NatTrans.naturality_apply (ι ⟨j⟩) g ⟨z⟩)).trans (hnat g _) }
      naturality := fun i j f => by
        ext A z
        exact congrArg (θ A) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (hι.naturality ((Monotone.functor (f := (ULift.up : ℕ → ULift.{u} ℕ))
            fun _ _ h => h).map f)) A) ⟨z⟩) }
  have : ∀ i j (f : i ⟶ j), IsClosedImmersion (Z.map f).left := fun i j f =>
    hι.isClosedImmersion _
  let q' : ∀ j, Z.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op R) := fun j => q ⟨j⟩
  have : ∀ j, IsProper (q' j).left := fun j => isProper_of_isProjectiveOver (hq ⟨j⟩)
  let e := coyonedaIsoSchemePoints R
  have hY : IsSeparatedFiniteType ((algSpec (CommRingCat.of k)).obj (op R)) :=
    ⟨isSeparated_algSpec R, locallyOfFiniteType_algSpec R,
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩
  obtain ⟨S, O, g, hcut, hS, hO, hcover, hgΨ, hgP, hpush⟩ :=
    exists_properStages_of_classified κ (fun w => θ _ (c w))
      (fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ)))
      (fun {w w'} h hw hh => hiso h hw ((θ _).injective ((hnat _ _).trans hh)))
      (fun A hA a => by
        obtain ⟨w, h, hh⟩ := hsurj A hA ((θ A).symm a)
        exact ⟨w, h, (hnat _ _).symm.trans
          ((congrArg (θ A) hh).trans (Equiv.apply_symm_apply _ _))⟩)
      (fun j A z z' h => congrArg ULift.down (hι.injective ⟨j⟩ A ((θ A).injective h)))
      (fun A x => by
        obtain ⟨⟨j⟩, ⟨z⟩, hz⟩ := hι.exists_preimage A ((θ A).symm x)
        exact ⟨j, z, (congrArg (θ A) hz).trans (Equiv.apply_symm_apply _ _)⟩)
      hY (π ≫ e.hom) q'
      (fun j => by
        ext A z
        change e.hom.app A (π.app A (θ A ((ι ⟨j⟩).app A ⟨z⟩))) = _
        rw [hπ, e.inv_hom_id_app_apply]
        exact congrArg ULift.down (ConcreteCategory.congr_hom
          (NatTrans.congr_app (hqι ⟨j⟩) A) ⟨z⟩).symm)
      (P.comp (ClassicalPrestack.ofFunctorMap e.hom))
      (fun w => by
        refine (ClassicalPrestack.valueAt_comp _ _ w).trans ?_
        change _ = e.hom.app _ (π.app _ (θ _ (c w)))
        rw [hπ, hP]
        exact (congrArg _ (Functor.map_id_apply _ _ _)).trans
          (NatTrans.naturality_apply e.hom _ _).symm)
  refine ⟨S, O, g, hcut, hS, hO, hcover, fun j y => ?_, hgP, hpush⟩
  have hΨ : (dgPointsMap (g j ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.toFunctor
      (fun w => θ _ (c w)) fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))))).app _ y =
      (dgPointsMap ((functorDeRham k).map (κ.app j))).app _ y := by
    rw [hgΨ j]
    rfl
  have h : (⟨_, θ _ (c (ClassicalPrestack.classicalPointAt ((dgPointsMap (g j)).app _ y)))⟩ :
      G.Elements) = ⟨(ClassicalPrestack.classicalPointAt y).1,
        θ _ ((ι ⟨j⟩).app _ ⟨(ClassicalPrestack.classicalPointAt y).2⟩)⟩ :=
    congrArg ClassicalPrestack.classicalPointAt hΨ
  have key : ∀ {A B : CommAlgCat.{u} k} {a : F.obj A} {b : F.obj B},
      (⟨A, θ A a⟩ : G.Elements) = ⟨B, θ B b⟩ → ∃ h : A = B, F.map (eqToHom h) a = b := by
    intro A B a b hab
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.1 hab
    exact ⟨rfl, (Functor.map_id_apply F A a).trans ((θ A).injective (eq_of_heq hab))⟩
  exact key h

end LanglandsTheory.FibreStages

end
