import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProperMaps
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineGraph
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.StratumInduction

/-!
# Induction on the fibre dimension through projective lines

A crystal on a scheme that is zero at the field points outside a piece quasi-finite over affine
space of dimension `r` on the target pushes along a proper map to a crystal whose bound grows by
at most `2 r`, once this holds for `r = 0` and one projection from a product with the projective
line raises the bound by at most two on crystals that vanish outside the chart.

## Main definitions and results

* `LanglandsTheory.vanishesOff`, `LanglandsTheory.pushBound`;
* `LanglandsTheory.isUniversallyLeftAdjointable_schemeDeRham_of_isProper`,
  `LanglandsTheory.exists_universalArrow_schemeDeRham_of_isProper`;
* `LanglandsTheory.fieldBound_push_of_quasiFinite_of_steps`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The points below the image of a dg point are the images of the points below it. -/
theorem pointRange_classicalPointAt_dgPointsMap {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌) :
    ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y))
      ((dgPointsMap ((schemeDeRham k).map f)).app _ p)) =
    f.left '' ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) := by
  let G := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ClassicalPrestack.dgPointsMap_classicalPoints G) (op ⦋0⦌)) p)
  have h' : ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Y))
      ((dgPointsMap ((schemeDeRham k).map f)).app _ p) =
    G.obj (ClassicalPrestack.classicalPointAt p) := h
  exact (congrArg (fun a : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements =>
    Set.range a.2.left) h').trans (Set.range_comp f.left _)

/-- The crystals on a scheme with zero values at the field points outside `U`. -/
abbrev vanishesOff (X : Over (Spec (CommRingCat.of k))) (U : Set X.left) :
    ObjectProperty (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) :=
  ZeroAtFieldPoints (X₀ := X) (W := ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)) (BasedFunctor.id _) (𝟙 _) Uᶜ

/-- The locus of a crystal given by a vertex. -/
theorem vanishesOff_hoObj_iff {X : Over (Spec (CommRingCat.of k))} {U : Set X.left}
    (F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌) :
    vanishesOff X U (SSet.hoObj F) ↔
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (p : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra ((schemeDeRham k).obj X)).app _ p = algebraVertex R →
          IsFieldAlgebra R →
          ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Uᶜ →
            ∀ n a, ((valueTuple _ F p).obj a).toDGModule.HomologyVanishes n :=
  Iff.rfl

/-- Pullback moves the locus to its preimage, on vertices. -/
theorem vanishesOff_underlyingPullback {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    {U : Set Y.left} {F : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌}
    (h : vanishesOff Y U (SSet.hoObj F)) :
    vanishesOff X (f.left ⁻¹' U)
      (SSet.hoObj ((underlyingPullback ((schemeDeRham k).map f)).app _ F)) :=
  (vanishesOff_hoObj_iff _).2 fun R p hp hR hU n =>
    forall_homologyVanishes_pullback _ F p n ((vanishesOff_hoObj_iff F).1 h R
      ((dgPointsMap ((schemeDeRham k).map f)).app _ p) ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra _) (op ⦋0⦌)) p).trans hp) hR
      ((pointRange_classicalPointAt_dgPointsMap f p).le.trans (Set.image_subset_iff.2 hU)) n)

/-- Pullback moves the locus to its preimage. -/
theorem vanishesOff_sheafPullback {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    {U : Set Y.left} {M : qcohHo.obj (op ((schemeDeRham k).obj Y))} (h : vanishesOff Y U M) :
    vanishesOff X (f.left ⁻¹' U) ((sheafPullback ((schemeDeRham k).map f)).obj M) := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  exact vanishesOff_underlyingPullback f h

/-- A proper map of de Rham prestacks of schemes is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_schemeDeRham_of_isProper
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (hY : IsSeparatedFiniteType Y)
    [IsProper f.left] : IsUniversallyLeftAdjointable ((schemeDeRham k).map f) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  exact isUniversallyLeftAdjointable_of_isProper (fun φ hY' _ =>
      ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ hY')
    (fun Z _ => isUniversallyLeftAdjointable_projectiveLine.schemeDeRham_productProjection Z)
    (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
    (fun {Z} hZ {ι} _ W g hg {V} m A t N hN => by
      have := hZ.2.1
      have : LocallyOfFinitePresentation Z.hom := inferInstance
      exact isZero_of_pullback_mapLeft_schemeDeRham g hg m t (fun T => isStableCategory_qcoh T)
        (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
          exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
          exists_adjunction_baseChange T).2.2) N hN)
    f hY

/-- Pullback along a proper map of de Rham prestacks of schemes has universal arrows. -/
theorem exists_universalArrow_schemeDeRham_of_isProper {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) (hY : IsSeparatedFiniteType Y) [IsProper f.left]
    (M : qcohHo.obj (op ((schemeDeRham k).obj X))) :
    ∃ (N : qcohHo.obj (op ((schemeDeRham k).obj Y)))
      (η : M ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N),
      (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η :=
  let ⟨N, η, hη, _⟩ := (isUniversallyLeftAdjointable_schemeDeRham_of_isProper f hY
    ).exists_isKeptUniversal (isEquivalence_toAnimated k) M
  ⟨N, η, hη⟩

/-- Two universal arrows out of one object have isomorphic ends. -/
theorem nonempty_iso_of_universalArrows {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {M : C} {N N' : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) {η' : M ⟶ G.obj N'}
    (hη' : G.IsUniversalArrowTo η') : Nonempty (N ≅ N') := by
  obtain ⟨φ, hφ : η ≫ G.map φ = η'⟩ := (hη N').2 η'
  obtain ⟨φ', hφ' : η' ≫ G.map φ' = η⟩ := (hη' N).2 η
  exact ⟨⟨φ, φ', (hη N).1 (by simp [reassoc_of% hφ, hφ']),
    (hη' N').1 (by simp [reassoc_of% hφ', hφ])⟩⟩

/-- The push of crystals on `X` without values outside `U` and bounded by `m` is bounded by
`m'`. -/
def pushBound {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (U : Set X.left) (m m' : ℤ) :
    Prop :=
  ∀ (C : qcohHo.obj (op ((schemeDeRham k).obj X))), vanishesOff X U C →
    fieldBound ((schemeDeRham k).obj X) m C →
    ∀ (N : qcohHo.obj (op ((schemeDeRham k).obj Y)))
      (η : C ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N),
      (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η →
        fieldBound ((schemeDeRham k).obj Y) m' N

/-- **The induction on the dimension of the fibres.**  Given the bound for pieces quasi-finite
over the target, that a proper modification unchanged over a locus keeps crystals without values
outside it, that a push vanishes outside the image of the locus and the bound for one projection
from a product with a projective line, the bound for pieces quasi-finite over affine space of
dimension `r` grows by `2 r`. -/
theorem fieldBound_push_of_quasiFinite_of_steps
    (hfin : ∀ {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsProper f.left],
      IsSeparatedFiniteType Y → ∀ {U : Scheme.{u}} (i : U ⟶ X.left) [IsImmersion i]
        [QuasiCompact i] [LocallyQuasiFinite (i ≫ f.left)] (m : ℤ),
        pushBound f (Set.range i) m m)
    (hcounit : ∀ {X' X : Over (Spec (CommRingCat.of k))} (π : X' ⟶ X) [IsProper π.left],
      IsSeparatedFiniteType X → ∀ {U : Scheme.{u}} (j : U ⟶ X'.left) (i : U ⟶ X.left)
        [IsImmersion i] [QuasiCompact i], IsPullback j (𝟙 U) π.left i →
        ∀ C : qcohHo.obj (op ((schemeDeRham k).obj X)), vanishesOff X (Set.range i) C →
          (sheafPullback ((schemeDeRham k).map π)).IsUniversalArrowTo
            (𝟙 ((sheafPullback ((schemeDeRham k).map π)).obj C)))
    (hsupport : ∀ {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsProper f.left],
      IsSeparatedFiniteType Y → ∀ (U : Set X.left), IsLocallyClosed U →
        ∀ (C : qcohHo.obj (op ((schemeDeRham k).obj X))), vanishesOff X U C →
        ∀ (N : qcohHo.obj (op ((schemeDeRham k).obj Y)))
          (η : C ⟶ (sheafPullback ((schemeDeRham k).map f)).obj N),
          (sheafPullback ((schemeDeRham k).map f)).IsUniversalArrowTo η →
            vanishesOff Y (f.left '' U) N)
    (hline : ∀ Y : Over (Spec (CommRingCat.of k)), IsSeparatedFiniteType Y → ∀ m : ℤ,
      pushBound (productProjection Y (projectiveLine k).hom)
        ((pullback.snd Y.hom (projectiveLine k).hom) ⁻¹' Set.range (projectiveLine.chart k 0))
        m (m + 2))
    (r : ℕ) : ∀ {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [IsProper f.left],
      IsSeparatedFiniteType Y → ∀ {U : Scheme.{u}} (i : U ⟶ X.left) [IsImmersion i]
        [QuasiCompact i] (ψ : U ⟶ 𝔸(ULift.{u} (Fin r); Y.left)) [LocallyQuasiFinite ψ],
        ψ ≫ 𝔸(ULift.{u} (Fin r); Y.left) ↘ Y.left = i ≫ f.left → ∀ m : ℤ,
          pushBound f (Set.range i) m (m + 2 * (r : ℤ)) := by
  induction r with
  | zero =>
    intro X Y f _ hY U i _ _ ψ _ hψ m
    have : IsIso (𝔸(ULift.{u} (Fin 0); Y.left) ↘ Y.left) := inferInstance
    have : LocallyQuasiFinite (i ≫ f.left) := hψ ▸ inferInstance
    simpa using hfin f hY i m
  | succ r ih =>
    intro X Y f _ hY U i _ _ ψ _ hψ m C hC hCm N η hη
    obtain ⟨X', π, h, j, ψ', hπ, hh, hsq, hj, hjqc, hpb, hrange, hψ', hψ'w, hchart⟩ :=
      exists_lineGraph f i ψ hψ
    let pr := productProjection Y (projectiveLine k).hom
    have hP : IsSeparatedFiniteType (Over.mk (pullback.fst Y.hom (projectiveLine k).hom ≫ Y.hom)) :=
      .of_isProper pr hY
    let C' := (sheafPullback ((schemeDeRham k).map π)).obj C
    have hC' : vanishesOff X' (Set.range j) C' := by
      rw [hrange]
      exact vanishesOff_sheafPullback π hC
    have hC'm : fieldBound ((schemeDeRham k).obj X') m C' := fieldBound_sheafPullback _ hCm
    obtain ⟨P, σ, hσ⟩ := exists_universalArrow_schemeDeRham_of_isProper h hP C'
    have hPm : fieldBound _ (m + 2 * (r : ℤ)) P :=
      ih h hP j ψ' hψ'w m C' hC' hC'm P σ hσ
    have hPoff : vanishesOff _
        ((pullback.snd Y.hom (projectiveLine k).hom) ⁻¹' Set.range (projectiveLine.chart k 0))
        P := fun R p hp hR hp' => hsupport h hP _
      j.isLocallyClosed_range C' hC' P σ hσ R p hp hR
      (pointsOver_mono _ _ (Set.compl_subset_compl.2 (by
        rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        exact hchart ⟨z, rfl⟩)) hp')
    obtain ⟨N', τ, hτ⟩ := exists_universalArrow_schemeDeRham_of_isProper pr hY P
    have hN' : fieldBound _ (m + 2 * (r : ℤ) + 2) N' := hline Y hY _ P hPoff hPm N' τ hτ
    have h₁ : sheafPullback ((schemeDeRham k).map (h ≫ pr)) =
        sheafPullback ((schemeDeRham k).map pr) ⋙ sheafPullback ((schemeDeRham k).map h) := by
      rw [Functor.map_comp, sheafPullback_comp]
    have h₂ : sheafPullback ((schemeDeRham k).map (h ≫ pr)) =
        sheafPullback ((schemeDeRham k).map f) ⋙ sheafPullback ((schemeDeRham k).map π) := by
      rw [hsq, Functor.map_comp, sheafPullback_comp]
    have u₁ := CategoryTheory.Functor.IsUniversalArrowTo.of_comp h₁ hσ hτ
    have u₂ := CategoryTheory.Functor.IsUniversalArrowTo.of_comp h₂
      (hcounit π (.of_isProper f hY) j i hpb C hC) hη
    obtain ⟨e⟩ := nonempty_iso_of_universalArrows u₁ u₂
    rw [show m + 2 * ((r + 1 : ℕ) : ℤ) = m + 2 * (r : ℤ) + 2 by push_cast; ring]
    exact (fieldBound _ _).prop_of_iso e hN'

end LanglandsTheory

end
