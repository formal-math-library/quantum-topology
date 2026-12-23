import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.FrameDetection
import Canon.Lemmas.LanglandsTheory.UnitSection.Reach

/-!
# The unit section reaches the trivial modifications of the local space flat locally

Let the frames of the chain of a point of the local space of a colour all have trivial
modification.  Near each prime of its algebra the point then has an edge, over a flat map of
dg algebras which is smooth on `H₀`, to a point of the Grassmannian under the unit section, and
finitely many of these suffice.

## Main results

* `LanglandsTheory.exists_unitSection_edge`
* `LanglandsTheory.exists_unitSection_cover`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory SSet LanglandsStatement
  FactorisationOperation CommDGAlgCat

namespace LanglandsTheory

/-- **Smooth maps reaching each prime have a finite subfamily that covers.** -/
theorem exists_finite_subcover {A : Type u} [CommRing A] {B : PrimeSpectrum A → Type u}
    [∀ P, CommRing (B P)] (φ : ∀ P, A →+* B P) (hφ : ∀ P, (φ P).Smooth)
    (hP : ∀ P, P ∈ Set.range (PrimeSpectrum.comap (φ P))) :
    ∃ (ι : Type u) (_ : Finite ι) (i : ι → PrimeSpectrum A),
      ∀ Q, ∃ a, Q ∈ Set.range (PrimeSpectrum.comap (φ (i a))) := by
  let := fun P => (φ P).toAlgebra
  have : ∀ P, Algebra.Smooth A (B P) := hφ
  obtain ⟨s, hs⟩ := Algebra.exists_finset_range_comap_cover (R := A) (S := B) fun P => ⟨P, hP P⟩
  exact ⟨{P // P ∈ s}, inferInstance, fun P => P.1, fun Q =>
    let ⟨P, hPs, hQ⟩ := hs Q
    ⟨⟨P, hPs⟩, hQ⟩⟩

/-- **A smooth algebra over the reduced components lifts flat near each prime.** -/
theorem exists_flat_lift_of_smooth {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : (semifreeAlgebras k).Obj) {W : CommAlgCat.{u} k}
    (φ₀ : (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) ⟶ W)
    (hφ₀ : φ₀.hom.toRingHom.Smooth) (q : PrimeSpectrum W) :
    ∃ (T : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ T.1)
      (v : W ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T)),
      IsFlatMap φ ∧ (homologyZeroMap φ).Smooth ∧
      PrimeSpectrum.comap (reductionHom R) (PrimeSpectrum.comap φ₀.hom.toRingHom q) ∈
        Set.range (PrimeSpectrum.comap (homologyZeroMap φ)) ∧
      φ₀ ≫ v = nerve.homEquiv ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k)) := by
  obtain ⟨S, hS, hst⟩ := hφ₀.locally_isStandardSmooth
  obtain ⟨t, ht, hqt⟩ : ∃ t ∈ S, t ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (hS.symm.le.trans (Ideal.span_le.2 h)))
  let l : W ⟶ CommAlgCat.of k (Localization.Away t) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k W (Localization.Away t))
  obtain ⟨T, φ, v, hflat, hsm, hv, hprime⟩ := exists_smooth_reduced_lift R (φ₀ ≫ l) (hst t ht)
  obtain ⟨q₂, rfl⟩ : q ∈ Set.range
      (PrimeSpectrum.comap (algebraMap W (Localization.Away t))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t]
    exact hqt
  obtain ⟨Q, hQ⟩ := hprime q₂
  exact ⟨T, φ, l ≫ v, hflat, hsm, ⟨Q, hQ⟩, (Category.assoc _ _ _).symm.trans hv⟩

/-- Identifications are surjective on spectra. -/
theorem exists_comap_eqToHom {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (a : A = B)
    (p₁ : PrimeSpectrum B) :
    ∃ p : PrimeSpectrum A, PrimeSpectrum.comap (eqToHom a.symm).hom.toRingHom p = p₁ := by
  subst a
  exact ⟨p₁, rfl⟩

/-- Smooth maps compose with identifications. -/
theorem smooth_eqToHom_comp {k : Type u} [CommRing k] {A B W : CommAlgCat.{u} k} (a : B = A)
    (f : A ⟶ W) (hf : f.hom.toRingHom.Smooth) : (eqToHom a ≫ f).hom.toRingHom.Smooth := by
  subst a
  rwa [eqToHom_refl, Category.id_comp]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **A chain all whose frames have trivial modification has, smooth locally, a frame under the
unit section.** -/
theorem exists_unitSection_frame (A : RootedChainPoint.{u, u + 1} k H X)
    (hA : A.chain.operation = identity (FactorisationColour.whole n true))
    (hw : ∀ (G : (grassmannianGerbe k H X n).obj) (m : A ⟶ G.obj.point),
      (∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) →
        G ∈ UnitLocus.unitLocus k H X n)
    (p : PrimeSpectrum A.chain.algebra) :
    ∃ (G : (grassmannianGerbe k H X n).obj) (m : A ⟶ G.obj.point)
      (q : PrimeSpectrum G.obj.point.chain.algebra),
      (RootedChainPoint.Hom.chain m).operation = eqToHom (hA.trans G.obj.operation_eq.symm) ∧
      (RootedChainPoint.Hom.chain m).map.hom.toRingHom.Smooth ∧
      PrimeSpectrum.comap (RootedChainPoint.Hom.chain m).map.hom.toRingHom q = p ∧
      ∃ x, Nonempty ((UnitSection.unitSection hH).obj x ⟶ G) := by
  obtain ⟨W, ι₀, hι, hW, G, m, hm, e, hme⟩ :=
    exists_grassmannianPoint_after_smooth_cover hH _ hA
  subst hme e
  obtain ⟨q, hq⟩ := hW p
  obtain ⟨x, b, m', hg, hm', q₁, hq₁⟩ :=
    UnitSection.exists_smooth_reach_unitSection hH G (hw G m ⟨_, hm⟩) q
  refine ⟨b, m ≫ m'.hom.hom, q₁,
    (congrArg₂ (· ≫ ·) hm m'.hom.operation_eq).trans (eqToHom_trans _ _), ?_, ?_, x, hg⟩
  · exact hι.comp hm'
  · rw [← hq, ← hq₁]
    rfl

include hH in
/-- **Near each prime of the reduced components a frame under the unit section lifts flat.** -/
theorem exists_unitSection_lift (A : RootedChainPoint.{u, u + 1} k H X)
    (hA : A.chain.operation = identity (FactorisationColour.whole n true))
    (hw : ∀ (G : (grassmannianGerbe k H X n).obj) (m : A ⟶ G.obj.point),
      (∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) →
        G ∈ UnitLocus.unitLocus k H X n)
    (R : (semifreeAlgebras k).Obj)
    (a : A.chain.algebra = (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R))
    (P : PrimeSpectrum R.1.homologyZero) :
    ∃ (T : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ T.1) (G : (grassmannianGerbe k H X n).obj)
      (m : A ⟶ G.obj.point) (W : CommAlgCat.{u} k) (e : G.obj.point.chain.algebra = W)
      (v : W ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra T)),
      IsFlatMap φ ∧ (homologyZeroMap φ).Smooth ∧
      P ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap φ)) ∧
      (RootedChainPoint.Hom.chain m).operation = eqToHom (hA.trans G.obj.operation_eq.symm) ∧
      (eqToHom a.symm ≫ (RootedChainPoint.Hom.chain m).map ≫ eqToHom e) ≫ v =
        nerve.homEquiv ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k)) ∧
      ∃ x, Nonempty ((UnitSection.unitSection hH).obj x ⟶ G) := by
  obtain ⟨p₁, rfl⟩ := surjective_comap_reductionHom R P
  obtain ⟨p, rfl⟩ := exists_comap_eqToHom a p₁
  obtain ⟨G, m, q, hm, hs, rfl, hx⟩ := exists_unitSection_frame hH A hA hw p
  obtain ⟨T, φ, v, hflat, hsm, hP, hv⟩ := exists_flat_lift_of_smooth R
    (eqToHom a.symm ≫ (RootedChainPoint.Hom.chain m).map) (smooth_eqToHom_comp a.symm _ hs) q
  exact ⟨T, φ, G, m, _, rfl, v, hflat, hsm, hP, hm,
    (congrArg (· ≫ v) (congrArg (eqToHom a.symm ≫ ·) (Category.comp_id _))).trans hv, hx⟩

variable (w : (colourSpace k H X n) _⦋0⦌)
  (hw : ∀ (G : (grassmannianGerbe k H X n).obj) (m : colourSpaceChain w ⟶ G.obj.point),
    (∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) →
      G ∈ UnitLocus.unitLocus k H X n)
  {R : (semifreeAlgebras k).Obj}
  (hR : algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R)

include hH hw hR

/-- **Near a prime the point has an edge to a point under the unit section.** -/
theorem exists_unitSection_edge (P : PrimeSpectrum R.1.homologyZero) :
    ∃ (T : (semifreeAlgebras k).Obj) (φ : R.1 ⟶ T.1), IsFlatMap φ ∧ (homologyZeroMap φ).Smooth ∧
      P ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap φ)) ∧
      ∃ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
          SSet.{u + 1}) _⦋0⦌) (e : (colourSpace k H X n) _⦋1⦌),
        (colourSpace k H X n).δ 1 e = w ∧
        (colourSpace k H X n).δ 0 e = (grassmannianParts k H X n).app _ y ∧
        algebrasOf ((colourSpacePoints k H X n).app _ e) = (algebraEdge φ).edge ∧
        ∃ x, Nonempty ((UnitSection.unitSection hH).obj x ⟶
          ClassicalPrestack.classicalPointAt y) := by
  have hbase := colourSpaceChain_base w
  have hA : (colourSpaceChain w).chain.operation =
      identity (FactorisationColour.whole n true) := congrArg Prod.fst hbase
  have a : (colourSpaceChain w).chain.algebra =
      (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R) :=
    (congrArg Prod.snd hbase).trans (congrArg reducedAlgebraOf hR)
  obtain ⟨T, φ, G, m, W, e, v, hflat, hsm, hP, hm, hv, x, ⟨g⟩⟩ :=
    exists_unitSection_lift hH _ hA hw R a P
  obtain ⟨y, c, hc₁, hc₀, hcR, ⟨χ⟩, -⟩ := exists_grassmannianParts_edge w hR φ m hA hm a e v hv
  exact ⟨T, φ, hflat, hsm, hP, y, c, hc₁, hc₀, hcR, x, ⟨g ≫ χ⟩⟩

/-- **Finitely many such edges cover.** -/
theorem exists_unitSection_cover :
    ∃ (ι : Type u) (_ : Finite ι) (T : ι → (semifreeAlgebras k).Obj)
      (φ : ∀ i, R.1 ⟶ (T i).1), (∀ i, IsFlatMap (φ i)) ∧
      (∀ P : PrimeSpectrum R.1.homologyZero, ∃ i,
        P ∈ Set.range (PrimeSpectrum.comap (homologyZeroMap (φ i)))) ∧
      ∀ i, ∃ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
          SSet.{u + 1}) _⦋0⦌) (e : (colourSpace k H X n) _⦋1⦌),
        (colourSpace k H X n).δ 1 e = w ∧
        (colourSpace k H X n).δ 0 e = (grassmannianParts k H X n).app _ y ∧
        algebrasOf ((colourSpacePoints k H X n).app _ e) = (algebraEdge (φ i)).edge ∧
        ∃ x, Nonempty ((UnitSection.unitSection hH).obj x ⟶
          ClassicalPrestack.classicalPointAt y) := by
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice (exists_unitSection_edge hH w hw hR)
  choose φ hflat hsm hP hy using hT
  obtain ⟨ι, hι, i, hi⟩ := exists_finite_subcover (B := fun P => (T P).1.homologyZero)
    (fun P => homologyZeroMap (φ P)) hsm hP
  exact ⟨ι, hι, fun a => T (i a), fun a => φ (i a), fun a => hflat _, hi, fun a => hy _⟩

end LanglandsTheory

end
