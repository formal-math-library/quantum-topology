import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.DerivedGeometry.IndProper.PointsDetect
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.SemifreeFibres

/-!
# Crystals on schemes without values at field points are zero

A crystal on a scheme locally of finite type without values at the dg points over fields outside
a locally closed subset is acyclic at every dg point outside it: a point with values in a field
spreads out to one over a smooth domain of finite type avoiding the subset, whose resolution maps
to every algebra with that field in its reduced components, and over that resolution semifree
field algebras detect vanishing.

## Main results

* `LanglandsTheory.exists_smoothModel`: spreading out of field points;
* `LanglandsTheory.forall_homologyVanishes_of_outside`: the detection outside a subset;
* `LanglandsTheory.forall_homologyVanishes_of_fieldAlgebraPoints`: the detection;
* `LanglandsTheory.isZero_of_forall_fieldBound`: in homotopy categories.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry CommDGAlgCat AlgebraicGeometry ReducedPoints

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

section Functor

variable {G : CommAlgCat.{u} k ⥤ Type u}

/-- Let a set of elements of a functor of points be closed under maps of algebras.  A crystal
without values at the field points in it is acyclic at every dg point in it, when the elements in
reduced algebras come from subalgebras of finite type and those in fields either have no images in
the set but in zero rings or come from elements of the set in smooth domains. -/
theorem forall_homologyVanishes_of_smoothModels
    (hG : ∀ (A : CommAlgCat.{u} k) [_root_.IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (Q : Set G.Elements) (hQ : ∀ (z z' : G.Elements), (z ⟶ z') → z ∈ Q → z' ∈ Q)
    (hmodel : ∀ (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)),
      (∀ (B : CommAlgCat.{u} k) (ι : CommAlgCat.of k L ⟶ B),
          G.elementsMk B (G.map ι w) ∈ Q → Subsingleton B) ∨
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (γ : A →ₐ[k] L)
        (a : G.obj (CommAlgCat.of k A)), Algebra.Smooth k A ∧ IsDomain A ∧
        G.map (CommAlgCat.ofHom γ) a = w ∧ G.elementsMk _ a ∈ Q)
    (F : (Prestack.QCoh (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor G)) :
      SSet.{u + 1}) _⦋0⦌)
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (Prestack.dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor G)) :
        SSet.{u + 1}) _⦋0⦌),
      (Prestack.dgPoints.algebra (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor G))).app _
        p = algebraVertex R → IsFieldAlgebra R → ClassicalPrestack.classicalPointAt p ∈ Q →
        ∀ n a, ((Prestack.valueTuple _ F p).obj a).toDGModule.HomologyVanishes n)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor G)) :
      SSet.{u + 1}) _⦋0⦌} (hyQ : ClassicalPrestack.classicalPointAt y ∈ Q) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ F y).obj i).toDGModule.HomologyVanishes n := by
  let W := ClassicalPrestack.ofFunctor G
  let T := Kashiwara.deRhamSet W Q
  have hT : ∀ a b, SSet.Edge a b → a ∈ T → b ∈ T := fun a b g ha =>
    hQ _ _ (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints W))) ha
  let c := Prestack.subprestackMap _ hT
  let y' : (InfinityCat.fullSubcomplex (Prestack.dgPoints W.deRham : SSet.{u + 1})
      (Prestack.dgPointsIn T) : SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hyQ⟩
  let x := (Prestack.subprestack.dgPointsIso hT).inv.app _ y'
  have hx : (Prestack.dgPointsMap c).app _ x = y := by
    rw [← Prestack.subprestack.dgPointsIso_hom_ι hT]
    exact congrArg Subtype.val
      (Iso.inv_hom_id_app_apply (Prestack.subprestack.dgPointsIso hT) _ y')
  suffices hG' : ∀ x n a, ((Prestack.valueTuple _ ((Prestack.underlyingPullback c).app _ F)
      x).obj a).toDGModule.HomologyVanishes n by
    have hv := hG' x n
    rw [Prestack.valueTuple_pullback c F x, hx] at hv
    exact hv
  intro x n i
  refine Prestack.forall_homologyVanishes_of_fieldPoints (G := G) hG c _
    (fun L _ _ w => ?_) x n i
  refine ⟨L, inferInstance, inferInstance, AlgHom.id k L, fun R ι p₀ hp₀ hb n =>
    forall_homologyVanishes_pullback c F p₀ n ?_⟩
  let p := (Prestack.dgPointsMap c).app _ p₀
  have hp : (Prestack.dgPoints.algebra W.deRham).app _ p = algebraVertex R :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Prestack.dgPointsMap_algebra c) (op ⦋0⦌)) p₀).trans hp₀
  have hpQ : ClassicalPrestack.classicalPointAt p ∈ Q := by
    show p ∈ Prestack.dgPointsIn T
    show (Prestack.dgPointsMap c).app _ p₀ ∈ _
    rw [← Prestack.subprestack.dgPointsIso_hom_ι hT]
    exact (vertex_mem_fullSubcomplex_iff _).1
      ((Prestack.subprestack.dgPointsIso hT).hom.app _ p₀).2
  have hcp : ClassicalPrestack.classicalPointAt p =
      G.elementsMk (reducedComponents R) (G.map ι w) := by
    refine (congrArg nerveEquiv hb).trans ?_
    exact congrArg (fun z => G.elementsMk (reducedComponents R) (G.map ι z))
      (G.map_id_apply (X := CommAlgCat.of k L) w)
  rcases hmodel L w with hL | ⟨A, _, _, γ, a, hA, hdom, haw, haQ⟩
  · obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hp
    have := hL (reducedComponents R) ι (hcp ▸ hpQ)
    obtain ⟨N, e, he, hde⟩ := (toReducedComponents_eq_zero_iff R 1).1 (Subsingleton.elim _ _)
    rw [one_pow] at hde
    rw [hM]
    exact fun _ => DGModule.homologyVanishes_of_d_eq_one he hde M.toDGModule n
  let P := resolvedAlgebra (ofAlgebra k A)
  obtain ⟨ε, hε⟩ := exists_resolution_reducedComponents (CommAlgCat.of k A)
  obtain ⟨φ, r, hr, hεr⟩ := exists_resolution_map (CommAlgCat.of k A) R ε hε
    (CommAlgCat.ofHom γ ≫ ι)
  obtain ⟨z, hz, hza⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show W.points _⦋0⦌ from nerveEquiv.symm (G.elementsMk _ (G.map ε.hom a)))
    (algebraVertex P)
    (show W.pointsProjection.app (op ⦋0⦌)
        (nerveEquiv.symm (G.elementsMk _ (G.map ε.hom a)) : (nerve W.obj) _⦋0⦌) =
      (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex P) from
      ComposableArrows.ext₀ rfl)
  change (Prestack.dgPoints.algebra W.deRham).app _ z = algebraVertex P at hza
  change (ClassicalPrestack.classicalPoints W).app _ z = _ at hz
  obtain ⟨e, he, hea⟩ := Prestack.exists_edge_of_algebraEdge φ hza
  have hy : (Prestack.dgPoints.algebra W.deRham).app _
      ((Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 0 e) = algebraVertex R := by
    rw [SSet.δ_naturality_apply, hea]
    exact (algebraEdge φ).tgt_eq
  obtain ⟨b, hb'⟩ := Prestack.exists_hasElementUnder (G := G) (𝟙 _) hy
  have hzu : Prestack.HasElementUnder (G := G) (𝟙 _) z (G.map ε.hom a) := hz
  have hpy : (Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 0 e = p := by
    refine (Types.isPullback_iff _ _ _ _).1
      ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋0⦌)))
      |>.2.1 _ _ ⟨?_, hy.trans hp.symm⟩
    have hbι : b = G.map ι w := by
      refine (Prestack.map_elementUnder (G := G) (𝟙 _) hr hea (he.symm ▸ hzu) hb').symm.trans
        ?_
      rw [← haw]
      exact ((G.map_comp_apply ε.hom r a).symm.trans (congrArg (fun f => G.map f a) hεr)).trans
        (G.map_comp_apply (CommAlgCat.ofHom γ) ι a)
    refine hb'.trans (Eq.trans ?_ hb.symm)
    rw [hbι]
    exact congrArg (fun z => nerveEquiv.symm (G.elementsMk (reducedComponents R) (G.map ι z)))
      (G.map_id_apply (X := CommAlgCat.of k L) w).symm
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hza
  have : IsNoetherianRing P.1.zeroHomology :=
    have := Algebra.FiniteType.isNoetherianRing k A
    isNoetherianRing_of_ringEquiv A (AlgEquiv.ofBijective (zeroHomologyProj (k := k) A)
      (bijective_zeroHomologyProj A)).symm.toRingEquiv
  have hzQ : ClassicalPrestack.classicalPointAt z ∈ Q :=
    (show ClassicalPrestack.classicalPointAt z = G.elementsMk _ (G.map ε.hom a) from
      congrArg nerveEquiv hz) ▸ hQ _ _ (CategoryOfElements.homMk
        (G.elementsMk _ a) (G.elementsMk _ (G.map ε.hom a)) ε.hom rfl) haQ
  obtain ⟨d, hd⟩ := exists_isSmoothIntegralOfDimension_resolution (k := k) A
  have hd' : ∀ q : ℤ, q ≠ 0 → homogeneousCycles P.1 q ≤ homogeneousBoundaries P.1 q :=
    fun q hq x hx => (toHomologyModule_eq_zero_iff ⟨x, hx⟩).1
      ((hd.discrete q hq).elim _ _)
  have hM₀ : ∀ j, M.toDGModule.HomologyVanishes j := fun j =>
    homologyVanishes_of_fieldAlgebras P hd' M (m := j - 1) (fun T ψ hT l _ => by
      obtain ⟨e', he', hea'⟩ := Prestack.exists_edge_of_algebraEdge ψ hza
      exact (Prestack.forall_homologyVanishes_valueTuple_iff F ψ hea' (he'.symm ▸ hM) l).1
        (h T _ (by rw [SSet.δ_naturality_apply, hea']; exact (algebraEdge ψ).tgt_eq) hT
          (hQ _ _ (ClassicalPrestack.classicalHom (SSet.Edge.mk e' he' rfl)) hzQ) l))
      (sub_one_lt j)
  intro i
  have key : ∀ q, (Prestack.dgPoints W.deRham : SSet.{u + 1}).δ 0 e = q →
      ∀ a, ((Prestack.valueTuple W.deRham F q).obj a).toDGModule.HomologyVanishes n := by
    rintro _ rfl
    exact Prestack.forall_homologyVanishes_valueTuple_of_edge F φ hea (he.symm ▸ hM) hM₀ n
  exact key p hpy i

end Functor

variable {X : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType X.hom]

/-- A point with values in a field outside a locally closed subset comes from a point over a
smooth domain of finite type with image outside it. -/
theorem exists_smoothModel {U : Set X.left} (hU : IsLocallyClosed U) (L : Type u) [Field L]
    [Algebra k L] (w : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k L))
    (hw : Set.range w.left ⊆ Uᶜ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (γ : A →ₐ[k] L)
      (a : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k A)),
      Algebra.Smooth k A ∧ IsDomain A ∧
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (CommAlgCat.ofHom γ) a = w ∧
      Set.range a.left ⊆ Uᶜ := by
  obtain ⟨S, a, ha⟩ := Scheme.exists_subalgebra_point (A := CommAlgCat.of k L) w
  have : Algebra.FiniteType k S.1 := (Subalgebra.fg_iff_finiteType _).1 S.2
  obtain ⟨g₁, hg₁, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) S.1
  -- the generic point of the model lies over the image of `w`
  let η : PrimeSpectrum S.1 := ⊥
  have hη : a.left η ∈ Uᶜ := by
    have e : PrimeSpectrum.comap S.1.val.toRingHom (⊥ : PrimeSpectrum L) = η :=
      PrimeSpectrum.ext ((Ideal.comap_bot_of_injective _ Subtype.val_injective))
    refine hw ⟨(⊥ : PrimeSpectrum L), ?_⟩
    rw [← ha, ← e]
    rfl
  obtain ⟨g₂, hg₂, hg₂U⟩ : ∃ g : S.1, g ≠ 0 ∧
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S.1)) ⊆ a.left ⁻¹' Uᶜ := by
    obtain ⟨V, C, hV, hC, rfl⟩ := hU
    by_cases hηV : η ∈ a.left ⁻¹' V
    · have hηC : η ∈ a.left ⁻¹' Cᶜ := fun h => hη ⟨hηV, h⟩
      obtain ⟨_, ⟨g, rfl⟩, hgη, hg⟩ :=
        (PrimeSpectrum.isTopologicalBasis_basic_opens (R := S.1)).exists_subset_of_mem_open hηC
          (hC.isOpen_compl.preimage a.left.continuous)
      exact ⟨g, fun h => hgη ((show (g : S.1) = 0 from h) ▸ η.asIdeal.zero_mem),
        fun x hx hxU => hg hx hxU.2⟩
    · refine ⟨1, one_ne_zero, fun x _ hxU => hηV ?_⟩
      exact ((PrimeSpectrum.le_iff_specializes η x).1 bot_le).mem_open
        (hV.preimage a.left.continuous) hxU.1
  have hunit : ∀ t : Submonoid.powers (g₁ * g₂), IsUnit (S.1.val t.1) := by
    rintro ⟨_, j, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 fun h => mul_ne_zero hg₁ hg₂ (Subtype.ext h)).pow j
  let γ : Localization.Away (g₁ * g₂) →ₐ[k] L := IsLocalization.liftAlgHom hunit
  let loc : CommAlgCat.of k S.1 ⟶ CommAlgCat.of k (Localization.Away (g₁ * g₂)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S.1 (Localization.Away (g₁ * g₂)))
  refine ⟨Localization.Away (g₁ * g₂), inferInstance, inferInstance, γ,
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map loc a,
    hsmooth g₂, IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hg₁ hg₂)), ?_, ?_⟩
  · have key : ∀ (G : CommAlgCat.{u} k ⥤ Type u) {P Q T : CommAlgCat.{u} k} (f : P ⟶ Q)
        (g : Q ⟶ T) (h : P ⟶ T) (c : G.obj P) (d : G.obj T), f ≫ g = h → G.map h c = d →
          G.map g (G.map f c) = d := by
      rintro G P Q T f g _ c _ rfl rfl
      exact (G.map_comp_apply f g c).symm
    exact key _ _ _ _ a w (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      IsLocalization.lift_eq hunit x)) ha
  · rintro _ ⟨x, rfl⟩
    let x' : PrimeSpectrum (Localization.Away (g₁ * g₂)) := x
    refine hg₂U (PrimeSpectrum.basicOpen_mul_le_right g₁ g₂
      (show PrimeSpectrum.comap (algebraMap S.1 (Localization.Away (g₁ * g₂))) x' ∈
        PrimeSpectrum.basicOpen (g₁ * g₂) from ?_))
    exact fun h => x'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      (IsLocalization.Away.algebraMap_isUnit _))

/-- **A crystal without values at the field points outside a locally closed subset is acyclic at
every dg point outside it.** -/
theorem forall_homologyVanishes_of_outside {U : Set X.left} (hU : IsLocallyClosed U)
    (F : (Prestack.QCoh (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p),
      (Prestack.dgPoints.algebra (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)))).app _ p = algebraVertex R →
        IsFieldAlgebra R →
        ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Uᶜ →
          ∀ n a, ((Prestack.valueTuple _ F p).obj a).toDGModule.HomologyVanishes n)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))) : SSet.{u + 1}) _⦋0⦌}
    (hy : ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt y) ⊆ Uᶜ) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ F y).obj i).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_of_smoothModels (G := (Scheme.schemePoints (CommRingCat.of k)).obj X)
    (fun _ _ b => Scheme.exists_subalgebra_point b)
    {z | ClosedSupport.pointRange z ⊆ Uᶜ}
    (fun _ _ g hz => (ClosedSupport.pointRange_subset g).trans hz)
    (fun L _ _ w => by
      by_cases hw : Set.range w.left ⊆ Uᶜ
      · exact .inr (exists_smoothModel hU L w hw)
      · refine .inl fun B ι hB => ?_
        obtain ⟨_, ⟨o, rfl⟩, ho⟩ := Set.not_subset.1 hw
        refine PrimeSpectrum.isEmpty_iff_subsingleton.1 ⟨fun q => ho ?_⟩
        have : Subsingleton (PrimeSpectrum L) := inferInstance
        rw [Subsingleton.elim (α := PrimeSpectrum L) o (PrimeSpectrum.comap ι.hom.toRingHom q)]
        exact hB ⟨q, rfl⟩)
    F h hy n

/-- **A crystal without values at field points is acyclic at every dg point.** -/
theorem forall_homologyVanishes_of_fieldAlgebraPoints
    (F : (Prestack.QCoh ((Prestack.schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p),
      (Prestack.dgPoints.algebra ((Prestack.schemeDeRham k).obj X)).app _ p = algebraVertex R →
        IsFieldAlgebra R → ∀ n a,
          ((Prestack.valueTuple _ F p).obj a).toDGModule.HomologyVanishes n)
    (y) (n : ℤ) (i) : ((Prestack.valueTuple _ F y).obj i).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_of_outside (U := (∅ : Set X.left)) isOpen_empty.isLocallyClosed F
    (fun R p hp hR _ => h R p hp hR) (by simp) n i

/-- **A crystal bounded in every degree is zero.** -/
theorem isZero_of_forall_fieldBound
    (M : Prestack.qcohHo.obj (op ((Prestack.schemeDeRham k).obj X)))
    (h : ∀ m, fieldBound ((Prestack.schemeDeRham k).obj X) m M) : IsZero M := by
  have := quasicategory_dgAlgebra k
  obtain ⟨F, rfl⟩ : ∃ F : (Prestack.QCoh ((Prestack.schemeDeRham k).obj X) :
      SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (Prestack.QCoh ((Prestack.schemeDeRham k).obj X) :
        SSet.{u + 1})) = M := SSet.Truncated.HomotopyCategory.mk_surjective M
  exact (Prestack.isZero_hoObj_iff_forall_homologyVanishes (Prestack.isStableCategory_qcoh _)
    (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 F).2
    (forall_homologyVanishes_of_fieldAlgebraPoints F fun R p hp hR n =>
      (fieldBound_hoObj_iff F).1 (h (n - 1)) R p hp hR n (sub_one_lt n))

end LanglandsTheory

end
