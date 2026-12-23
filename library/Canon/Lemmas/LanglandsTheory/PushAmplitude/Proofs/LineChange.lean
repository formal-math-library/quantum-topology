import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps

/-!
# Projections from products with the projective line, from one point

A bound on pushes from the de Rham prestack of the projective line over a point with values in a
field gives the bound for the projection from the product of any scheme with the line: universal
arrows stay universal over every point of the scheme, and the fibre over such a point is the line
over the point of the final scheme under it.

## Main definitions and results

* `LanglandsTheory.lineBound`: the bound over the point;
* `LanglandsTheory.exists_dgPointsMap_identityPoint`: dg points are maps of affine prestacks;
* `LanglandsTheory.pushBound_productProjection_of_lineBound`: the bound for projections.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u}

/-- The map of de Rham prestacks of a cartesian square of functors to the fibre product by paths is
an isomorphism. -/
theorem isIso_functorDeRham_lift [CommRing k] {P G H K : CommAlgCat.{u} k ⥤ Type u}
    {a : P ⟶ G} {b : P ⟶ H} {f : G ⟶ K} {g : H ⟶ K} (sq : IsPullback a b f g) :
    IsIso (fibreProduct.lift ((functorDeRham k).map a) ((functorDeRham k).map b)
      (by rw [← Functor.map_comp, ← Functor.map_comp, sq.w]) :
        (functorDeRham k).obj P ⟶
          fibreProduct ((functorDeRham k).map f) ((functorDeRham k).map g)) := by
  let F := functorDeRham k
  let κ : F.obj P ⟶ fibreProduct (F.map f) (F.map g) :=
    fibreProduct.lift (F.map a) (F.map b) (by rw [← F.map_comp, ← F.map_comp, sq.w])
  have hd := fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_functorDeRham K)
    (F.map f) (F.map g)
  have hκ : Hom.points κ = ((isPullback_functorDeRham sq).isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst (F.map a) (F.map b) _)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd (F.map a) (F.map b) _))
  have : IsIso ((Over.forget _).map κ.hom) :=
    show IsIso (Hom.points κ) from hκ ▸ inferInstance
  have : IsIso ((ObjectProperty.ι _).map κ) :=
    show IsIso κ.hom from isIso_of_reflects_iso κ.hom (Over.forget _)
  exact isIso_of_reflects_iso κ (ObjectProperty.ι _)

/-- A dg point is the image of the identity point under a map of an affine prestack. -/
theorem exists_dgPointsMap_identityPoint [CommRing k] {Y : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (p : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hp : (dgPoints.algebra Y).app _ p = algebraVertex R) :
    ∃ t : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ Y,
      (dgPointsMap t).app _ (Spec.dgIdentityPoint (algebraVertex R)) = p := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨⟨x, S⟩, hx⟩, rfl⟩ : ∃ p', p' = p := ⟨p, rfl⟩
  obtain rfl : S = algebraVertex R := hp
  obtain ⟨f, hf, hfp⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.2
    (Spec ((toAnimated k).app _ (algebraVertex R))).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) x
    (hx.trans (Spec.proj_identityPoint _).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), Subtype.ext (Prod.ext hfp rfl)⟩

/-- The square of functors of points of the projection from a product with a scheme. -/
theorem isPullback_schemePoints_productProjection [CommRing k] (Y : Over (Spec (CommRingCat.of k)))
    {Q : Scheme.{u}} (t : Q ⟶ Spec (CommRingCat.of k)) :
    IsPullback ((Scheme.schemePoints (CommRingCat.of k)).map
        (Over.homMk (pullback.snd Y.hom t) pullback.condition.symm :
          Over.mk (pullback.fst Y.hom t ≫ Y.hom) ⟶ Over.mk t))
      ((Scheme.schemePoints (CommRingCat.of k)).map (productProjection Y t))
      ((Scheme.schemePoints (CommRingCat.of k)).map
        (Over.homMk t (Category.comp_id _) : Over.mk t ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))))
      ((Scheme.schemePoints (CommRingCat.of k)).map
        (Over.homMk Y.hom (Category.comp_id _) :
          Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) :=
  Scheme.isPullback_schemePoints (isPullback_productProjection Y t)

variable [Field k] [CharZero k]

omit [CharZero k] in
/-- A dg point lies over a subset when the points below its image do. -/
theorem mem_pointsOver_id_map_iff {X : Over (Spec (CommRingCat.of k))} {U : Prestack k}
    (t : U ⟶ (schemeDeRham k).obj X) {T : Set X.left} (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    y ∈ pointsOver (X₀ := X) (W := ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)) (BasedFunctor.id _) t T ↔
      ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
        (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X))
        ((dgPointsMap t).app _ y)) ⊆ T :=
  Iff.rfl

/-- The vanishing of crystals over a subset passes to pullbacks. -/
theorem zeroAtFieldPoints_sheafPullback {X : Over (Spec (CommRingCat.of k))} {U U' : Prestack k}
    (t : U ⟶ (schemeDeRham k).obj X) (r : U' ⟶ U) {T : Set X.left}
    {M : qcohHo.obj (op U)}
    (h : ZeroAtFieldPoints (X₀ := X) (W := ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)) (BasedFunctor.id _) t T M) :
    ZeroAtFieldPoints (X₀ := X) (W := ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)) (BasedFunctor.id _) (r ≫ t) T
        ((sheafPullback r).obj M) := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  intro R p hp hR hT n
  exact forall_homologyVanishes_pullback r F p n (h R ((dgPointsMap r).app _ p)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra r) (op ⦋0⦌)) p).trans hp)
    hR hT n)

/-- An isomorphism of first factors gives an equivalence of sheaves on fibre products. -/
theorem isEquivalence_sheafPullback_mapLeft_of_isIso {X W V S : Prestack k} {a : X ⟶ W}
    [IsIso a] {g : W ⟶ V} {pX : X ⟶ V} (h : a ≫ g = pX) (t : S ⟶ V) :
    (sheafPullback (fibreProduct.mapLeft (g := t) a h)).IsEquivalence := by
  subst h
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : IsIso (Hom.points a) :=
    inferInstanceAs (IsIso ((Over.forget _).map ((ObjectProperty.ι _).map a)))
  exact (isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _))
    |>.isEquivalence_qcohHo_map_mapLeft g t

/-- The bound for the projective line over a point with values in a field. -/
def lineBound (m m' : ℤ) : Prop :=
  ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
    ∀ (s : Prestack.Spec ((toAnimated k).app _ (algebraVertex R)) ⟶
        (schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
      (M : qcohHo.obj (op (fibreProduct ((schemeDeRham k).map (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) s))),
      fieldBound _ m M →
      ZeroAtFieldPoints (X₀ := Over.mk (projectiveLine k).hom) (W := ClassicalPrestack.ofFunctor
          ((Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (projectiveLine k).hom)))
        (BasedFunctor.id _) (fibreProduct.fst _ s) (Set.range (projectiveLine.chart k 0))ᶜ M →
      ∀ (N : qcohHo.obj (op (pathReplacement s)))
        (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement _ s)).obj N),
        (sheafPullback (fibreProduct.toPathReplacement _ s)).IsUniversalArrowTo η →
          fieldBound _ m' ((sheafPullback (pathReplacement.incl s)).obj N)

/-- **The bound for the projection from a product with the projective line.** -/
theorem pushBound_productProjection_of_lineBound {m m' : ℤ} (h : lineBound (k := k) m m')
    (Y : Over (Spec (CommRingCat.of k))) :
    pushBound (productProjection Y (projectiveLine k).hom)
      ((pullback.snd Y.hom (projectiveLine k).hom) ⁻¹' Set.range (projectiveLine.chart k 0))
      m m' := by
  intro C hC hCm N η hη
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) = N :=
    SSet.Truncated.HomotopyCategory.mk_surjective N
  refine (fieldBound_hoObj_iff F).2 fun R p hp hR n hn => ?_
  obtain ⟨t, rfl⟩ := exists_dgPointsMap_identityPoint p hp
  rw [← valueTuple_pullback]
  suffices hb : fieldBound (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) m'
      ((sheafPullback t).obj (SSet.hoObj F)) from hb R _ rfl hR n hn
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let pr := (schemeDeRham k).map (productProjection Y (projectiveLine k).hom)
  have hpr : IsUniversallyLeftAdjointable pr :=
    isUniversallyLeftAdjointable_projectiveLine.schemeDeRham_productProjection Y
  have hk := hpr.isKeptUniversal_proj η hη t
  let pt := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let p₀ := (schemeDeRham k).map
    (Over.homMk (projectiveLine k).hom (Category.comp_id _) : Over.mk (projectiveLine k).hom ⟶ pt)
  let g := (schemeDeRham k).map (Over.homMk Y.hom (Category.comp_id _) : Y ⟶ pt)
  let snd' : Over.mk (pullback.fst Y.hom (projectiveLine k).hom ≫ Y.hom) ⟶
      Over.mk (projectiveLine k).hom :=
    Over.homMk (pullback.snd Y.hom (projectiveLine k).hom) pullback.condition.symm
  have sq := isPullback_schemePoints_productProjection Y (projectiveLine k).hom
  let ψ := fibreProduct.lift ((functorDeRham k).map
      ((Scheme.schemePoints (CommRingCat.of k)).map snd'))
    ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map
      (productProjection Y (projectiveLine k).hom)))
    (((functorDeRham k).map_comp _ _).symm.trans
      ((congrArg (functorDeRham k).map sq.w).trans ((functorDeRham k).map_comp _ _)))
  have : IsIso ψ := isIso_functorDeRham_lift sq
  have hw : inv ψ ≫ pr = fibreProduct.snd p₀ g :=
    (IsIso.inv_comp_eq ψ).2 (fibreProduct.lift_snd _ _ _).symm
  have hv : inv ψ ≫ (schemeDeRham k).map snd' = fibreProduct.fst p₀ g :=
    (IsIso.inv_comp_eq ψ).2 (fibreProduct.lift_fst _ _ _).symm
  let e : fibreProduct p₀ (t ≫ g) ⟶ fibreProduct pr t :=
    fibreProduct.pasteSnd p₀ g t ≫ fibreProduct.mapLeft (inv ψ) hw
  have : (sheafPullback e).IsEquivalence := by
    have := isEquivalence_qcohHo_map_pasteSnd p₀ g t
    have := isEquivalence_sheafPullback_mapLeft_of_isIso (a := inv ψ) hw t
    rw [sheafPullback_comp]
    infer_instance
  let ι : pathReplacement (t ≫ g) ⟶ pathReplacement t :=
    fibreProduct.snd (𝟙 _) (t ≫ g) ≫ pathReplacement.incl t
  have : (sheafPullback ι).IsEquivalence := isEquivalence_qcohHo_map_snd_incl g t
  have hsq : e ≫ fibreProduct.toPathReplacement pr t =
      fibreProduct.toPathReplacement p₀ (t ≫ g) ≫ ι := by
    rw [Category.assoc, mapLeft_comp_toPathReplacement hw]
    exact fibreProduct.pasteSnd_toPathReplacement p₀ g t
  have hfst : (e ≫ fibreProduct.fst pr t) ≫ (schemeDeRham k).map snd' =
      fibreProduct.fst p₀ (t ≫ g) := by
    simp only [e, Category.assoc, fibreProduct.mapLeft_fst_assoc, hv]
    rw [← Category.assoc, fibreProduct.pasteSnd, fibreProduct.lift_fst]
    exact fibreProduct.mapRight_fst _ _
  have hu := (CategoryTheory.Functor.IsUniversalArrowTo.map_equivalence_congr_iff
    (sheafPullback_square hsq) _).2 hk
  have hbound := h R hR (t ≫ g) _
    (fieldBound_sheafPullback e (fieldBound_sheafPullback (fibreProduct.fst pr t) hCm)) ?_ _ _ hu
  · refine (congrArg (fieldBound _ m') ((sheafPullback_obj_eq
      (φ := pathReplacement.incl t) ?_ _).trans (sheafPullback_obj_eq ?_ _))).mp hbound
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pathReplacement.incl t) (pathReplacement.incl_snd _)).trans
          (Category.id_comp _))
    · exact fibreProduct.lift_fst t (𝟙 _) ((Category.comp_id t).trans (Category.id_comp t).symm)
  · refine (congrArg (ZeroAtFieldPoints _ _ _) (sheafPullback_obj_eq rfl C)).mpr ?_
    intro R' y hy hR' hT d
    refine zeroAtFieldPoints_sheafPullback (X := Over.mk
      (pullback.fst Y.hom (projectiveLine k).hom ≫ Y.hom)) (𝟙 _) (e ≫ fibreProduct.fst pr t) hC R'
      y hy hR' ((mem_pointsOver_id_map_iff _ y).2 ?_) d
    have hmap := congrArg (fun r => ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
        (Over.mk (projectiveLine k).hom))) ((dgPointsMap r).app _ y))) hfst
    refine ((congrArg (fun r => ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
      (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
        (Over.mk (pullback.fst Y.hom (projectiveLine k).hom ≫ Y.hom))))
      ((dgPointsMap r).app _ y))) (Category.comp_id (e ≫ fibreProduct.fst pr t))).le).trans ?_
    exact Set.image_subset_iff.1 ((pointRange_classicalPointAt_dgPointsMap snd'
      ((dgPointsMap (e ≫ fibreProduct.fst pr t)).app _ y)).ge.trans
        (hmap.le.trans ((mem_pointsOver_id_map_iff _ y).1 hT)))

end LanglandsTheory

end
