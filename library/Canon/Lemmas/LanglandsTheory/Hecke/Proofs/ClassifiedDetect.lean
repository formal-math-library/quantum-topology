import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect

/-!
# Field points detect crystals on prestacks classified by ind-projective functors

A functor of points whose elements in reduced algebras come from subalgebras of finite type has,
at every point in a field, a model over a smooth domain.  So crystals on it, and on prestacks
equivalent to it over reduced algebras, are zero once they are bounded in every degree at the dg
points over fields.

## Main results

* `LanglandsTheory.exists_smoothModel_of_subalgebraPoints`: the models;
* `LanglandsTheory.Hecke.exists_dgPoint_lift_of_classified`: dg points lift to a classified prestack;
* `LanglandsTheory.Hecke.isZero_of_forall_fieldBound_of_classified`: the detection.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  ReducedPoints LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A point with values in a field comes from a point over a smooth domain of finite type, when
the points in reduced algebras come from subalgebras of finite type. -/
theorem exists_smoothModel_of_subalgebraPoints {G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (A : CommAlgCat.{u} k) [_root_.IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (L : Type u) [Field L] [Algebra k L] (w : G.obj (CommAlgCat.of k L)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (γ : A →ₐ[k] L)
      (a : G.obj (CommAlgCat.of k A)), Algebra.Smooth k A ∧ IsDomain A ∧
      G.map (CommAlgCat.ofHom γ) a = w := by
  obtain ⟨S, a, ha⟩ := hG (CommAlgCat.of k L) w
  have : Algebra.FiniteType k S.1 := (Subalgebra.fg_iff_finiteType _).1 S.2
  obtain ⟨g, hg, hsmooth⟩ := exists_ne_zero_and_smooth_away (k := k) S.1
  have hunit : ∀ t : Submonoid.powers (g * 1), IsUnit (S.1.val t.1) := by
    rintro ⟨_, j, rfl⟩
    rw [map_pow, mul_one]
    exact (isUnit_iff_ne_zero.2 fun h => hg (Subtype.ext h)).pow j
  let γ : Localization.Away (g * 1) →ₐ[k] L := IsLocalization.liftAlgHom hunit
  let loc : CommAlgCat.of k S.1 ⟶ CommAlgCat.of k (Localization.Away (g * 1)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S.1 (Localization.Away (g * 1)))
  refine ⟨Localization.Away (g * 1), inferInstance, inferInstance, γ, G.map loc a, hsmooth 1,
    IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by rwa [mul_one])), ?_⟩
  rw [← G.map_comp_apply]
  refine Eq.trans ?_ ha
  exact congrArg (fun f => G.map f a)
    (CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.lift_eq hunit x))

namespace Hecke

variable {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}
  {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}

omit [CharZero k] in
/-- A dg point of the functor of a classified prestack comes from a dg point of the prestack. -/
theorem exists_dgPoint_lift_of_classified {G : CommAlgCat.{u} k ⥤ Type u}
    (θ : ∀ A, F.obj A ≃ G.obj A)
    (hnat : ∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B) (a : F.obj A),
      θ B (F.map g a) = G.map g (θ A a))
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor G)) :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ x, (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ClassicalPrestack.toFunctor
      (fun w => θ _ (c w)) fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))))).app _ x
        = y := by
  let Ψ := ClassicalPrestack.toFunctor (F := G) (W := W) (fun w => θ _ (c w))
    fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ))
  let E := ClassicalPrestack.ofFunctor G
  let v := (Prestack.dgPoints.algebra E.deRham).app _ y
  let z := ClassicalPrestack.classicalPointAt y
  have hz : E.p.obj z = nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v) :=
    ClassicalPrestack.obj_classicalPointAt rfl
  have hred : IsReduced (E.p.obj z) := by
    rw [hz]
    exact ReducedPoints.isReduced_quotient_nilradical
  obtain ⟨w, hw⟩ : ∃ w : W.obj, Ψ.obj w = z := by
    obtain ⟨A, a⟩ := z
    obtain ⟨w, e, he⟩ := hsurj A hred ((θ A).symm a)
    subst e
    rw [eqToHom_refl, Functor.map_id_apply] at he
    exact ⟨w, congrArg (Sigma.mk _) ((congrArg (θ _) he).trans ((θ _).apply_symm_apply a))⟩
  obtain ⟨x, hx, hxv⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints W).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show W.points _⦋0⦌ from nerveEquiv.symm w) v
    (ComposableArrows.ext₀ ((show W.p.obj w = E.p.obj z by rw [← hw]; rfl).trans hz))
  refine ⟨x, (Types.isPullback_iff _ _ _ _).1
    ((ClassicalPrestack.isPullback_classicalPoints E).map ((evaluation _ _).obj (op ⦋0⦌)))
    |>.2.1 _ _ ⟨?_, ?_⟩⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ClassicalPrestack.dgPointsMap_classicalPoints Ψ) (op ⦋0⦌)) x).trans ?_
    refine nerveEquiv.injective ?_
    exact (congrArg (fun s => nerveEquiv ((ClassicalPrestack.pointsMap Ψ).app _ s)) hx).trans hw
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (ClassicalPrestack.deRhamMap Ψ)) (op ⦋0⦌)) x).trans hxv

/-- **Field points detect crystals on a prestack classified by an ind-projective functor**: a
crystal bounded in every degree at the dg points over fields is zero. -/
theorem isZero_of_forall_fieldBound_of_classified (hR : Algebra.FiniteType k R)
    (hR' : IsReduced R)
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p)
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), IsReduced (W.p.obj w) →
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    (hsurj : ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A,
      ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
    (M : Prestack.qcohHo.obj (op (ClassicalPrestack.deRham W)))
    (h : ∀ m, fieldBound (ClassicalPrestack.deRham W) m M) : IsZero M := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨G, -, θ, hnat, -, -, hdesc⟩ :=
    exists_points_of_isIndProjectiveOnAlgebras hR hR' p hp
  let f := ClassicalPrestack.deRhamMap (ClassicalPrestack.toFunctor (F := G) (W := W)
    (fun w => θ _ (c w)) fun φ => (hnat _ _).symm.trans (congrArg (θ _) (hc φ)))
  have : (Prestack.sheafPullback f).IsEquivalence :=
    Prestack.IsPointwiseEquivalence.isEquivalence_qcohHo_map
      (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
        (isEquivalence_fiber_toFunctor_of_classified θ hnat hc hiso hsurj))
  have hG : ∀ (A : CommAlgCat.{u} k) [_root_.IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (a : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) a = b := fun A hA b => by
    obtain ⟨B, g, a, hB, -, ha⟩ := hdesc A hA ((θ A).symm b)
    refine ⟨⟨g.hom.range, Algebra.map_top g.hom ▸ Algebra.FiniteType.out.map g.hom⟩,
      G.map (CommAlgCat.ofHom g.hom.rangeRestrict) (θ B a), ?_⟩
    refine (G.map_comp_apply _ _ _).symm.trans ((hnat g a).symm.trans ?_)
    rw [ha, Equiv.apply_symm_apply]
  have hmk : ∀ N : Prestack.qcohHo.obj (op (ClassicalPrestack.deRham
      (ClassicalPrestack.ofFunctor G))), ∃ N₀ : (Prestack.QCoh (ClassicalPrestack.deRham
        (ClassicalPrestack.ofFunctor G)) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj N₀ : SSet.hoFunctor.obj (Prestack.QCoh (ClassicalPrestack.deRham
        (ClassicalPrestack.ofFunctor G)) : SSet.{u + 1})) = N :=
    fun N => SSet.Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨N₀, hN₀⟩ := hmk ((Prestack.sheafPullback f).objPreimage M)
  let e := (Prestack.sheafPullback f).objObjPreimageIso M
  rw [← hN₀] at e
  refine IsZero.of_iso ?_ e.symm
  have hb := fun m => (fieldBound _ m).prop_of_iso e.symm (h m)
  have hfield := fun y => forall_homologyVanishes_of_smoothModels (G := G) (y := y) hG Set.univ
    (fun _ _ _ _ => trivial) (fun L _ _ w => .inr <| by
      obtain ⟨A, i₁, i₂, γ, a, h₁, h₂, h₃⟩ := exists_smoothModel_of_subalgebraPoints hG L w
      exact ⟨A, i₁, i₂, γ, a, h₁, h₂, h₃, trivial⟩)
    N₀ (fun T y hy hT _ n a => by
      obtain ⟨x, hx⟩ := exists_dgPoint_lift_of_classified θ hnat hc hsurj y
      have hv := (fieldBound_hoObj_iff ((Prestack.underlyingPullback f).app _ N₀)).1 (hb (n - 1))
        T x ((ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.dgPointsMap_algebra f)
          (op ⦋0⦌)) x).symm.trans ((congrArg _ hx).trans hy)) hT n (sub_one_lt n)
      rw [Prestack.valueTuple_pullback f N₀ x, hx] at hv
      exact hv a) trivial
  exact (Prestack.isZero_hoObj_iff_forall_homologyVanishes (Prestack.isStableCategory_qcoh _)
    (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 _).2 fun x n a =>
    forall_homologyVanishes_pullback f N₀ x n (fun b => hfield _ n b) a

end Hecke

end LanglandsTheory

end
