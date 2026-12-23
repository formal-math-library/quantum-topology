import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.DerivedGeometry.Proofs.InitialPointFibres
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ReducedCocone
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveThinLoops
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothPointsLifts

/-!
# Prestacks with the discrete points of a smooth affine scheme

Let `F` be a Postnikov local left fibration over animated algebras and `x` a point of it over a
smooth algebra `C`.  If every point over an ordinary algebra `R` is the transport of `x` along
exactly one map `C ⟶ R`, up to components, the loops over ordinary algebras are contractible and
points over `T ⊕ N[m]`, `m ≥ 1`, with one image over `T` are in one component, then `F` is
corepresented by `x`: it is `Spec C`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* II.1, 7.3.

## Main results

* `LanglandsSpectral.exists_transports_of_spec`: points of `Spec C` over ordinary algebras.
* `LanglandsSpectral.isStronglyInitial_of_discretePoints`: the comparison.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat CommDGAlgCat
open SSet (overFibreMap leftFibrations hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (C : Type u) [CommRing C] [Algebra k C]

/-- The prestack of maps out of an algebra. -/
private abbrev corepresentedPoints : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor (coyoneda.obj (op (CommAlgCat.of k C)))

omit [CharZero k] in
/-- The identity is initial among the maps out of an algebra. -/
private theorem nonempty_isInitial_corepresentedPoints :
    ∃ a : (corepresentedPoints (k := k) C).obj,
      a = ⟨CommAlgCat.of k C, 𝟙 _⟩ ∧ Nonempty (IsInitial a) :=
  ⟨_, rfl, ⟨IsInitial.ofUniqueHom
    (fun t => CategoryOfElements.homMk _ t t.2 (show 𝟙 _ ≫ t.2 = t.2 from Category.id_comp _))
    fun _ m => CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans m.2)⟩⟩

/-- Over ordinary algebras the points of `Spec C` are transports of the identity and their loops
are contractible. -/
theorem exists_transports_of_spec {E : Over (animatedAlgebras k : SSet.{u + 1})}
    (hE : leftFibrations E.hom)
    {i₀ : (pullback E.hom (SSet.const (X := Δ[0]) (discretePoint (CommAlgCat.of k C)))) _⦋0⦌}
    (hi : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ E.left).app _ i₀)) (R : CommAlgCat.{u} k) :
    (∀ q : (pullback E.hom (SSet.const (X := Δ[0]) (discretePoint R))) _⦋0⦌,
        ∃ g : CommAlgCat.of k C ⟶ R, Transports (discreteClass g) i₀ q) ∧
      ∀ z : Δ[0] ⟶ pullback E.hom (SSet.const (X := Δ[0]) (discretePoint R)),
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := by
  have := animatedAlgebras.quasicategory k
  let X := corepresentedPoints (k := k) C
  obtain ⟨a₀, rfl, ⟨ha⟩⟩ := nonempty_isInitial_corepresentedPoints (k := k) C
  let a : X.obj := ⟨CommAlgCat.of k C, 𝟙 _⟩
  obtain ⟨ηc, hηc, -⟩ := X.exists_isUniversalMapTo_spec ha (fun _ => True) trivial
  obtain ⟨g, hg, hgi⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hE _
    (HomInitial.isStronglyInitial_identity
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (X.p.obj a))))
    ((pullback.fst _ _ : _ ⟶ E.left).app _ i₀) ((hom_app_fst i₀).trans
      (Prestack.Spec.proj_identityPoint _).symm)
  let η : X.animatedPoints ⟶ E := ηc ≫ Over.homMk g hg
  have hη : η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      (pullback.fst _ _ : _ ⟶ E.left).app _ i₀ := (congrArg (g.app _) hηc).trans hgi
  have hw := X.isWeakEquivalence_fibre_of_isInitial hE η ha (hη ▸ hi) R
  refine ⟨fun q => ?_, fun z => ?_⟩
  · obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk q)
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨t, ht⟩ : ∃ t : X.obj, (pullback.fst X.pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))).app (op ⦋0⦌) p = nerveEquiv.symm t :=
      ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
    obtain rfl : t.1 = R := by
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f :=
        X.pointsProjection) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm R))) (op ⦋0⦌)) p
      exact congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0)
        (((congrArg (X.pointsProjection.app (op ⦋0⦌)) ht).symm.trans e).trans
          (SSet.const_app_vertex _ _))
    refine ⟨t.2, Transports.congr (W := E) hE ?_ rfl hc⟩
    let m : a ⟶ t :=
      CategoryOfElements.homMk a t t.2 (show 𝟙 _ ≫ t.2 = t.2 from Category.id_comp _)
    refine Transports.of_edge ((nerve.edgeMk t.2).map (animatedAlgebras.ofAlgebraFunctor k))
      (((nerve.edgeMk m).map η.left).ofEq hη ?_) ?_
    · refine Eq.symm (Eq.trans ?_ (congrArg (η.left.app (op ⦋0⦌)) ht))
      exact congrArg (fun h : pullback X.pointsProjection (SSet.const (nerveEquiv.symm t.1)) ⟶
        E.left => h.app (op ⦋0⦌) p) (pullback.lift_fst _ _ _)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌))
        (nerve.edgeMk m).edge :).trans ?_
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · have := kanComplex_fibre_of_leftFibration hE (discretePoint R)
    have := kanComplex_fibre_of_leftFibration (p := X.pointsProjection)
      X.leftFibrations_pointsProjection (nerveEquiv.symm R)
    refine HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hw (fun y => ?_) z
    have hval : ∀ {c d : X.p.Fiber R} (f : c ⟶ d),
        X.p.map f.1 = eqToHom c.2 ≫ 𝟙 R ≫ eqToHom d.2.symm :=
      fun f => have := f.2; IsHomLift.fac' X.p (𝟙 R) f.1
    have : Quiver.IsThin (X.p.Fiber R) := fun c d => ⟨fun f g =>
      Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ ((hval f).trans (hval g).symm))⟩
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isIso (inv (nerveFiberToPullback X.p R))
      isWeakEquivalence_toUnit_loops_nerve y

omit [CharZero k] in
/-- The projection of `T ⊕ N[m]` to `T`, for `m ≥ 1`, is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_splitQuotient (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N] (n : ℕ) :
    Function.Bijective (homologyZeroMap (A := squareZeroShift k T N (n + 1 : ℕ))
      (DGQuotient.commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) := by
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨x, hx, hxb⟩ := DGQuotient.exists_commQuotientMap_eq b.2.1
    refine ⟨⟨x, hx, (Submodule.eq_bot_iff _).1 (squareZeroShift_connective k T N
      (Int.natCast_nonneg (n + 1)) (0 - 1) (by decide)) _
        ((squareZeroShift k T N _).obj.d_mem hx)⟩,
      ?_⟩
    rw [hxb, sub_self]
    exact zero_mem _
  · obtain ⟨w, hw, hdw⟩ := ha
    rw [(Submodule.eq_bot_iff _).1 (splitSquareZero_quotient_discrete k T N _ (0 + 1) (by decide))
      _ hw, map_zero] at hdw
    have h₁ := mem_shiftIdeal.1 (DGQuotient.commQuotientMap_eq_zero_iff.1 hdw.symm)
    have h₂ : a.1 = (0 : TrivSqZeroExt T N) :=
      TrivSqZeroExt.ext h₁ (a.2.1.2 (by omega))
    rw [h₂]
    exact zero_mem _

/-- **Prestacks with the discrete points of a smooth affine scheme are affine.**  A point of a
Postnikov local left fibration over a smooth algebra is strongly initial as soon as every point
over an ordinary algebra is its transport along exactly one map, the loops over ordinary algebras
are contractible and points over `T ⊕ N[m]`, `m ≥ 1`, with one image over `T` are in one
component. -/
theorem isStronglyInitial_of_discretePoints [Algebra.Smooth k C]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {F : Over (animatedAlgebras k : SSet.{u + 1})} (hF : leftFibrations F.hom)
    (hlF : IsPostnikovLocal F)
    {x₀ : (pullback F.hom (SSet.const (X := Δ[0]) (discretePoint (CommAlgCat.of k C)))) _⦋0⦌}
    (hd : ∀ (R : CommAlgCat.{u} k)
      (y : (pullback F.hom (SSet.const (X := Δ[0]) (discretePoint R))) _⦋0⦌),
      ∃! g : CommAlgCat.of k C ⟶ R, Transports (discreteClass g) x₀ y)
    (hl : ∀ (R : CommAlgCat.{u} k)
      (z : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) (discretePoint R))),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)))
    (hπ : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ)
      (x x' : (algebraFibre F (squareZeroShift k T N (n + 1 : ℕ))) _⦋0⦌)
      (y : (algebraFibre F
        (DGQuotient.commQuotient (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) _⦋0⦌),
      Transports (resolvedClass
        (DGQuotient.commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y →
      Transports (resolvedClass
        (DGQuotient.commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y →
      SSet.π₀.mk x = SSet.π₀.mk x') :
    IsStronglyInitial ((pullback.fst _ _ : _ ⟶ F.left).app _ x₀) := by
  have := animatedAlgebras.quasicategory k
  let A := discretePoint (CommAlgCat.of k C)
  let E := (Prestack.Spec A).obj
  have hE : leftFibrations E.hom := (Prestack.Spec A).property
  have hid : IsStronglyInitial (Prestack.Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  obtain ⟨i₀, hi₀⟩ := exists_fibre_point (W := E) (Prestack.Spec.identityPoint A)
    (Prestack.Spec.proj_identityPoint A)
  have hi : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ E.left).app _ i₀) := hi₀ ▸ hid
  obtain ⟨g, hg, hgi⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hF E.hom hi
    ((pullback.fst _ _ : _ ⟶ F.left).app _ x₀) ((hom_app_fst x₀).trans (hom_app_fst i₀).symm)
  let f : E ⟶ F := Over.homMk g hg
  have hfi : (overFibreMap f A).app _ i₀ = x₀ :=
    fibre_point_ext ((fst_app_overFibreMap f i₀).trans hgi)
  -- ordinary algebras
  have hR : ∀ R : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence (overFibreMap f (discretePoint R)) := fun R => by
    obtain ⟨hpts, hloops⟩ := exists_transports_of_spec C hE hi R
    have := kanComplex_fibre_of_leftFibration hE (discretePoint R)
    have := kanComplex_fibre_of_leftFibration hF (discretePoint R)
    refine HigherCat.isWeakEquivalence_of_bijective_mapπ₀_of_loops _
      ⟨fun a a' h => ?_, fun b => ?_⟩ fun z => ?_
    · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨p', rfl⟩ := SSet.π₀.mk_surjective a'
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
      obtain ⟨φ, hφ⟩ := hpts p
      obtain ⟨φ', hφ'⟩ := hpts p'
      have h₁ := hφ.map f
      have h₂ := hφ'.map f
      rw [hfi] at h₁ h₂
      obtain rfl : φ = φ' := (hd R _).unique (h₁.congr hF rfl h) h₂
      exact hφ.π₀_mk_eq hE hφ'
    · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      obtain ⟨φ, hφ, -⟩ := hd R y
      obtain ⟨p, hp⟩ := Transports.exists_right hE (discreteClass φ) i₀
      have h₁ := hp.map f
      rw [hfi] at h₁
      exact ⟨SSet.π₀.mk p, (SSet.mapπ₀_mk _ _).trans (h₁.π₀_mk_eq hF hφ)⟩
    · refine HigherCat.IsWeakEquivalence.of_comp_right (hl R _) ?_
      rw [show HigherCat.pathsMap _ z z ≫ toUnit _ = toUnit (HigherCat.hoPullback z z) from
        toUnit_unique _ _]
      exact hloops z
  -- discrete dg algebras
  have hB : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (overFibreMap f (resolvedPoint B)) := fun B hB =>
    isWeakEquivalence_fibre_resolvedPoint_of_discrete hE hF f hR hB
  have hlB : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      ∀ z : Δ[0] ⟶ algebraFibre E B,
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z)) := fun B hB z => by
    have hmem : ∀ x : B.obj.carrier, x ∈ zeroCycles B := fun x => by
      have hx : x ∈ B.obj.deg 0 := by
        classical
        rw [← DirectSum.sum_support_decompose B.obj.deg x]
        refine sum_mem fun i _ => ?_
        by_cases hi : i = 0
        · subst hi
          exact Submodule.coe_mem _
        · rw [(Submodule.eq_bot_iff _).1 (hB i hi) _ (Submodule.coe_mem _)]
          exact zero_mem _
      exact ⟨hx, (Submodule.eq_bot_iff _).1 (hB (0 - 1) (by decide)) _ (B.obj.d_mem hx)⟩
    obtain ⟨ψ, -, hψ⟩ := exists_discreteModels k
    obtain ⟨e, he, -⟩ := hψ (CommAlgCat.of k (zeroCycles B)) (B := B)
      (ofZeroCyclesHom (AlgHom.id k (zeroCycles B))) (fun i hi => hB i hi.ne)
      ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, hmem x⟩, rfl⟩⟩
    obtain ⟨φ, hφ⟩ := SSet.exists_isWeakEquivalence_fibre hE e he
    have := kanComplex_fibre_of_leftFibration hE (resolvedPoint B)
    have := kanComplex_fibre_of_leftFibration hE (discretePoint (CommAlgCat.of k (zeroCycles B)))
    exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hφ
      (exists_transports_of_spec C hE hi _).2 z
  have hequiv := isEquivalenceOver_of_discretePoints hT hE hF f (isPostnikovLocal_spec hT A) hlF
    hB hlB fun T _ _ N _ _ _ _ _ _ n => ?_
  · have := hE.innerFibration
    have := hF.innerFibration
    have : SSet.Quasicategory E.left := SSet.quasicategory_of_innerFibration E.hom
    have : SSet.Quasicategory F.left := SSet.quasicategory_of_innerFibration F.hom
    rw [← hgi]
    exact hequiv.isEquivalence.isStronglyInitial_app hi
  -- square-zero extensions
  let S := splitSquareZero k T N (n + 1 : ℕ)
  let q := DGQuotient.commQuotientMap S.isDGIdeal_ann
  have hQ := splitSquareZero_quotient_discrete k T N ((n + 1 : ℕ) : ℤ)
  have hbij := (hB _ hQ).bijective_mapπ₀
  refine ⟨fun a a' h => ?_, fun b => ?_⟩
  · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨p', rfl⟩ := SSet.π₀.mk_surjective a'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    obtain ⟨c, hc⟩ := Transports.exists_right hE (resolvedClass q) p
    obtain ⟨c', hc'⟩ := Transports.exists_right hE (resolvedClass q) p'
    have hcc : SSet.π₀.mk c = SSet.π₀.mk c' := hbij.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact ((hc.map f).congr hF h rfl).π₀_mk_eq hF (hc'.map f))
    exact π₀_mk_eq_of_transports_of_smooth C hT hE hid (Prestack.Spec.proj_identityPoint A)
      (fun j hj => squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1)) j hj)
      (fun j hj => hQ j hj.ne) (bijective_homologyZeroMap_splitQuotient T N n)
      (hc.congr hE rfl hcc) hc'
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨c, hc⟩ := Transports.exists_right hF (resolvedClass q) y
    obtain ⟨a, ha⟩ := hbij.2 (SSet.π₀.mk c)
    obtain ⟨c', rfl⟩ := SSet.π₀.mk_surjective a
    rw [SSet.mapπ₀_mk] at ha
    obtain ⟨p, hp⟩ :=
      Transports.exists_right hE (resolvedClass (splitSection k T N (n + 1 : ℕ))) c'
    refine ⟨SSet.π₀.mk p, (SSet.mapπ₀_mk _ _).trans (hπ T N n _ _ c ?_ hc)⟩
    obtain ⟨w, hw⟩ := Transports.exists_right hF (resolvedClass q)
      ((overFibreMap f _).app _ p)
    have h₁ := (hp.map f).trans hF hw
    rw [← resolvedClass_comp, splitSection_commQuotientMap] at h₁
    have h₂ : resolvedClass (𝟙 (DGQuotient.commQuotient S.isDGIdeal_ann)) = 𝟙 _ := by
      have hc : ∀ i : ℤ, i < 0 → (DGQuotient.commQuotient S.isDGIdeal_ann).obj.deg i = ⊥ :=
        fun i hi => hQ i hi.ne
      obtain ⟨e, he₁, -⟩ := exists_inv_resolvedClass hc hc (𝟙 _) (fun x => ⟨x, rfl⟩)
        fun a ha _ => ⟨0, map_zero _, (map_zero _).trans ha.symm⟩
      have hh := congrArg (· ≫ e)
        ((resolvedClass_comp (𝟙 _) (𝟙 _)).symm.trans
          (congrArg resolvedClass (Category.id_comp _)))
      simp only [Category.assoc, he₁, Category.comp_id] at hh
      exact hh
    rw [h₂] at h₁
    exact hw.congr hF rfl (((transports_id_iff hF).1 h₁).symm.trans ha)

end LanglandsSpectral

end
