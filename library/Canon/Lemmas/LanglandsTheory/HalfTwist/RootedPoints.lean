import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReducedSmoothLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothExtension
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechDescent
import Canon.Lemmas.LanglandsTheory.HalfTwist.RootAlgebra
import Canon.Lemmas.LanglandsSpectral.TORI.RootFrames
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Descent to the points with a root of the trivialisation

On the gerbe of square roots of a trivialised line the roots of the trivialisation of a point are
the points of an étale algebra over the algebra of the point.  This algebra lifts to a flat smooth
map of dg algebras, out of which maps are those on `H₀`.  So a dg point has a root exactly when it
receives the lifted algebra, and modules descend to the dg points with a root.

## Main results

* `LanglandsTheory.RootedPoints.exists_rootForm_iff`: roots after a morphism are forms.
* `LanglandsTheory.RootedPoints.descends_rootedPoints`: descent.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open InfinityCat.MarkedPair (Descends baseAt)
open CommDGAlgCat (homologyZeroMap mapZeroHomology zeroClassEquiv NullTests)
open LanglandsSpectral (TrivialisingRoot hasTrivialisingRoot)

noncomputable section

namespace LanglandsTheory.RootedPoints

/-- A map out of a smooth algebra lifts along a surjection with nil kernel. -/
theorem exists_lift_of_smooth {A B R C : Type u} [CommRing A] [CommRing B] [CommRing R]
    [CommRing C] {α : A →+* B} (hα : α.Smooth) (ψ : A →+* R) (π : R →+* C)
    (hπ : Function.Surjective π) (hnil : RingHom.ker π ≤ nilradical R) (h : B →+* C)
    (hc : h.comp α = π.comp ψ) : ∃ h' : B →+* R, h'.comp α = ψ ∧ π.comp h' = h := by
  algebraize [α, ψ, π.comp ψ]
  have : Algebra.Smooth A B := RingHom.smooth_algebraMap.1 hα
  obtain ⟨n, p, hp, hker⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  choose r hr using fun i => hπ (h (p (MvPolynomial.X i)))
  let q : MvPolynomial (Fin n) A →ₐ[A] R := MvPolynomial.aeval r
  have hq : π.comp q.toRingHom = h.comp p.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · show π (q (MvPolynomial.C a)) = h (p (MvPolynomial.C a))
      rw [← MvPolynomial.algebraMap_eq, q.commutes, p.commutes]
      exact (RingHom.congr_fun hc a).symm
    · show π (q (MvPolynomial.X i)) = h (p (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, hr]
  let J : Ideal R := (RingHom.ker p.toRingHom).map q.toRingHom
  have hJ : J ≤ RingHom.ker π := Ideal.map_le_iff_le_comap.2 fun x hx => by
    show π (q x) = 0
    rw [show π (q x) = h (p x) from RingHom.congr_fun hq x, show p x = 0 from hx, map_zero]
  let f : B →ₐ[A] R ⧸ J :=
    AlgHom.liftOfSurjective p hp ((Ideal.Quotient.mkₐ A J).comp q) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
  have hn : IsNilpotent J := (hker.map _).isNilpotent_iff_le_nilradical.2 (hJ.trans hnil)
  refine ⟨(Algebra.FormallySmooth.lift J hn f).toRingHom,
    RingHom.ext fun a => (Algebra.FormallySmooth.lift J hn f).commutes a, RingHom.ext fun b => ?_⟩
  obtain ⟨x, rfl⟩ := hp b
  have hx : Algebra.FormallySmooth.lift J hn f (p x) - q x ∈ J := Ideal.Quotient.eq.1
    ((DFunLike.congr_fun (Algebra.FormallySmooth.comp_lift J hn f) (p x)).trans
      (AlgHom.liftOfSurjective_apply _ _ _ _ x))
  exact (sub_eq_zero.1 ((map_sub π _ _).symm.trans (hJ hx))).trans (RingHom.congr_fun hq x)

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The pairing of a root, read in the algebra of the point by the trivialisation. -/
def pairing (P : SquareRootPoint L) :
    P.root →ₗ[X.p.obj P.point] P.root →ₗ[X.p.obj P.point] X.p.obj P.point :=
  P.square.compr₂ (trivialisationAt e P.point).symm.toLinearMap

/-- The pairing identifies the tensor square with the algebra. -/
theorem surjective_lift_pairing (P : SquareRootPoint L) :
    Function.Surjective (TensorProduct.lift (pairing e P)) := fun r => by
  obtain ⟨t, ht⟩ := P.square_surjective (trivialisationAt e P.point r)
  refine ⟨t, ?_⟩
  rw [show TensorProduct.lift (pairing e P) =
    (trivialisationAt e P.point).symm.toLinearMap ∘ₗ TensorProduct.lift P.square from
    TensorProduct.ext' fun _ _ => rfl, LinearMap.comp_apply, ht]
  exact (trivialisationAt e P.point).symm_apply_apply r

/-- The square of two vectors is their pairing times the unit section. -/
theorem square_eq_pairing_smul (P : SquareRootPoint L) (x y : P.root) :
    P.square x y = pairing e P x y • trivialisingVector e P.point :=
  ((trivialisationAt e P.point).apply_symm_apply _).symm.trans
    (app_eq_smul_trivialisingVector e _ _)

/-- **After a morphism a root of the trivialisation is a form that squares to the pairing.** -/
theorem exists_rootForm_iff {P Q : SquareRootPoint L} (m : P ⟶ Q) :
    hasTrivialisingRoot e Q ↔ ∃ w : P.root →+ X.p.obj Q.point,
      (∀ r x, w (r • x) = (X.p.map m.point).hom r * w x) ∧
        ∀ x y, w x * w y = (X.p.map m.point).hom (pairing e P x y) := by
  have hinj := LanglandsSpectral.smul_trivialisingVector_injective e (a := Q.point)
  have hmap : ∀ x y, Q.square (m.root x) (m.root y) =
      (X.p.map m.point).hom (pairing e P x y) • trivialisingVector e Q.point := fun x y => by
    rw [← m.map_square, square_eq_pairing_smul e P, L.map_smul,
      LanglandsSpectral.map_trivialisingVector]
  constructor
  · rintro ⟨v⟩
    choose c hc using fun x => LanglandsSpectral.exists_smul_eq_of_trivialisingRoot e v (m.root x)
    have huniq : ∀ r s : X.p.obj Q.point, r • v.1 = s • v.1 → r = s := fun r s h => hinj (by
      simpa [v.2] using congrArg (fun z => Q.square z v.1) h)
    refine ⟨{ toFun := c, map_zero' := huniq _ _ (by rw [hc, map_zero, zero_smul]),
              map_add' := fun x y => huniq _ _ (by rw [hc, map_add, add_smul, hc, hc]) },
      fun r x => huniq _ _ ?_, fun x y => hinj ?_⟩
    · show c (r • x) • v.1 = _
      rw [hc, m.root_smul, mul_smul]
      exact congrArg (_ • ·) (hc x).symm
    · change (c x * c y) • trivialisingVector e Q.point =
        (X.p.map m.point).hom (pairing e P x y) • trivialisingVector e Q.point
      rw [← hmap, ← hc x, ← hc y, LinearMap.map_smul₂, map_smul, v.2, smul_smul]
  · rintro ⟨w, -, hw⟩
    obtain ⟨n, a, b, hab⟩ := RootAlgebra.exists_sum_eq_one (surjective_lift_pairing e P)
    let τ := pairing e P
    have h4 : ∀ x y z t, τ x y * τ t z = τ x z * τ t y := fun x y z t => by
      simpa using congrArg (τ t) (RootAlgebra.pairing_smul τ x y z)
    have hswap : ∀ i j, τ (a i) (a j) * τ (b i) (b j) = τ (a i) (b i) * τ (a j) (b j) := fun i j => by
      rw [h4, RootAlgebra.pairing_comm τ (b i) (a j), h4]
    refine ⟨⟨∑ i, w (a i) • m.root (b i), ?_⟩⟩
    have hsq : ∀ i j, Q.square (w (a i) • m.root (b i)) (w (a j) • m.root (b j)) =
        (X.p.map m.point).hom (τ (a i) (b i) * τ (a j) (b j)) • trivialisingVector e Q.point :=
      fun i j => by
        rw [LinearMap.map_smul₂, map_smul, hmap, smul_smul, smul_smul, hw,
          ← map_mul, hswap]
    simp only [map_sum, LinearMap.sum_apply, hsq, ← Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [map_mul]
    rw [← Finset.sum_mul_sum, ← map_sum, hab, map_one, one_mul, one_smul]

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map between renamed algebras acts as the map itself. -/
theorem apply_eqToHom_of_eq {A A' B B' : CommAlgCat.{u} k} {f : A' ⟶ B'} {g : A ⟶ B} (hA : A = A')
    (hB : B = B') (hg : g = eqToHom hA ≫ f ≫ eqToHom hB.symm) (a : A') :
    g.hom ((eqToHom hA.symm).hom a) = (eqToHom hB.symm).hom (f.hom a) := by
  subst hA hB hg
  simp

/-- At a dg point the algebra of the point is a quotient of `H₀` by a nil ideal. -/
def toPointAlgebra {Y : ClassicalPrestack k}
    {x : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {R : (semifreeAlgebras k).Obj}
    (hx : (Prestack.dgPoints.algebra Y.deRham).app _ x = algebraVertex R) :
    R.1.homologyZero →+* Y.p.obj (classicalPointAt x) :=
  (eqToHom ((nilradicalReduction_obj_componentsAlgebra R).trans
    (obj_classicalPointAt hx).symm)).hom.toRingHom.comp (reductionHom R)

/-- It is surjective, its kernel is nil and the algebra of the point is reduced. -/
theorem toPointAlgebra_spec {Y : ClassicalPrestack k}
    {x : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {R : (semifreeAlgebras k).Obj}
    (hx : (Prestack.dgPoints.algebra Y.deRham).app _ x = algebraVertex R) :
    Function.Surjective (toPointAlgebra hx) ∧
      RingHom.ker (toPointAlgebra hx) ≤ nilradical R.1.homologyZero ∧
      IsReduced (Y.p.obj (classicalPointAt x)) := by
  let h := (nilradicalReduction_obj_componentsAlgebra R).trans (obj_classicalPointAt hx).symm
  let i := CommAlgCat.algEquivOfIso (eqToIso h)
  exact ⟨i.surjective.comp (reductionHom_surjective R),
    fun c hc => ker_reductionHom_le R (RingHom.mem_ker.2 (i.injective (hc.trans (map_zero i).symm))),
    h ▸ (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)⟩

/-- The morphism under an edge is compatible with the map on `H₀`. -/
theorem map_classicalHom_toPointAlgebra {Y : ClassicalPrestack k}
    {x y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} (ε : Edge x y)
    {R T : (semifreeAlgebras k).Obj} (φ : R.1 ⟶ T.1)
    (hx : (Prestack.dgPoints.algebra Y.deRham).app _ x = algebraVertex R)
    (hy : (Prestack.dgPoints.algebra Y.deRham).app _ y = algebraVertex T)
    (h : (Prestack.dgPoints.algebra Y.deRham).app _ ε.edge = (algebraEdge φ).edge)
    (c : R.1.homologyZero) :
    (Y.p.map (classicalHom ε)).hom (toPointAlgebra hx c) =
      toPointAlgebra hy (homologyZeroMap φ c) := by
  obtain ⟨h₁, h₂, h'⟩ :=
    exists_homEquiv_map_eq_of_app_edge (isPullback_classicalPoints Y).w ε (algebraEdge φ) h
  have hp : Y.p.map (classicalHom ε) = eqToHom h₁ ≫
      nerve.homEquiv ((algebraEdge φ).map (ClosedSupport.dgReducedPiZero k)) ≫ eqToHom h₂.symm :=
    (InfinityCat.homEquiv_map_nerveMap Y.p (ε.map (classicalPoints Y))).symm.trans h'
  rw [homEquiv_map_dgReducedPiZero] at hp
  refine (apply_eqToHom_of_eq (g := Y.p.map (classicalHom ε)) h₁ h₂ hp (reductionHom R c)).trans ?_
  exact congrArg (CommAlgCat.Hom.hom (eqToHom h₂.symm)) (reductionHom_natural φ c)

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- A dg point over `R'` under one over `R` has a root when a map out of a lifted algebra of
roots exists on `H₀`. -/
theorem hasTrivialisingRoot_iff_exists_hom
    {x y : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} (ε : Edge x y)
    {R R' : (semifreeAlgebras k).Obj} (ψ : R.1 ⟶ R'.1)
    (hx : (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ x = algebraVertex R)
    (hy : (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ y = algebraVertex R')
    (hε : (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ ε.edge = (algebraEdge ψ).edge)
    {B E : Type u} [CommRing B] [CommRing E] [Algebra (X.p.obj (classicalPointAt x).point) E]
    (α : R.1.homologyZero →+* B) (hα : α.Smooth) (g : B →+* E) (hg : Function.Surjective g)
    (hgker : RingHom.ker g ≤ nilradical B)
    (hgc : ∀ c, g (α c) =
      algebraMap (X.p.obj (classicalPointAt x).point) E (toPointAlgebra hx c))
    {w₀ : (classicalPointAt x).root →ₗ[X.p.obj (classicalPointAt x).point] E}
    (hw₀ : RootAlgebra.IsRoot (pairing e (classicalPointAt x)) w₀)
    (huniv : ∀ (T : Type u) [CommRing T] [Algebra (X.p.obj (classicalPointAt x).point) T]
      (v : (classicalPointAt x).root →ₗ[X.p.obj (classicalPointAt x).point] T),
      RootAlgebra.IsRoot (pairing e (classicalPointAt x)) v →
        ∃ f : E →ₐ[X.p.obj (classicalPointAt x).point] T, ∀ z, f (w₀ z) = v z) :
    hasTrivialisingRoot e (classicalPointAt y) ↔
      ∃ h : B →+* R'.1.homologyZero, h.comp α = homologyZeroMap ψ := by
  obtain ⟨hρ, -, -⟩ := toPointAlgebra_spec hx
  obtain ⟨hπ, hπker, hred'⟩ := toPointAlgebra_spec hy
  have hnat := map_classicalHom_toPointAlgebra ε ψ hx hy hε
  let f : X.p.obj (classicalPointAt x).point →+* X.p.obj (classicalPointAt y).point :=
    (X.p.map (classicalHom ε).point).hom.toRingHom
  let _ : Algebra (X.p.obj (classicalPointAt x).point) (X.p.obj (classicalPointAt y).point) :=
    f.toAlgebra
  refine (exists_rootForm_iff e (classicalHom ε)).trans ⟨fun ⟨w, hw₁, hw₂⟩ => ?_, fun ⟨h, hh⟩ => ?_⟩
  · let v : (classicalPointAt x).root →ₗ[X.p.obj (classicalPointAt x).point]
        X.p.obj (classicalPointAt y).point :=
      { toFun := w, map_add' := map_add w, map_smul' := fun r z => hw₁ r z }
    obtain ⟨u, -⟩ := huniv _ v fun z z' => hw₂ z z'
    obtain ⟨h, hh, -⟩ := exists_lift_of_smooth (R := R'.1.homologyZero) hα (homologyZeroMap ψ) (toPointAlgebra hy)
      hπ hπker (u.toRingHom.comp g) (RingHom.ext fun c => by
        show u (g (α c)) = _
        rw [hgc]
        exact (u.commutes _).trans (hnat c))
    exact ⟨h, hh⟩
  · let h₀ : B →+* X.p.obj (classicalPointAt y).point := (toPointAlgebra hy).comp h
    have : IsReduced (X.p.obj (classicalPointAt y).point) := hred'
    let u₀ : E →+* X.p.obj (classicalPointAt y).point :=
      g.liftOfSurjective hg ⟨h₀, fun b hb => ((mem_nilradical.1 (hgker hb)).map h₀).eq_zero⟩
    have hcomm : ∀ c, u₀ (algebraMap (X.p.obj (classicalPointAt x).point) E c) = f c := fun c => by
      obtain ⟨c, rfl⟩ := hρ c
      rw [← hgc]
      exact (RingHom.liftOfRightInverse_comp_apply g _ _ _ _).trans
        ((congrArg (toPointAlgebra hy) (RingHom.congr_fun hh c)).trans (hnat c).symm)
    let u : E →ₐ[X.p.obj (classicalPointAt x).point] X.p.obj (classicalPointAt y).point :=
      { u₀ with commutes' := hcomm }
    refine ⟨(u.toLinearMap ∘ₗ w₀).toAddMonoidHom, fun r z => ?_, fun z z' => ?_⟩
    · show u (w₀ (r • z)) = f r * u (w₀ z)
      rw [map_smul, map_smul, Algebra.smul_def]
      rfl
    · show u (w₀ z) * u (w₀ z') = f _
      rw [← map_mul, hw₀, u.commutes]
      rfl

omit e in
/-- Maps out of a flat smooth cell extension exist as soon as their maps on `H₀` do. -/
theorem exists_incl_comp_eq_of_homologyZero {R R' : (semifreeAlgebras k).Obj}
    (Ext : CellExtension R.1) (hExt : IsSemifree Ext.total) (hflat : CommDGAlgCat.IsFlatMap Ext.incl)
    (hsm : (homologyZeroMap Ext.incl).Smooth) (ψ : R.1 ⟶ R'.1)
    (h : Ext.total.homologyZero →+* R'.1.homologyZero)
    (hh : h.comp (homologyZeroMap Ext.incl) = homologyZeroMap ψ) :
    ∃ F : Ext.total ⟶ R'.1, Ext.incl ≫ F = ψ := by
  obtain ⟨GT⟩ := FreeGenerators.nonempty_of_isSemifree hExt
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree R'.2
  have hnull : ∀ j : ℕ, 2 ≤ j → NullTests Ext.incl GT.classZero j := fun j hj =>
    CellExtension.nullTests_of_isFlatMap_of_smooth GT R.2 hflat
      ((mapZeroHomology_iff_homologyZeroMap RingHom.Smooth.respectsIso _).2 hsm) (le_of_lt hj)
  let χ : Ext.total.zeroHomology →+* R'.1.zeroHomology :=
    (zeroClassEquiv R'.1).symm.toRingHom.comp (h.comp (zeroClassEquiv Ext.total).toRingHom)
  have hχ : ∀ s, χ (mapZeroHomology Ext.incl s) = mapZeroHomology ψ s := fun s => by
    rw [mapZeroHomology_eq_zeroHomologyMap, mapZeroHomology_eq_zeroHomologyMap]
    refine (zeroClassEquiv R'.1).symm_apply_eq.2 ?_
    show h (zeroClassEquiv Ext.total _) = _
    rw [CommDGAlgCat.zeroClassEquiv_zeroHomologyMap, CommDGAlgCat.zeroClassEquiv_zeroHomologyMap,
      ← hh]
    rfl
  obtain ⟨F, hF, -⟩ := CellExtension.exists_lift_zeroHomology (E := Ext) GT GA
    (fun m hm b hb => (Submodule.eq_bot_iff _).1 (R.2.deg_eq_bot m hm) b hb) ψ
    (AlgHom.mk χ fun c => ((congrArg χ ((mapZeroHomology Ext.incl).commutes c).symm).trans
      (hχ _)).trans ((mapZeroHomology ψ).commutes c))
    (AlgHom.ext hχ) hnull
  exact ⟨F, hF⟩

/-- **Modules descend to the dg points of the gerbe with a root of the trivialisation.** -/
theorem descends_rootedPoints :
    Descends (moduleFamilyProj k)
      (baseAt (Prestack.dgPoints.algebra (squareRootGerbe L).deRham ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1})
        {y | hasTrivialisingRoot e (classicalPointAt y)}).ι := by
  have := quasicategory_dgAlgebra k
  let G := squareRootGerbe L
  let al := Prestack.dgPoints.algebra G.deRham
  have hleft : SSet.leftFibrations al :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints G.deRham) G.deRham.2
  refine Prestack.descends_coveredPoints
    (fun _ _ _ hφ _ hY hR => (sections_clauses_of_conerve hY hφ hR).2.2.2.1) G.deRham _
    fun x R hR => ?_
  have hx : al.app _ x = algebraVertex R :=
    (congrArg (al.app _) (SSet.yonedaEquiv_const x).symm).trans
      (((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hR)).trans
        (SSet.yonedaEquiv_const _))
  let P : SquareRootPoint L := classicalPointAt x
  obtain ⟨hρ, hρker, hred⟩ := toPointAlgebra_spec hx
  let C := X.p.obj P.point
  obtain ⟨E, _, _, w₀, hEt, hsurj, hw₀, huniv⟩ :=
    RootAlgebra.exists_rootAlgebra (surjective_lift_pairing e P)
      (map_ofNat (algebraMap k C) 2 ▸ (isUnit_iff_ne_zero.2 two_ne_zero).map (algebraMap k C))
  obtain ⟨B, _, α, g, hα, hg, hgker, hgc⟩ := (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1
    (RingHom.etale_algebraMap.2 hEt)).isStandardSmooth.exists_lift_of_le_nilradical
      (toPointAlgebra hx) hρ hρker
  obtain ⟨Ext, eB, hExt, hflat, hsm, heB⟩ := CommDGAlgCat.exists_smooth_extension R.2 α hα.smooth
  let T : (semifreeAlgebras k).Obj := ⟨Ext.total, hExt⟩
  let φ : R.1 ⟶ T.1 := Ext.incl
  -- points with a root are those that receive maps from `B`
  have key : ∀ {y : (Prestack.dgPoints G.deRham : SSet.{u + 1}) _⦋0⦌} (ε : Edge x y)
      {R' : (semifreeAlgebras k).Obj} (ψ : R.1 ⟶ R'.1) (_ : al.app _ y = algebraVertex R'),
      al.app _ ε.edge = (algebraEdge ψ).edge →
      (hasTrivialisingRoot e (classicalPointAt y) ↔
        ∃ h : B →+* R'.1.homologyZero, h.comp α = homologyZeroMap ψ) := fun ε _ ψ hy hε =>
    hasTrivialisingRoot_iff_exists_hom e ε ψ hx hy hε α hα.smooth g hg hgker
      (fun c => RingHom.congr_fun hgc c) hw₀ huniv
  refine ⟨PUnit.{u + 2}, fun _ => T, fun _ => φ, fun _ => ⟨hflat, hsm.finitePresentation⟩,
    fun p => ⟨⟨⟩, ?_⟩, fun a => ?_⟩
  · obtain ⟨p₀, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (toPointAlgebra hx)) := by
      rw [range_comap_of_surjective _ _ hρ]
      exact hρker.trans (nilradical_le_prime p.asIdeal)
    obtain ⟨q₀, rfl⟩ := hsurj p₀
    refine ⟨PrimeSpectrum.comap (g.comp eB.symm.toRingHom) q₀, ?_⟩
    refine (PrimeSpectrum.comap_comp_apply _ _ _).symm.trans
      (Eq.trans ?_ (PrimeSpectrum.comap_comp_apply _ _ _))
    refine congrFun (congrArg PrimeSpectrum.comap (RingHom.ext fun c => ?_)) q₀
    show g (eB.symm (homologyZeroMap Ext.incl c)) = algebraMap C E (toPointAlgebra hx c)
    rw [← heB, RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun hgc c
  have hflatW : ∀ {y z : (Prestack.dgPoints G.deRham : SSet.{u + 1}) _⦋0⦌}, Edge y z →
      hasTrivialisingRoot e (classicalPointAt y) → hasTrivialisingRoot e (classicalPointAt z) :=
    fun ε => LanglandsSpectral.hasTrivialisingRoot_of_hom e (classicalHom ε)
  let y := (altSlice.forget (SSet.const x : Δ[0] ⟶ _)).app _ a
  obtain ⟨R', hy⟩ : ∃ R', algebraVertex R' = al.app _ y := ⟨algebraOf _, algebraVertex_algebraOf _⟩
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq (((slicePointEdge a).map al).ofEq hx hy.symm)
  constructor
  · intro ha
    obtain ⟨h, hh⟩ := (key (slicePointEdge a) ψ hy.symm hψ.symm).1 ha
    obtain ⟨F, hF⟩ := exists_incl_comp_eq_of_homologyZero (R' := R') Ext hExt hflat hsm ψ
      (h.comp eB.symm.toRingHom) (RingHom.ext fun c => by
        show h (eB.symm (homologyZeroMap Ext.incl c)) = _
        rw [← heB, RingEquiv.symm_apply_apply, ← hh]
        rfl)
    obtain ⟨ω, -⟩ := exists_edge_edgeVertex_comp (R := R) (S := T) (T := R') φ F
    refine ⟨⟨⟩, ⟨ω.ofEq rfl (eq_of_slicePointEdge_eq ?_)⟩⟩
    rw [slicePointEdge_edgeVertex, slicePointEdge_postcomp]
    exact (congrArg (fun f => (algebraEdge (R := R) (S := R') f).edge) hF).trans hψ
  · rintro ⟨_, hω⟩
    obtain ⟨ε, hε₁, hε⟩ := hleft.exists_lift_edge x (algebraEdge φ).edge
      ((algebraEdge φ).src_eq.trans hx.symm)
    let ε' : Edge x ((Prestack.dgPoints G.deRham : SSet.{u + 1}).δ 0 ε) := Edge.mk ε hε₁ rfl
    have hb : (altSlice.postcomp al hR).app _ (altSlice.edgeVertex x ε') =
        altSlice.edgeVertex (algebraVertex R) (algebraEdge φ) := eq_of_slicePointEdge_eq (by
      rw [slicePointEdge_postcomp, slicePointEdge_edgeVertex, slicePointEdge_edgeVertex]
      exact hε)
    obtain ⟨ν⟩ := nonempty_edge_of_trivialFibration
      (altSlice.trivialFibrations_postcomp_vertex hleft x hR) (Edge.ofEq hω.some hb.symm rfl)
    refine hflatW (ν.map (altSlice.forget _)) ?_
    rw [forget_app_edgeVertex]
    refine (key ε' φ ?_ hε).2 ⟨eB.toRingHom, RingHom.ext heB⟩
    rw [SSet.δ_naturality_apply, hε]
    exact (algebraEdge φ).tgt_eq

end LanglandsTheory.RootedPoints
