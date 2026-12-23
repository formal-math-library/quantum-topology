import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.IndProper.PointsDetect
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent

/-!
# Vanishing of sheaves is smooth local in the point on ordinary algebras

Let a prestack `U` map to the de Rham prestack of a prestack in groupoids `X`.  A dg point of `U`
has an ordinary point of `X` under it.  A sheaf on `U` has no homology at a dg point when, smooth
locally on the algebra of that ordinary point, it has none at the dg points over it.

## Main results

* `LanglandsSpectral.forall_homologyVanishes_of_smooth_locally`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {U : Prestack k}

/-- A morphism out of the point under a dg point through which an edge of algebras factors gives a
morphism to the point under the end of an edge of dg points over it. -/
theorem nonempty_hom_classicalPointAt_of_factor
    {x y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} {v v' : (DGAlgebra k) _⦋0⦌}
    (α : Edge v v') (e : Edge x y)
    (he : (Prestack.dgPoints.algebra X.deRham).app _ e.edge = α.edge) {b : X.obj}
    (m : ClassicalPrestack.classicalPointAt x ⟶ b)
    (w : X.p.obj b ⟶ nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v'))
    (hz : X.p.obj (ClassicalPrestack.classicalPointAt x) =
      nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ v))
    (hw : X.p.map m ≫ w =
      eqToHom hz ≫ nerve.homEquiv (α.map (ClosedSupport.dgReducedPiZero k))) :
    Nonempty (b ⟶ ClassicalPrestack.classicalPointAt y) := by
  obtain ⟨h₁, h₂, h⟩ := ClassicalPrestack.exists_homEquiv_map_eq_of_app_edge
    (ClassicalPrestack.isPullback_classicalPoints X).w e α he
  have hp : X.p.map (ClassicalPrestack.classicalHom e) =
      eqToHom h₁ ≫ nerve.homEquiv (α.map (ClosedSupport.dgReducedPiZero k)) ≫ eqToHom h₂.symm :=
    (InfinityCat.homEquiv_map_nerveMap X.p (e.map (ClassicalPrestack.classicalPoints X))).symm.trans
      h
  obtain ⟨χ, -, -⟩ := X.existsUnique_factor m (c := ClassicalPrestack.classicalPointAt _)
    (ClassicalPrestack.classicalHom e) (w ≫ eqToHom h₂.symm)
    (by rw [hp, ← Category.assoc, hw, Category.assoc]; rfl)
  exact ⟨χ⟩

/-- Over each prime of the components a flat map to an algebra at which the sheaf vanishes. -/
theorem exists_flat_homologyVanishes (π : U ⟶ X.deRham)
    (F : (Prestack.QCoh U : SSet.{u + 1}) _⦋0⦌) {y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ x : X.obj, (x = ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap π).app _ y)) →
      IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x), ∃ (b : X.obj) (m : x ⟶ b),
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        ∀ y' : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌,
          Nonempty (b ⟶ ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap π).app _ y')) →
            ∀ n a, ((Prestack.valueTuple U F y').obj a).toDGModule.HomologyVanishes n)
    {R : (semifreeAlgebras k).Obj} (hy : (Prestack.dgPoints.algebra U).app _ y = algebraVertex R)
    (n : ℤ) (P : PrimeSpectrum R.1.homologyZero) :
    ∃ (T : (semifreeAlgebras k).Obj)
      (φ : R.1 ⟶ T.1), CommDGAlgCat.IsFlatMap φ ∧
        P ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap φ)) ∧
        ∀ (M : SemifreeModule R.1.obj), Prestack.valueTuple U F y = oneTuple R M →
          (M.baseChange φ.hom).toDGModule.HomologyVanishes n := by
  obtain ⟨x, hx⟩ : ∃ x, ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap π).app _ y) = x :=
    ⟨_, rfl⟩
  have hxR : (Prestack.dgPoints.algebra X.deRham).app _ ((Prestack.dgPointsMap π).app _ y) =
      algebraVertex R := by
    rw [← NatTrans.comp_app_apply, Prestack.dgPointsMap_algebra]
    exact hy
  let C := (CommAlgCat.nilradicalReduction k).obj (componentsAlgebra R)
  have hz : X.p.obj x = C := hx ▸ (ClassicalPrestack.obj_classicalPointAt hxR).trans
    (nilradicalReduction_obj_componentsAlgebra R).symm
  have hC : IsReduced C :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical (componentsAlgebra R))).1
      (Ideal.radical_isRadical _)
  let θ : C ≅ X.p.obj x := eqToIso hz.symm
  let θr := (CommAlgCat.algEquivOfIso θ).toRingEquiv
  obtain ⟨p₁, rfl⟩ := surjective_comap_reductionHom R P
  obtain ⟨b, m, hm, ⟨q₀, hq₀⟩, hv⟩ :=
    h x hx.symm (hz.symm ▸ hC) (PrimeSpectrum.comap θr.symm.toRingHom p₁)
  obtain ⟨b', l, hstd, q₁, hq₁⟩ := X.exists_standard_smooth_refinement m hm q₀
  obtain ⟨T, φ, w, hflat, -, hw, hprime⟩ := exists_smooth_reduced_lift R
    (θ.hom ≫ X.p.map (m ≫ l)) (RingHom.isStandardSmooth_respectsIso.2 _ θr hstd)
  obtain ⟨q, hq⟩ := hprime q₁
  obtain ⟨ε, hε₁, hε⟩ := Prestack.exists_edge_of_algebraEdge φ hy
  refine ⟨T, φ, hflat, ⟨q, ?_⟩, fun M hM => ?_⟩
  · rw [hq]
    refine congrArg (PrimeSpectrum.comap (reductionHom R)) ?_
    refine Eq.trans ?_ ((congrArg (PrimeSpectrum.comap θr.toRingHom) (hq₁.trans hq₀)).trans ?_)
    · exact PrimeSpectrum.comap_comp_apply θr.toRingHom (X.p.map (m ≫ l)).hom.toRingHom q₁
    · rw [← PrimeSpectrum.comap_comp_apply,
        show θr.symm.toRingHom.comp θr.toRingHom = RingHom.id _ from
          RingHom.ext θr.symm_apply_apply]
      rfl
  · refine (Prestack.forall_homologyVanishes_valueTuple_iff F φ hε (hε₁.symm ▸ hM) n).1
      (hv _ ?_ n)
    let e : Edge y ((Prestack.dgPoints U : SSet.{u + 1}).δ 0 ε) := Edge.mk ε hε₁ rfl
    have he : (Prestack.dgPoints.algebra X.deRham).app _ (e.map (Prestack.dgPointsMap π)).edge =
        (algebraEdge φ).edge := by
      rw [Edge.map_edge, ← NatTrans.comp_app_apply, Prestack.dgPointsMap_algebra]
      exact hε
    subst hx
    obtain ⟨χ⟩ := nonempty_hom_classicalPointAt_of_factor (algebraEdge φ)
      (e.map (Prestack.dgPointsMap π)) he (m ≫ l) w hz (by
        rw [← cancel_epi θ.hom]
        refine ((Category.assoc _ _ _).symm.trans hw).trans ?_
        exact ((eqToHom_trans_assoc hz.symm hz _).trans (Category.id_comp _)).symm)
    exact ⟨l ≫ χ⟩

/-- **Vanishing is smooth local in the point on ordinary algebras.** -/
theorem forall_homologyVanishes_of_smooth_locally (π : U ⟶ X.deRham)
    (F : (Prestack.QCoh U : SSet.{u + 1}) _⦋0⦌) (y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ x : X.obj, (x = ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap π).app _ y)) →
      IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x), ∃ (b : X.obj) (m : x ⟶ b),
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        ∀ y' : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌,
          Nonempty (b ⟶ ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap π).app _ y')) →
            ∀ n a, ((Prestack.valueTuple U F y').obj a).toDGModule.HomologyVanishes n)
    (n : ℤ) (a) : ((Prestack.valueTuple U F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hy⟩ : ∃ R, (Prestack.dgPoints.algebra U).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hy
  obtain ⟨e₀, he₀⟩ := CommDGAlgCat.exists_zeroHomologyEquiv R.1
  choose T φ hflat hP hv using exists_flat_homologyVanishes π F h hy n
  revert a
  rw [hM]
  refine fun _ => DerivedGeometry.SemifreeModule.homologyVanishes_of_baseChange φ hflat
    (fun p => ?_) M fun P => hv P M hM
  obtain ⟨P, hPdef⟩ : ∃ P, PrimeSpectrum.comap e₀.symm.toRingHom p = P := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hP P
  obtain ⟨e₁, he₁⟩ := CommDGAlgCat.exists_zeroHomologyEquiv (T P).1
  refine ⟨P, PrimeSpectrum.comap e₁.toRingHom q, PrimeSpectrum.ext (Ideal.ext fun t => ?_)⟩
  have hq' := SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal (hq.trans hPdef.symm)) (e₀ t)
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hq' ⊢
  rw [CommDGAlgCat.homologyZeroMap_zeroHomologyEquiv he₀ he₁] at hq'
  refine Iff.trans ?_ (hq'.trans ?_)
  · exact Iff.rfl
  · exact (congrArg (· ∈ p.asIdeal) (e₀.symm_apply_apply t)).to_iff

end LanglandsSpectral
