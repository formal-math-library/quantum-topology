import Canon.Lemmas.LanglandsTheory.CartanPosition.Disc
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions

/-!
# The functions on the discs of one point over a ground field

Around one point of a curve over an algebra that is the algebraically closed field `k` the
functions on the disc are `k⟦X⟧` and those on the punctured disc `k⸨X⸩`, as `k`-algebras and
compatibly with restriction; the variable is a generator of the ideal of the point, and every
other generator differs from it by a unit.

## Main results

* `LanglandsTheory.algebraMap_functions`: constants act through the algebra of the test scheme.
* `LanglandsTheory.exists_algEquiv_functions`: the two identifications.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped PowerSeries LaurentSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Constants

variable [IsProper X.hom]

/-- The constants act on the functions on a punctured disc through the algebra of the test
scheme. -/
theorem algebraMap_functions (D : PuncturedDiscData X) (c : k) :
    algebraMap k (PuncturedDiscData.functionsFunctor.obj D) c =
      D.baseHom (algebraMap k D.algebra c) := by
  have h₁ : ClassicalLanglands.discBaseMap D.tuple =
      (testScheme D.algebra).hom.appTop ≫ PuncturedDiscData.discTestMap D.tuple := by
    refine Limits.limit.hom_ext fun n => ?_
    refine (ClassicalLanglands.discBaseMap_π D.tuple n).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (PuncturedDiscData.discTestMap_π D.tuple n)).trans ?_)
    exact ((congrArg Scheme.Hom.appTop (Category.assoc _ _ _).symm).trans
      (Scheme.Hom.comp_appTop _ _)).symm
  have h₂ : CommRingCat.ofHom (algebraMap k D.algebra) ≫ (Scheme.ΓSpecIso _).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (testScheme D.algebra).hom.appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have h : D.functionsStructureMap = CommRingCat.ofHom (algebraMap k D.algebra) ≫ D.baseMap := by
    rw [PuncturedDiscData.functionsStructureMap, PuncturedDiscData.baseMap, h₁, reassoc_of% h₂]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c

/-- Restriction to more punctures extends the identity of the functions on the disc. -/
theorem functionsMap_toPuncturedAt_apply {R : CommAlgCat.{u} k}
    {pts s s' : Finset (testScheme R ⟶ X)} {hs : s ⊆ pts} {hs' : s' ⊆ pts}
    (f : (⟨R, pts, s, hs⟩ : PuncturedDiscData X) ⟶ ⟨R, pts, s', hs'⟩) (hf : f.map = 𝟙 _)
    (r : discRing (⟨R, pts, s, hs⟩ : PuncturedDiscData X).tuple) :
    (PuncturedDiscData.functionsFunctor.map f).hom
      ((toPuncturedAt (⟨R, pts, s, hs⟩ : PuncturedDiscData X).tuple
        (⟨R, pts, s, hs⟩ : PuncturedDiscData X).puncturedLabels).hom r) =
      (toPuncturedAt (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).tuple
        (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).puncturedLabels).hom r :=
  (congrArg (fun φ => φ.hom r) (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
    (PuncturedDiscData.puncturedAt_le f))).trans (congrArg (toPuncturedAt _ _).hom
      (congrArg (fun φ => φ.hom r) ((PuncturedDiscData.isSubtuple f).discMap_id
        (by rw [hf]; exact PuncturedDiscData.testHom_id _))))

end Constants

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}

set_option maxHeartbeats 400000 in
/-- **The discs of one point over an algebra that is the ground field**: the functions are the
power series and the Laurent series, restriction is the inclusion, and the generators of the ideal
of the point are the variable times a unit. -/
theorem exists_algEquiv_functions (hR : Function.Bijective (algebraMap k R))
    {pts s s' : Finset (testScheme R ⟶ X)} (hs : s ⊆ pts) (hs' : s' ⊆ pts) (h : s = ∅)
    (h' : s' = pts) {p : testScheme R ⟶ X} (hp : pts = {p}) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj ⟨R, pts, s, hs⟩ : Type u) ≃ₐ[k] k⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj ⟨R, pts, s', hs'⟩ : Type u) ≃ₐ[k] k⸨X⸩),
      (∀ f : (⟨R, pts, s, hs⟩ : PuncturedDiscData X) ⟶ ⟨R, pts, s', hs'⟩, f.map = 𝟙 _ →
        ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map f).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k k (φ r)) ∧
      (∃ ϖ, (∀ i, pointDiscIdeal (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).tuple i =
        Ideal.span {ϖ}) ∧
        ψ ((toPuncturedAt (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).tuple
          (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).puncturedLabels).hom ϖ) =
            HahnSeries.single 1 1) ∧
      ∀ ϖ, (∀ i, pointDiscIdeal (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).tuple i =
        Ideal.span {ϖ}) →
        ∃ u : k⟦X⟧ˣ, ψ ((toPuncturedAt (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).tuple
          (⟨R, pts, s', hs'⟩ : PuncturedDiscData X).puncturedLabels).hom ϖ) =
            LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.X * (u : k⟦X⟧)) := by
  classical
  subst h h' hp
  obtain ⟨R, _, _⟩ := R
  let _ : Field R := ((RingEquiv.ofBijective _ hR).toMulEquiv.symm.isField
    (Field.toIsField k)).toField
  let D : PuncturedDiscData X := ⟨CommAlgCat.of k R, {p}, ∅, Finset.empty_subset _⟩
  let D' : PuncturedDiscData X := ⟨CommAlgCat.of k R, {p}, {p}, Finset.Subset.refl _⟩
  let x : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} →
      ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X) := fun q => q.1
  let i : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} :=
    ⟨p, Finset.mem_singleton_self p⟩
  have : Subsingleton {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k R) ⟶ X))} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  obtain ⟨ϖ₀, e, hϖ₀, he⟩ := exists_algEquiv_powerSeries_discRing x i
  obtain ⟨ψ₀, hψ₀⟩ := exists_ringEquiv_laurentSeries x i
    (P := D'.puncturedLabels) (Finset.mem_singleton_self p) e hϖ₀ he
  let c : R ≃+* k := (RingEquiv.ofBijective _ hR).symm
  let cP : R⟦X⟧ ≃+* k⟦X⟧ := RingEquiv.ofRingHom (PowerSeries.map (c : R →+* k))
    (PowerSeries.map (c.symm : k →+* R))
    (RingHom.ext fun f => PowerSeries.ext fun n => by simp)
    (RingHom.ext fun f => PowerSeries.ext fun n => by simp)
  have hcX : cP PowerSeries.X = PowerSeries.X := PowerSeries.map_X (c : R →+* k)
  have hsub : (Submonoid.powers (PowerSeries.X : R⟦X⟧)).map cP.toMonoidHom =
      Submonoid.powers (PowerSeries.X : k⟦X⟧) := by
    rw [Submonoid.map_powers]
    exact congrArg _ hcX
  let cL : R⸨X⸩ ≃+* k⸨X⸩ := IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (PowerSeries.X : R⟦X⟧)) R⸨X⸩ k⸨X⸩ cP hsub
  have hcL : ∀ f, cL (algebraMap R⟦X⟧ R⸨X⸩ f) = algebraMap k⟦X⟧ k⸨X⸩ (cP f) := fun f =>
    IsLocalization.ringEquivOfRingEquiv_eq hsub f
  have hbij := LanglandsSpectral.bijective_toPuncturedAt (D := D) rfl
  let θ : (discRing x : Type u) ≃+* (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D.tuple D.puncturedLabels).hom hbij
  let ψ₁ : (PuncturedDiscData.functionsFunctor.obj D' : Type u) ≃+* R⸨X⸩ := ψ₀
  have hψ : ∀ r, cL (ψ₁ ((toPuncturedAt D'.tuple D'.puncturedLabels).hom r)) =
      algebraMap k⟦X⟧ k⸨X⸩ (cP (e r)) := fun r => (congrArg cL (hψ₀ r)).trans (hcL _)
  clear_value ψ₁ cL
  have hC : ∀ a : k, cP (e (discParamMap (discInclusion x) (algebraMap k R a))) =
      PowerSeries.C a := fun a => by
    refine (congrArg cP (e.commutes (algebraMap k R a))).trans ?_
    change PowerSeries.map (c : R →+* k) (algebraMap R R⟦X⟧ _) = _
    rw [PowerSeries.algebraMap_apply, PowerSeries.map_C]
    exact congrArg PowerSeries.C ((RingEquiv.ofBijective _ hR).symm_apply_apply a)
  have hφC : ∀ a : k, cP (e (θ.symm (algebraMap k (PuncturedDiscData.functionsFunctor.obj D) a))) =
      algebraMap k k⟦X⟧ a := fun a => by
    rw [algebraMap_functions, LanglandsSpectral.baseHom_eq (D := D) (i := discInclusion x)
      (isDiscInclusion_discInclusion x)]
    exact (congrArg (fun z => cP (e z)) (θ.symm_apply_apply _)).trans (hC a)
  have hψC : ∀ a : k, cL (ψ₁ (algebraMap k (PuncturedDiscData.functionsFunctor.obj D') a)) =
      algebraMap k k⸨X⸩ a := fun a => by
    rw [algebraMap_functions, LanglandsSpectral.baseHom_eq (D := D') (i := discInclusion x)
      (isDiscInclusion_discInclusion x)]
    exact (hψ _).trans (congrArg (algebraMap k⟦X⟧ k⸨X⸩) (hC a))
  refine ⟨AlgEquiv.ofRingEquiv (f := θ.symm.trans (e.toRingEquiv.trans cP)) hφC,
    AlgEquiv.ofRingEquiv (f := ψ₁.trans cL) hψC, fun f hf r => ?_, ⟨ϖ₀, fun j => ?_, ?_⟩,
    fun ϖ hϖ => ?_⟩
  · obtain ⟨r, rfl⟩ := θ.surjective r
    refine Eq.trans (congrArg (fun z => cL (ψ₁ z))
      (functionsMap_toPuncturedAt_apply f hf r)) ((hψ r).trans ?_)
    exact congrArg (algebraMap k⟦X⟧ k⸨X⸩) (congrArg (fun z => cP (e z)) (θ.symm_apply_apply r).symm)
  · exact Subsingleton.elim i j ▸ hϖ₀
  · refine (hψ ϖ₀).trans ((congrArg (fun z => algebraMap k⟦X⟧ k⸨X⸩ (cP z)) he).trans ?_)
    rw [hcX]
    exact HahnSeries.ofPowerSeries_X
  · have : IsDomain (discRing x) := e.toRingEquiv.toMulEquiv.isDomain R⟦X⟧
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.1 (hϖ₀.symm.trans (hϖ i))
    have hv' : e ϖ = PowerSeries.X * e v := by rw [← hv, map_mul, he]
    refine ⟨(v.map (e.toRingEquiv.trans cP).toMonoidHom), (hψ ϖ).trans ?_⟩
    rw [hv', map_mul, hcX]
    rfl

end LanglandsTheory
