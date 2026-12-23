import Canon.LanglandsStatement.Hecke.Local
import Canon.Lemmas.LanglandsTheory.CartanPosition.Functions
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc

/-!
# The functions on the discs of one point with values in a field

Around one point of a curve with values in a field `K` over `k` the functions on the disc are
`K⟦X⟧` and those on the punctured disc `K⸨X⸩`, as `k`-algebras and compatibly with restriction.  A
function that generates the maximal ideal does so after an extension of the field.

## Main results

* `LanglandsStatement.exists_algEquiv_functions_field`: the two identifications.
* `LanglandsStatement.GrassmannianPoint.exists_series`: the same for tuples of one point.
* `LanglandsStatement.GrassmannianPoint.isMaximal_span_map`: extension of the field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory (algebraMap_functions functionsMap_toPuncturedAt_apply
  exists_algEquiv_powerSeries_discRing exists_ringEquiv_laurentSeries)
open LanglandsSpectral (graphsFunctionsIdeal)
open scoped PowerSeries LaurentSeries

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {K : Type u} [Field K] [Algebra k K]

/-- **The discs of one point over a field**: the functions are the power series and the Laurent
series, and restriction is the inclusion. -/
theorem exists_algEquiv_functions_field {pts s s' : Finset (testScheme (CommAlgCat.of k K) ⟶ X)}
    (hs : s ⊆ pts) (hs' : s' ⊆ pts) (h : s = ∅) (h' : s' = pts)
    {p : testScheme (CommAlgCat.of k K) ⟶ X} (hp : pts = {p}) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj ⟨CommAlgCat.of k K, pts, s, hs⟩ : Type u)
        ≃ₐ[k] K⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj ⟨CommAlgCat.of k K, pts, s', hs'⟩ : Type u)
        ≃ₐ[k] K⸨X⸩),
      ∀ f : (⟨CommAlgCat.of k K, pts, s, hs⟩ : PuncturedDiscData X) ⟶
          ⟨CommAlgCat.of k K, pts, s', hs'⟩, f.map = 𝟙 _ →
        ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map f).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k K (φ r) := by
  classical
  subst h h' hp
  let D : PuncturedDiscData X := ⟨CommAlgCat.of k K, {p}, ∅, Finset.empty_subset _⟩
  let D' : PuncturedDiscData X := ⟨CommAlgCat.of k K, {p}, {p}, Finset.Subset.refl _⟩
  let x : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k K) ⟶ X))} →
      ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X) := fun q => q.1
  let i : {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k K) ⟶ X))} :=
    ⟨p, Finset.mem_singleton_self p⟩
  have : Subsingleton {q // q ∈ ({p} : Finset (testScheme (CommAlgCat.of k K) ⟶ X))} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  obtain ⟨ϖ₀, e, hϖ₀, he⟩ := exists_algEquiv_powerSeries_discRing x i
  obtain ⟨ψ₀, hψ₀⟩ := exists_ringEquiv_laurentSeries x i
    (P := D'.puncturedLabels) (Finset.mem_singleton_self p) e hϖ₀ he
  have hbij := LanglandsSpectral.bijective_toPuncturedAt (D := D) rfl
  let θ : (discRing x : Type u) ≃+* (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D.tuple D.puncturedLabels).hom hbij
  let ψ₁ : (PuncturedDiscData.functionsFunctor.obj D' : Type u) ≃+* K⸨X⸩ := ψ₀
  have hψ : ∀ r, ψ₁ ((toPuncturedAt D'.tuple D'.puncturedLabels).hom r) =
      algebraMap K⟦X⟧ K⸨X⸩ (e r) := fun r => hψ₀ r
  clear_value ψ₁
  have hC : ∀ a : k, e (discParamMap (discInclusion x) (algebraMap k K a)) =
      algebraMap k K⟦X⟧ a := fun a =>
    (e.commutes (algebraMap k K a)).trans (IsScalarTower.algebraMap_apply k K K⟦X⟧ a).symm
  have hφC : ∀ a : k, e (θ.symm (algebraMap k (PuncturedDiscData.functionsFunctor.obj D) a)) =
      algebraMap k K⟦X⟧ a := fun a => by
    rw [algebraMap_functions, LanglandsSpectral.baseHom_eq (D := D) (i := discInclusion x)
      (isDiscInclusion_discInclusion x)]
    exact (congrArg e (θ.symm_apply_apply _)).trans (hC a)
  have hψC : ∀ a : k, ψ₁ (algebraMap k (PuncturedDiscData.functionsFunctor.obj D') a) =
      algebraMap k K⸨X⸩ a := fun a => by
    rw [algebraMap_functions, LanglandsSpectral.baseHom_eq (D := D') (i := discInclusion x)
      (isDiscInclusion_discInclusion x)]
    exact (hψ _).trans (congrArg (algebraMap K⟦X⟧ K⸨X⸩) (hC a))
  refine ⟨AlgEquiv.ofRingEquiv (f := θ.symm.trans e.toRingEquiv) hφC,
    AlgEquiv.ofRingEquiv (f := ψ₁) hψC, fun f hf r => ?_⟩
  obtain ⟨r, rfl⟩ := θ.surjective r
  refine Eq.trans (congrArg ψ₁ (functionsMap_toPuncturedAt_apply f hf r)) ((hψ r).trans ?_)
  exact congrArg (algebraMap K⟦X⟧ K⸨X⸩) (congrArg e (θ.symm_apply_apply r).symm)

namespace GrassmannianPoint

variable {I : Type} [Unique I]

/-- A power series generates a maximal ideal exactly if it is the variable times a unit. -/
theorem isMaximal_span_iff {f : K⟦X⟧} :
    (Ideal.span {f}).IsMaximal ↔ ∃ w : K⟦X⟧ˣ, f = PowerSeries.X * (w : K⟦X⟧) := by
  rw [show (Ideal.span {f}).IsMaximal ↔ Ideal.span {PowerSeries.X} = Ideal.span {f} from
    ⟨fun h => PowerSeries.maximalIdeal_eq_span_X.symm.trans (IsLocalRing.eq_maximalIdeal h).symm,
      fun h => h ▸ PowerSeries.maximalIdeal_eq_span_X (k := K) ▸
        IsLocalRing.maximalIdeal.isMaximal _⟩, Ideal.span_singleton_eq_span_singleton]
  exact exists_congr fun w => eq_comm

omit [IsAlgClosed k] in
/-- The variable generates a maximal ideal. -/
theorem isMaximal_span_symm_X {S : Type u} [CommRing S] [Algebra k S] (φ : S ≃ₐ[k] K⟦X⟧) :
    (Ideal.span {φ.symm PowerSeries.X}).IsMaximal := by
  have := (isMaximal_span_iff (f := (PowerSeries.X : K⟦X⟧))).2 ⟨1, (mul_one _).symm⟩
  have := Ideal.map_isMaximal_of_equiv φ.symm (p := Ideal.span {(PowerSeries.X : K⟦X⟧)})
  rwa [Ideal.map_span, Set.image_singleton] at this

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Around a tuple of one point there is one point. -/
theorem card_points_tupleDisc {R : CommAlgCat.{u} k} (x : I → (testScheme R ⟶ X)) (s : Set I) :
    (tupleDisc x s).points.card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨x default, by ext q; simp [Unique.exists_iff, eq_comm]⟩

/-- The functions on the discs around one point over a field are the power series and the Laurent
series. -/
theorem exists_series (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅) : Type u) ≃ₐ[k] K⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) : Type u) ≃ₐ[k] K⸨X⸩),
      ∀ f : tupleDisc x ∅ ⟶ tupleDisc x Set.univ, f.map = 𝟙 _ → ∀ r,
        ψ ((PuncturedDiscData.functionsFunctor.map f).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k K (φ r) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (card_points_tupleDisc x ∅)
  obtain ⟨φ, ψ, h⟩ := exists_algEquiv_functions_field (tupleDisc x ∅).punctured_subset
    (tupleDisc x Set.univ).punctured_subset (by simp) rfl hp
  exact ⟨φ, ψ, h⟩

/-- At a point over a field there is a uniformiser that is invertible on the punctured disc. -/
theorem exists_uniformiser (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    ∃ (ϖ : PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅))
      (v : (PuncturedDiscData.functionsFunctor.obj (tupleDisc x Set.univ) : Type u)ˣ),
      (Ideal.span {ϖ}).IsMaximal ∧ ∀ f : tupleDisc x ∅ ⟶ tupleDisc x Set.univ, f.map = 𝟙 _ →
        v.val = (PuncturedDiscData.functionsFunctor.map f).hom ϖ := by
  obtain ⟨φ, ψ, h⟩ := exists_series x
  refine ⟨φ.symm PowerSeries.X, Units.map (ψ.symm : K⸨X⸩ →* _) (LanglandsTheory.variableUnit K),
    isMaximal_span_symm_X φ, fun f hf => ψ.injective ((ψ.apply_symm_apply _).trans ?_)⟩
  rw [h f hf, φ.apply_symm_apply]
  exact HahnSeries.ofPowerSeries_X.symm

/-- The functions that vanish at the point are a maximal ideal. -/
theorem isMaximal_graphsFunctionsIdeal (x : I → (testScheme (CommAlgCat.of k K) ⟶ X)) :
    (graphsFunctionsIdeal (tupleDisc x ∅)).IsMaximal := by
  obtain ⟨π, hπ, hu⟩ := LanglandsTheory.exists_retraction_disc (D := tupleDisc x ∅) (by simp)
    (card_points_tupleDisc x ∅)
  refine Ideal.isMaximal_iff.2 ⟨fun h => one_ne_zero (α := K) ?_, fun J s _ hs hJ => ?_⟩
  · exact (map_one π).symm.trans ((hπ 1).2 h)
  · rw [← Ideal.eq_top_iff_one]
    exact Ideal.eq_top_of_isUnit_mem J hJ (hu s (IsUnit.mk0 (G₀ := K) _ fun h => hs ((hπ s).1 h)))

/-- Functions on the disc are determined on the punctured disc. -/
theorem restriction_injective (x : I → (testScheme (CommAlgCat.of k K) ⟶ X))
    {f : tupleDisc x ∅ ⟶ tupleDisc x Set.univ} (hf : f.map = 𝟙 _) :
    Function.Injective (PuncturedDiscData.functionsFunctor.map f).hom := by
  obtain ⟨φ, ψ, h⟩ := exists_series x
  intro a b hab
  refine φ.injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_)
  exact (h f hf a).symm.trans ((congrArg ψ hab).trans (h f hf b))

/-- Two uniformisers differ by a factor. -/
theorem exists_eq_mul_of_isMaximal {x : I → (testScheme (CommAlgCat.of k K) ⟶ X)}
    {ϖ ϖ' : PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅)}
    (h : (Ideal.span {ϖ}).IsMaximal) (h' : (Ideal.span {ϖ'}).IsMaximal) : ∃ y, ϖ' = ϖ * y := by
  obtain ⟨φ, -, -⟩ := exists_series x
  have : IsLocalRing (PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅)) :=
    φ.symm.toRingEquiv.isLocalRing
  exact Ideal.mem_span_singleton.1 ((IsLocalRing.eq_maximalIdeal h).trans
    (IsLocalRing.eq_maximalIdeal h').symm ▸ Ideal.mem_span_singleton_self ϖ')

/-- A uniformiser at a point over a field is one over an extension. -/
theorem isMaximal_span_map {K' : Type u} [Field K'] [Algebra k K']
    {x : I → (testScheme (CommAlgCat.of k K) ⟶ X)} {x' : I → (testScheme (CommAlgCat.of k K') ⟶ X)}
    (f : tupleDisc x ∅ ⟶ tupleDisc x' ∅)
    {ϖ : PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅)} (h : (Ideal.span {ϖ}).IsMaximal) :
    (Ideal.span {(PuncturedDiscData.functionsFunctor.map f).hom ϖ}).IsMaximal := by
  obtain ⟨φ, -, -⟩ := exists_series x
  have : IsLocalRing (PuncturedDiscData.functionsFunctor.obj (tupleDisc x ∅)) :=
    φ.symm.toRingEquiv.isLocalRing
  have h' : Ideal.span {ϖ} = graphsFunctionsIdeal (tupleDisc x ∅) :=
    (IsLocalRing.eq_maximalIdeal h).trans
      (IsLocalRing.eq_maximalIdeal (isMaximal_graphsFunctionsIdeal x)).symm
  have := isMaximal_graphsFunctionsIdeal x'
  rwa [← LanglandsTheory.map_graphsFunctionsIdeal f (card_points_tupleDisc x ∅)
    (card_points_tupleDisc x' ∅), ← h', Ideal.map_span, Set.image_singleton] at this

end GrassmannianPoint

end LanglandsStatement
