/-
The trivial principal bundle on a curve is semistable.
-/
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.AlongSection
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Subsheaves
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# The trivial bundle is semistable

The vector bundles associated with a torsor that has a section have a global frame. On a curve a
subbundle of a bundle with a global frame projects injectively to some of the coordinates, so its
degree is at most zero. So a torsor with a section is semistable.

## Main results

* `ClassicalLanglands.CurveBridge.degree_nonpos_of_isFrame`: subsheaves of free bundles.
* `AlgebraicGeometry.SchemeTorsor.hasSemistableAdjoint_of_section`.
* `ClassicalLanglands.Bun.hasSemistableAdjoint_trivialPoint`: the trivial bundle.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Module AlgebraicSet
open StatementNotions
open ClassicalLanglands hiding associatedBundle
open scoped TensorProduct

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- Subbundles of the bundle of a basis have degree at most zero. -/
theorem chi_restrict_basisLattice_le {ι : Type*} [Fintype ι] (b : Basis ι K V)
    (W : Submodule K V) :
    chi (restrict (fun x : Place k K ↦ basisLattice b x) W) ≤
      finrank K W * (1 - genus k K : ℤ) := by
  have : FiniteDimensional K V := .of_basis b
  obtain ⟨t, ht, hcard, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn K
    (Set.range fun i ↦ (b.coord i).comp W.subtype)
  let φ : W →ₗ[K] t → K := LinearMap.pi fun f ↦ f.1
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine Subtype.ext (b.ext_elem fun i ↦ ?_)
    have h1 : Submodule.span K (t : Set (W →ₗ[K] K)) ≤ LinearMap.ker (Dual.eval K W w) :=
      Submodule.span_le.2 fun f hf ↦ congrFun hw ⟨f, hf⟩
    exact (h1 (hspan.ge (Submodule.subset_span ⟨i, rfl⟩))).trans (map_zero (b.coord i)).symm
  have hW : Fintype.card t = finrank K W := by
    refine le_antisymm ?_ ?_
    · rw [Fintype.card_coe, hcard]
      exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
    · exact (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq (finrank_fintype_fun_eq_card K)
  have hr : φ.range = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [LinearMap.finrank_range_of_inj hφ, finrank_fintype_fun_eq_card, hW]
  have hc := isLatticeFamily_basisLattice (k := k) (Pi.basisFun K t)
  refine (chi_le_chi_restrict_range ((isLatticeFamily_basisLattice b).restrict W) hc hφ
    fun x w hw f ↦ ?_).trans_eq ?_
  · obtain ⟨i, hi⟩ := ht f.2
    rw [Pi.basisFun_repr]
    change f.1 w ∈ _
    rw [← hi]
    exact hw i
  · rw [hr, chi_restrict_top hc, (chi_basisLattice _).2, hW]

end CurveField

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsNoetherian X]
  {M : X.Modules}

/-- **A bundle with a global frame has no subsheaf of positive degree.** -/
theorem degree_nonpos_of_isFrame {n : ℕ} {e : Fin n → Γ(M, ⊤)} (he : IsFrame M e) {F : X.Modules}
    (i : F ⟶ M) [Mono i] {r : ℕ} (hF : Scheme.Modules.IsLocallyFreeOfRank r F) {d : ℤ}
    (hd : (Scheme.Modules.det F r).HasLineDegree f d) : d ≤ 0 := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have := isCurveField f
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  refine (forall_degree_nonpos_iff f fun x ↦ ⟨⊤, trivial, n, e, he⟩).2 (fun W ↦ ?_) F i r
    inferInstance hF d hd
  rw [show lattice f M = fun x ↦ CurveField.basisLattice he.fibreBasis x from funext fun P ↦ by
    obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    exact lattice_eq_basisLattice f he x trivial]
  exact CurveField.chi_restrict_basisLattice_le _ W

end ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {σ : Y ⟶ P.tot}

/-- The bundles associated with a torsor that has a section have a global frame. -/
theorem exists_isFrame_of_section (hσ : σ ≫ P.proj = 𝟙 Y) (V : FDComod.{u, u} k H) :
    ∃ e : Fin (finrank k V) → Γ(P.associatedBundle V, ⊤),
      CurveBridge.IsFrame (P.associatedBundle V) e := by
  let b := finBasis k V
  choose e he using fun i ↦ (bijective_valuesAlong hσ V ⊤).2 (1 ⊗ₜ[k] b i)
  refine ⟨e, fun W hW ↦ (Function.Bijective.of_comp_iff' (bijective_valuesAlong hσ V W) _).1 ?_⟩
  convert! (Algebra.TensorProduct.basis (overSections Y.hom W) b).equivFun.symm.bijective using 1
  funext a
  refine (valuesAlong_sum_smul hσ _ _).trans ?_
  refine Eq.trans ?_ (Basis.equivFun_symm_apply _ _).symm
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((show overSections Y.hom W from a i) • ·) ?_
  refine (valuesAlong_res hσ V hW (e i)).trans ?_
  rw [he, Algebra.TensorProduct.basis_apply]
  simp

/-- **A torsor with a section is semistable** if its group is reductive. -/
theorem hasSemistableAdjoint_of_section [CharZero k] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) (hσ : σ ≫ P.proj = 𝟙 Y) {K : Type u} [Field K]
    [IsAlgClosed K] (f : Y.left ⟶ Spec (CommRingCat.of K)) [IsSmoothProjectiveCurve f] :
    P.HasSemistableAdjoint f := by
  refine ⟨hG, fun F i r hi hF d hd ↦ ?_⟩
  have : AlgebraicGeometry.IsIntegral Y.left := CurveBridge.isIntegral f
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
    {}
  obtain ⟨e, he⟩ := exists_isFrame_of_section hσ (HopfAlgebra.adjointComodule k H)
  exact @CurveBridge.degree_nonpos_of_isFrame _ _ _ _ _ f _ _ _ _ _ he _ i hi _ hF _ hd

end AlgebraicGeometry.SchemeTorsor

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- **The trivial bundle is semistable.** -/
theorem ClassicalLanglands.Bun.hasSemistableAdjoint_trivialPoint {k H : Type u} [Field k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) (X : Over (Spec (CommRingCat.of k))) :
    Bun.HasSemistableAdjoint (Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := by
  intro K _ _ b s _
  let P := SchemeTorsor.trivial ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ 𝟙_ _)
  exact SchemeTorsor.hasSemistableAdjoint_of_section (P := P.pullback (X ◁ s)) hG
    (σ := (P.isPullback_pullbackFst (X ◁ s)).lift (lift (X ◁ s) (toUnit _ ≫ MonObj.one)) (𝟙 _)
      ((lift_fst _ _).trans (Category.id_comp _).symm)) (IsPullback.lift_snd _ _ _ _) _
