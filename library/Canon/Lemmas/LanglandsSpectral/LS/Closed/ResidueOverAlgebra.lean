import Canon.ClassicalLanglands.BundleSectionsPullback
import Canon.Lemmas.LanglandsSpectral.LS.Closed.RingChart
import Canon.Lemmas.LanglandsSpectral.LS.ResiduePairingPullback
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueNatural

/-!
# The residue duality of local systems over any algebra

The residue of a curve extends to every algebra over the ground field, so the horizontal sections
of the coadjoint bundle of a local system over any algebra are the functionals on the forms on
the overlap modulo the relations, and these dualities commute with all morphisms of local systems.

## Main results

* `LanglandsSpectral.exists_chartResidue_algebra`: the residue on the base change of two charts.
* `LanglandsSpectral.exists_residueDuality_algebra`, `LanglandsSpectral.pullback_residueDuality`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard DeRhamPairing DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The scalars are compatible with restriction. -/
theorem map_baseScalars {K : Type u} [CommRing K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))
    {U V : Y.Opens} (h : V ≤ U) (c : K) :
    Y.presheaf.map (homOfLE h).op (baseScalars f U c) = baseScalars f V c := by
  simp only [baseScalars, ← ConcreteCategory.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {K : Type u} [CommRing K] [Algebra k K]

/-- **The base change of two charts to an algebra has a residue** with the values of the residue
of the curve. -/
theorem exists_chartResidue_algebra {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (C : TwoChartCover X.hom)
    (R : ChartDuality (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁))
    (hR : ∀ a w, R.B a w = R.B 1 (a • w))
    (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0) :
    let U₀ := π ⁻¹ᵁ C.U₀
    let U₁ := π ⁻¹ᵁ C.U₁
    letI := (baseScalars Y.hom U₀).toAlgebra
    letI := (baseScalars Y.hom U₁).toAlgebra
    letI := (baseScalars Y.hom (U₀ ⊓ U₁)).toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
    letI := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
    haveI : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (map_baseScalars Y.hom inf_le_left c).symm
    haveI : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
      .of_algebraMap_eq fun c => (map_baseScalars Y.hom inf_le_right c).symm
    Function.Injective (KaehlerDifferential.map K K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)) ∧
    Function.Injective (KaehlerDifferential.map K K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)) ∧
    ∃ (v : Γ(Y.left, U₀ ⊓ U₁)ˣ) (ρ : Ω[Γ(Y.left, U₀ ⊓ U₁)⁄K] →ₗ[K] K),
      (v : Γ(Y.left, U₀ ⊓ U₁)) = Y.left.presheaf.map (homOfLE inf_le_left).op (π.app C.U₀ C.t) ∧
      ((v⁻¹ : Γ(Y.left, U₀ ⊓ U₁)ˣ) : Γ(Y.left, U₀ ⊓ U₁)) =
        Y.left.presheaf.map (homOfLE inf_le_right).op (π.app C.U₁ C.s) ∧
      IsResidue (IsScalarTower.toAlgHom K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)).range
        (IsScalarTower.toAlgHom K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)).range
        (LinearMap.range
          ((KaehlerDifferential.map K K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁)).restrictScalars K))
        (LinearMap.range
          ((KaehlerDifferential.map K K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁)).restrictScalars K))
        v (D K Γ(Y.left, U₀ ⊓ U₁)) ρ ∧
      let φ : C.toTwoChartCurve.A → Γ(Y.left, U₀ ⊓ U₁) := fun a => π.app (C.U₀ ⊓ C.U₁) a
      ∀ a b : C.toTwoChartCurve.A, ρ (φ a • D K Γ(Y.left, U₀ ⊓ U₁) (φ b)) =
          algebraMap k K (R.B a (D k C.toTwoChartCurve.A b)) := by
  intro U₀ U₁
  let _ := (baseScalars Y.hom U₀).toAlgebra
  let _ := (baseScalars Y.hom U₁).toAlgebra
  let _ := (baseScalars Y.hom (U₀ ⊓ U₁)).toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.left.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y.left, U₀) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (map_baseScalars Y.hom inf_le_left c).symm
  have : IsScalarTower K Γ(Y.left, U₁) Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (map_baseScalars Y.hom inf_le_right c).symm
  let gr := groundAlgebra k Y
  let _ := gr U₀
  let _ := gr U₁
  let _ := gr (U₀ ⊓ U₁)
  have : IsScalarTower k K Γ(Y.left, U₀) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₁) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K Γ(Y.left, U₀ ⊓ U₁) := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra C.toTwoChartCurve.A₀ Γ(Y.left, U₀) := (π.app C.U₀).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A₁ Γ(Y.left, U₁) := (π.app C.U₁).hom.toAlgebra
  let _ : Algebra C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) := (π.app (C.U₀ ⊓ C.U₁)).hom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₀ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ C.U₁ c).symm
  have : IsScalarTower k C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (app_algebraMap π hπ (C.U₀ ⊓ C.U₁) c).symm
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₀ Γ(Y.left, U₀) :=
    isPushout_sections π hπ C.isAffineOpen₀
  have : Algebra.IsPushout k K C.toTwoChartCurve.A₁ Γ(Y.left, U₁) :=
    isPushout_sections π hπ C.isAffineOpen₁
  have : Algebra.IsPushout k K C.toTwoChartCurve.A Γ(Y.left, U₀ ⊓ U₁) :=
    isPushout_sections π hπ (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t)
  obtain ⟨ρ, hρ, hone, hi₀, hi₁⟩ := exists_isResidue R hR hexact K
    (B₀ := Γ(Y.left, U₀)) (B₁ := Γ(Y.left, U₁)) (B := Γ(Y.left, U₀ ⊓ U₁))
    (fun a => (app_restrictSections π inf_le_left a).symm)
    (fun a => (app_restrictSections π inf_le_right a).symm)
  refine ⟨hi₀, hi₁, _, ρ, ?_, ?_, hρ, fun a b => ?_⟩
  · exact app_restrictSections π inf_le_left C.t
  · exact app_restrictSections π inf_le_right C.s
  · rw [hR, ← hone, map_smul, map_D, ← algebraMap_smul Γ(Y.left, U₀ ⊓ U₁) a]
    rfl

section Extension

variable {K' : Type u} [CommRing K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
  {Y : Over (Spec (CommRingCat.of K))} {Y' : Over (Spec (CommRingCat.of K'))}
  {π : Y.left ⟶ X.left} {π' : Y'.left ⟶ X.left} (g : Y'.left ⟶ Y.left)
  (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (hπ' : IsPullback π' Y'.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))))
  (hg : g ≫ π = π') (hgY : g ≫ Y.hom = Y'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include hπ hπ' hg hgY in
/-- Functions pull back linearly over the smaller algebra. -/
theorem isScalarTower_appLE {U : Y.left.Opens} {U' : Y'.left.Opens} (h : U' ≤ g ⁻¹ᵁ U) :
    letI := (baseScalars Y.hom U).toAlgebra
    letI : Algebra Γ(Y.left, U) Γ(Y'.left, U') := (g.appLE _ _ h).hom.toAlgebra
    letI : Algebra K Γ(Y'.left, U') :=
      ((baseScalars Y'.hom U').comp (algebraMap K K')).toAlgebra
    IsScalarTower K Γ(Y.left, U) Γ(Y'.left, U') := by
  let _ := (baseScalars Y.hom U).toAlgebra
  let _ : Algebra Γ(Y.left, U) Γ(Y'.left, U') := (g.appLE _ _ h).hom.toAlgebra
  let _ : Algebra K Γ(Y'.left, U') := ((baseScalars Y'.hom U').comp (algebraMap K K')).toAlgebra
  have hbase : IsPullback g Y'.hom Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
    refine IsPullback.of_right ?_ hgY hπ
    rw [hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact hπ'
  refine .of_algebraMap_eq fun r => (map_baseScalars Y'.hom h (algebraMap K K' r)).symm.trans ?_
  exact congrArg (Y'.left.presheaf.map (homOfLE h).op) (app_algebraMap g hbase U r).symm

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include hπ hπ' hg hgY in
/-- **Residues with the same values on the functions of the curve commute with maps of
algebras.** -/
theorem residue_map_eq_algebra {D₀ : X.left.Opens} (hD₀ : IsAffineOpen D₀)
    (F : Γ(X.left, D₀) → Γ(X.left, D₀) → k) (h : π' ⁻¹ᵁ D₀ ≤ g ⁻¹ᵁ π ⁻¹ᵁ D₀) :
    letI := (baseScalars Y.hom (π ⁻¹ᵁ D₀)).toAlgebra
    letI := (baseScalars Y'.hom (π' ⁻¹ᵁ D₀)).toAlgebra
    ∀ (ρ : Ω[Γ(Y.left, π ⁻¹ᵁ D₀)⁄K] →ₗ[K] K) (ρ' : Ω[Γ(Y'.left, π' ⁻¹ᵁ D₀)⁄K'] →ₗ[K'] K'),
      (∀ a b, ρ (π.app D₀ a • D K Γ(Y.left, π ⁻¹ᵁ D₀) (π.app D₀ b)) = algebraMap k K (F a b)) →
      (∀ a b, ρ' (π'.app D₀ a • D K' Γ(Y'.left, π' ⁻¹ᵁ D₀) (π'.app D₀ b)) =
        algebraMap k K' (F a b)) →
      letI : Algebra Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
        (g.appLE _ _ h).hom.toAlgebra
      letI : Algebra K Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
        ((baseScalars Y'.hom (π' ⁻¹ᵁ D₀)).comp (algebraMap K K')).toAlgebra
      haveI : IsScalarTower K K' Γ(Y'.left, π' ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
      haveI := isScalarTower_appLE g hπ hπ' hg hgY h
      ∀ ω, ρ' (KaehlerDifferential.map K K' Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) ω) =
          algebraMap K K' (ρ ω) := by
  let _ := (baseScalars Y.hom (π ⁻¹ᵁ D₀)).toAlgebra
  let _ := (baseScalars Y'.hom (π' ⁻¹ᵁ D₀)).toAlgebra
  intro ρ ρ' hρ hρ'
  let _ : Algebra Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) := (g.appLE _ _ h).hom.toAlgebra
  let _ : Algebra K Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
    ((baseScalars Y'.hom (π' ⁻¹ᵁ D₀)).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' Γ(Y'.left, π' ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
  have := isScalarTower_appLE g hπ hπ' hg hgY h
  let _ := sectionsAlgebra X D₀
  let _ : Algebra Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) := preimageAlgebra π D₀
  let _ : Algebra k Γ(Y.left, π ⁻¹ᵁ D₀) := groundAlgebra k Y (π ⁻¹ᵁ D₀)
  have : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) := isScalarTower_preimage π hπ D₀
  have : Algebra.IsPushout k K Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) :=
    isPushout_sections π hπ hD₀
  let _ : Algebra Γ(X.left, D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) := (π'.app D₀).hom.toAlgebra
  have hA : ∀ a, π'.app D₀ a = g.appLE _ _ h (π.app D₀ a) := fun a => by
    subst hg
    rw [Scheme.Hom.app_eq_appLE π, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.app_eq_appLE]
  have : IsScalarTower Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
    .of_algebraMap_eq hA
  exact DeRhamPairing.residue_map_eq (k := k) (A := Γ(X.left, D₀)) fun a b =>
    (hρ' a b).trans ((IsScalarTower.algebraMap_apply k K K' _).trans
      (congrArg (algebraMap K K') (hρ a b)).symm)

end Extension

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (C : TwoChartCover X.hom)
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- **A torsor with connection over any algebra has a residue duality.** -/
theorem exists_residueDuality_algebra (hperf : Function.Bijective B) {R : ChartDuality
      (mulUnit k (coordUnit C.toTwoChartCurve)) C.toTwoChartCurve.i₀.toLinearMap
      C.toTwoChartCurve.i₁.toLinearMap (kaehlerMap C.toTwoChartCurve.i₀)
      (kaehlerMap C.toTwoChartCurve.i₁)}
    (hR : ∀ a w, R.B a w = R.B 1 (a • w)) (hexact : ∀ a, R.B 1 (D k C.toTwoChartCurve.A a) = 0)
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA) :
    ∃ e, IsResidueDuality C B hB (sA := sA) c f
      (fun a b => R.B a (D k C.toTwoChartCurve.A b)) e := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  rw [Category.comp_id] at hf
  subst hf
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let sK : S.left ⟶ Spec (CommRingCat.of K) := 𝟙 _
  let π := (CartesianMonoidalCategory.fst X S).left
  let Y := (X ⊗ S).left
  let f := (CartesianMonoidalCategory.snd X S).left
  let U₀ := π ⁻¹ᵁ C.U₀
  let U₁ := π ⁻¹ᵁ C.U₁
  let _ := (baseScalars f U₀).toAlgebra
  let _ := (baseScalars f U₁).toAlgebra
  let _ := (baseScalars f (U₀ ⊓ U₁)).toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom.toAlgebra
  let _ := (Y.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.toAlgebra
  have : IsScalarTower K Γ(Y, U₀) Γ(Y, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (map_baseScalars f inf_le_left c).symm
  have : IsScalarTower K Γ(Y, U₁) Γ(Y, U₀ ⊓ U₁) :=
    .of_algebraMap_eq fun c => (map_baseScalars f inf_le_right c).symm
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨hi₀, hi₁, v, ρ, hv₀, hv₁, hρ, hφ⟩ :=
    exists_chartResidue_algebra (Y := Over.mk f) π hπ C R hR hexact
  obtain ⟨θ₀, hθ₀⟩ := exists_isFormsMap_preimage (T := K) C.isAffineOpen₀ (W := U₀) rfl
  obtain ⟨θ₁, hθ₁⟩ := exists_isFormsMap_preimage (T := K) C.isAffineOpen₁ (W := U₁) rfl
  obtain ⟨θ, hθ⟩ := exists_isFormsMap_preimage (T := K)
    (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t : IsAffineOpen (C.U₀ ⊓ C.U₁))
    (W := U₀ ⊓ U₁) rfl
  obtain ⟨e, he⟩ := exists_residueEquiv c B hB sK
    (fun _ => rfl) (fun _ => rfl) hθ₀ hθ₁ hθ hρ hperf (hasFormFrames_family P V)
    (isAffineOpen_preimage (Y := Over.mk f) π hπ C.isAffineOpen₀)
    (isAffineOpen_preimage (Y := Over.mk f) π hπ C.isAffineOpen₁)
    (fun y => show π y ∈ C.U₀ ⊔ C.U₁ by rw [C.sup_eq_top]; trivial) hi₀ hi₁ _ _
    ((congrArg (π ⁻¹ᵁ ·) C.basicOpen_t.symm).trans (Scheme.preimage_basicOpen π C.t))
    ((congrArg (π ⁻¹ᵁ ·) C.basicOpen_s.symm).trans (Scheme.preimage_basicOpen π C.s))
    hv₀ hv₁ fun r => by simp [Scheme.Modules.globalScalars]; rfl
  exact ⟨e, θ, ρ, hθ, hφ, he⟩

-- Unifying the two residue pairings over general rings is slow.
set_option maxHeartbeats 1000000 in
omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Residue dualities over algebras with one residue on the curve agree along maps.** -/
theorem pullback_residueDuality [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {K' : Type u} [CommRing K'] [Algebra k K']
    (φ : K →ₐ[k] K') {S S' : Over (Spec (CommRingCat.of k))}
    {sA : S.left ⟶ Spec (CommRingCat.of K)} {sA' : S'.left ⟶ Spec (CommRingCat.of K')}
    (hS : IsSpecBase K S sA) (hS' : IsSpecBase K' S' sA')
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S')}
    {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
    {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA)
    {f' : (X ⊗ S').left ⟶ Spec (CommRingCat.of K')}
    (hf' : f' = (CartesianMonoidalCategory.snd X S').left ≫ sA')
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (hD : IsAffineOpen (C.U₀ ⊓ C.U₁)) {e e'}
    (he : IsResidueDuality C B hB (sA := sA) c f F e)
    (he' : IsResidueDuality C B hB (sA := sA') c' f' F e') {q : S' ⟶ S}
    (hq : q.left ≫ sA = sA' ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    (m : MapOver (X ◁ q) P' P) (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA' V').hom.app (op ⊤)).hom)
    (hs : sectionsOf (sA := sA') (M := P'.associatedBundle V') s'.1 =
      pullSection m V' (sectionsOf (sA := sA) (M := P.associatedBundle V') s.1))
    (x : Γ(formsModule P V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (μ : Γ(formsModule P' V, (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
      (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁))
    (hμ : formValue V μ = ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le (preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)))).op
        (pullSection (neighbourhoodMap _ m) V (formValue V x))) :
    e' s' (Submodule.Quotient.mk μ) = φ (e s (Submodule.Quotient.mk x)) := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  have hS'₀ : (⟨S', sA'⟩ :
      Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K')) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K'))), 𝟙 _⟩ := hS'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS'₀
  cases h
  rw [Category.comp_id] at hf hf'
  rw [Category.comp_id, Category.id_comp] at hq
  subst hf hf'
  let _ : Algebra K K' := φ.toRingHom.toAlgebra
  have : IsScalarTower k K K' := .of_algebraMap_eq fun r => (φ.commutes r).symm
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let S' := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K')))
  let π := (CartesianMonoidalCategory.fst X S).left
  let π' := (CartesianMonoidalCategory.fst X S').left
  let f := (CartesianMonoidalCategory.snd X S).left
  let f' := (CartesianMonoidalCategory.snd X S').left
  let W := π ⁻¹ᵁ C.U₀ ⊓ π ⁻¹ᵁ C.U₁
  let W' := π' ⁻¹ᵁ C.U₀ ⊓ π' ⁻¹ᵁ C.U₁
  let g := (X ◁ q).left
  have hgW : W' ≤ g ⁻¹ᵁ W := preimage_fst_le_whiskerLeft q (C.U₀ ⊓ C.U₁)
  let _ := (baseScalars f W).toAlgebra
  let _ := (baseScalars f' W').toAlgebra
  obtain ⟨θ, ρ, hθ, hρ, he⟩ := he
  obtain ⟨θ', ρ', hθ', hρ', he'⟩ := he'
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsPullback.of_hasPullback _ _
  have hπ' : IsPullback π' f' X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))) :=
    IsPullback.of_hasPullback _ _
  have hgπ : g ≫ π = π' := by rw [← Over.comp_left, whiskerLeft_fst]
  have hgf : g ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
    rw [← Over.comp_left, whiskerLeft_snd]
    exact congrArg (f' ≫ ·) hq
  let _ : Algebra Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') := (g.appLE _ _ hgW).hom.toAlgebra
  let _ := ((baseScalars f' W').comp (algebraMap K K')).toAlgebra
  let _ : Algebra (CommRingCat.of K) (CommRingCat.of K') := φ.toRingHom.toAlgebra
  have : IsScalarTower (CommRingCat.of K) (CommRingCat.of K') Γ((X ⊗ S').left, W') :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (CommRingCat.of K) Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') :=
    isScalarTower_appLE (Y := Over.mk f) (Y' := Over.mk f') g hπ hπ' hgπ hgf hgW
  have hmap : ∀ ω, ρ' (KaehlerDifferential.map (CommRingCat.of K) (CommRingCat.of K')
      Γ((X ⊗ S).left, W) Γ((X ⊗ S').left, W') ω) =
      algebraMap (CommRingCat.of K) (CommRingCat.of K') (ρ ω) :=
    residue_map_eq_algebra (Y := Over.mk f) (Y' := Over.mk f') g hπ hπ' hgπ hgf hD F hgW ρ ρ' hρ hρ'
  exact pullback_residuePairing B hB he he' hθ hθ' hgW (fun _ => rfl) hmap m s s' hs x μ hμ

end LanglandsSpectral

end
