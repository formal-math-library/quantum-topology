/-
Flat bundles are semistable.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.MarkedPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaCharts
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.SharpDegree
import Canon.Lemmas.FurtherProofs.LaszloTheta.Points
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Action
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointAction
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointSemistable
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Conjugation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.IndependentValues
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarRows
import Canon.Lemmas.WittenVolume.Semisimple

/-!
# Flat bundles are semistable

A subbundle of positive degree would have too many sections with a large pole at the marked point:
the sections of a unitary bundle with values in a subbundle of rank `k` have at most `k` times the
dimension of the functions.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.chi_restrict_le`: no subbundle has positive degree.
* `UnitaryBundles.Cover.IsFlatAt.hasSemistableAdjoint`: flat bundles are semistable.
* `UnitaryBundles.Cover.IsFlatAt.exists_isThetaFrame`: they have frames with an invertible
  determinant.
-/

noncomputable section

open Module TensorProduct UpperHalfPlane AlgebraicSet CurveField FlatConnection LaszloTheta
open LaszloLoops LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection QuantumRep.SUn
open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra (IsComplexification IsSelfPairing adjointComodule)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open scoped MatrixGroups

/-- The sections with values in a subspace of the generic fibre. -/
theorem CurveField.finrank_H0_restrict {k K V S : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [AddCommGroup S] [Module k S]
    {L : Place k K → Submodule k V} {f : S →ₗ[k] V} (hf : Function.Injective f)
    (h : ∀ v, v ∈ H0 L ↔ ∃ s, f s = v) (W : Submodule K V) :
    finrank k (H0 (CurveField.restrict L W)) = finrank k ((W.restrictScalars k).comap f) := by
  let e : (W.restrictScalars k).comap f →ₗ[k] H0 (CurveField.restrict L W) :=
    { toFun := fun s => ⟨⟨f s, s.2⟩, mem_H0.2 fun P => mem_H0.1 ((h _).2 ⟨s.1, rfl⟩) P⟩
      map_add' := fun s t => Subtype.ext (Subtype.ext (map_add f _ _))
      map_smul' := fun a s => Subtype.ext (Subtype.ext (map_smul f _ _)) }
  have he : Function.Bijective e := by
    refine ⟨fun s t h => Subtype.ext (hf (congrArg (fun v => (v.1 : V)) h)), fun v => ?_⟩
    obtain ⟨s, hs⟩ := (h v.1).1 (mem_H0.2 fun P => mem_H0.1 v.2 P)
    exact ⟨⟨s, (congrArg (· ∈ W) hs).mpr v.1.2⟩, Subtype.ext (Subtype.ext hs)⟩
  exact (LinearEquiv.ofBijective e he).finrank_eq.symm

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : RelatorGroup g →* K} {d : ℕ}

section Bundles

variable {C : TwoChartCurve ℂ} {U : Cover (mirrorHom h) C} {T : TwoChartTorsor A C ℂ} {n : ℕ}
  {c : Fin n → Fin n → A} {σ : Equiv.Perm (Fin n)} {F : Type} [Field F] [Algebra ℂ F]
  {ψ : ℂ ⊗[ℂ] C.A →ₐ[ℂ] F}

/-- **Flat bundles have no subbundles of positive degree.** -/
theorem Cover.IsFlatAt.chi_restrict_le (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hι : IsComplexification ι) (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ))
    (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := ℂ) c)
    (hσ : IsSelfPairing c σ) (W : Submodule F (T.Fibre ψ c)) :
    chi (CurveField.restrict (T.lattice ψ c) W) ≤ finrank F W * (1 - genus ℂ F : ℤ) := by
  have := isDedekindDomain_self_tensor ℂ C.A₀
  have := isDedekindDomain_self_tensor ℂ C.A₁
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have hL := T.isLatticeFamily_lattice hψ hc
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := ℂ) hψ.transcendental
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨S, S', -, hS, hu⟩ := WittenVolume.exists_conj_mem_unitaryGroup ((pointMatrix hc).comp ι)
    (continuous_matrix fun i j => hι.continuous_apply (c i j))
  obtain ⟨n₀, hn₀⟩ := exists_forall_isSharpDegree_mirrorMarking hg hh n
  obtain ⟨m₀, hm₀⟩ := C.exists_surjective_twistedDifference
  let m := max n₀ m₀
  let D : Place ℂ F →₀ ℤ := (m : ℤ) • poleDivisor (ψ (C.coord ℂ))
  have hm : IsSharpDegree (mirrorMarking h) n (m * d) :=
    hn₀ _ ((le_max_left n₀ m₀).trans (Nat.le_mul_of_pos_right m hU.pos))
  obtain ⟨s, e, -, he⟩ := hT.exists_sections hg hh hU hc hσ m
  let R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x => S * multipliers ι c ρ x * S'
  have hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin n) ℂ := fun x => hu (ρ (PresentedGroup.of x))
  let Θ : T.sections c m →ₗ[ℂ] T.Fibre ψ c :=
    { toFun := fun x => T.toFibre₀ ψ c x.1.1
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun a x => by
        have h := T.toFibre₀_smul ψ (algebraMap ℂ (ℂ ⊗[ℂ] C.A₀) a) x.1.1
        rw [algebraMap_smul, AlgHom.commutes, AlgHom.commutes] at h
        exact h }
  let Ψ : T.sections c m →ₗ[ℂ] ℂ → Fin n → ℂ :=
    S.mulVecLin.compLeft ℂ ∘ₗ Submodule.subtype _ ∘ₗ e.toLinearMap
  have hΨ : Function.Injective Ψ := fun x y hxy => e.injective <| Subtype.ext <| funext fun z =>
    Function.LeftInverse.injective (g := S'.mulVec) (f := S.mulVec) (fun v => by
      rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]) (congrFun hxy z)
  let N : Submodule ℂ (T.sections c m) := (W.restrictScalars ℂ).comap Θ
  have hN : N.map Ψ ≤ polarSections (mirrorMarking h) R (m * d) := by
    rintro _ ⟨x, -, rfl⟩
    exact mulVec_mem_polarSections (fun y => by rw [Matrix.mul_assoc, hS, Matrix.mul_one]) (e x).2
  obtain ⟨k, -, u, hu, huN, hle, -⟩ := exists_frame hP hN
  have hk : k ≤ finrank F W := by
    obtain ⟨z, hz, hzu⟩ := hu.exists_linearIndependent
    choose y hy hyu using huN
    have hz₀ : z ∉ U.D₀ := fun h => hz ((mem_markedOrbit_iff hg hh hU.mem_iff z).2 h)
    have h1 : LinearIndependent ℂ fun a i => s ⟨z, hz₀⟩ ((y a).1.1.1 i) := by
      refine .of_comp (S.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ σ.symm) ?_
      convert hzu using 2 with a
      rw [← hyu]
      refine congrArg S.mulVec (funext fun i => (he (y a) ⟨z, hz₀⟩ (σ.symm i)).symm.trans ?_)
      rw [σ.apply_symm_apply]
      rfl
    have h2 := h1.of_algHom (F := F) (f := (T.genericHom₀ ψ).toAlgHom.toRingHom)
      ((T.genericHom₀ ψ).injective (hψ.injective.comp (C.res₀_injective ℂ)))
    have h3 : LinearIndependent F fun a => (⟨Θ (y a), hy a⟩ : W) :=
      .of_comp (Submodule.subtype _ ∘ₗ W.subtype) h2
    simpa using h3.fintype_card_le_finrank
  have := finiteDimensional_polarSections (n := m * d) hP (mirrorMarking_centre hh) hR
  have := Submodule.finiteDimensional_inf_left (polarSections (mirrorMarking h) R (m * d))
    (Submodule.pi Set.univ (frameSpan u))
  have h1 := (Submodule.finrank_mono hle).trans (hm.finrank_le le_rfl hR hu)
  have h2 := (N.equivMapOfInjective Ψ hΨ).finrank_eq
  have h3 := CurveField.finrank_H0_restrict (S := T.sections c m) (L := twist (T.lattice ψ c) D)
    (f := Θ) (fun x y hxy => Subtype.ext (T.eq_of_toFibre₀_eq hψ hc x.2 y.2 hxy))
    (fun v => (T.mem_H0_twist_iff hψ hc hP₀ hP₁ m v).trans
      ⟨fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩, fun ⟨w, h⟩ => ⟨w.1, w.2, h⟩⟩) W
  have h4 : chi (twist (CurveField.restrict (T.lattice ψ c) W) D) ≤
      finrank F W * functionCount (mirrorMarking h) (m * d) := by
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast (h3.trans h2).le.trans (h1.trans (Nat.mul_le_mul_right _ hk))
  have h5 := hψ.degree_poleDivisor m
  rw [LinearMap.range_eq_top.2 (hm₀ m (le_max_right _ _)), hU.finrank_ker hg hh,
    finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero] at h5
  rw [chi_twist_eq (hL.restrict W) D, ← h5] at h4
  linarith

end Bundles

section Curves

variable [Algebra.FinitePresentation ℂ A] {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {T : TwoChartTorsor A C.toTwoChartCurve ℂ}

/-- **Flat bundles are semistable.** -/
theorem Cover.IsFlatAt.hasSemistableAdjoint (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hU : U.IsPointed d) (hι : IsComplexification ι) (hA : HopfAlgebra.IsReductive ℂ A)
    (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) (M : Model T) :
    M.E.HasSemistableAdjoint (snd X ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))).left := by
  let e := Module.finBasis ℂ (adjointComodule ℂ A)
  obtain ⟨F, _, i, i', hF, ψ, hψ, hM⟩ :=
    TwoChartTorsor.exists_hasSemistableAdjoint_iff_forall M hA e
  obtain rfl : i = i' := Algebra.algebra_ext _ _ fun r =>
    (@IsScalarTower.algebraMap_apply ℂ ℂ F _ _ _ _ i i' hF r).symm
  obtain ⟨n, c, σ, hc, hσ, hdet, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one ℂ A
  have hc' := (FDComod.isComatrix_coeff (adjointComodule ℂ A) e).transpose_antipode
  have := C.isDedekindDomain₀ ℂ
  have := C.isDedekindDomain₁ ℂ
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have := T.finiteDimensional_fibre ψ hc'
  have hL : IsSemistableFamily (T.lattice ψ c) :=
    ⟨T.isLatticeFamily_lattice hψ hc, by rw [T.finrank_fibre ψ hc, T.chi_lattice hψ hc hdet],
      hT.chi_restrict_le hg hh hU hι hψ hc hσ⟩
  exact hM.2 fun W => sub_nonpos.1 <| hL.bundleDegree_restrict_le_of_injective
    (T.isLatticeFamily_lattice hψ hc')
    (fun x a ha v hv => TwoChartTorsor.adjointAction_mem_lattice e hc ha hv)
    (TwoChartTorsor.injective_adjointAction e T ψ hc htop) W

/-- **Flat bundles have frames with an invertible determinant.** -/
theorem Cover.IsFlatAt.exists_isThetaFrame {D : BundleQuotient.Setting C.toTwoChartCurve A}
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d) (hι : IsComplexification ι)
    (hD : D.DetectsSemistable) (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ)) :
    ∃ l w, D.IsThetaFrame l T w := by
  obtain ⟨M⟩ := BunG.nonempty_model T
  exact (hD.2 T M).1 (hT.hasSemistableAdjoint hg hh hU hι hD.1 M)

end Curves

end UnitaryBundles
