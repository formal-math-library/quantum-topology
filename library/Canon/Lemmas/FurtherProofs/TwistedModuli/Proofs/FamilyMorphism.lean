/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.Proofs.Variety
import Canon.Lemmas.FurtherProofs.TwistedModuli.NormalLift
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.IrreducibleMembers
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.SpecialUnitaryModuli

/-!
# The classes of the members of a family

The semistable members of a family of bundles with a normal base `R` form an open set.  Their
classes are the values of a morphism to the moduli space.  If the irreducible ones lie in the image
of a proper variety `X` that is injective on points, then this is a morphism to `X`.

## Main results

* `TwistedModuli.exists_hom_of_family`
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands StatementNotions FlatConnection ComplementaryLemmas UnitaryBundles HopfAlgebra
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn LaszloRoute FurtherTheory FurtherTheory.Faithful
open FurtherProofs.CompactFactors FurtherProofs.LaszloSection BundleQuotient
open StatementNotions.SchemePoints
open ClassicalLanglands.BunG (TwoChartTorsor Model nonempty_model)
open ClassicalLanglands.Picard (TwoChartCover)
open CurveField.Complex StackVerlinde.Bridge
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace TwistedModuli

attribute [local instance] Published.Links.SpecialUnitary.chartedSpace
  Published.Links.SpecialUnitary.lieGroup

variable {g N : ℕ} [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {C₀ : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve C₀.hom] {C : TwoChartCover C₀.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ℕ}

/-- **The classes of the semistable members of a family** as a morphism.  A complex point `p` of the
open set `Y` lies at the point `χ` of the base if `p.1 ≫ Y.ι` is the map of spectra of `χ`. -/
theorem exists_hom_of_family (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    {y : Surface (RationalFunctions C₀)}
    (hy : ∀ x : Surface (RationalFunctions C₀), (closedPoint x : C₀.left) ∈ C.U₀ ↔ x ≠ y)
    (S : Scheme.SemistableModuli C₀ N) {Φ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g N 0}
    (hΦ : ∀ (ρ : Rep g N) (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ)
      (M : Model T), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
        ∃ hM : semistableFamilies C₀ N M.obj, ∀ p : analyticPoints S.space.pt,
          p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ p = ρ.toModuli)
    {X : Over (Spec (CommRingCat.of ℂ))} (m : X ⟶ S.space.pt) [IsFinite m.left]
    (hm : Function.Injective (AnalyticPoints.map m))
    {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R]
    (T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve R)
    (h₁ : ∃ (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N), IsIrreducible ρ.1 ∧
      U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ)
    (h₂ : ∀ (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N), IsIrreducible ρ.1 →
      U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ →
        ∃ x, Φ (AnalyticPoints.map m x) = ρ.toModuli) :
    ∃ (Y : (Spec (.of R)).Opens)
      (φ : Over.mk (Y.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) ⟶ X),
      (∀ (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N), U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ →
        ∃ p, p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) ∧
          Φ (AnalyticPoints.map m (AnalyticPoints.map φ p)) = ρ.toModuli) ∧
      (∀ p (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N), p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) →
        IsIrreducible ρ.1 → Φ (AnalyticPoints.map m (AnalyticPoints.map φ p)) = ρ.toModuli →
          U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ) ∧
      ∀ p (χ χ' : R →ₐ[ℂ] ℂ)
        (T₀ : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ),
        p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) →
          Nonempty (TwoChartTorsor.Hom χ T T₀) → Nonempty (TwoChartTorsor.Hom χ' T T₀) → ∃ p',
            p'.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ'.toRingHom) ∧
              AnalyticPoints.map φ p' = AnalyticPoints.map φ p := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := compactSpace_su
  have : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin N) ℂ) := isTopologicalGroup_su
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup N
  have : LieGroup 𝓘(ℝ, suAlgebra N) (minSmoothness ℝ 3) (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    LieGroup.of_le (n := ∞) (by simpa using ENat.LEInfty.out (m := 3))
  obtain ⟨e, he⟩ := ThetaMetric.exists_pairGenerator_equiv g
  obtain ⟨_, hred⟩ := isReductive_of_isComplexification (suAlgebra N)
    (isComplexification_unitaryPoint (N := N))
  have hss : semistableFamilies C₀ N = Bun.HasSemistableAdjoint :=
    Bun.isSemistable_eq_hasSemistableAdjoint hred C₀
  obtain ⟨D, -, -, hD, -⟩ := exists_setting_of_injective (E := suAlgebra N) hg hh hU
    (isComplexification_unitaryPoint (N := N)) (w := MonoidHom.id _) continuous_id
    Function.injective_id
  -- the family over the semistable points
  obtain ⟨M⟩ := nonempty_model T
  obtain ⟨Y, hY⟩ : ∃ Y : (Spec (.of R)).Opens, ∀ {z} (f : z ⟶ M.obj),
      z.HasSemistableAdjoint ↔ f.base.left ⁻¹ᵁ Y = ⊤ := Setting.exists_opens hD M.obj
  let B : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (Y.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  let j : B ⟶ M.obj.base := Over.homMk Y.ι
  let z : Bun C₀ ((Spec (.of (SpecialLinearFunctions ℂ N))).asOver (Spec (.of ℂ))) :=
    ⟨B, M.E.pullback (C₀ ◁ j)⟩
  let u : z ⟶ M.obj := { base := j, map := .ofPullback _ _ }
  have hz : semistableFamilies C₀ N z := by
    rw [hss]
    exact (hY u).2 (top_unique fun t _ => t.2)
  let φ₁ : B ⟶ S.space.pt := S.space.ι.app ⟨z, hz⟩
  have hpt {χ : R →ₐ[ℂ] ℂ} {T₀ : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ}
      (ψ : TwoChartTorsor.Hom χ T T₀) (M₀ : Model T₀) (p : analyticPoints B)
      (hp : p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom)) :
      ∃ hM₀ : semistableFamilies C₀ N M₀.obj,
        (AnalyticPoints.map φ₁ p).1 = (S.space.ι.app ⟨M₀.obj, hM₀⟩).left := by
    let q : M₀.obj.base ⟶ B := Over.homMk p.1 p.2
    obtain ⟨v, hv, -⟩ := Functor.exists_lift_of_fibered (p := Bun.toBase) u (M.map M₀ ψ) q
      (Over.OverMorphism.ext hp)
    have hM₀ : semistableFamilies C₀ N M₀.obj := by
      rw [hss] at hz ⊢
      exact .of_hom v hz
    have h₃ := S.space.w (j' := ⟨M₀.obj, hM₀⟩) (j := ⟨z, hz⟩) (ObjectProperty.homMk v)
    refine ⟨hM₀, Eq.trans ?_ (congrArg Over.Hom.left h₃)⟩
    exact congrArg (fun q : M₀.obj.base ⟶ B => q.left ≫ φ₁.left) hv.symm
  have hex {χ : R →ₐ[ℂ] ℂ} {T₀ : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ}
      (ψ : TwoChartTorsor.Hom χ T T₀) (M₀ : Model T₀) (hM₀ : semistableFamilies C₀ N M₀.obj) :
      ∃ p : analyticPoints B, p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) := by
    rw [hss] at hM₀
    have h₃ : (algHomEquivSpec χ).left ⁻¹ᵁ Y = ⊤ := (hY (M.map M₀ ψ)).1 hM₀
    have h₄ : Set.range (algHomEquivSpec χ).left ⊆ Set.range Y.ι := by
      rintro _ ⟨t, rfl⟩
      exact Y.range_ι.ge (h₃.ge (TopologicalSpace.Opens.mem_top t))
    have h₅ := IsOpenImmersion.lift_fac Y.ι (algHomEquivSpec χ).left h₄
    exact ⟨⟨IsOpenImmersion.lift Y.ι _ h₄, (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q : Spec (.of ℂ) ⟶ Spec (.of R) => q ≫ _) h₅).trans
        (Over.w (algHomEquivSpec χ)))⟩, h₅⟩
  -- flat members and their classes
  have hflat (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N) (h : U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ) :
      ∃ p : analyticPoints B, p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) ∧
        Φ (AnalyticPoints.map φ₁ p) = ρ.toModuli := by
    obtain ⟨T₀, ⟨ψ⟩⟩ := T.exists_hom χ
    obtain ⟨M₀⟩ := nonempty_model T₀
    obtain ⟨hM₀, h₃⟩ := hΦ ρ T₀ M₀ ((Cover.isFlatAt_comp_iff ψ (AlgHom.id ℂ ℂ)).1
      (by rwa [AlgHom.id_comp]))
    obtain ⟨p, hp⟩ := hex ψ M₀ hM₀
    obtain ⟨_, h₄⟩ := hpt ψ M₀ p hp
    exact ⟨p, hp, h₃ _ h₄⟩
  have hclass (p : analyticPoints B) (χ : R →ₐ[ℂ] ℂ) (ρ : Rep g N)
      (hp : p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom)) (hρ : IsIrreducible ρ.1)
      (h : Φ (AnalyticPoints.map φ₁ p) = ρ.toModuli) :
      U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T χ := by
    obtain ⟨T₀, ⟨ψ⟩⟩ := T.exists_hom χ
    obtain ⟨M₀⟩ := nonempty_model T₀
    obtain ⟨hM₀, h₃⟩ := hpt ψ M₀ p hp
    obtain ⟨T', hT'⟩ := exists_isFlatAt U hg hh (isComplexification_unitaryPoint (N := N))
      (surfaceHom ρ)
    obtain ⟨M'⟩ := nonempty_model T'
    obtain ⟨hM', h₄⟩ := hΦ ρ T' M' hT'
    let q : analyticPoints S.space.pt := ⟨(S.space.ι.app ⟨M'.obj, hM'⟩).left, Over.w _⟩
    have h₅ : AnalyticPoints.map φ₁ p = q := Φ.injective (h.trans (h₄ q rfl).symm)
    have h₆ := isFlatAt_of_app_eq (E := suAlgebra N) hg hh hU hy
      (isComplexification_unitaryPoint (N := N)) (w := MonoidHom.id _) continuous_id
      Function.injective_id rfl S.isModuliSpace (φ := surfaceHom ρ)
      ((mem_centralLocus_iff he).2 (by rw [rep_surfaceHom he]; exact hρ)) (M := M₀) hT'
      (hM := hM₀) (hM' := hM') (h₃.symm.trans (congrArg Subtype.val h₅))
    have h₇ := (Cover.isFlatAt_comp_iff ψ (AlgHom.id ℂ ℂ)).2 h₆
    rwa [AlgHom.id_comp] at h₇
  -- the irreducible members are dense
  obtain ⟨_, _, -, -, -⟩ := ComplementaryLemmas.SemistableModuli.isNormalVariety S (NeZero.ne N)
  have : LocallyOfFiniteType X.hom := by
    rw [← Over.w m]
    infer_instance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType ℂ R›)
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (Y.ι ≫ _))
  obtain ⟨χ₁, ρ₁, hρ₁, hχ₁⟩ := h₁
  obtain ⟨p₁, -, hp₁⟩ := hflat χ₁ ρ₁ hχ₁
  have : Nonempty Y := ⟨basePoint p₁⟩
  have : IsIntegral B.left := inferInstanceAs (IsIntegral Y)
  have hB (x : Y) : IsIntegrallyClosed (Y.toScheme.presheaf.stalk x) := by
    have := QuotientCharts.Quotient.isIntegrallyClosed_stalk_spec x.1
    exact .of_equiv (Y.stalkIso x).symm.commRingCatIsoToRingEquiv
  obtain ⟨W, hW⟩ := exists_opens_irreducibleModuli hg hh hU hy S hΦ
  have hr (t : analyticPoints B) : AnalyticPoints.map φ₁ t ∈ Set.range (AnalyticPoints.map m) := by
    by_contra ht
    let V : B.left.Opens := ⟨φ₁.left ⁻¹' (Set.range m.left)ᶜ,
      m.left.isClosedMap.isClosed_range.isOpen_compl.preimage φ₁.left.continuous⟩
    have hV : basePoint t ∈ V := fun h => ht (exists_map_eq m h)
    have hp₁W : basePoint p₁ ∈ φ₁.left ⁻¹ᵁ W := mem_pointsIn_iff.1
      (AnalyticPoints.map_mem_pointsIn.1 ((hW _).2 (hp₁ ▸ ⟨ρ₁, hρ₁, rfl⟩)))
    obtain ⟨s, hs⟩ := nonempty_preirreducible_inter V.2 (φ₁.left ⁻¹ᵁ W).2 ⟨_, hV⟩ ⟨_, hp₁W⟩
    obtain ⟨q, hqV, hqW⟩ := exists_basePoint_mem (X := B)
      (V.2.inter (φ₁.left ⁻¹ᵁ W).2).isLocallyClosed ⟨s, hs⟩
    obtain ⟨ρ, hρ, h₃⟩ := (hW _).1 (AnalyticPoints.map_mem_pointsIn.2 (mem_pointsIn_iff.2 hqW))
    let q' : (Spec (.of ℂ)).asOver (Spec (.of ℂ)) ⟶ M.obj.base :=
      Over.homMk (q.1 ≫ Y.ι) ((Category.assoc _ _ _).trans q.2)
    obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective q'
    obtain ⟨x, hx⟩ := h₂ χ ρ hρ (hclass q χ ρ (congrArg Over.Hom.left hχ).symm hρ h₃.symm)
    refine hqV ⟨basePoint x, ?_⟩
    exact congrArg basePoint (Φ.injective (hx.trans h₃))
  obtain ⟨φ, hφ⟩ := exists_lift hB m hm φ₁ hr
  have hφ' (p : analyticPoints B) :
      AnalyticPoints.map m (AnalyticPoints.map φ p) = AnalyticPoints.map φ₁ p := by
    rw [← map_comp, hφ]
  refine ⟨Y, φ, fun χ ρ h => ?_, fun p χ ρ hp hρ h => hclass p χ ρ hp hρ (by rwa [hφ'] at h),
    fun p χ χ' T₀ hp ⟨ψ⟩ ⟨ψ'⟩ => ?_⟩
  · obtain ⟨p, hp, h₃⟩ := hflat χ ρ h
    exact ⟨p, hp, by rwa [hφ']⟩
  · obtain ⟨M₀⟩ := nonempty_model T₀
    obtain ⟨hM₀, h₃⟩ := hpt ψ M₀ p hp
    obtain ⟨p', hp'⟩ := hex ψ' M₀ hM₀
    obtain ⟨_, h₄⟩ := hpt ψ' M₀ p' hp'
    exact ⟨p', hp', hm (by rw [hφ', hφ']; exact Subtype.ext (h₄.trans h₃.symm))⟩

end TwistedModuli
