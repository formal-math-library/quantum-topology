/-
The lattices of the bundles associated with a torsor that has a section.
-/
import Canon.Lemmas.FurtherNotions.Ramanathan.TorsorPoint
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.Lemmas.SatakeTheory.VacuumChart.PointFrame

/-!
# Associated bundles of a torsor with a section

Let a torsor on a curve have a section. At the generic point the section is a point of the torsor,
and the sections of an associated bundle that are regular at a place are those whose values at this
point are.

## Main results

* `ClassicalLanglands.BunG.IsRealisation.exists_lattice_eq_basisLattice`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct CategoryTheory MonoidalCategory
open AlgebraicGeometry

universe u

namespace HopfAlgebra.AffineTorsor

attribute [local instance] constantsModule isScalarTower_constants

variable {k H B K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field K] [Field F] [Algebra k F] [Algebra K F] {n : ℕ} {c : Fin n → Fin n → H}

/-- The coordinates for the basis of the sections with constant values at a point. -/
theorem repr_ofEquivFun_rowsAt (Q : AffineTorsor k H F) (p : Q.A →ₐ[F] F)
    (hc : FDComod.IsComatrix (k := k) c) (v : Q.rows c) (j : Fin n) :
    (Basis.ofEquivFun (Q.rowsAt p hc)).repr v j = p ((v : Fin n → Q) j) := by
  rw [← Basis.equivFun_apply, Basis.equivFun_ofEquivFun, rowsAt_apply]

/-- At a place that is regular on a chart with a section of a torsor, the sections of an associated
bundle over the chart generate those with regular values. -/
theorem Hom.generatedLattice_mapRows_eq_basisLattice {φ : B →ₐ[k] F} {P : AffineTorsor k H B}
    {Q : AffineTorsor k H F} (g : Hom φ P Q) (hc : FDComod.IsComatrix (k := k) c)
    {s : P.A →ₐ[B] B} {p : Q.A →ₐ[F] F} (hs : ∀ a, p (g.toAlgHom a) = φ (s a)) {x : Place K F}
    (hx : ∀ b, φ b ∈ x.ring) : generatedLattice (g.mapRows (c := c)) x =
      basisLattice (Basis.ofEquivFun (Q.rowsAt p hc)) x := by
  have hs' (v : P.rows c) (j : Fin n) : (Basis.ofEquivFun (Q.rowsAt p hc)).repr (g.mapRows v) j =
      φ (s ((v : Fin n → P) j)) := (Q.repr_ofEquivFun_rowsAt p hc _ j).trans (hs _)
  refine generatedLattice_eq _ (fun i ↦ ?_) fun v j ↦ hs' v j ▸ hx _
  let r : P.rows c →ₗ[B] Fin n → B := s.toLinearMap.compLeft (Fin n) ∘ₗ (P.rows c).subtype
  have h : LinearMap.range r = ⊤ := eq_top_iff.2 <|
    (P.span_range_comp hc (s : P.A →+* B)).ge.trans (Submodule.span_le.2 fun _ ⟨v, hv⟩ ↦ ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 h (Pi.single i 1)
  refine ⟨v, (Basis.ofEquivFun (Q.rowsAt p hc)).ext_elem fun j ↦ (hs' v j).trans ?_⟩
  rw [Basis.repr_self, Finsupp.single_eq_pi_single]
  exact (congrArg φ (congrFun hv j)).trans
    ((Pi.apply_single (fun _ ↦ φ) (fun _ ↦ map_zero φ) i 1 j).trans (by rw [map_one]))

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.IsRealisation

open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

variable {k H K F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Field K] [Algebra k K] [IsAlgClosed K] [Field F] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve K} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot}

/-- **Associated bundles of a torsor with a section.** The section is a point of the torsor at the
generic point, and the lattices of every associated bundle consist of the sections with regular
values at this point. -/
theorem exists_lattice_eq_basisLattice (h : IsRealisation E T q₀ q₁) {σ : X ⊗ _ ⟶ E.tot}
    (hσ : σ ≫ E.proj = 𝟙 _) {ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) :
    ∃ p : (T.generic ψ).A →ₐ[F] F, ∀ {n : ℕ} {c : Fin n → Fin n → H}
      (hc : FDComod.IsComatrix (k := k) c) (x : Place K F),
        T.lattice ψ c x = basisLattice (show Basis (Fin n) F (T.Fibre ψ c) from
          .ofEquivFun ((T.generic ψ).rowsAt p hc)) x := by
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  obtain ⟨s₀, hs₀⟩ := AffineTorsor.exists_section h.isBaseChange₀ (y := C.chart₀ K ≫ σ)
    (by rw [Category.assoc, hσ, Category.comp_id])
  obtain ⟨s₁, hs₁⟩ := AffineTorsor.exists_section h.isBaseChange₁ (y := C.chart₁ K ≫ σ)
    (by rw [Category.assoc, hσ, Category.comp_id])
  obtain ⟨p, hp⟩ := AffineTorsor.exists_section
    ((T.genericHom₀ ψ).isBaseChange.comp h.isBaseChange₀) (y := (_ ≫ C.chart₀ K) ≫ σ)
    (by rw [Category.assoc, hσ, Category.comp_id])
  refine ⟨p, fun {n c} hc x ↦ ?_⟩
  rcases x.ring.mem_or_inv_mem (ψ (C.toTwoChartCurve.coord K)) with hx | hx
  · refine (T.lattice_eq₀ hx).trans ((T.genericHom₀ ψ).generatedLattice_mapRows_eq_basisLattice hc
      (s := s₀) (fun a ↦ ?_) fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx)
    exact AffineTorsor.section_apply (T.genericHom₀ ψ) h.isBaseChange₀
      (hp.trans ((Category.assoc _ _ _).trans (congrArg _ hs₀.symm))) a
  · refine (T.lattice_eq₁ hψ hc hx).trans
      ((T.genericHom₁ ψ).generatedLattice_mapRows_eq_basisLattice hc
        (s := s₁) (fun a ↦ ?_) fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx)
    have h1 : (T.genericHom₁ ψ).specMap ≫ q₁ = (T.genericHom₀ ψ).specMap ≫ q₀ := by
      have h2 : (T.genericHom₀ ψ).specMap = (T.genericHom ψ).specMap ≫ T.ι₀.specMap :=
        algHomEquivSpec_comp _ _
      have h3 : (T.genericHom₁ ψ).specMap = (T.genericHom ψ).specMap ≫ T.ι₁.specMap :=
        algHomEquivSpec_comp _ _
      rw [h2, h3, Category.assoc, Category.assoc, h.comm]
    have h2 : algHomEquivSpec ((ψ.comp (C.toTwoChartCurve.res₀ K)).restrictScalars k) ≫
        C.chart₀ K = algHomEquivSpec ((ψ.comp (C.toTwoChartCurve.res₁ K)).restrictScalars k) ≫
          C.chart₁ K := by
      change algHomEquivSpec ((ψ.restrictScalars k).comp
        ((C.toTwoChartCurve.res₀ K).restrictScalars k)) ≫ _ = algHomEquivSpec
          ((ψ.restrictScalars k).comp ((C.toTwoChartCurve.res₁ K).restrictScalars k)) ≫ _
      rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
        (C.isPullback_chart K).w]
    refine AffineTorsor.section_apply (T.genericHom₁ ψ) h.isBaseChange₁ ?_ a
    refine (congrArg _ h1).trans (hp.trans ?_)
    rw [h2]
    exact (Category.assoc _ _ _).trans (congrArg _ hs₁.symm)

end ClassicalLanglands.BunG.IsRealisation
