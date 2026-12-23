/-
A positive twist keeps the class of a contact structure non-zero.
-/
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BoundaryGenerators.HatComplex
import Canon.Lemmas.FloerAnalysis.Contact.Proofs.Cycle
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.NonzeroClass
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.Step

/-!
# A positive twist keeps the class non-zero

Let two open books that support contact structures differ by a positive twist.  If the
distinguished generators of the second structure are not null-homologous, those of the first one
are not null-homologous either.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.hasNonzeroClass`.
-/

open Set Filter Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram
open FarFloer.Signs (toBasedDiagram toBasedData)
open KnotFloer.SurgeryFormula (analyticDiagramOfData)
open FloerTheory.BorderedUniqueness (IsRegularBothWays holdsForGenericPath_isRegularBothWays)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The distinguished generator of a contact diagram is null-homologous if it is a boundary. -/
theorem isBoundaryGenerator_iff_mem_range {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hx : IsContactDiagram o α D x) {J : D.StructurePath} (hJ : J ∈ GenericPaths D) :
    IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x ↔
      Finsupp.single x (1 : ZMod 2) ∈ LinearMap.range (hatFloerDifferential
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
        (fun _ => D.basepoint) J) := by
  have := AnalyticBridge.finite_generator D
  have h := FloerTheory.BoundaryGenerators.isBoundaryGenerator_iff_hatFloerDifferential
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x
  exact h.trans (and_iff_right (Finsupp.ext fun y =>
    (FloerTheory.BoundaryGenerators.levelCount_zero_eq _ _ _ J x y).symm.trans
      (hx.levelCount_zero_eq_zero (isAdmissible_of_isContactDiagram hx) hJ.1 y)))

/-- Near the complex structure there are generic paths that are regular both ways. -/
theorem exists_mem_genericPaths (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hO : O ∈ 𝓝 (complexStructurePath D.SymProduct)) :
    ∃ J ∈ O, J ∈ GenericPaths D ∧ (toBasedData (AnalyticBridge.data D hd)).IsPath J ∧
      IsRegularBothWays (toBasedDiagram (AnalyticBridge.pointed D hd)) J := by
  obtain ⟨O₁, hO₁, h₁⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D hd
    (holdsForGenericPath_mem_genericPaths D)
  let E := toBasedData (AnalyticBridge.data D hd)
  have h₁' : E.HoldsForGenericPath fun J => J ∈ O₁ → J ∈ GenericPaths D := h₁
  obtain ⟨J, hJ, hp, hg, hr⟩ := E.toNearlySymmetricData.exists_generic_near_complexStructure
    (NearlySymmetricData.HoldsForGenericPath.and h₁' (holdsForGenericPath_isRegularBothWays E))
    (inter_mem hO hO₁)
  exact ⟨J, hJ.1, hg hJ.2, hp, hr⟩

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o' : Manifold.Orientation (𝓡 3) N} {α' : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε₀ : ℝ} {z : S} {θ : S → M} {θ' : S → N} {H₁ H₂ : Set M} {H₁' H₂' : Set N}

/-- **A positive twist keeps the class non-zero.** -/
theorem IsTwistSurface.hasNonzeroClass (h : IsTwistSurface a G B Q i₀ κ z)
    (hb : IsContactPair o α θ H₁ H₂ a (levelCircles G κ) z fun i => G i (crossAngle κ 0 0, κ))
    (hε₀ : 0 < ε₀) (hc : ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀,
      IsContactPair o' α' θ' H₁' H₂' a (slowCircles G B i₀ κ ε k) z
        fun i => G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k)))
    (hone : HasOneClass o α) (hα' : HasNonzeroClass o' α') : HasNonzeroClass o α := by
  obtain ⟨ε₁, hε₁, hne⟩ := h.exists_forall_ne
  set δ := min (min ε₀ ε₁) (1 / 16)
  have hδ : 0 < δ := lt_min (lt_min hε₀ hε₁) (by norm_num)
  -- a shift for which no point is on three circles
  obtain ⟨k, hk, hoff⟩ :=
    h.exists_shift hb.isDiagram hδ ((min_le_right _ _).trans (by norm_num))
  have hδ₀ : δ ≤ ε₀ ∧ δ ≤ ε₁ ∧ δ ≤ 1 / 16 := ⟨(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hsub : ∀ {r : ℝ}, δ ≤ r → k ∈ Ioo (-r) r := fun {r} hr =>
    ⟨by linarith [hk.1], by linarith [hk.2]⟩
  -- a small slope
  obtain ⟨ε, hrange, hε⟩ := ((h.eventually_mem_range (o' := -o') (θ' := θ') (H₁' := H₁')
    (H₂' := H₂') (hsub hδ₀.2.2) (fun i _ => hoff i) hb.isDiagram).and
      (Ioo_mem_nhdsGT hδ)).exists
  have hs : IsSlowTwist G B i₀ κ ε k := ⟨⟨hε.1, hε.2.trans_le hδ₀.2.2⟩, hsub hδ₀.2.2,
    hne ε ⟨hε.1, hε.2.trans_le hδ₀.2.1⟩ k (hsub hδ₀.2.1)⟩
  have hc := hc ε ⟨hε.1, hε.2.trans_le hδ₀.1⟩ k (hsub hδ₀.1)
  have hrange := hrange hs hc.isDiagram
  set T := tripleOfDiagrams i₀.pos hb.isDiagram hc.isDiagram (h.crosses_level_slow hs)
    (h.inter_eq_empty hs fun i _ => hoff i)
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData T
  have hx := h.mk_mem_level
  have hv := h.mk_mem_slow hs
  obtain ⟨O, hO, O', hO', hrange⟩ := hrange Δ ⟨_, hx⟩ ⟨_, hv⟩ rfl rfl
  -- the diagrams with their paths
  have near : ∀ i j, ∃ J, IsNearlySymmetric (range ∘ T.curve i) (range ∘ T.curve j) Δ.marked
    Δ.nearDiagonal Δ.metric J := fun i j => Δ.exists_isNearlySymmetric.imp fun _ hJ => hJ i j
  let E := Δ.pairData 0 1 (by decide)
  let E' := Δ.pairData 0 2 (by decide)
  have hD := hb.isContactDiagram (near 0 1) E.meetsEveryRegion (Δ.w_mem 0) E.disjoint_closure hx
  have hD' := hc.isContactDiagram (near 0 2) E'.meetsEveryRegion (Δ.w_mem 0) E'.disjoint_closure hv
  obtain ⟨J, hJO, hJ, hJp, hJr⟩ := exists_mem_genericPaths
    (analyticDiagramOfData hb.isDiagram hb.sphere_eq_const (near 0 1) E.meetsEveryRegion
      (Δ.w_mem 0) E.disjoint_closure) i₀.pos hO
  obtain ⟨J', hJO', hJ', hJp', hJr'⟩ := exists_mem_genericPaths
    (analyticDiagramOfData hc.isDiagram hc.sphere_eq_const (near 0 2) E'.meetsEveryRegion
      (Δ.w_mem 0) E'.disjoint_closure) i₀.pos hO'
  refine hone.hasNonzeroClass hD hJ fun hbd => hα' _ _ hD' J' hJ' ?_
  rw [isBoundaryGenerator_iff_mem_range hD hJ] at hbd
  rw [isBoundaryGenerator_iff_mem_range hD' hJ']
  exact hrange J hJO J' hJO' hJp hJp' hJr hJr' hbd

end FurtherProofs.ContactClass

end
