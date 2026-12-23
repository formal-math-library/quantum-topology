/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.GraphHQFT.Proofs.QuotientTheory
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.OfFillings

/-!
# The surgery HQFT by its vectors on fillings

A theory has the vectors of the surgery HQFT for all coloured `G`-graphs that fill a surface if it
has them for the fillings, and conversely.  So the theories with these vectors are those that are
isomorphic to the quotient of the spaces of coloured graphs.

## Main results

* `FieldTheoryResults.SurgeryHQFT.isSurgeryHQFT_iff`: the conditions for fillings and for all coloured graphs.
* `FieldTheoryResults.SurgeryHQFT.exists_isSurgeryHQFT_iff_nonempty_iso`: the surgery HQFT is the quotient of
  the spaces of coloured graphs.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT AlgebraicTopology
open ShortProofs.SurgeryHQFT (bijective_map_diffeomorph isLagrangianB_comap_xHomeomorph)
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section General

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k} {D : k}

/-- A surgery theory with gluing anomaly that forgets the extension data has the vectors of the
surgery HQFT. -/
theorem isSurgeryHQFT_of_extended (hD : D ≠ 0)
    (hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D)
    (h : ShortProofs.SurgeryHQFT.IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H)) :
    IsSurgeryHQFT S D φ H := by
  obtain ⟨hX, hS, hR, v, hspan, hpush, hunion, hclosed⟩ := h
  have : PathConnectedSpace X := hX.1
  have key : ∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) → ∀ L hL K hK (n m : ℤ),
      v ⟨Q, K, hK, m⟩ = H.act e (H.τ W (H.act f (v ⟨P, L, hL, n⟩))) := by
    intro P W Q f g e F he hF hm L hL K hK n m
    have hz : ∀ z : ℤ, ∃ l, m = n + l - z := fun z => ⟨m - n + z, by ring⟩
    let W' (l : ℤ) : WeightedXCobordism X x :=
      ⟨W, _, isLagrangianB_comap_xHomeomorph f hL, _,
        isLagrangianB_map e hK, l⟩
    obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing (toClosedSurface P.surface)
    have hf : ((W' 0).base₀.lagrangian).map (singularCohomologyB.map ℝ ℝ 1
        ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) = L :=
      Submodule.map_comap_eq_of_surjective (bijective_map_diffeomorph f.toDiffeomorph).2 L
    obtain ⟨l, hl⟩ := hz (β.maslovIndexB (ExtendedFilling.bare ⟨P, L, hL, n⟩).pushLagrangian L
      ((W' 0).forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
        ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩)))
    exact hpush ⟨P, L, hL, n⟩ (W' l) ⟨Q, K, hK, m⟩ ⟨f, hf⟩ g ⟨e, rfl⟩ F he hF hm
      ⟨Submodule.map_bot _, congrArg (fun a => K.map (singularCohomologyB.map ℝ ℝ 1 a))
        (ContinuousMap.ext fun m => (he m).symm), β, hβ, hl⟩
  have indep : ∀ (P : Filling S φ) L hL L' hL' (n n' : ℤ),
      v ⟨P, L, hL, n⟩ = v ⟨P, L', hL', n'⟩ := by
    intro P L hL L' hL' n n'
    obtain ⟨Q, g, e, F, he, hF, hm⟩ :=
      HQFTUnique.exists_filling_glued P P.surface.cylinderCobordism (.refl _)
    obtain ⟨K, hK⟩ := Published2.ExtendedSurface.exists_isLagrangianB (toClosedSurface Q.surface)
    have h := (H.act e).injective ((key P _ Q _ g e F he hF hm L hL K hK n 0).symm.trans
      (key P _ Q _ g e F he hF hm L' hL' K hK n' 0))
    exact (H.act _).injective ((HQFTUnique.τ_cylinderCobordism H _ _).symm.trans
      (h.trans (HQFTUnique.τ_cylinderCobordism H _ _)))
  choose L hL using fun P : Filling S φ =>
    Published2.ExtendedSurface.exists_isLagrangianB (toClosedSurface P.surface)
  refine ⟨hX, hS, hR, hgauss, fun P => v ⟨P, L P, hL P, 0⟩, fun M => ?_,
    fun P W Q f g e F he hF hm => key P W Q f g e F he hF hm _ _ _ _ 0 0,
    fun P P' Q D₀ D₁ F F' hi hj hc => ?_,
    fun P h hc => ⟨ShortProofs.SurgeryHQFT.nonempty_surgeryPresentation P h hc, fun Q N R hR => ?_⟩⟩
  · obtain ⟨K, hK⟩ := Published2.ExtendedSurface.exists_isLagrangianB (toClosedSurface M)
    refine top_le_iff.1 ((hspan ⟨M, K, hK⟩).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨P, e, rfl⟩
    exact ⟨P.toFilling, e.toXHomeomorph, congrArg (H.act e.toXHomeomorph) (indep _ _ _ _ _ _ _)⟩
  · have h := hunion ⟨P, L P, hL P, 0⟩ ⟨P', L P', hL P', 0⟩
      ⟨Q, _, ShortProofs.SurgeryHQFT.isLagrangianB_union ⟨P.surface, L P, hL P⟩
        ⟨P'.surface, L P', hL P'⟩ Q.surface D₁, 0⟩ D₀ ⟨D₁, rfl⟩ F F' hi hj hc (add_zero 0).symm
    exact (congrArg (H.tensorIso D₁) (indep _ _ _ _ _ _ _)).trans h
  · refine (hclosed ⟨P, L P, hL P, 0⟩ h hc Q N R hR).trans ?_
    rw [ExtendedFilling.presentedValue, (hgauss _ _ (hR 1)).2, div_self hD, one_zpow, one_mul]

/-- A theory that is isomorphic to the surgery HQFT has the vectors of the surgery HQFT. -/
theorem IsSurgeryHQFT.of_hom {H' : HQFT.{0} X x 2 k} (h : IsSurgeryHQFT S D φ H)
    (f : HQFT.Hom H H') (hf : ∀ M, Function.Bijective (f.app M)) : IsSurgeryHQFT S D φ H' := by
  obtain ⟨hX, hS, hR, hgauss, v, hspan, hpush, hunion, hclosed⟩ := h
  have hact {M N : XManifold.{0} X x 2} (e : M.XHomeomorph N) (a : H.space M) :
      f.app N (H.act e a) = H'.act e (f.app M a) := LinearMap.congr_fun (f.app_act e) a
  have hτ (W : XCobordism.{0} X x 2) (a : H.space W.xBase₀) :
      f.app _ (H.τ W a) = H'.τ W (f.app _ a) := LinearMap.congr_fun (f.app_τ W) a
  refine ⟨hX, hS, hR, hgauss, fun P => f.app _ (v P), fun M => ?_,
    fun P W Q e g e' F he hF hm => ?_, fun P P' Q D₀ D₁ F F' hi hj hc => ?_,
    fun P h hc => ⟨(hclosed P h hc).1, fun Q N R hR => ?_⟩⟩
  · refine top_le_iff.1 ((LinearMap.range_eq_top.2 (hf M).2).ge.trans ?_)
    rw [← Submodule.map_top, ← hspan M, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨P, e, rfl⟩, rfl⟩
    exact ⟨P, e, hact e _⟩
  · refine (congrArg (f.app _) (hpush P W Q e g e' F he hF hm)).trans ?_
    rw [hact, hτ, hact]
  · refine (LinearMap.congr_fun (f.app_tensor D₁) (v Q)).trans ?_
    exact (congrArg (TensorProduct.map _ _) (hunion P P' Q D₀ D₁ F F' hi hj hc)).trans
      (TensorProduct.map_tmul _ _ _ _)
  · exact (LinearMap.congr_fun (f.app_unit _ h) (v P)).trans ((hclosed P h hc).2 Q N R hR)

end General

section Modular

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x) {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- **The vectors of fillings determine the surgery HQFT.**  For a `G`-modular category a theory has
the vectors of the surgery HQFT for the fillings exactly if it has them for all coloured `G`-graphs
that fill a surface. -/
theorem isSurgeryHQFT_iff (hC : S.IsGModular) {D : k} {H : HQFT.{0} X x 2 k} :
    FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S D T.fundamentalGroupEquiv H ↔
      DefectTQFT.IsSurgeryHQFT S D T.fundamentalGroupEquiv H := by
  have : PathConnectedSpace X := T.isEilenbergMacLaneOne.1
  have := (FurtherTheory.isGModular_iff.1 hC).1
  constructor
  · intro h
    obtain ⟨_, _, hJ⟩ := hC.isModularGraded.isFusionGraded.exists_representativeSet
    exact FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings (h.2.2.1.ne_zero hC hJ) h
  · intro h
    obtain ⟨-, hS, rfl, -⟩ := id h
    have hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
        neutralGaussSum S I hI.mem true = hS.canonicalRank ∧
          neutralGaussSum S I hI.mem false = hS.canonicalRank := fun N I hI =>
      ⟨hS.neutralGaussSum_eq_canonicalRank hI true, hS.neutralGaussSum_eq_canonicalRank hI false⟩
    obtain ⟨_, -, -, -, hdescent⟩ := ShortProofs.SurgeryHQFT.exists_surgeryHQFT_of_theory
      (ShortProofs.SurgeryHQFT.exists_isSurgeryExtendedHQFT x T S hC _
        (isNeutralRank_canonicalRank hS))
    obtain ⟨H₀, h₀, -⟩ := hdescent hgauss
    have h₁ := isSurgeryHQFT_of_extended (canonicalRank_ne_zero hS) hgauss h₀
    obtain ⟨f, hf⟩ := FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT
      (FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings (canonicalRank_ne_zero hS) h₁) h
    exact h₁.of_hom f hf

/-- **The surgery HQFT is the quotient of the spaces of coloured graphs.**  Over an anomaly free
`G`-modular category there is an HQFT `τ` with target a `K(G, 1)` whose spaces are the quotients of
the spaces that the coloured graphs span, by the relations of the surgery formula.  A theory has the
vectors of the surgery HQFT if and only if it is isomorphic to `τ`. -/
theorem exists_isSurgeryHQFT_iff_nonempty_iso (hC : S.IsGModular)
    (hS : FurtherTheory.IsAnomalyFree S) : ∃ τ : HQFT.{0} X x 2 k,
      ComplementaryLemmas.SurgeryQuotient.IsSurgeryQuotient hS T.fundamentalGroupEquiv τ ∧
      ∀ H, FieldTheoryResults.SurgeryHQFT.IsSurgeryHQFT S hS.canonicalRank T.fundamentalGroupEquiv H ↔
        Nonempty (τ ≅ H) :=
  (ComplementaryLemmas.SurgeryQuotient.exists_isSurgeryHQFT_iff_nonempty_iso T hC hS).imp fun _ h =>
    ⟨h.1, fun H => (isSurgeryHQFT_iff T hC).trans (h.2 H)⟩

end Modular

end FieldTheoryResults.SurgeryHQFT

end
