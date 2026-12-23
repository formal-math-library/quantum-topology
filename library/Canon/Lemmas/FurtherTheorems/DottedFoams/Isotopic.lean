/-
Data on the cobordisms of isotopic foams with dots.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.CarriedCut
import Canon.Lemmas.FurtherTheorems.DottedFoams.FewerDots
import Canon.Lemmas.FurtherTheorems.DottedFoams.MovedDot
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlabFamilies
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamTetrahedra
import Canon.Lemmas.FurtherProofs.FoamMaps.Isotopic
import Canon.FurtherTheorems.DottedFoams.DottedCobordism

/-!
# Data on isotopic foams with dots

A diffeomorphism carries data on the cobordism of a foam with dots to data on that of an isotopic
foam with dots, for any balls at infinity.  The maps of chains are equal.

## Main results

* `FurtherTheorems.DottedFoams.exists_isotopic`: the data.
* `FurtherTheorems.DottedFoams.exists_inducesMap_iff`: the maps on homology.
* `FurtherTheorems.DottedFoams.isEdgeOperator_iff`: the operator of an edge, read at one place of the
  dot.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FoamBifolds GaugeAnalysis.FoamIsotopy FurtherProofs.FoamMaps

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The names of the dots do not matter. -/
theorem exists_dotCut_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {ι κ : Type} [Finite ι]
    [Finite κ] {δ : ι → ℝ × M} {δ' : κ → ℝ × M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
    {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
    (D : DotCut X δ) (e : κ ≃ ι) (he : ∀ k, δ' k = δ (e k)) :
    ∃ D' : DotCut X δ', D'.chainMap = D.chainMap := by
  obtain rfl : δ' = δ ∘ e := funext he
  obtain ⟨D', h⟩ := exists_dotCut_comp D e.injective
  refine ⟨D', congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (fun n : ℕ => Finsupp.single y (n : ZMod 2)) (Nat.card_congr (Quot.congr
      (Equiv.subtypeEquivRight fun T => ?_) fun _ _ => Iff.rfl)))⟩
  rw [Nat.card_congr e]
  refine exists_congr fun _ => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact e.forall_congr fun k => by rw [h k]

variable {K₀ K₁ : Web} {F F' : DottedFoam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}

/-- The foams beneath isotopic foams with dots are isotopic. -/
theorem DottedFoam.IsIsotopic.foam (h : F.IsIsotopic F') : F.foam.IsIsotopic F'.foam :=
  h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **Isotopic foams with dots** have the same data: those of one foam give some of the other one,
with any balls, with the same map of chains. -/
theorem exists_isotopic (h : F.IsIsotopic F')
    (ρ : {ρ : ℝ → ℝ // IsBallPath F.foam a.radius b.radius ρ}) (D' : DottedCobordismData F' a b) :
    ∃ D : DottedCobordismData F a b, D.toCobordismData.ball = ρ ∧
      D.cut.chainMap = D'.cut.chainMap := by
  obtain ⟨h, k, hh, hk, hs, h0, hFF', hdots⟩ := h
  have H := isSlabFamily_of_isotopy hh hk hs
  have hq (q) (hq : q ∈ F.dots) : q ∈ F.foam.carrier ∧ q.1 ∈ Ioo 0 1 ∧ (h (1, q)).1 ∈ Ioo 0 1 := by
    obtain ⟨h1, h2, φ, h3, h4, -, -, h5⟩ := F.isFacetPoint q hq
    exact ⟨(h5 q h3).2 (h4 ▸ ⟨rfl, rfl⟩), ⟨h1, h2⟩, mapsTo_inner H 1 ⟨h1, h2⟩⟩
  have hinj : InjOn (fun q => h (1, q)) F.dots := (LeftInvOn.injOn (f₁' := fun q => k (1, q))
    fun q hq' => H.left_inv 1 q (F.foam.subset_slab (hq q hq').1))
  let e : F.dots ≃ F'.dots := (Equiv.Set.imageOfInjOn _ _ hinj).trans (Equiv.setCongr hdots)
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := exists_diffeomorph_isotopic H h0 hFF' F.finite_dots hq
    a.ball.2 b.ball.2 ρ.2 D'.toCobordismData.ball.2
  have key {R R' : Set CylinderSpace} (h : Θ ⁻¹' R' = R) (p) : Θ.symm p ∈ R ↔ p ∈ R' := by
    rw [← h, mem_preimage, Θ.apply_symm_apply]
  obtain ⟨X, D, i1, i2, i3, i4⟩ := exists_carried_cut (Θ := Θ.symm.toHomeomorph)
    (fun p hp => Θ.injective ((Θ.apply_symm_apply p).trans (h1 p hp).symm))
    (fun p _ => Θ.symm.isLocalDiffeomorph p) (key h2) (key h3) (key h4) D'.cut
  obtain ⟨D, i5⟩ := exists_dotCut_equiv D e (δ' := F.point) fun q =>
    Θ.injective ((h5 q q.2).trans (Θ.apply_symm_apply _).symm)
  obtain ⟨j1, j2, j3, j4⟩ := D'.toCobordismData.goodCobordism.2
  refine ⟨⟨⟨ρ, X, i3 1 j1, i1 j2, fun p hp => ?_, fun q hq => ?_⟩, D⟩, rfl, i5.trans i4⟩
  · obtain ⟨p, rfl⟩ := Θ.symm.surjective p
    have hp' := (key h2 p).1 hp
    exact (i2 p).isIsoAt.isConicalAt (Θ.symm.isLocalDiffeomorph p) hp' (j3 p hp')
  · obtain ⟨r, hr, hrq, hr'⟩ := exists_mem_tetrahedralPoints D'.toCobordismData.ball.2 ρ.2
      (Θ.symm.isLocalDiffeomorph (Θ (toCylinder q))) (.of_forall (key h2)) hq
        (Θ.symm_apply_apply _).symm
    obtain ⟨ψ, k1, k2, k3⟩ := j4 r hr
    have k4 : ψ 0 = Θ (toCylinder q) := k1.trans hrq
    refine ⟨Θ.symm ∘ ψ, ?_, k2.trans (i2 _), fun hq' =>
      (k3 (hr' hq')).comp (g := Θ.symm) _ _ (Θ.symm.isLocalDiffeomorph _)⟩
    rw [Function.comp_apply, k4, Θ.symm_apply_apply]
    rfl

/-- **Isotopic foams with dots** have the same maps: for data of the second one there are data of
the first one with the same map on homology. -/
theorem exists_inducesMap_iff (h : F.IsIsotopic F') (D' : DottedCobordismData F' a b) :
    ∃ D : DottedCobordismData F a b, ∀ f, D.InducesMap f ↔ D'.InducesMap f := by
  obtain ⟨ρ, hρ, -⟩ := exists_isBallPath F.foam a.ball.2 b.ball.2
  obtain ⟨D, -, hD⟩ := exists_isotopic h ⟨ρ, hρ⟩ D'
  exact ⟨D, fun f => by simp only [DottedCobordismData.InducesMap, DotCut.InducesMap, hD]⟩

/-- **The operator of an edge** may be read on one cylinder with a dot over the edge. -/
theorem isEdgeOperator_iff {K : Web} {e : K.Edge} {F : DottedFoam K K} (hF : F.IsEdgeDot e)
    {a : SharpData K} {u : a.homology →ₗ[ZMod 2] a.homology} : IsEdgeOperator e a u ↔
      Nonempty (DottedCobordismData F a a) ∧ ∀ D : DottedCobordismData F a a, D.InducesMap u := by
  refine ⟨fun h => h F hF, fun ⟨⟨D⟩, hu⟩ F' hF' => ⟨?_, fun D' => ?_⟩⟩
  · obtain ⟨D', -⟩ := exists_inducesMap_iff (isIsotopic_of_isEdgeDot hF' hF) D
    exact ⟨D'⟩
  · obtain ⟨D, hD⟩ := exists_inducesMap_iff (isIsotopic_of_isEdgeDot hF hF') D'
    exact (hD u).1 (hu D)

end FurtherTheorems.DottedFoams
