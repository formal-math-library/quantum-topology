/-
The relative grading in a Spin^c structure with torsion first Chern class is by the integers.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.TuplePairing

/-!
# No indeterminacy for a torsion structure

The periodic domain of a class from a generator of `s` to itself pairs with `c₁(s)` to
`μ - 2 n_z` of the class, so this number vanishes when `c₁(s)` is torsion.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 4.9 and Proposition 7.5.

## Main results

* `FloerTheory.TorsionGrading.shiftedIndex_loop_eq_zero`: the number of a loop class is zero.
* `FloerTheory.TorsionGrading.shiftedIndex_eq`: the number of a class depends only on its ends.
* `FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero`: no indeterminacy, in any genus.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory.TorsionGrading

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- A torsion class pairs to zero with every domain. -/
theorem eq_zero_of_hasChernPairing (ht : HasTorsionChernClass o s) {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {φ : M → ℤ} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) : k = 0 := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hu', hθ, hθ1, -, hk⟩ := h
  rw [ht e he u hu θ ho hs hu' hθ hθ1, mul_zero] at hk
  exact_mod_cast hk

/-- **The number of a loop class**: at a generator of a torsion structure every class from it to
itself has `μ = 2 n_z`. -/
theorem shiftedIndex_loop_eq_zero (ht : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    {x : D.Generator} (hx : x ∈ D.spinGenerators s)
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {μ n : ℤ} (hg : 0 < D.genus) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ n) :
    μ - 2 * n = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  have hι := D.isDiagram.complexStructure
  have hw := RationalGrading.basepoint_mem_offCurves D
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  have hfz : f D.basepoint = n := ((hf D.basepoint hw n).1 hn).symm
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have : ConnectedSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.connectedSpace
  have hsa := (AnalyticBridge.pointed D hd).contMDiff_lower
  have hsb := (AnalyticBridge.pointed D hd).contMDiff_upper
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨⟨a, ha', hax⟩, b, hb', hbx⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbx.trans hax.symm)
  have ha'' : a = p ∘ π.symm := funext fun k => by simp [hπ]
  have hp' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ a) s := by
    rw [ha'']
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨w, hwf, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  have hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} fun q => f q - n :=
    hf.isPeriodicDomain_sub_const ha.isClosed_range hb.isClosed_range
      (by rintro _ rfl; exact hfz)
  obtain ⟨K, hK, hKe⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_hasChernPairing_tuple (n := D.genus)
      hD he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab hsa hsb hwf τ ha'
    (fun k => by simpa [hτ] using hb' (τ k)) hv hball hP
  have hK0 : K = 0 := eq_zero_of_hasChernPairing ht (hvs ▸ hK)
  rw [hK0, ← IND.pointMeasure_mk, hax] at hKe
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R,
      f q = regionValue f R := fun R hR q hq =>
    hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hq
  have hE := (AnalyticBridge.pointed D hd).maslovIndex_eq_measures x x hμ hf
  have hd1 : ((AnalyticBridge.pointed D hd).d : ℚ) = D.genus := by
    exact_mod_cast (show D.genus + 1 - 1 = D.genus by omega)
  have hcross : ∀ q ∈ SymmetricProductSpace.points (x : D.SymProduct),
      IsCrossing (range ∘ D.lower) (range ∘ D.upper) q := fun q hq =>
    (AnalyticBridge.pointed D hd).isCrossing_of_mem_points x hq
  simp only [sub_eq_add_neg] at hKe
  rw [FloerAnalysis.eulerMeasure_add_const ha hb hab hsa hsb hreg, pointMeasure_add_const f (-n)
    hcross, (AnalyticBridge.pointed D hd).isOfType.eulerCharacteristic_eq_of_punctured] at hKe
  have key : (μ : ℚ) - 2 * n = 0 := by
    push_cast at hKe hd1 ⊢
    linear_combination hE - hKe
  exact_mod_cast key

/-- **The number of a class**: `μ - 2 n_z` depends only on the ends in a torsion structure. -/
theorem shiftedIndex_eq (ht : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hg : 0 < D.genus)
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {μ μ' n n' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n)
    (hn' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ' n') :
    μ - 2 * n = μ' - 2 * n' := by
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  have hw := RationalGrading.basepoint_mem_offCurves D
  obtain ⟨χ, -, -, hχd, hχμ⟩ := exists_inverse_class ha hb hab x.2 y.2 φ'
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have hχn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint χ (-n') := by
    exact (hχd f' hf' D.basepoint hw (-n')).2
      (by rw [Pi.neg_apply, (hf' D.basepoint hw n').1 hn'])
  have h := shiftedIndex_loop_eq_zero ht D hx hg
    ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 x.2 hμ (hχμ μ' hμ') _).2 rfl)
    (isClassMultiplicity_juxtapose hw x.2 y.2 x.2 hn hχn)
  omega

/-- **No indeterminacy** in a structure with torsion first Chern class, in any genus. -/
theorem gradingIndeterminacy_eq_zero (ht : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    {G : Set D.Generator} (hG : G ⊆ D.spinGenerators s) : D.gradingIndeterminacy G = 0 := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · exact (gradingIndeterminacy_eq_zero_of_genus_eq_zero hg G).1
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
  simpa using shiftedIndex_loop_eq_zero ht D (hG hx) hg hμ hn

end FloerTheory.TorsionGrading
