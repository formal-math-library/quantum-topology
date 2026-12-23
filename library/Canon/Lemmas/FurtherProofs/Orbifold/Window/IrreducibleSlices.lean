/-
Solutions with symmetric terms are irreducible over regions of the slices of an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermsOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Irreducible slices of solutions with symmetric terms

A group of automorphisms acts on the slice of an end of a four-orbifold.  It keeps the perturbations
there, and modulo the gauge transformations it acts freely on the classes of critical connections.
If each connection which is reducible over a region is kept by an automorphism in the group, then
the slices of solutions are irreducible over the region.  For by unique continuation such an
automorphism keeps the class of the limit, so it is a gauge transformation, and this is trivial
because the slices of a solution with a regular limit are irreducible.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isIrreducibleOver_slice`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε} {φ b : ℝ → ℝ}
  {S : ∀ k, SliceTerm (N k).bundle} {P Q : Perturbation F} {β : ℝ} {A : M → FormSpace}

/-- **The slices of solutions** are irreducible over the region `R`, if all connections which are
reducible there have automorphisms in a group of symmetries. -/
theorem isIrreducibleOver_slice (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b)
    (h0 : ∀ t ≤ 1 / 4, φ t = 0 ∧ b t = 0) (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0)
    (hP : W.HasTerms φ (fun k => (N k).term) P) (hQ : W.HasTerms b S Q) {k : κ}
    (hN : (N k).term.IsRegular) {G : Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : (N k).IsSymmetryGroup G)
    (hS : ∀ {u c} (h : (N k).bundle.IsTurn (N k).bundle u c), u ∈ G → h.Keeps (S k).toFun)
    {R : Set (N k).Slice} (hR : ∀ a, (N k).bundle.IsConnection a →
      ¬(N k).bundle.IsIrreducibleOver R a → ∃ u ∈ G, u ≠ 1 ∧
        ∃ c, ∃ h : (N k).bundle.IsTurn (N k).bundle u c, h.carry a = a)
    (hA : F.IsSolution (P + Q).toFun A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    {t : ℝ} (ht : 0 < ε k * t) : (N k).bundle.IsIrreducibleOver R ((W.toEnd k).slice A t) := by
  by_contra hr
  have ha {s : ℝ} (hs : 0 < ε k * s) := (W.toEnd k).isConnection_slice hA.isConnection hs
  obtain ⟨u, hu, hu1, c, h, hc⟩ := hR _ (ha ht) hr
  -- the terms on the slices
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ t, ‖φ t‖₊ ≤ C ∧ ‖b t‖₊ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 1 / 4) (b := β)).exists_bound_of_continuousOn
      (hφ.continuous.prodMk hb.continuous).continuousOn
    refine ⟨max C.toNNReal 1, fun t => ?_⟩
    rcases le_or_gt t (1 / 4) with h2 | h2
    · simp [h0 t h2]
    rcases le_or_gt β t with h3 | h3
    · simp [h1 t h3]
    · have h4 := hC t ⟨h2.le, h3.le⟩
      rw [Prod.norm_mk, max_le_iff] at h4
      exact h4.imp (fun h => (NNReal.le_toNNReal_of_coe_le h).trans (le_max_left _ _))
        fun h => (NNReal.le_toNNReal_of_coe_le h).trans (le_max_left _ _)
  set q : ℝ → SliceTerm (N k).bundle := fun s => φ (ε k * s) • (N k).term + b (ε k * s) • S k
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ s, (q s).majorant.bound ≤ K := ⟨_, fun s =>
    add_le_add (mul_le_mul' (add_le_add le_rfl (hC _).1) le_rfl)
      (mul_le_mul' (add_le_add le_rfl (hC _).2) le_rfl)⟩
  have hqA {s : ℝ} (hs : 0 < ε k * s) (y : (N k).Slice) : (P + Q).toFun A ((W.endAt k).map (s, y)) =
      liftForm ((q s).toFun ((W.toEnd k).slice A s) y) := by
    refine (congrArg₂ (· + ·) (hP.isWeightedTerm k A hA.isConnection s hs y)
      (hQ.isWeightedTerm k A hA.isConnection s hs y)).trans ?_
    exact ((map_add (InstantonKnot.headForm 3 ℍ[ℝ]) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
  have hqh (s : ℝ) : h.Keeps (q s).toFun := fun a ha y =>
    (congrArg₂ (φ (ε k * s) • · + b (ε k * s) • ·) ((hG.isFreeSymmetry h hu).keeps a ha y)
      (hS h hu a ha y)).trans ((map_add (formMap 1 _) _ _).trans
        (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
  -- the automorphism is a gauge transformation
  obtain ⟨B, hB⟩ := Quotient.exists_rep (x k)
  obtain ⟨v, hv, hvu⟩ := (hG.isFreeSymmetry h hu).isInner B.2 <|
    isGaugeEquivalent_carry_of_slice hA hx le_rfl h (fun s hs => ⟨(q s).toFun, hqh s,
      fun a ha v hv y i => (q s).toFun_gaugeTransform ha hv y i, fun a b ha hb =>
        ((q s).eLpNorm_toFun_sub_le ha hb).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (hK s)) le_rfl),
      hqA hs⟩) ht (by rw [hc]; exact .refl _) hB
  have hva : (N k).bundle.gaugeTransform v ((W.toEnd k).slice A t) = (W.toEnd k).slice A t :=
    (h.gaugeTransform_eq_carry hv hvu (ha ht)).trans hc
  -- its imaginary part is parallel
  have h2 : (fun y => v y - star (v y)) = 0 := by
    refine eq_zero_of_covForm_slice hA hx hN le_rfl (C := K)
      (fun s hs => ⟨(q s).toFun _, fun ψ hψ => ?_, hqA hs⟩) ht
        ⟨hv.1.sub (isSmooth_star hv.1), .of_compactSpace _, fun y => by simp⟩
          (funext fun y => norm_le_zero_iff.1 ((norm_covForm_sub_star_le (fun i => (ha ht).2 y i)
            (hv.1.isDiffAt y)).trans_eq ?_))
    · have h3 := (N k).bundle.hasSymmetries_tsum (ι := Unit) (fun _ => q s) (c := fun _ => 1)
        .of_finite (ha hs) ψ hψ
      simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, one_smul, nnnorm_one,
        one_mul] at h3
      exact h3.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (hK s)) le_rfl)
    · have h3 := defect_gaugeTransform (F := (N k).bundle) (A := (W.toEnd k).slice A t)
        (ne_zero_of_mem_gaugeGroup hv y)
      rw [hva] at h3
      rw [h3, norm_zero, mul_zero]
  refine hu1 (funext fun y => LinearIsometryEquiv.ext fun p => (u y).symm.injective ?_)
  have h3 : v y = (v y).re := Quaternion.star_eq_self.1 (sub_eq_zero.1 (congrFun h2 y)).symm
  rw [(u y).symm_apply_apply, hvu, mul_assoc, h3, ← Quaternion.coe_commutes, ← h3,
    inv_mul_cancel_left₀ (ne_zero_of_mem_gaugeGroup hv y)]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends
