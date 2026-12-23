/-
Families of metrics for which all anti-self-dual connections are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmallCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularRebase

/-!
# Families of metrics

The equations of anti-self-duality for a family of metrics on a closed four-manifold have no other
terms.  If the solutions for one metric are regular, then they are so as solutions for the family.
If the charge of the bundle is less than one, then solutions have limits.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isRegularPoint_of_surjective`: regular solutions
  for one metric.
* `FurtherProofs.InstantonKnot.Family.exists_hasGap_and_surjective`: they are regular for the
  family.
* `FurtherProofs.InstantonKnot.Family.isProperAt_of_charge_lt`: limits.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Manifold MeasureTheory Module Function Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- **Regular solutions**: the deformation operator is onto, and its index is `k`. -/
theorem QuaternionBundle.isRegularPoint_of_surjective {A : M → FormSpace} {k : ℕ}
    (hk : (0 : Perturbation F).problem.HasDimension ((), A) k) {hA : F.IsConnection A}
    {hb : ∃ K, ∀ x, ‖A x‖ ≤ K} (h : Surjective (F.deformationOperator hA hb)) :
    (0 : Perturbation F).IsRegularPoint k A := by
  obtain ⟨D, hD, hF, hk⟩ := hk
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  refine ⟨D, hD, hF, hk, Perturbation.surjective_of_forall_inner (fun _ _ => rfl)
    (F.imaginaryForms.isEmbedded hC) hA hb (fun q hq => ?_) hD hF⟩
  obtain ⟨J, rfl⟩ := h q
  exact inner_self_eq_zero.1 (hq J)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {l : Λ}

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Uniformly close sections are close, if the volume is finite. -/
private theorem exists_isClose [IsFiniteMeasure T.volume] {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ A B : M → FormSpace, (∀ x, ‖A x - B x‖ ≤ ε) → T.IsClose ∅ A B δ := by
  set c := 1 + T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹ + T.volume univ ^ (4 : ℝ≥0∞).toReal⁻¹
  have h1 : 1 ≤ c := le_self_add.trans le_self_add
  have h2 : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), T.volume univ ^ p.toReal⁻¹ ≤ c := by
    rintro p (rfl | rfl)
    · exact le_add_self.trans le_self_add
    · exact le_add_self
  obtain ⟨ε, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (ENNReal.div_pos hδ.ne' (by finiteness : c ≠ ⊤))
  have h5 : ε * c ≤ δ := ENNReal.mul_le_of_le_div h4.le
  refine ⟨ε, by exact_mod_cast h3, fun A B h => ⟨⟨ε, h⟩, fun p hp => ?_, fun x _ => ?_⟩⟩
  · refine (eLpNorm_le_of_ae_bound (ae_of_all _ h)).trans (le_trans ?_ h5)
    rw [mul_comm, ENNReal.ofReal_coe_nnreal]
    gcongr
    exact h2 p hp
  · refine le_trans ?_ ((le_mul_of_one_le_right' h1).trans h5)
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h x)

namespace Family

/-- **Solutions have limits** if the charge of the bundle is less than one. -/
theorem isProperAt_of_charge_lt [ConnectedSpace M] (hP : ∀ l, P.term l = 0)
    (hT : ∀ k, T.source k ≠ univ) (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2) (l : Λ) :
    P.IsProperAt l := fun z hz hl => by
  have h0 (z) : (P.problem fun _ _ => ()).equation z = F.theory.equation (P.metric z.1) z.2 := by
    show _ + P.term z.1 z.2 = _
    rw [hP]
    exact add_zero _
  obtain ⟨ψ, hψ, t, -, B, h1, hB, h2, h3⟩ := P.isSmoothFamily_metric.exists_subseq_of_charge_lt hT
    hq hl.isCompact_insert_range (fun n => .inr ⟨n, rfl⟩) (fun n => (hz n).isField.1)
      fun n => (h0 _).symm.trans (hz n).equation_eq_zero
  obtain rfl := tendsto_nhds_unique h1 (hl.comp hψ.tendsto_atTop)
  refine ⟨ψ, hψ, B, ⟨⟨hB, ?_⟩, (h0 _).trans h2, rfl⟩, fun δ hδ => ?_⟩
  · exact (isCompact_range hB.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩
  · obtain ⟨ε, hε, h4⟩ := exists_isClose (T := T) hδ
    exact (h3 ε hε).mono fun n ⟨g, hg, h5⟩ => ⟨g, hg, h4 _ _ h5⟩

/-- **Regular solutions** for one metric are regular for the family. -/
theorem exists_hasGap_and_surjective {k : ℕ} (hP : P.term l = 0)
    (h : ∀ B, (F.stretch (P.metric l)).IsSolution 0 B →
      (0 : Perturbation (F.stretch (P.metric l))).IsRegularPoint k B) {A : M → FormSpace}
    (hA : (P.problem fun _ _ => ()).IsSolution (l, A)) : (∃ C, F.HasGap A C) ∧ ∀ L,
      (P.problem fun _ _ => ()).IsLinearization (l, A) L →
        Surjective L ∧ finrank ℝ L.ker = k + finrank ℝ Λ := by
  have hQ : (0 : Perturbation (F.stretch (P.metric l))).toFun = (P.rebase l).term l :=
    funext fun B => (congrFun hP ((P.metric l).inv.components B)).symm
  have h1 := h _ ((Family.isSolution_components_iff hQ).2 hA)
  have h2 := h1.mem_irreducibles ((F.isConnection_components (P.metric l)).2 hA.isField.1)
  refine ⟨hA.isField.1.exists_hasGap fun f hf h0 => h2.2 f hf.isSmooth hf.re_eq_zero ?_,
    fun L hL => ?_⟩
  · rw [QuaternionBundle.covForm_components, h0]
    exact funext fun x => (PiLp.ext fun i => by simp [MetricFrame.Stretch.components])
  · have h3 : Surjective L := fun y =>
      (h1.surjective_linearization hA hQ hL y).elim fun J hJ => ⟨_, hJ⟩
    obtain ⟨L', h4, -, h5⟩ := h1.hasDimension hA
    obtain rfl := hL.eq h4
    have h6 := (LinearMap.index_of_surjective h3).symm.trans h5
    exact ⟨h3, by exact_mod_cast h6⟩

end Family

end FurtherProofs.InstantonKnot
