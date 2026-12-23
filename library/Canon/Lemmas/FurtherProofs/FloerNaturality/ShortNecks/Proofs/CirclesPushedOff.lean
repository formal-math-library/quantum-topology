/-
Circles are pushed off a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTranslations
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData

/-!
# Circles are pushed off a disc

Finitely many families of circles of a Riemann surface do not cover a disc: a point near its centre
is off all of them.  A translation of the disc carries this point to the centre, and then a small
disc about the centre is stretched until it covers the closed disc of half the radius.

## Main results

* `FurtherProofs.FloerNaturality.exists_isotopy_closedDisc`: circles are pushed off a closed disc.
* `FurtherProofs.FloerNaturality.exists_isotopy_notMem`: circles are pushed off a smaller disc.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- The points off finitely many families of circles are dense. -/
theorem dense_compl_iUnion_circles {n : ℕ} {c : Fin n → CircleFamily E}
    (h : ∀ i, IsDiagramFamily E (c i)) : Dense (⋃ i, Manifold3.circleSet (c i))ᶜ := by
  have := E.isOfType.compactSpace
  rw [compl_iUnion]
  refine dense_iInter_of_isOpen (fun i => ?_) fun i => ?_ <;>
    obtain ⟨G, hG⟩ := exists_cutFamily_of_circles (h i).isSmoothEmbedding (h i).disjoint <;>
    rw [← show G.union = Manifold3.circleSet (c i) from iUnion_congr hG]
  exacts [G.isClosed_union.isOpen_compl, G.dense_compl_union]

variable {n : ℕ} {c : Fin n → CircleFamily E}

/-- **Circles are pushed off a closed disc** by an isotopy of a larger one. -/
theorem exists_isotopy_closedDisc (M : NeckPlace E) (h : ∀ i, IsDiagramFamily E (c i)) :
    ∃ Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface,
      IsIsotopyOn {x ∈ (M.coord.coord 0).source | ‖M.coord.coord 0 x‖ ≤ 3} ∅ Φ ∧
        ∀ i k t, Φ 1 (c i k t) ∉ M.closedDisc := by
  have := E.isOfType.compactSpace
  set e := M.coord.coord 0
  obtain ⟨τ, hτ, hτ0, hτid, hτe, -⟩ := exists_discTranslation M.coord M.target
  obtain ⟨φ, r, hadd, hφ, hφid, -, hφs, hφe, -⟩ :=
    exists_stretchFlow M.coord M.target (a := 5 / 2) (b := 3) (by norm_num) (by norm_num)
      (by norm_num)
  have hφ0 : ∀ x, φ 0 x = x := fun x => (φ 0).injective
    ((hadd 0 0 x).symm.trans (congrArg (φ · x) (add_zero 0)))
  have h0 : (0 : ℂ) ∈ e.target := M.target ▸ mem_ball_self (by norm_num)
  set C := ⋃ i, Manifold3.circleSet (c i)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((h i).isSmoothEmbedding k).isEmbedding.continuous).isClosed
  -- a point near the centre off the circles goes to the centre
  obtain ⟨x, hxC, hx, hx2, hxe⟩ : ∃ x ∉ C, (∀ y ∈ e.source, ‖e y‖ < 2 →
      τ (-e x) y ∈ e.source ∧ e (τ (-e x) y) = e y + -e x) ∧ ‖e x‖ < 2 ∧ x ∈ e.source := by
    have he : Tendsto e (𝓝 (e.symm 0)) (𝓝 0) := by
      have := (e.continuousAt (e.map_target h0)).tendsto
      rwa [e.right_inv h0] at this
    exact (dense_compl_iUnion_circles h).inter_nhds_nonempty (((by simpa using he.neg :
      Tendsto (fun x => -e x) (𝓝 (e.symm 0)) (𝓝 0)).eventually hτe).and
        ((he.norm.eventually_lt_const (by simp)).and (e.open_source.mem_nhds (e.map_target h0))))
  have hxτ : τ (-e x) x = e.symm 0 := by
    obtain ⟨h1, h2⟩ := hx x hxe hx2
    rw [← e.left_inv h1, h2, add_neg_cancel]
  -- a disc about the centre off the new circles
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ y ∈ C, τ (-e x) y ∈ e.source → ε ≤ ‖e (τ (-e x) y)‖ := by
    have hD : (τ (-e x) '' C)ᶜ ∈ 𝓝 (e.symm 0) :=
      ((τ (-e x)).toHomeomorph.isClosedMap C hC).isOpen_compl.mem_nhds fun ⟨y, hy, hyx⟩ =>
        hxC ((τ (-e x)).injective (hyx.trans hxτ.symm) ▸ hy)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((e.continuousAt_symm h0).eventually hD)
    refine ⟨ε, hε, fun y hy hye => not_lt.1 fun hlt => ?_⟩
    exact h1 (by simpa using hlt) ⟨y, hy, (e.left_inv hye).symm⟩
  set t := |Real.log (ε / 3)|
  have ht : 3 * Real.exp (-t) ≤ ε := by
    have : Real.exp (-t) ≤ ε / 3 := (Real.exp_le_exp.2 (neg_abs_le _)).trans_eq
      (Real.exp_log (by positivity))
    linarith
  refine ⟨fun s => (τ ((-s : ℝ) * e x)).trans (φ (-(s * t))), ⟨?_, fun y => ?_, fun s y hy => ?_,
    fun _ _ => False.elim⟩, fun i k z hz => ?_⟩
  · refine hφ.comp (((by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(s * t)).contMDiff.comp
      contMDiff_fst).prodMk (hτ.comp (ContMDiff.prodMk ?_ contMDiff_snd)))
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const).contMDiff.comp
      contMDiff_fst
  · show φ (-(0 * t)) (τ ((-0 : ℝ) * e x) y) = y
    rw [zero_mul, neg_zero, Complex.ofReal_zero, zero_mul, hτ0, hφ0]
  · have hy' : y ∉ e.source ∨ 3 ≤ ‖e y‖ := or_iff_not_imp_left.2 fun h1 =>
      (not_le.1 fun h2 => hy ⟨not_not.1 h1, h2⟩).le
    exact (congrArg (φ _) (hτid _ y hy')).trans (hφid _ y hy')
  · have key : ∀ y, φ t y = τ (-e x) (c i k z) → ¬ (y ∈ e.source ∧ ‖e y‖ ≤ 2) := by
      rintro y hy ⟨h1, h2⟩
      have h3 := hεC (c i k z) (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_range_self z⟩⟩)
        (hy ▸ (hφs t y h1).1)
      rw [← hy, hφe t (abs_nonneg _) y h1 (by linarith), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h3
      nlinarith [Real.exp_pos (-t)]
    obtain ⟨v, hv, hvz⟩ := hz
    have hvt : v ∈ e.target := M.target ▸ closedBall_subset_ball (by norm_num) hv
    refine key (φ (-(1 * t)) (τ ((-1 : ℝ) * e x) (c i k z))) ?_ (hvz ▸ ⟨e.map_target hvt, ?_⟩)
    · rw [← hadd, one_mul, add_neg_cancel, hφ0, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
    · rw [e.right_inv hvt]
      exact mem_closedBall_zero_iff.1 hv

/-- **Circles are pushed off a disc** by an isotopy of a larger one. -/
theorem exists_isotopy_notMem {M N : NeckPlace E}
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) (h : ∀ i, IsDiagramFamily E (c i)) :
    ∃ Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface,
      IsIsotopyOn {x ∈ (M.coord.coord 0).source | ‖M.coord.coord 0 x‖ ≤ 3} ∅ Φ ∧
        ∀ i, N.Misses fun k => Φ 1 ∘ c i k :=
  let ⟨Φ, hΦ, hM⟩ := exists_isotopy_closedDisc M h
  ⟨Φ, hΦ, fun i k t ht => hM i k t (NeckPlace.source_subset_closedDisc hN ht)⟩

end FurtherProofs.FloerNaturality
