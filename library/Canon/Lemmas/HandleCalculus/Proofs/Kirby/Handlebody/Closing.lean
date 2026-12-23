/-
The piece that closes a dotted diagram: a rounded hollow ball below a planar flow.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.PlanarSystem
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.RoundedFlow

/-!
# The closing piece

For every `k` there are `k` discs, a flow on four-space that leaves their hollow ball through its
boundary, and inside the hollow ball a rounded copy of the model of genus `k`, crossed outwards by
the flow, into which some time of the flow carries the whole hollow ball.

## Main results

* `HandleCalculus.exists_closingPiece`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace HandleCalculus

namespace ClosingPiece

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}

/-- With no squeezing the stretched square is the square of the norm. -/
theorem stretchSq_one (p : E4) : Kirby.stretchSq 1 p = ‖p‖ ^ 2 := by
  rw [Kirby.stretchSq, one_pow, div_one, Kirby.norm_sq_eq_add]

/-- The frontier of a hollow ball is its hollow sphere. -/
theorem frontier_hollowBall (hε : 0 < ε) :
    frontier (Kirby.hollowBall (range c) ε) = Kirby.hollowSphere (range c) ε := by
  have hcl : IsClosed (Kirby.hollowBall (range c) ε) :=
    (Kirby.isCompact_hollowBall (range c) ε).isClosed
  rw [hcl.frontier_eq]
  ext p
  rw [← Kirby.squeezedHollow_one, Kirby.interior_squeezedHollow hε, Kirby.squeezedHollow_one]
  constructor
  · rintro ⟨hp, hno⟩
    refine ⟨hp, ?_⟩
    by_contra! h
    refine hno ⟨?_, fun i => ?_⟩
    · rw [stretchSq_one]
      exact pow_lt_one₀ (norm_nonneg p) (hp.1.lt_of_ne h.1) two_ne_zero
    · exact (hp.2 _ (mem_range_self i)).lt_of_ne (h.2 _ (mem_range_self i)).symm
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun hin => ?_⟩
    rcases h with h | ⟨a, ⟨i, rfl⟩, hi⟩
    · have := hin.1
      rw [stretchSq_one, h, one_pow] at this
      exact lt_irrefl _ this
    · exact (hin.2 i).ne' hi

end ClosingPiece

open ClosingPiece in
/-- There are discs, a flow and a rounded copy of the model inside their hollow ball such that
the flow crosses both outwards and carries the hollow ball into the copy. -/
theorem exists_closingPiece (k : ℕ) :
    ∃ (S : Set ℂ) (ε : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (R : Set (EuclideanSpace ℝ (Fin 4))),
      Kirby.IsDotConfiguration S ε ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ s t x, ψ (s + t) x = ψ s (ψ t x)) ∧
      IsCompact R ∧ IsConnected R ∧ IsOutwardDomain (𝓡 4) ψ R ∧
      R ⊆ Kirby.hollowBall S ε ∧
      (∀ t < 0, MapsTo (ψ t) (Kirby.hollowBall S ε) (interior (Kirby.hollowBall S ε))) ∧
      (∃ T, MapsTo (ψ T) (Kirby.hollowBall S ε) R) ∧
      frontier (Kirby.hollowBall S ε) = Kirby.hollowSphere S ε ∧
      IsConnected (frontier R) ∧
      Nonempty (↥(frontier R) ≃ₜ ↥(frontier (Trisection.model k))) := by
  obtain ⟨c, ε, Y, ψ, z, hconf, hinj, hY, hsub, hzero, hout, hin⟩ := Kirby.exists_planarSystem k
  have hε : 0 < ε := hconf.2.1
  obtain ⟨hψ, h0, hadd, -⟩ := hY.isFlow
  obtain ⟨ℓ, hℓ, hpos, hball, hneg⟩ := Trisect.exists_rounded_outward hconf hinj
    (contMDiff_vectorSpace_iff_contDiff.1 hY.contMDiff_field).continuous hY.isFlow hout hin
  set g : EuclideanSpace ℝ (Fin 4) → ℝ := Rounded.height c ε ℓ
  have hg : ContDiff ℝ ∞ g := Rounded.contDiff_height c ε ℓ
  have hR : IsOutwardDomain (𝓡 4) ψ {p | g p ≤ 0} :=
    Trisect.isOutwardDomain_sublevel hg.contMDiff hpos
  -- the model's copy
  obtain ⟨Ψ, hΨ, -⟩ := Rounded.exists_diffeomorph hε hinj
    (fun i => hconf.2.2.1 _ (mem_range_self i))
    (fun i j hij => hconf.2.2.2 _ (mem_range_self i) _ (mem_range_self j) fun e => hij (hinj e)) hℓ
  have hfr : frontier {p | g p ≤ 0} = Ψ.toHomeomorph '' frontier (Trisection.model k) := by
    rw [Homeomorph.image_frontier]
    exact congrArg frontier hΨ.symm
  -- each smooth piece of the boundary of the hollow ball is crossed outwards
  have hsphere : IsOutwardDomain (𝓡 4) ψ
      {p : EuclideanSpace ℝ (Fin 4) | ‖p‖ ^ 2 - 1 ≤ 0} :=
    Trisect.isOutwardDomain_sublevel ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff
      fun x hx => by
        obtain ⟨d, hd, hder⟩ := hout 1 x (by rw [stretchSq_one]; exact sub_eq_zero.1 hx)
        simp only [stretchSq_one] at hder
        exact ⟨d, hd, hder.sub_const 1⟩
  have hhole : ∀ i, IsOutwardDomain (𝓡 4) ψ {p : EuclideanSpace ℝ (Fin 4) |
      ε ^ 2 - ‖Kirby.secondCoord p - c i‖ ^ 2 ≤ 0} := fun i =>
    Trisect.isOutwardDomain_sublevel (contDiff_const.sub
      ((Rounded.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ)).contMDiff fun x hx => by
        obtain ⟨d, hd, hder⟩ := hin x i
          ((pow_left_inj₀ (norm_nonneg _) hε.le two_ne_zero).1 (sub_eq_zero.1 hx).symm)
        exact ⟨-d, neg_pos.2 hd, hder.const_sub (ε ^ 2)⟩
  have hdecomp : Kirby.hollowBall (range c) ε =
      {p : EuclideanSpace ℝ (Fin 4) | ‖p‖ ^ 2 - 1 ≤ 0} ∩
        ⋂ i, {p | ε ^ 2 - ‖Kirby.secondCoord p - c i‖ ^ 2 ≤ 0} := by
    ext p
    simp only [Kirby.hollowBall, forall_mem_range, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      sub_nonpos, sq_le_one_iff₀ (norm_nonneg p),
      pow_le_pow_iff_left₀ hε.le (norm_nonneg _) two_ne_zero]
  -- the hollow ball is absorbed
  have hopen : IsOpen {p | g p < 0} := isOpen_lt hg.continuous continuous_const
  have habs : ∀ x ∈ Kirby.hollowBall (range c) ε,
      ∃ n : ℕ, ψ (-n) x ∈ interior {p | g p ≤ 0} := by
    intro x hx
    rw [← Kirby.squeezedHollow_one] at hx
    have hev : ∀ᶠ t in atBot, ψ t x ∈ {p | g p < 0} := by
      rcases hsub hx with h | ⟨u, h⟩
      · exact h.eventually (hopen.mem_nhds (hneg _ fun η => (hzero η).1))
      · exact h.eventually (hopen.mem_nhds (hneg _ fun η => (hzero η).2 u))
    obtain ⟨n, hn⟩ :=
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually hev).exists
    exact ⟨n, interior_maximal (fun p (hp : g p < 0) => hp.le) hopen hn⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Kirby.hollowBall (range c) ε ⊆
      {x | ψ (-N) x ∈ interior {p | g p ≤ 0}} := by
    refine (Kirby.isCompact_hollowBall (range c) ε).elim_directed_cover
      (fun n : ℕ => {x | ψ (-n) x ∈ interior {p | g p ≤ 0}})
      (fun n => isOpen_interior.preimage (hY.isFlow.contMDiff_time _).continuous)
      (fun x hx => mem_iUnion.2 (habs x hx)) ?_
    refine (monotone_nat_of_le_succ fun n x (hx : ψ (-n) x ∈ interior _) => ?_).directed_le
    exact hR.flow_mem_interior_of_lt hψ h0 hadd (interior_subset hx)
      (neg_lt_neg (Nat.cast_lt.2 n.lt_succ_self))
  have hsubR : {p | g p ≤ 0} ⊆ Kirby.hollowBall (range c) ε := fun p hp =>
    Kirby.squeezedHollow_one.subset (hball p hp)
  refine ⟨range c, ε, ψ, {p | g p ≤ 0}, hconf, hψ, h0, hadd,
    (Kirby.isCompact_hollowBall (range c) ε).of_isClosed_subset hR.isClosed hsubR, ?_, hR,
    hsubR, fun t ht x hx => ?_, ⟨-N, fun x hx => interior_subset (s := {p | g p ≤ 0}) (hN hx)⟩,
    frontier_hollowBall hε, ?_, ⟨?_⟩⟩
  · exact hΨ ▸ ((Model.isPathConnected_model k).isConnected.image _
      Ψ.toHomeomorph.continuous.continuousOn)
  · rw [hdecomp, interior_inter, interior_iInter_of_finite]
    rw [hdecomp] at hx
    exact ⟨hsphere.flow_mem_interior hψ h0 hadd hx.1 ht, mem_iInter.2 fun i =>
      (hhole i).flow_mem_interior hψ h0 hadd (mem_iInter.1 hx.2 i) ht⟩
  · rw [hfr]
    exact (Model.isPathConnected_frontier k).isConnected.image _
      Ψ.toHomeomorph.continuous.continuousOn
  · exact (Homeomorph.setCongr hfr).trans
      (Ψ.toHomeomorph.image (frontier (Trisection.model k))).symm

end HandleCalculus

end
