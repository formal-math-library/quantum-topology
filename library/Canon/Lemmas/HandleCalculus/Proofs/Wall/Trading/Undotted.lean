/-
Presentations without dots from handle orders without saddles of index one.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation

/-!
# Presentations without dots

A handle order of a closed connected oriented four-manifold that has no saddle of index one has a
low region without holes.  The saddles of index two then stand on the ball, and the manifold is
presented by a framed link none of whose components carries a dot.

## Main results

* `HandleCalculus.Wall.exists_isDottedPresentation_empty`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle Kirby
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [CompactSpace W] {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ}

/-- A handle order without saddles of index one is changed into one that has a low region without
holes below and a low region above, and whose saddles of index two descend to the lower level. -/
theorem exists_lowBall (h : IsHandleOrder f X φ a b) (h1 : ∀ q, ¬ IsLinearZero X q 1)
    (o : Manifold.Orientation (𝓡 4) W) :
    ∃ (f' : W → ℝ) (X' : W → E4) (φ' : ℝ → W → W) (c : Fin 0 → ℂ) (ε : ℝ) (Φ : E4 → W)
      (U : Set E4) (k : ℕ) (c' : Fin k → ℂ) (ε' : ℝ) (Φ' : E4 → W) (U' : Set E4),
      IsHandleOrder f' X' φ' a b ∧ IsLowRegion o f' φ' a c ε Φ U ∧
        IsLowRegion o (fun x => -f' x) (fun t => φ' (-t)) (-b) c' ε' Φ' U' ∧
        ∀ p, IsLinearZero X' p 2 → DescendsOff f' φ' a ∅ p := by
  obtain ⟨c, ε, Y, ψ, z, hconf, hc, hY, hsub, hzero, hout, hin⟩ := exists_planarSystem 0
  obtain ⟨f₁, X₁, φ₁, Φ, U, h₁, -, -, hR₁⟩ := h.exists_isLowRegion_of_model hY hconf hc hsub
    (fun η _ => hzero η) (fun η _ p _ => hout η p) (fun p _ => hin p)
    (by simp [h1]) o
  obtain ⟨c', ε', Y', ψ', z', hconf', hc', hY', hsub', hzero', hout', hin'⟩ :=
    exists_planarSystem {q | IsLinearZero (fun x => -X₁ x) q 1}.ncard
  obtain ⟨g, V, θ, Φ', U', h₂, hiff, heq, hR'⟩ := h₁.neg.exists_isLowRegion_of_model hY' hconf' hc'
    hsub' (fun η _ => hzero' η) (fun η _ p _ => hout' η p) (fun p _ => hin' p) rfl o
  have hN : IsHandleOrder (fun x => -g x) (fun x => -V x) (fun t => θ (-t)) a b := by
    simpa using h₂.neg
  -- up to the upper level nothing has changed
  have hsame : ∀ x, f₁ x ≤ b → -g x = f₁ x ∧ -V x = X₁ x := fun x hx => by
    simp [heq x (neg_le_neg hx)]
  have hback : ∀ x, f₁ x ≤ a → ∀ t ≤ 0, θ (-t) x = φ₁ t x := fun x hx t ht => by
    have hcont : Continuous fun s => f₁ (φ₁ s x) :=
      h₁.isMorse.1.continuous.comp (h₁.isFlow.continuous.comp (Continuous.prodMk_left x))
    have hx0 : f₁ (φ₁ 0 x) < b := by
      rw [h₁.isFlow.map_zero]
      exact hx.trans_lt h₁.lt
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto 0).eventually (eventually_lt_nhds hx0))
    refine h₁.isFlow.eqOn_of_forall_eq hN.isFlow hN.isGradientLike.1 (a := t - 1) (b := δ)
      ⟨by linarith, hδ⟩ (fun s hs => (hsame _ ?_).2) ⟨by linarith, by linarith⟩
    rcases le_total s 0 with hs0 | hs0
    · exact (h₁.isGradientLike.monotone_height h₁.isFlow h₁.isMorse.1 x hs0).trans hx0.le
    · exact (hδb (by simpa [Real.dist_eq, abs_of_nonneg hs0] using hs.2)).le
  have hR := hR₁.congr h₁.isMorse.1.continuous (φ' := fun t => θ (-t)) h₁.isFlow.continuous
    h₁.isFlow.map_zero hN.isFlow.map_zero h₁.isFlow.map_add hN.isFlow.map_add hback
  -- the saddles of index two descend to the lower level
  obtain ⟨X', φ', h₃, heq₃, hdesc⟩ := hN.exists_descendsOff isClosed_empty
    ⟨∅, countable_empty, by simp, empty_subset _⟩
  have hfc := h₃.isMorse.1
  have hlo : IsFlowPairBelow (fun x => -g x) (fun x => -V x) X' (fun t => θ (-t)) φ' a :=
    ⟨hfc, hN.isGradientLike, h₃.isGradientLike, hN.isFlow, h₃.isFlow,
      fun x hx => heq₃ x fun hI => hI.1.not_ge hx⟩
  have hhi : IsFlowPairBelow g V (fun x => -X' x) θ (fun t => φ' (-t)) (-b) :=
    ⟨h₂.isMorse.1, h₂.isGradientLike, by simpa using h₃.neg.isGradientLike, h₂.isFlow,
      h₃.neg.isFlow, fun x hx => by
        simpa using congrArg Neg.neg (heq₃ x fun hI => hI.2.not_ge (le_neg_of_le_neg hx))⟩
  have hR'' := hR'.congr h₂.isMorse.1.continuous (φ' := fun t => φ' (-t)) h₂.isFlow.continuous
    h₂.isFlow.map_zero h₃.neg.isFlow.map_zero h₂.isFlow.map_add h₃.neg.isFlow.map_add
    fun x hx t ht => hhi.flow_eq hx ht
  refine ⟨fun x => -g x, X', φ', c, ε, Φ, U, _, c', ε', Φ', U', h₃, ?_, by simpa using hR'',
    hdesc⟩
  refine IsLowRegion.congr (φ := fun t => θ (-t))
    { hR with below := fun q hq => ?_, backward := fun η hη x hx => hR.backward η hη x ?_ }
    hfc.continuous hN.isFlow.continuous hN.isFlow.map_zero h₃.isFlow.map_zero hN.isFlow.map_add
    h₃.isFlow.map_add fun x hx t ht => hlo.flow_eq hx ht
  · have := hR.below q hq
    simp only [(hsame (Φ q) (by linarith [h₁.lt])).1, this]
  · rcases le_or_gt (f₁ x) b with hb | hb
    · rwa [(hsame x hb).1] at hx
    · exact absurd hx (not_le.2 (lt_trans h₁.lt (lt_neg_of_lt_neg ((hiff x).2 (neg_lt_neg hb)))))

/-- A closed connected oriented four-manifold with a handle order without saddles of index one is
presented by a framed link without dots. -/
theorem exists_isDottedPresentation_empty (h : IsHandleOrder f X φ a b)
    (h1 : ∀ q, ¬ IsLinearZero X q 1) (o : Manifold.Orientation (𝓡 4) W) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) n),
      IsDottedPresentation L ∅ W o := by
  obtain ⟨f₁, X₁, φ₁, c, ε, Φ, U, k', c', ε', Φ', U', h₁, hR, hR', hdesc⟩ := exists_lowBall h h1 o
  obtain ⟨m, B, hbox, hdisj, hcen, -, hside, honce, -, -⟩ :=
    h₁.exists_boxes o.toOther isClosed_empty hdesc
  have hB : IsBoxSystem f₁ X₁ φ₁ a B :=
    ⟨hbox, hdisj, hcen, fun j u w hu hw => (hside j u w hu hw).imp fun t ht => ht.1,
      fun i j p p' e₁ e₂ e₃ e₄ =>
        honce i j p (mem_closedSide.2 ⟨e₁, e₂⟩) p' (mem_closedSide.2 ⟨e₃, e₄⟩)⟩
  obtain ⟨δ, ρ, hC⟩ := hB.exists_columns h₁ hR fun _ _ _ _ _ _ _ _ _ i => i.elim0
  have hδ := hC.radius_pos
  have hr : 0 < δ / 2 := half_pos hδ
  have hrlt : δ / 2 * √2 < δ := by nlinarith [Real.sqrt_two_lt_three_halves]
  obtain ⟨eA, hA⟩ : ∃ e, Manifold.IsShiftRegion (𝓡 4) φ₁ (Φ' '' openSqueezedHollow c' ε' 1) e := by
    simpa using hR'.exists_isShiftRegion h₁.neg.isFlow.contMDiff h₁.neg.isFlow.map_zero
      h₁.neg.isFlow.map_add
  obtain ⟨eB, hB'⟩ := hC.exists_isShiftRegion h₁ hR hB hr (half_lt_self hδ)
  obtain ⟨L, T, -, hlk, hT⟩ := hC.exists_tubes h₁ hR hB hr hrlt
  set e : Fin m ↪ Fin (0 + m) := ⟨Fin.natAdd 0, Fin.natAdd_injective m 0⟩ with he
  have hall : ∀ i : Fin (0 + m), ∃ j, e j = i :=
    fun i => ⟨⟨i, by omega⟩, Fin.ext (by simp [he])⟩
  set cT : Fin (0 + m) → ℂ := fun _ => 0
  have hcd : cT '' ∅ = range c := by simp [range_eq_empty]
  have hfoot : ∀ j (x : Circle) (z : closedBall (0 : ℂ) 1),
      Φ (attachingMap T (e j) (x, z) : E4) = boxExtend φ₁ (B j)
        (rayPoint (columnRadius φ₁ Φ c ε (B j) ρ ((x : ℂ), columnDisc (δ / 2) z))
          ((x : ℂ), columnDisc (δ / 2) z)) := fun j x z => by
    have hw : ‖columnDisc (δ / 2) z‖ ≤ δ := (norm_columnDisc_lt hr _).le.trans hrlt.le
    show Φ (T (Fin.natAdd 0 j) (Complex.arg (x : ℂ), (z : ℂ)) : E4) = _
    rw [hT, footArg, Circle.exp_arg]
    exact (hC.columnFoot_spec h₁ hR hB j x.coe_ne_zero hw).2.2.2.2
  obtain ⟨ψ, hψ, hψr, hψb, hψball, hψh⟩ := hC.exists_handlebody h₁ hR hB hr hrlt.le
    (fun j => attachingMap T (e j)) (fun j => continuous_attachingMap T (e j))
    (fun j p => hcd ▸ attachingMap_mem_hollowBall (c := cT) (ε := ε) T
      (fun i hi => absurd hi (notMem_empty i)) (notMem_empty _) p) hfoot
  obtain ⟨χ, hχ, hχu, hχi, hχb, hχs⟩ :=
    hC.exists_closingPiece h₁ hR hB hr (half_le_self hδ.le) hR' hA hB'
  have hU : hollowBall (range c) ε ⊆ U := squeezedHollow_one.symm.subset.trans hR.hollow_subset
  refine ⟨0 + m, L, IsDottedPresentation.of_closed ⟨T, cT, ε, m, e, range c', ε', ?_⟩⟩
  rw [hcd]
  exact ⟨hR.config, hR'.config, by simpa [Set.eq_univ_iff_forall] using hall,
    fun i hi => absurd hi (notMem_empty i),
    fun i _ => by
      obtain ⟨j, rfl⟩ := hall i
      exact hlk j,
    ψ, χ, Φ, fun j => handleMap φ₁ Φ c ε (B j) ρ (δ / 2), hψ, hχ, by rw [hψr]; exact hχu,
    by rw [hψr, hχi]; exact hψb.symm, by rw [hψr, hχi]; exact hχb.symm, hψball,
    fun p hp => (hR.localDiffeo p (hU hp)).contMDiffAt,
    fun p hp => hR.oriented p (hU hp), hψh,
    fun j q hq => hC.contMDiffAt_handleMap h₁ hB hr hrlt.le j (mem_closedBall_zero_iff.1 hq.1),
    fun j q hq => hC.bijective_mfderiv_handleMap h₁ hB hr hrlt.le j
      (mem_closedBall_zero_iff.1 hq.1),
    hχs⟩

end HandleCalculus.Wall

end
