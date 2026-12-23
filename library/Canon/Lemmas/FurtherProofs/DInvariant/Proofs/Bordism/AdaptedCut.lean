import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.MorseScale
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.CutBoth
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.RegularBicollar

/-!
# Cutting at a regular level

A regular level of an adapted Morse function cuts a bordism, in any dimension, into two bordisms
with adapted Morse functions, the given one rescaled, with the same indices at the critical
points below and above the level.

## Main results

* `FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction.exists_isGluing_of_regular`
-/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold FurtherProofs.DInvariant.Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [FiniteDimensional ℝ E] in
/-- A positive multiple of a function has its index. -/
theorem morseIndexB_const_smul (g : M → ℝ) (x : M) {c : ℝ} (hc : 0 < c) :
    morseIndexB I (c • g) x = morseIndexB I g x := by
  have h : ∀ v, chartHessianB I (c • g) x v v < 0 ↔ chartHessianB I g x v v < 0 := fun v => by
    rw [chartHessianB_const_smul]
    exact ⟨fun h => by simp at h; nlinarith, fun h => by simp; nlinarith⟩
  simp only [morseIndexB, h]

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction

open _root_.BordismB _root_.BordismB.AdaptedMorseFunction

open FurtherProofs.DInvariant

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- An adapted Morse function read on a part between two of its levels, and rescaled. -/
private theorem exists_comp (F : AdaptedMorseFunction W) {M' N' : ClosedOrientedManifold m}
    {V : BordismB M' N'} {j : V.carrier → W.carrier} {α β : ℝ} (hαβ : α < β)
    (hj : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j) (hji : Injective j)
    (hin : ∀ w, F.toFun (j w) = α ↔ w ∈ V.inCollar '' {p | p.1.1 0 = 0})
    (hout : ∀ w, F.toFun (j w) = β ↔ w ∈ V.outCollar '' {p | p.1.1 0 = 0})
    (hmem : ∀ w, F.toFun (j w) ∈ Icc α β)
    (hloc : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary V.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (hend : ∀ w, w ∈ (𝓡∂ (m + 1)).boundary V.carrier →
      ¬ IsCriticalPoint (𝓡∂ (m + 1)) (F.toFun ∘ j) w) :
    ∃ F' : AdaptedMorseFunction V,
      {w | IsCriticalPoint (𝓡∂ (m + 1)) F'.toFun w} =
        j ⁻¹' ({x | IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x} ∩
          {x | F.toFun x ∈ Ioo α β}) ∧
      ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) F'.toFun w →
        morseIndexB (𝓡∂ (m + 1)) F'.toFun w = morseIndexB (𝓡∂ (m + 1)) F.toFun (j w) := by
  set c := (β - α)⁻¹
  have hc : 0 < c := inv_pos.2 (sub_pos.2 hαβ)
  set f' : V.carrier → ℝ := fun w => F.toFun (j w) + -α
  have hev : ∀ w, ∀ᶠ y in 𝓝 w, f' y = (F.toFun ∘ j) y + -α := fun w => Eventually.of_forall fun _ => rfl
  have hbd : ∀ w, w ∈ (𝓡∂ (m + 1)).boundary V.carrier ↔
      F.toFun (j w) = α ∨ F.toFun (j w) = β := fun w => by
    rw [V.boundary_eq, hin, hout]
    rfl
  have hjint : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary V.carrier →
      (𝓡∂ (m + 1)).IsInteriorPoint w := fun w hw =>
    ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
  have hcrit : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (c • f') w ↔
      IsCriticalPoint (𝓡∂ (m + 1)) F.toFun (j w) ∧ F.toFun (j w) ∈ Ioo α β := by
    intro w
    rw [isCriticalPoint_const_smul_iff hc.ne', isCriticalPoint_congr_add_const (hev w)]
    by_cases hw : w ∈ (𝓡∂ (m + 1)).boundary V.carrier
    · exact iff_of_false (hend w hw) fun h => ((hbd w).1 hw).elim h.2.1.ne' h.2.2.ne
    · rw [isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc w hw)
        ((F.contMDiff_toFun _).mdifferentiableAt (by simp)), hbd, not_or] at *
      exact ⟨fun h => ⟨h, (hmem w).1.lt_of_ne' hw.1, (hmem w).2.lt_of_ne hw.2⟩, fun h => h.1⟩
  have hnb : ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) (c • f') w →
      w ∉ (𝓡∂ (m + 1)).boundary V.carrier := fun w hw hb =>
    ((hbd w).1 hb).elim ((hcrit w).1 hw).2.1.ne' ((hcrit w).1 hw).2.2.ne
  refine ⟨{
      toFun := c • f'
      contMDiff_toFun := (contDiff_const.mul (contDiff_id.add contDiff_const)).contMDiff.comp
        (F.contMDiff_toFun.comp hj)
      preimage_zero := ?_
      preimage_one := ?_
      mem_Icc := fun w => ?_
      nondegenerate := fun w hw => ?_
      isInteriorPoint := fun w hw => hjint w (hnb w hw)
      injOn := fun x hx y hy h => hji (F.injOn ((hcrit x).1 hx).1 ((hcrit y).1 hy).1 ?_) },
    Set.ext fun w => hcrit w, fun w hw => ?_⟩
  · ext w
    rw [← hin]
    show c * (F.toFun (j w) + -α) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hc.ne', ← sub_eq_add_neg, sub_eq_zero]
  · ext w
    rw [← hout]
    show c * (F.toFun (j w) + -α) = 1 ↔ _
    rw [inv_mul_eq_one₀ (sub_pos.2 hαβ).ne']
    constructor <;> intro h <;> linarith
  · show c * (F.toFun (j w) + -α) ∈ Icc (0 : ℝ) 1
    obtain ⟨h0, h1⟩ := hmem w
    refine ⟨mul_nonneg hc.le (by linarith), ?_⟩
    rw [inv_mul_le_iff₀ (sub_pos.2 hαβ)]
    linarith
  · have hw' := hnb w hw
    rw [isNondegenerateCriticalPointB_const_smul_iff hc.ne',
      isNondegenerateCriticalPoint_congr_add_const (hjint w hw')
        (((F.contMDiff_toFun.comp hj) w).of_le (by norm_cast)) (hev w),
      isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc w hw')
        (Eventually.of_forall fun y => F.contMDiff_toFun y) (hjint w hw')
        (F.isInteriorPoint _ ((hcrit w).1 hw).1)]
    exact F.nondegenerate _ ((hcrit w).1 hw).1
  · have h' := mul_left_cancel₀ hc.ne' (show c * f' x = c * f' y from h)
    exact add_right_cancel h'
  · have hw' := hnb w hw
    show morseIndexB _ (c • f') w = _
    rw [morseIndexB_const_smul _ _ hc, morseIndex_congr_add_const (hev w),
      morseIndex_comp_of_isLocalDiffeomorphAt (hloc w hw') (F.contMDiff_toFun _)
        ((hcrit w).1 hw).1 (hjint w hw') (F.isInteriorPoint _ ((hcrit w).1 hw).1)]

/-- Near the incoming end the values are small, near the outgoing end large. -/
private theorem exists_collar_bound (F : AdaptedMorseFunction W) {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε → F.toFun (W.inCollar p) < a) ∧
      ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → 1 - a < F.toFun (W.outCollar p) := by
  have key : ∀ {L : ClosedOrientedManifold m} {c : EuclideanHalfSpace 1 × L.carrier → ℝ},
      Continuous c → (∀ y, c (halfLineMk 0, y) < a) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → c p < a := by
    intro L c hc h0
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 <|
      isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun (t : ℝ) (y : L.carrier) => c (halfLineMk t, y) < a) (x₀ := (0 : ℝ)) fun y _ =>
        ((hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
          continuous_snd)).continuousAt.eventually (eventually_lt_nhds (h0 y)))
    refine ⟨ε, hε, fun p hp => ?_⟩
    have := h (y := p.1.1 0) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ p.1.1 0 from p.1.2)]
      exact hp) p.2 (mem_univ _)
    rwa [show halfLineMk (p.1.1 0) = p.1 from halfLineMk_coord _] at this
  have hF := F.contMDiff_toFun.continuous
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, h⟩ := key (hF.comp W.continuous_inCollar) fun y => by
    rw [Function.comp_apply, show F.toFun (W.inCollar (halfLineMk 0, y)) = 0 from
      F.preimage_zero.superset ⟨_, hz, rfl⟩]
    exact ha
  obtain ⟨ε', hε', h'⟩ := key (c := fun p => 1 - F.toFun (W.outCollar p))
    (continuous_const.sub (hF.comp W.continuous_outCollar)) fun y => by
      rw [show F.toFun (W.outCollar (halfLineMk 0, y)) = 1 from
        F.preimage_one.superset ⟨_, hz, rfl⟩, sub_self]
      exact ha
  exact ⟨min ε ε', lt_min hε hε', fun p hp => h p (hp.trans_le (min_le_left _ _)), fun p hp => by
    linarith [h' p (hp.trans_le (min_le_right _ _))]⟩

/-- **Cutting at a regular level.**  A level without critical points cuts the bordism into two
with adapted Morse functions, whose critical points are those below and above it, with their
indices. -/
theorem exists_isGluing_of_regular (F : AdaptedMorseFunction W) {c : ℝ} (hc₀ : 0 < c)
    (hc₁ : c < 1) (hreg : ∀ x, F.toFun x = c → ¬ IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    ∃ (L : ClosedOrientedManifold m) (W₁ : BordismB M L) (W₂ : BordismB L N)
      (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier)
      (F₁ : AdaptedMorseFunction W₁) (F₂ : AdaptedMorseFunction W₂),
      IsGluing W₁ W₂ W j₁ j₂ ∧
      range j₁ = {x | F.toFun x ≤ c} ∧ range j₂ = {x | c ≤ F.toFun x} ∧
      {w | IsCriticalPoint (𝓡∂ (m + 1)) F₁.toFun w} =
        j₁ ⁻¹' ({x | IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x} ∩ {x | F.toFun x ∈ Ioo 0 c}) ∧
      (∀ w, IsCriticalPoint (𝓡∂ (m + 1)) F₁.toFun w →
        morseIndexB (𝓡∂ (m + 1)) F₁.toFun w = morseIndexB (𝓡∂ (m + 1)) F.toFun (j₁ w)) ∧
      {w | IsCriticalPoint (𝓡∂ (m + 1)) F₂.toFun w} =
        j₂ ⁻¹' ({x | IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x} ∩ {x | F.toFun x ∈ Ioo c 1}) ∧
      ∀ w, IsCriticalPoint (𝓡∂ (m + 1)) F₂.toFun w →
        morseIndexB (𝓡∂ (m + 1)) F₂.toFun w = morseIndexB (𝓡∂ (m + 1)) F.toFun (j₂ w) := by
  have hint₀ : ∀ x, F.toFun x ∈ Ioo (0 : ℝ) 1 → (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx => by
    refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
    have hb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hb
    rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hb'
    exact hb'.elim hx.1.ne' hx.2.ne
  obtain ⟨L, δ, β, hδ, hδ0, hδ1, hβ, hβinj, hβo, hfβ, hcover⟩ :=
    exists_bicollar_of_regular W F.contMDiff_toFun hint₀ hc₀ hc₁ hreg
  obtain ⟨ε₀, hε₀, hin₀, hout₀⟩ := F.exists_collar_bound
    (show 0 < min (c - δ) (1 - c - δ) from lt_min (by linarith) (by linarith))
  obtain ⟨W₁, W₂, j₁, j₂, hG, hj₁, hj₂, hr₁, hr₂, ⟨ε₁, hε₁, hb₁⟩, ε₂, hε₂, hb₂⟩ :=
    exists_isGluing_both_of_bicollar W β (fun x => F.toFun x - c) hδ
      (F.contMDiff_toFun.continuous.sub continuous_const) hβ hβinj hβo
      (fun p hp => by rw [hfβ p hp]; ring) hcover
      ⟨ε₀, hε₀, fun p hp => by linarith [hin₀ p hp, min_le_left (c - δ) (1 - c - δ)]⟩
      ⟨ε₀, hε₀, fun p hp => by linarith [hout₀ p hp, min_le_right (c - δ) (1 - c - δ)]⟩
  have hr₁' : range j₁ = {x | F.toFun x ≤ c} := hr₁.trans (Set.ext fun x => sub_nonpos (a := F.toFun x) (b := c))
  have hr₂' : range j₂ = {x | c ≤ F.toFun x} := hr₂.trans (Set.ext fun x => sub_nonneg (a := F.toFun x) (b := c))
  have hz : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨εi, hεi, hji⟩ := hG.exists_inCollar
  obtain ⟨εo, hεo, hjo⟩ := hG.exists_outCollar
  -- the seam
  have hseam₁ : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < min ε₁ δ →
      F.toFun (j₁ (W₁.outCollar p)) = c + -1 * p.1.1 0 := fun p hp => by
    rw [hb₁ p (hp.trans_le (min_le_left _ _)), hfβ (-(p.1.1 0), p.2)
      (by rw [abs_neg, abs_of_nonneg (show 0 ≤ p.1.1 0 from p.1.2)]
          exact hp.trans_le (min_le_right _ _)), neg_one_mul]
  have hseam₂ : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < min ε₂ δ →
      F.toFun (j₂ (W₂.inCollar p)) = c + 1 * p.1.1 0 := fun p hp => by
    rw [hb₂ p (hp.trans_le (min_le_left _ _)), hfβ (p.1.1 0, p.2)
      (by rw [abs_of_nonneg (show 0 ≤ p.1.1 0 from p.1.2)]
          exact hp.trans_le (min_le_right _ _)), one_mul]
  have hlevel : ∀ x, F.toFun x = c → ∃ y : L.carrier,
      x = j₁ (W₁.outCollar (halfLineMk 0, y)) ∧ x = j₂ (W₂.inCollar (halfLineMk 0, y)) := by
    intro x hx
    obtain ⟨w₁, hw₁⟩ : x ∈ range j₁ := by rw [hr₁']; exact hx.le
    obtain ⟨w₂, hw₂⟩ : x ∈ range j₂ := by rw [hr₂']; exact hx.ge
    obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff w₁ w₂).1 (hw₁.trans hw₂.symm)
    exact ⟨y, hw₁.symm, hw₂.symm⟩
  have hopen : ∀ ε : ℝ, ∀ {P : ClosedOrientedManifold m},
      IsOpen {q : EuclideanHalfSpace 1 × P.carrier | halfLineCoord q.1 < ε} := fun ε _ =>
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  obtain ⟨F₁, hF₁, hi₁⟩ := F.exists_comp (V := W₁) (j := j₁) hc₀ hj₁ hG.injective_left
    (fun w => ⟨fun hw => by
      obtain ⟨p, hp, hpx⟩ := F.preimage_zero.subset (show j₁ w ∈ F.toFun ⁻¹' {0} from hw)
      exact ⟨p, hp, hG.injective_left (by rw [hji p (by rw [show p.1.1 0 = 0 from hp]; exact hεi), hpx])⟩,
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hji p (by rw [show p.1.1 0 = 0 from hp]; exact hεi)]
        exact F.preimage_zero.superset ⟨p, hp, rfl⟩⟩)
    (fun w => ⟨fun hw => by
      obtain ⟨y, hy, -⟩ := hlevel _ hw
      exact ⟨_, hz, (hG.injective_left hy).symm⟩,
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hseam₁ p (by rw [show p.1.1 0 = 0 from hp]; exact lt_min hε₁ hδ),
          show p.1.1 0 = 0 from hp, mul_zero, add_zero]⟩)
    (fun w => ⟨(F.mem_Icc _).1, (show j₁ w ∈ {x | F.toFun x ≤ c} from hr₁' ▸ mem_range_self w)⟩)
    (fun w hw => hG.isLocalDiffeomorphAt_left w fun hmem =>
      hw (by rw [W₁.boundary_eq]; exact Or.inr hmem))
    (fun w hw => by
      rw [W₁.boundary_eq] at hw
      rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_left _
          (W₁.inCollar_notMem_image_outCollar p _))
          ((F.contMDiff_toFun _).mdifferentiableAt (by simp))]
        intro hc
        have hb : j₁ (W₁.inCollar p) ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
          rw [hji p (by rw [show p.1.1 0 = 0 from hp]; exact hεi), W.boundary_eq]
          exact Or.inl ⟨p, hp, rfl⟩
        exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (F.isInteriorPoint _ hc) hb
      · refine not_isCriticalPoint_of_comp_eventuallyEq (a := c) (σ := -1)
          (neg_ne_zero.2 one_ne_zero)
          ((W₁.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
        filter_upwards [(hopen (min ε₁ δ)).mem_nhds (show halfLineCoord p.1 < min ε₁ δ by
          rw [show halfLineCoord p.1 = 0 from hp]; exact lt_min hε₁ hδ)] with q hq
        exact hseam₁ q hq)
  obtain ⟨F₂, hF₂, hi₂⟩ := F.exists_comp (V := W₂) (j := j₂) hc₁ hj₂ hG.injective_right
    (fun w => ⟨fun hw => by
      obtain ⟨y, -, hy⟩ := hlevel _ hw
      exact ⟨_, hz, (hG.injective_right hy).symm⟩,
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hseam₂ p (by rw [show p.1.1 0 = 0 from hp]; exact lt_min hε₂ hδ),
          show p.1.1 0 = 0 from hp, mul_zero, add_zero]⟩)
    (fun w => ⟨fun hw => by
      obtain ⟨p, hp, hpx⟩ := F.preimage_one.subset (show j₂ w ∈ F.toFun ⁻¹' {1} from hw)
      exact ⟨p, hp, hG.injective_right (by rw [hjo p (by rw [show p.1.1 0 = 0 from hp]; exact hεo), hpx])⟩,
      fun ⟨p, hp, hpw⟩ => by
        subst hpw
        rw [hjo p (by rw [show p.1.1 0 = 0 from hp]; exact hεo)]
        exact F.preimage_one.superset ⟨p, hp, rfl⟩⟩)
    (fun w => ⟨(show j₂ w ∈ {x | c ≤ F.toFun x} from hr₂' ▸ mem_range_self w), (F.mem_Icc _).2⟩)
    (fun w hw => hG.isLocalDiffeomorphAt_right w fun hmem =>
      hw (by rw [W₂.boundary_eq]; exact Or.inl hmem))
    (fun w hw => by
      rw [W₂.boundary_eq] at hw
      rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · refine not_isCriticalPoint_of_comp_eventuallyEq (a := c) (σ := 1) one_ne_zero
          ((W₂.isLocalDiffeomorph_inCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
        filter_upwards [(hopen (min ε₂ δ)).mem_nhds (show halfLineCoord p.1 < min ε₂ δ by
          rw [show halfLineCoord p.1 = 0 from hp]; exact lt_min hε₂ hδ)] with q hq
        exact hseam₂ q hq
      · rw [isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hG.isLocalDiffeomorphAt_right _
          (W₂.outCollar_notMem_image_inCollar p _))
          ((F.contMDiff_toFun _).mdifferentiableAt (by simp))]
        intro hc
        have hb : j₂ (W₂.outCollar p) ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
          rw [hjo p (by rw [show p.1.1 0 = 0 from hp]; exact hεo), W.boundary_eq]
          exact Or.inr ⟨p, hp, rfl⟩
        exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (F.isInteriorPoint _ hc) hb)
  exact ⟨L, W₁, W₂, j₁, j₂, F₁, F₂, hG, hr₁', hr₂', hF₁, hi₁, hF₂, hi₂⟩

end FurtherProofs.DInvariant.BordismB.AdaptedMorseFunction
