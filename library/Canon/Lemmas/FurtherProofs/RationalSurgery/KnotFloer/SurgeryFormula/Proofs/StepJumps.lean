/-
The jumps of a domain of two steps along the segments of the band of the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedPassages

/-!
# Jumps of the domains of two steps

A multi-periodic domain of the quadruple of two steps jumps by one number across each of the two
curves at the meridian.  In a row, a height at which the strands of both curves lie in the slots
above a radius, a horizontal segment counts the strands below its end; a segment at a generic
angle between two rows counts the strands that descend across it.  With the order of the pair at
the ends of its first interval, signs of the domain between the strands of the pair then force
both jumps to vanish.

## Main definitions

* `KnotFloer.SurgeryFormula.IsStepRow`: the strands of two curves in the slots above a radius.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.exists_hasJump_curves`: the two jumps.
* `KnotFloer.SurgeryFormula.IsStepSystem.row_sub_eq`, `row_top_sub`: along a row.
* `KnotFloer.SurgeryFormula.IsStepSystem.vertical_sub`: between two rows.
* `KnotFloer.SurgeryFormula.IsStepSystem.row_pair_nonneg`, `jumps_eq_zero_of_orders`: the signs at
  the pair.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *A row of two curves*: at the height `θ` the strands `j + c'` and `j + c` are in the slot `j`
above `B`, just above the radius `A`, a half turn multiple from `s₀`. -/
structure IsStepRow (q : ℕ) (ε η s₀ : ℝ) (L' L : ℤ → ℝ → ℝ) (c' c : ℤ) (A B θ : ℝ) : Prop where
  /-- The radius. -/
  radius : ∃ k : ℤ, A = s₀ + k * π
  /-- The slots have a width. -/
  width : 0 < ε
  /-- They are above the radius. -/
  lt : A < B
  /-- They are within the gap. -/
  lt_gap : B + ε * q < A + η
  /-- They are less than a turn above it. -/
  lt_turn : B + ε * q < A + 2 * π
  /-- The strands of the first curve. -/
  cell' : ∀ j, L' (j + c') θ - slotLevel q ε j ∈ Ico B (B + ε)
  /-- The strands of the second curve. -/
  cell : ∀ j, L (j + c) θ - slotLevel q ε j ∈ Ico B (B + ε)

/-- A value in a slot above `B`: below a turn down, in the slot, or above a turn up. -/
theorem slot_cases {q : ℕ} (hq : 0 < q) {ε B y : ℝ} (hε : 0 < ε) {j : ℤ}
    (hy : y - slotLevel q ε j ∈ Ico B (B + ε)) :
    (j < 0 → y < B + ε * q - 2 * π) ∧ ((q : ℤ) ≤ j → B + 2 * π ≤ y) ∧ (0 ≤ j → B ≤ y) ∧
      (0 ≤ j → j < q → B + ε * j ≤ y ∧ y < B + ε * j + ε) := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := slotLevel_mem hq hε j
  have h3 : slotLevel q ε j + ε ≤ 2 * π * (j / q : ℤ) + ε * q := by
    rw [slotLevel]
    have : ((j % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos j hqz
    nlinarith
  have hlow : 0 ≤ j → B ≤ y := fun hj => by
    have : (0 : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast Int.ediv_nonneg hj hqz.le
    nlinarith [hy.1, Real.pi_pos]
  refine ⟨fun hj => ?_, fun hj => ?_, hlow, fun hj hjq => ?_⟩
  · have : ((j / q : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos hj hqz)
    nlinarith [hy.2, Real.pi_pos]
  · have : (1 : ℝ) ≤ (j / q : ℤ) := by
      exact_mod_cast (Int.le_ediv_iff_mul_le hqz).2 (by linarith)
    nlinarith [hy.1, Real.pi_pos]
  · have e : slotLevel q ε j = ε * j := by
      simpa using IsMiddleCluster.slotLevel_residue (ε := ε) hj hjq
    rw [e] at hy
    constructor <;> linarith [hy.1, hy.2]

namespace IsStepRow

variable {q : ℕ} {ε η s₀ A B θ : ℝ} {L' L : ℤ → ℝ → ℝ} {c' c : ℤ}
  (R : IsStepRow q ε η s₀ L' L c' c A B θ)

include R

/-- The slots of one turn are shorter than the turn. -/
theorem width_le : ε * q ≤ 2 * π := by linarith [R.lt, R.lt_turn]

/-- The strand in the slot `j` meets the turn above the radius only for `0 ≤ j < q`. -/
theorem index_mem (hq : 0 < q) {y : ℝ} {j : ℤ} (hy : y - slotLevel q ε j ∈ Ico B (B + ε))
    (h : y ∈ Ico A (A + 2 * π)) : 0 ≤ j ∧ j < q := by
  obtain ⟨h1, h2, -, -⟩ := slot_cases hq R.width hy
  constructor <;> by_contra! hc
  · linarith [h1 hc, h.1, R.lt_turn]
  · linarith [h2 hc, h.2, R.lt]

end IsStepRow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

omit [RiemannSurface S] in
/-- A point of the band off the strands of a curve is off its family of small waves. -/
theorem IsFractionalSystem.band_notMem_wave {b₀ : ℝ} {L₀ : ℤ → ℝ → ℝ} {g : Circle → S} {u : ℝ × ℝ}
    (E : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b₀ η L₀ g) (hu : |u.1| + |u.2| ≤ 1 / 4)
    {s θ : ℝ} (hθ : |θ| ≤ 3 / 4) (hs : ∀ j, s ≠ L₀ j θ) :
    F.band F.μ (s, θ) ∉ circleSet (waveFamily F u g) := by
  intro hm
  obtain ⟨k, w, hw⟩ := mem_iUnion.1 hm
  rcases eq_or_ne k F.μ with rfl | hk
  · rw [waveFamily_self] at hw
    obtain ⟨j, hj⟩ := (E.curve.band_mem_middle_iff E.strands E.frame E.injective hθ).1 ⟨w, hw⟩
    exact hs j hj
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    rw [waveFamily_exp u g hk] at hw
    exact hk (F.band_disjoint k F.μ _ _
      (((abs_wave_le u x).trans hu).trans_lt (by norm_num)) (hθ.trans_lt (by norm_num)) hw)

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)

include D

omit [RiemannSurface S] in
/-- Two strands of the two curves differ outside the two intervals of the pair. -/
theorem strands_ne {θ : ℝ} (hθ : θ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂) (i j : ℤ) : L' j θ ≠ L i θ :=
  fun e => hθ (D.pair.meet i j θ e).2.2

omit [RiemannSurface S] in
/-- **A point of the band off the levels and both rows of strands is off the families.** -/
theorem band_notMem_families {s θ : ℝ} (hθ : |θ| ≤ 3 / 4) (h0 : θ ≠ 0)
    (hlev : ∀ i, s ∉ F.level F.μ i) (h' : ∀ j, s ≠ L' j θ) (h : ∀ j, s ≠ L j θ) (i : Fin 4) :
    F.band F.μ (s, θ) ∉ circleSet (stepFamilies F v' v γ' γ i) := by
  have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  fin_cases i
  · intro hm
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact hlev k (((F.isRadial F.μ).mem_iff k (s, θ) hθ1).1 hk)
  · exact D.upper.band_notMem_wave D.waves.small' hθ h'
  · exact D.lower.band_notMem_wave D.waves.small hθ h
  · exact F.band_notMem_core (j := F.μ) (p := (s, θ)) hθ1 h0

variable [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)} {f : S → ℤ}
  (hf : (D.quadruple x hx).IsMultiPeriodicDomain f)

include hf

/-- A multi-periodic domain is constant on the regions of the four families. -/
theorem apply_eq_of_mem_component :
    ∀ u ∈ (⋃ i, circleSet (stepFamilies F v' v γ' γ i))ᶜ,
      ∀ w ∈ connectedComponentIn (⋃ i, circleSet (stepFamilies F v' v γ' γ i))ᶜ u,
        f w = f u := by
  have hset : (univ \ ((⋃ k, range ((D.quadruple x hx).curve 0 k)) ∪
      ⋃ j ∈ {j : Fin 4 | j ≠ 0}, ⋃ k, range ((D.quadruple x hx).curve j k))) =
      (⋃ i, circleSet (stepFamilies F v' v γ' γ i))ᶜ := by
    ext u
    refine ⟨fun hu hm => ?_, fun hu => ⟨trivial, fun hm => hu ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i 0 with rfl | hne
      exacts [hu.2 (Or.inl hi), hu.2 (Or.inr (mem_biUnion hne hi))]
    · rcases hm with hm | hm
      · exact mem_iUnion.2 ⟨0, hm⟩
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hm
        exact mem_iUnion.2 ⟨i, hi⟩
  intro u hu w hw
  exact (hf 0).1 u (hset ▸ hu) w (hset ▸ hw)

/-- One jump along a member of a family. -/
theorem exists_hasJump (i : Fin 4) (k : Fin (t + 1)) :
    ∃ M : ℤ, ∀ y, stepFamilies F v' v γ' γ i k (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (stepFamilies F v' v γ' γ j) →
      HasJump f (stepFamilies F v' v γ' γ i k) y M := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  refine exists_hasJump_of_isSplit (D.isCurveFamily i)
    ((toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((D.isCurveFamily j).continuous k)).isClosed) ?_ (hf.isSplit i) k
  rw [inter_iUnion₂]
  exact (toFinite _).biUnion fun l hl => (D.quadruple x hx).finite_inter (Ne.symm hl)

/-- **One jump on each of the two curves at the meridian.** -/
theorem exists_hasJump_curves : ∃ k' k : ℤ,
    (∀ y, γ' (Circle.exp y) ∉
        ⋃ j ∈ {j : Fin 4 | j ≠ 1}, circleSet (stepFamilies F v' v γ' γ j) →
      HasJump f γ' y k') ∧
    ∀ y, γ (Circle.exp y) ∉ ⋃ j ∈ {j : Fin 4 | j ≠ 2}, circleSet (stepFamilies F v' v γ' γ j) →
      HasJump f γ y k := by
  obtain ⟨k', hk'⟩ := D.exists_hasJump hf 1 F.μ
  obtain ⟨k, hk⟩ := D.exists_hasJump hf 2 F.μ
  have e' : stepFamilies F v' v γ' γ 1 F.μ = γ' := waveFamily_self v' γ'
  have e : stepFamilies F v' v γ' γ 2 F.μ = γ := waveFamily_self v γ
  rw [e'] at hk'
  rw [e] at hk
  exact ⟨k', k, hk', hk⟩

/-- The jump at a strand along a direction to its right. -/
private theorem eventually_sub {i : Fin 4} {b₀ : ℝ} {L₀ : ℤ → ℝ → ℝ} {g : Circle → S}
    (E : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b₀ η L₀ g)
    (hi : stepFamilies F v' v γ' γ i F.μ = g) {M : ℤ}
    (hM : ∀ y, g (Circle.exp y) ∉
      ⋃ j ∈ {j : Fin 4 | j ≠ i}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f g y M)
    {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (hoff : ∀ l, l ≠ i → F.band F.μ (L₀ j θ, θ) ∉ circleSet (stepFamilies F v' v γ' γ l))
    {e : ℝ × ℝ} (he : 0 < e.1 - deriv (L₀ j) θ * e.2) :
    ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (L₀ j θ + τ * e.1, θ + τ * e.2)) -
      f (F.band F.μ (L₀ j θ - τ * e.1, θ - τ * e.2)) = M := by
  have hpt := E.apply_strandParam j hθ.le
  refine E.eventually_sub_eq_dir (D.isCurveFamily i) hi D.isClosed_families
    (D.apply_eq_of_mem_component hf) hθ (hM _ ?_) ?_ he
  · rw [show Circle.exp ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q) =
      strandParam a₀ δ₀ q N j θ from rfl, hpt]
    rintro hm
    obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
    exact hoff l hl hm
  have hmem : F.band F.μ (L₀ j θ, θ) ∈ range (stepFamilies F v' v γ' γ i F.μ) :=
    hi ▸ ⟨_, hpt⟩
  have h : ∀ᶠ y in 𝓝 (F.band F.μ (L₀ j θ, θ)), ∀ l k, (l ≠ i ∨ k ≠ F.μ) →
      y ∉ range (stepFamilies F v' v γ' γ l k) := by
    refine eventually_all.2 fun l => eventually_all.2 fun k => ?_
    by_cases hlk : l ≠ i ∨ k ≠ F.μ
    · have hy : F.band F.μ (L₀ j θ, θ) ∉ range (stepFamilies F v' v γ' γ l k) := by
        rcases eq_or_ne l i with rfl | hl
        · exact fun hm => disjoint_left.1
            ((D.isCurveFamily l).disjoint (hlk.resolve_left fun h => h rfl)) hm hmem
        · exact fun hm => hoff l hl (mem_iUnion.2 ⟨k, hm⟩)
      filter_upwards [(isCompact_range ((D.isCurveFamily l).continuous k)).isClosed.isOpen_compl
        |>.mem_nhds hy] with z hz _
      exact hz
    · exact Eventually.of_forall fun z h => absurd h hlk
  filter_upwards [h] with y hy hyC
  obtain ⟨l, hl⟩ := mem_iUnion.1 hyC
  obtain ⟨k, hk⟩ := mem_iUnion.1 hl
  by_cases hlk : l ≠ i ∨ k ≠ F.μ
  · exact absurd hk (hy l k hlk)
  · push Not at hlk
    rwa [hlk.1, hlk.2, hi] at hk

variable {k' k : ℤ}
  (hk' : ∀ y, γ' (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 1}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ' y k')
  (hk : ∀ y, γ (Circle.exp y) ∉
    ⋃ j ∈ {j : Fin 4 | j ≠ 2}, circleSet (stepFamilies F v' v γ' γ j) → HasJump f γ y k)

include hk' in
/-- The jump at a strand of the upper curve off the levels and the other curve. -/
theorem eventually_sub_upper {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (h0 : θ ≠ 0)
    (hlev : ∀ i, L' j θ ∉ F.level F.μ i) (hne : ∀ i, L' j θ ≠ L i θ) {e : ℝ × ℝ}
    (he : 0 < e.1 - deriv (L' j) θ * e.2) :
    ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (L' j θ + τ * e.1, θ + τ * e.2)) -
      f (F.band F.μ (L' j θ - τ * e.1, θ - τ * e.2)) = k' := by
  refine D.eventually_sub hf (i := 1) D.upper (waveFamily_self v' γ') hk' hθ (fun l hl => ?_) he
  have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
  fin_cases l
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hlev i (((F.isRadial F.μ).mem_iff i (_, θ) hθ1).1 hi)
  · exact absurd rfl hl
  · exact D.lower.band_notMem_wave D.waves.small hθ.le hne
  · exact F.band_notMem_core (j := F.μ) (p := (_, θ)) hθ1 h0

include hk in
/-- The jump at a strand of the lower curve off the levels and the other curve. -/
theorem eventually_sub_lower {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (h0 : θ ≠ 0)
    (hlev : ∀ i, L j θ ∉ F.level F.μ i) (hne : ∀ i, L j θ ≠ L' i θ) {e : ℝ × ℝ}
    (he : 0 < e.1 - deriv (L j) θ * e.2) :
    ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (L j θ + τ * e.1, θ + τ * e.2)) -
      f (F.band F.μ (L j θ - τ * e.1, θ - τ * e.2)) = k := by
  refine D.eventually_sub hf (i := 2) D.lower (waveFamily_self v γ) hk hθ (fun l hl => ?_) he
  have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
  fin_cases l
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hlev i (((F.isRadial F.μ).mem_iff i (_, θ) hθ1).1 hi)
  · exact D.upper.band_notMem_wave D.waves.small' hθ.le hne
  · exact absurd rfl hl
  · exact F.band_notMem_core (j := F.μ) (p := (_, θ)) hθ1 h0

include hk' hk

section Row

variable {c' c : ℤ} {A B θ : ℝ} (R : IsStepRow q ε η F.s₀ L' L c' c A B θ)

include R

omit hf hk' hk [Nonempty S] [RiemannSurface S] in
/-- The segment of a row above its radius meets no lower circle. -/
theorem row_off_level {s : ℝ} (h1 : A ≤ s) (h2 : s < A + η) (i : Fin (t + 1)) :
    s ∉ F.level F.μ i := fun h => by
  obtain ⟨l, hl⟩ := R.radius
  have := D.upper.gap.level i s h l
  rw [← hl, abs_of_nonneg (by linarith)] at this
  linarith

/-- **Along a row** the domain counts the strands below the end. -/
theorem row_sub_eq (hθ : |θ| < 3 / 4) (h0 : θ ≠ 0) (hpair : θ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂) {s : ℝ}
    (h1 : A ≤ s) (h2 : s < A + η) (h3 : s < A + 2 * π)
    (hs : ∀ j, s ≠ L' j θ ∧ s ≠ L j θ) :
    f (F.band F.μ (s, θ)) - f (F.band F.μ (A, θ)) =
      ∑ i : Fin q, ((if L' ((i : ℕ) + c') θ < s then k' else 0) +
        if L ((i : ℕ) + c) θ < s then k else 0) := by
  classical
  have hq := D.upper.strands.pos
  have hne := fun i j => D.strands_ne hpair i j
  set e : Fin q ⊕ Fin q → ℝ :=
    Sum.elim (fun i => L' ((i : ℕ) + c') θ) fun i => L ((i : ℕ) + c) θ with he
  have hinj : Injective e := by
    rintro (i | i) (i' | i') h <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h
    · have := (D.upper.strands.strictMono θ).injective h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact absurd h (hne _ _)
    · exact absurd h.symm (hne _ _)
    · have := (D.lower.strands.strictMono θ).injective h
      exact congrArg Sum.inr (Fin.ext (by omega))
  set J : ℝ → ℤ := Function.extend e (Sum.elim (fun _ => k') fun _ => k) 0 with hJ
  have hJe : ∀ z, J (e z) = Sum.elim (fun _ => k') (fun _ => k) z :=
    fun z => hinj.extend_apply _ _ z
  have key := sub_eq_sum_jumps (f := fun y => f (F.band F.μ (y, θ))) (J := J)
    (({z | e z < s} : Finset (Fin q ⊕ Fin q)).image e) h1 ?_ ?_ ?_
  · rw [key, Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_filter, Fintype.sum_sum_type,
      Finset.sum_add_distrib]
    simp only [hJe]
    simp only [he, Sum.elim_inl, Sum.elim_inr]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨R.lt.trans_le ?_, (Finset.mem_filter.1 hz).2⟩
    rcases z with i | i
    exacts [(slot_cases hq R.width (R.cell' _)).2.2.1 (by omega),
      (slot_cases hq R.width (R.cell _)).2.2.1 (by omega)]
  · intro u w hu huw hw hfree
    refine (Plus.eq_of_isPreconnected (D.apply_eq_of_mem_component hf)
      ((isPreconnected_Icc (a := u) (b := w)).image (fun y => F.band F.μ (y, θ))
        (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
      ⟨u, left_mem_Icc.2 huw, rfl⟩ ⟨w, right_mem_Icc.2 huw, rfl⟩).symm
    rintro _ ⟨y, hy, rfl⟩ hm
    have hy1 : A ≤ y := hu.trans hy.1
    have hy2 : y ≤ s := hy.2.trans hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    refine D.band_notMem_families hθ.le h0 (D.row_off_level R hy1 (hy2.trans_lt h2))
      (fun j hj => ?_) (fun j hj => ?_) i hi
    · obtain ⟨j0, j1⟩ := R.index_mem hq (j := j - c') (by simpa [← hj] using R.cell' (j - c'))
        ⟨hy1, hy2.trans_lt h3⟩
      refine hfree y (Finset.mem_image.2 ⟨.inl ⟨(j - c').toNat, by omega⟩, ?_, ?_⟩) hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, Sum.elim_inl,
          Int.toNat_of_nonneg j0, sub_add_cancel, ← hj]
        exact hy2.lt_of_ne fun h => (hs j).1 (h ▸ hj)
      · simp [he, Int.toNat_of_nonneg j0, hj]
    · obtain ⟨j0, j1⟩ := R.index_mem hq (j := j - c) (by simpa [← hj] using R.cell (j - c))
        ⟨hy1, hy2.trans_lt h3⟩
      refine hfree y (Finset.mem_image.2 ⟨.inr ⟨(j - c).toNat, by omega⟩, ?_, ?_⟩) hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, he, Sum.elim_inr,
          Int.toNat_of_nonneg j0, sub_add_cancel, ← hj]
        exact hy2.lt_of_ne fun h => (hs j).2 (h ▸ hj)
      · simp [he, Int.toNat_of_nonneg j0, hj]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rw [hJe]
    have hzs : e z < s := (Finset.mem_filter.1 hz).2
    have hzA : A < e z := R.lt.trans_le <| by
      rcases z with i | i
      exacts [(slot_cases hq R.width (R.cell' _)).2.2.1 (by omega),
        (slot_cases hq R.width (R.cell _)).2.2.1 (by omega)]
    rcases z with i | i <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at hzs hzA ⊢
    · simpa using D.eventually_sub_upper hf hk' hθ h0
        (D.row_off_level R hzA.le (hzs.trans h2)) (fun l => hne l _) (e := (1, 0)) (by simp)
    · simpa using D.eventually_sub_lower hf hk hθ h0
        (D.row_off_level R hzA.le (hzs.trans h2)) (fun l => (hne _ l).symm) (e := (1, 0)) (by simp)

/-- Above the slots all strands are below. -/
theorem row_top_sub (hθ : |θ| < 3 / 4) (h0 : θ ≠ 0) (hpair : θ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂) {s : ℝ}
    (h1 : B + ε * q ≤ s) (h2 : s < A + η) (h3 : s < A + 2 * π) :
    f (F.band F.μ (s, θ)) - f (F.band F.μ (A, θ)) = q * (k' + k) := by
  have hq := D.upper.strands.pos
  have hεq : 0 ≤ ε * q := mul_nonneg R.width.le (Nat.cast_nonneg q)
  have hup : ∀ {y : ℝ} {j : ℤ}, y - slotLevel q ε j ∈ Ico B (B + ε) → 0 ≤ j → j < q → y < s :=
    fun {y j} hy hj0 hj1 => by
      have h4 := ((slot_cases hq R.width hy).2.2.2 hj0 hj1).2
      have : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj1
      nlinarith [R.width]
  have hnot : ∀ {y : ℝ} {j : ℤ}, y - slotLevel q ε j ∈ Ico B (B + ε) → s ≠ y := fun {y j} hy e => by
    subst e
    obtain ⟨hj0, hj1⟩ := R.index_mem hq hy ⟨by linarith [R.lt], h3⟩
    exact lt_irrefl _ (hup hy hj0 hj1)
  rw [D.row_sub_eq hf hk' hk R hθ h0 hpair (by linarith [R.lt]) h2 h3 fun j =>
    ⟨hnot (j := j - c') (by simpa using R.cell' (j - c')),
      hnot (j := j - c) (by simpa using R.cell (j - c))⟩]
  rw [Finset.sum_congr rfl fun i _ => show _ = k' + k by
    rw [if_pos (hup (R.cell' _) (by omega) (by omega)),
      if_pos (hup (R.cell _) (by omega) (by omega))]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Row

/-- **The sign between the two strands of the pair** in a row: the domain at the radius, the
jumps of the slots below and that of the lower strand. -/
theorem row_pair_nonneg {c : ℤ} {A B θ : ℝ} (R : IsStepRow q ε η F.s₀ L' L (c + d) c A B θ)
    (hθ : |θ| < 3 / 4) (h0 : θ ≠ 0) (hpair : θ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂)
    (hpos : ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u) (i : ℤ) :
    0 ≤ f (F.band F.μ (A, θ)) + (i - c) % q * (k' + k) +
      if L' (i + d) θ < L i θ then k' else k := by
  classical
  have hq := D.upper.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set i₀ := (i - c) % (q : ℤ) with hi₀
  have hi0 : 0 ≤ i₀ := Int.emod_nonneg _ hqz.ne'
  have hi1 : i₀ < q := Int.emod_lt_of_pos _ hqz
  set y' := L' (i₀ + (c + d)) θ with hy'
  set y := L (i₀ + c) θ with hy
  have hyne : y' ≠ y := D.strands_ne hpair _ _
  -- the sign is that of the residue
  have hsign : L' (i + d) θ < L i θ ↔ y' < y := by
    have e : i = i₀ + c + (i - c) / (q : ℤ) * q := by
      linear_combination -(Int.emod_add_mul_ediv (i - c) q)
    conv_lhs => rw [e]
    rw [show i₀ + c + (i - c) / (q : ℤ) * q + d = i₀ + (c + d) + (i - c) / (q : ℤ) * q by ring,
      D.upper.strands.add_mul, D.lower.strands.add_mul, add_lt_add_iff_right]
  obtain ⟨c1, c2⟩ := (slot_cases hq R.width (R.cell' i₀)).2.2.2 hi0 hi1
  obtain ⟨c3, c4⟩ := (slot_cases hq R.width (R.cell i₀)).2.2.2 hi0 hi1
  rw [← hy'] at c1 c2
  rw [← hy] at c3 c4
  set s := (y' + y) / 2 with hs
  have hiq : ε * i₀ + ε ≤ ε * q := by
    have : (i₀ : ℝ) + 1 ≤ q := by exact_mod_cast hi1
    nlinarith [R.width]
  have hi0' : 0 ≤ ε * (i₀ : ℝ) := mul_nonneg R.width.le (by exact_mod_cast hi0)
  have hsA : A ≤ s := by linarith [R.lt]
  have hsη : s < A + η := by linarith [R.lt_gap]
  have hst : s < A + 2 * π := by linarith [R.lt_turn]
  have hcell : ∀ {z : ℝ} {j : ℤ}, z - slotLevel q ε j ∈ Ico B (B + ε) → 0 ≤ j → j < q →
      (j < i₀ → z < s) ∧ (i₀ < j → s < z) := fun {z j} hz hj0 hj1 => by
    obtain ⟨d1, d2⟩ := (slot_cases hq R.width hz).2.2.2 hj0 hj1
    constructor <;> intro hji
    · have : (j : ℝ) + 1 ≤ i₀ := by exact_mod_cast hji
      nlinarith [R.width]
    · have : (i₀ : ℝ) + 1 ≤ j := by exact_mod_cast hji
      nlinarith [R.width]
  have hoff : ∀ j, s ≠ L' j θ ∧ s ≠ L j θ := fun j => by
    constructor <;> intro e
    · have hz : s - slotLevel q ε (j - (c + d)) ∈ Ico B (B + ε) := by
        simpa [← e] using R.cell' (j - (c + d))
      obtain ⟨j0, j1⟩ := R.index_mem hq hz ⟨hsA, hst⟩
      rcases lt_trichotomy (j - (c + d)) i₀ with h | h | h
      · exact lt_irrefl _ ((hcell hz j0 j1).1 h)
      · rw [show j = i₀ + (c + d) by linarith, ← hy'] at e
        exact hyne (by linarith)
      · exact lt_irrefl _ ((hcell hz j0 j1).2 h)
    · have hz : s - slotLevel q ε (j - c) ∈ Ico B (B + ε) := by
        simpa [← e] using R.cell (j - c)
      obtain ⟨j0, j1⟩ := R.index_mem hq hz ⟨hsA, hst⟩
      rcases lt_trichotomy (j - c) i₀ with h | h | h
      · exact lt_irrefl _ ((hcell hz j0 j1).1 h)
      · rw [show j = i₀ + c by linarith, ← hy] at e
        exact hyne (by linarith)
      · exact lt_irrefl _ ((hcell hz j0 j1).2 h)
  have hval := hpos (F.band F.μ (s, θ)) fun hm => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    exact D.band_notMem_families hθ.le h0 (D.row_off_level R hsA hsη) (fun j => (hoff j).1)
      (fun j => (hoff j).2) l hl
  have hsub := D.row_sub_eq hf hk' hk R hθ h0 hpair hsA hsη hst hoff
  set n₀ : Fin q := ⟨i₀.toNat, by omega⟩
  have hn₀ : ((n₀ : ℕ) : ℤ) = i₀ := Int.toNat_of_nonneg hi0
  have hsum : (∑ l : Fin q, ((if L' ((l : ℕ) + (c + d)) θ < s then k' else 0) +
      if L ((l : ℕ) + c) θ < s then k else 0)) =
        i₀ * (k' + k) + if y' < y then k' else k := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic n₀)) fun l _ hl => ?_,
      ← Finset.Iio_insert, Finset.sum_insert (by simp), Finset.sum_congr rfl (g := fun _ => k' + k)
        fun l hl => ?_, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
    · simp only [hn₀, ← hy', ← hy]
      rcases lt_or_gt_of_ne hyne with h | h
      · rw [if_pos (by linarith), if_neg (by linarith), if_pos h]
        ring
      · rw [if_neg (by linarith), if_pos (by linarith), if_neg h.not_gt]
        ring
    · have hlt : ((l : ℕ) : ℤ) < i₀ := hn₀ ▸ by exact_mod_cast Finset.mem_Iio.1 hl
      rw [if_pos ((hcell (R.cell' _) (by omega) (by omega)).1 hlt),
        if_pos ((hcell (R.cell _) (by omega) (by omega)).1 hlt)]
    · have hlt : i₀ < ((l : ℕ) : ℤ) := hn₀ ▸ by
        simpa [Finset.mem_Iic] using hl
      rw [if_neg ((hcell (R.cell' _) (by omega) (by omega)).2 hlt).le.not_gt,
        if_neg ((hcell (R.cell _) (by omega) (by omega)).2 hlt).le.not_gt, add_zero]
  rw [hsum] at hsub
  simp only [hsign]
  linarith

/-- **Opposite jumps with both orders vanish.** -/
theorem jumps_eq_zero_of_orders {c₁ c₂ : ℤ} {A₁ B₁ A₂ B₂ : ℝ}
    (R₁ : IsStepRow q ε η F.s₀ L' L (c₁ + d) c₁ A₁ B₁ l₁)
    (R₂ : IsStepRow q ε η F.s₀ L' L (c₂ + d) c₂ A₂ B₂ h₁)
    (hl : l₁ < h₁) (hl₁ : |l₁| < 3 / 4 ∧ l₁ ≠ 0) (hh₁ : |h₁| < 3 / 4 ∧ h₁ ≠ 0)
    (hpos : ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u)
    (h₁0 : f (F.band F.μ (A₁, l₁)) = 0) (h₂0 : f (F.band F.μ (A₂, h₁)) = 0)
    (hsum : k' + k = 0) : k' = 0 ∧ k = 0 := by
  have hl' : l₁ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂ := by
    rintro (h | h)
    exacts [lt_irrefl _ h.1, (hl.trans_le (D.zone_le.trans h.1.le)).false]
  have hh' : h₁ ∉ Ioo l₁ h₁ ∪ Ioo l₂ h₂ := by
    rintro (h | h)
    exacts [lt_irrefl _ h.2, (D.zone_le.trans_lt h.1).false]
  have e₁ := D.row_pair_nonneg hf hk' hk R₁ hl₁.1 hl₁.2 hl' hpos r
  have e₂ := D.row_pair_nonneg hf hk' hk R₂ hh₁.1 hh₁.2 hh' hpos r
  rw [hsum, h₁0] at e₁
  rw [hsum, h₂0] at e₂
  simp only [mul_zero, zero_add] at e₁ e₂
  rcases mul_neg_iff.1 (D.pair.order r (by simp)) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_neg (by linarith)] at e₁
    rw [if_pos (by linarith)] at e₂
    omega
  · rw [if_pos (by linarith)] at e₁
    rw [if_neg (by linarith)] at e₂
    omega

/-- **A generic segment between two rows**: the strands that descend across it. -/
theorem vertical_sub {c' c : ℕ} {B B' s : ℝ}
    (R : ∀ θ ∈ Icc (-(3 / 5) : ℝ) (-(1 / 2)), IsStepRow q ε η F.s₀ L' L 0 0 F.s₀ B θ)
    (R' : IsStepRow q ε η F.s₀ L' L c' c (F.s₀ + π) B' (-(1 / 4)))
    (hB : B ≤ F.s₀ + π) (hB' : B' + ε * q ≤ F.s₀ + 2 * π)
    (hd' : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L' j) θ < 0)
    (hd : ∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (L j) θ < 0)
    (hs : s ∈ Ioo F.s₀ B) (hgen : ∀ i j θ, L' j θ = L i θ → L i θ ≠ s) :
    f (F.band F.μ (s, -(1 / 4))) - f (F.band F.μ (s, -(3 / 5))) = c' * k' + c * k := by
  classical
  have hq := D.upper.strands.pos
  have R₀ := R _ ⟨le_rfl, by norm_num⟩
  have hε := R'.width
  have hsη : s < F.s₀ + η := by
    linarith [hs.2, R₀.lt_gap, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) q)]
  have hlev : ∀ i, s ∉ F.level F.μ i := D.row_off_level R₀ hs.1.le hsη
  have cross : ∀ {M : ℤ → ℝ → ℝ} {e : ℕ}, (∀ j, Continuous (M j)) →
      (∀ j, ∀ θ ∈ Icc (-(3 / 5) : ℝ) (-(1 / 2)), M j θ - slotLevel q ε j ∈ Ico B (B + ε)) →
      (∀ j : ℤ, M (j + e) (-(1 / 4)) - slotLevel q ε j ∈ Ico B' (B' + ε)) →
      (∀ j, ∀ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), deriv (M j) θ < 0) →
      ∃ g : Fin e → ℝ, (∀ l : Fin e, g l ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∧ M (l : ℕ) (g l) = s) ∧
        ∀ j, ∀ θ ∈ Icc (-(3 / 5) : ℝ) (-(1 / 4)), M j θ = s →
          ∃ l : Fin e, ((l : ℕ) : ℤ) = j ∧ θ = g l := by
    intro M e hc hleft hright hder
    have hanti : ∀ j, StrictAntiOn (M j) (Icc (-(1 / 2)) (-(1 / 4))) := fun j =>
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc j).continuousOn fun w hw => by
        rw [interior_Icc] at hw
        exact hder j w hw
    have hl : ∀ j, ∀ θ ∈ Icc (-(3 / 5) : ℝ) (-(1 / 2)),
        (0 ≤ j → s < M j θ) ∧ (j < 0 → M j θ < s) := fun j θ hθ => by
      obtain ⟨a₁, -, a₃, -⟩ := slot_cases hq hε (hleft j θ hθ)
      exact ⟨fun hj => hs.2.trans_le (a₃ hj), fun hj => by
        linarith [a₁ hj, hs.1, R₀.lt_turn]⟩
    have hr : ∀ j : ℤ, ((e : ℤ) ≤ j → s < M j (-(1 / 4))) ∧
        (j < e → M j (-(1 / 4)) < s) := fun j => by
      have := slot_cases hq hε (j := j - e) (by simpa using hright (j - e))
      exact ⟨fun hj => by linarith [this.2.2.1 (by omega), hs.2, R'.lt],
        fun hj => by linarith [this.1 (by omega), hs.1]⟩
    have hin : ∀ l : Fin e, ∃ θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)), M (l : ℕ) θ = s := fun l => by
      obtain ⟨θ, hθ, he⟩ := intermediate_value_Ioo' (show (-(1 / 2) : ℝ) ≤ -(1 / 4) by norm_num)
        (hc (l : ℕ)).continuousOn
        ⟨(hr _).2 (by exact_mod_cast l.2), (hl _ _ ⟨by norm_num, le_rfl⟩).1 (by omega)⟩
      exact ⟨θ, hθ, he⟩
    choose g hg hge using hin
    refine ⟨g, fun l => ⟨hg l, hge l⟩, fun j θ hθ he => ?_⟩
    rcases le_or_gt θ (-(1 / 2)) with h | h
    · rcases le_or_gt 0 j with hj | hj
      · exact absurd he ((hl j θ ⟨hθ.1, h⟩).1 hj).ne'
      · exact absurd he ((hl j θ ⟨hθ.1, h⟩).2 hj).ne
    have hθI : θ ∈ Icc (-(1 / 2) : ℝ) (-(1 / 4)) := ⟨h.le, hθ.2⟩
    have hj0 : 0 ≤ j := by
      by_contra! hj
      have := (hanti j).antitoneOn (left_mem_Icc.2 (by norm_num)) hθI h.le
      linarith [(hl j _ ⟨by norm_num, le_rfl⟩).2 hj]
    have hje : j < e := by
      by_contra! hj
      have := (hanti j).antitoneOn hθI (right_mem_Icc.2 (by norm_num)) hθ.2
      linarith [(hr j).1 hj]
    refine ⟨⟨j.toNat, by omega⟩, Int.toNat_of_nonneg hj0, (hanti j).injOn hθI
      (Ioo_subset_Icc_self (hg _)) ?_⟩
    have := hge ⟨j.toNat, by omega⟩
    simp only [Int.toNat_of_nonneg hj0] at this
    rw [he, this]
  obtain ⟨g', hg', hall'⟩ := cross (fun j => (D.upper.strands.contDiff j).continuous)
    (fun j θ hθ => by simpa using (R θ hθ).cell' j) R'.cell' hd'
  obtain ⟨g, hg, hall⟩ := cross (fun j => (D.lower.strands.contDiff j).continuous)
    (fun j θ hθ => by simpa using (R θ hθ).cell j) R'.cell hd
  set e : Fin c' ⊕ Fin c → ℝ := Sum.elim g' g with he
  have hinj : Injective e := by
    rintro (i | i) (i' | i') h <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h
    · have h1 := (hg' i).2.trans (hg' i').2.symm
      rw [h] at h1
      have := (D.upper.strands.strictMono _).injective h1
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h1 := (hg' i).2
      rw [h] at h1
      exact absurd (hg i').2 (hgen _ _ _ (h1.trans (hg i').2.symm))
    · have h1 := (hg' i').2
      rw [← h] at h1
      exact absurd (hg i).2 (hgen _ _ _ (h1.trans (hg i).2.symm))
    · have h1 := (hg i).2.trans (hg i').2.symm
      rw [h] at h1
      have := (D.lower.strands.strictMono _).injective h1
      exact congrArg Sum.inr (Fin.ext (by omega))
  set J : ℝ → ℤ := Function.extend e (Sum.elim (fun _ => k') fun _ => k) 0 with hJ
  have hJe : ∀ z, J (e z) = Sum.elim (fun _ => k') (fun _ => k) z :=
    fun z => hinj.extend_apply _ _ z
  have key := sub_eq_sum_jumps (f := fun θ => f (F.band F.μ (s, θ))) (J := J)
    (Finset.univ.image e) (A := -(3 / 5)) (B := -(1 / 4)) (by norm_num) ?_ ?_ ?_
  · rw [key, Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_sum_type]
    simp only [hJe, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i | i, rfl⟩
    exacts [⟨by simp only [he, Sum.elim_inl]; linarith [(hg' i).1.1], (hg' i).1.2⟩,
      ⟨by simp only [he, Sum.elim_inr]; linarith [(hg i).1.1], (hg i).1.2⟩]
  · intro u w hu huw hw hfree
    refine (Plus.eq_of_isPreconnected (D.apply_eq_of_mem_component hf)
      ((isPreconnected_Icc (a := u) (b := w)).image (fun θ => F.band F.μ (s, θ))
        (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)) ?_
      ⟨u, left_mem_Icc.2 huw, rfl⟩ ⟨w, right_mem_Icc.2 huw, rfl⟩).symm
    rintro _ ⟨θ, hθ, rfl⟩ hm
    have hθI : θ ∈ Icc (-(3 / 5) : ℝ) (-(1 / 4)) := ⟨hu.trans hθ.1, hθ.2.trans hw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    refine D.band_notMem_families (abs_le.2 ⟨by linarith [hθI.1], by linarith [hθI.2]⟩)
      (show θ ≠ 0 by linarith [hθI.2]) hlev (fun j hj => ?_) (fun j hj => ?_) i hi
    · obtain ⟨l, -, rfl⟩ := hall' j θ hθI hj.symm
      exact hfree (g' l) (Finset.mem_image.2 ⟨.inl l, Finset.mem_univ _, rfl⟩) hθ
    · obtain ⟨l, -, rfl⟩ := hall j θ hθI hj.symm
      exact hfree (g l) (Finset.mem_image.2 ⟨.inr l, Finset.mem_univ _, rfl⟩) hθ
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i | i, rfl⟩ <;> rw [hJe] <;> simp only [he, Sum.elim_inl, Sum.elim_inr]
    · obtain ⟨⟨h3, h4⟩, hi⟩ := hg' i
      simpa [hi] using D.eventually_sub_upper hf hk' (j := ((i : ℕ) : ℤ)) (θ := g' i)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (show g' i ≠ 0 by linarith) (by rwa [hi])
        (fun l e => hgen l _ _ e (by rw [← e, hi])) (e := (0, 1))
        (by simpa using hd' _ _ (hg' i).1)
    · obtain ⟨⟨h3, h4⟩, hi⟩ := hg i
      simpa [hi] using D.eventually_sub_lower hf hk (j := ((i : ℕ) : ℤ)) (θ := g i)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (show g i ≠ 0 by linarith) (by rwa [hi])
        (fun l e => hgen _ l _ e.symm hi) (e := (0, 1)) (by simpa using hd _ _ (hg i).1)

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
