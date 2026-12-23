/-
The twist of crossing lines is their relative twisting number.
-/
import Canon.Published2.AnnularTwist
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Defs

/-!
# Twists of crossing lines

Lines are lifts of simple closed curves to the universal covering of a closed surface.  The proofs
about conjugacy of mapping classes measure how often a line `Y` turns along a line `L`, in
comparison with a line `X`, by the positions of the two ends of `Y` among the translates of `X`.
Officially the translates of `Y` which cross `X` are counted.  The two numbers agree.

## Main results

* `Published2.Links.AnnularTwist.exists_forwardSide_iff`: the official forward side of a line.
* `Published2.Links.AnnularTwist.relativeTwist_eq_lineTwist`: the two numbers.
-/

open Set Function Filter Surface Topology NormalSurfaces.Conjugacy
open Published2.AnnularTwist
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Published2.Links.AnnularTwist

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} {L X Y : Line p} (hp : IsCoveringMap p)
  (hps : Surjective p)

include hp hps

/-- The two sides of a line `X` across `L`: the forward side is the one where the transformation of
`L` ends. -/
theorem exists_forwardSide_iff (hLX : InPosition L X) (hXL : (L.range ∩ X.range).Nonempty) :
    ∃ σ b, IsSide p X.lift σ ∧
      (∀ z, z ∈ forwardSide (L.elt : E ≃ₜ E) X.lift ↔ z ∉ X.range ∧ σ z = b) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, L.elt⁻¹ ^ n • u ∉ X.range ∧ σ (L.elt⁻¹ ^ n • u) = !b := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp X
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  obtain ⟨b, hb, -, -, hγ⟩ := hLX.symm.exists_eventually o hp hps hσ hzX
  refine ⟨σ, b, hσ, fun z => ?_, hγ⟩
  -- the translate of the line is on the side `b`
  have hoff : ∀ u ∈ X.range, L.elt • u ∉ X.range := fun u hu hu' =>
    hLX.symm.zpow_notMem o hp hps hzX 1 one_ne_zero
      (by rw [zpow_one]; exact X.smul_lift_zero_mem hp _ u hu hu')
  have h1 : σ (L.elt • X.lift 0) = b := by
    refine (hσ.const ((isPreconnected_range X.lift.continuous).image _
      L.elt.1.continuous.continuousOn) (disjoint_left.2 (by rintro _ ⟨u, hu, rfl⟩; exact hoff u hu))
      ⟨_, mem_range_self 0, rfl⟩ ⟨_, hzX, rfl⟩).trans ?_
    have := (hb (s₀ + 1) (lt_add_one s₀)).2
    rwa [L.add_one] at this
  have h2 := hoff _ (mem_range_self 0)
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ.target ▸ hγ 1, h1 ▸ ?_⟩
    exact hσ.const (isPreconnected_range γ.continuous)
      (disjoint_left.2 fun y ⟨r, hr⟩ => hr ▸ hγ r) ⟨1, γ.target⟩ ⟨0, γ.source⟩
  · rintro ⟨hz, hzb⟩
    exact hσ.joinedIn h2 hz (h1.trans hzb.symm)

/-- The curves of the lines are one curve, or they are in minimal position and not homotopic. -/
def IsGeneral (X Y : Line p) : Prop :=
  X.curve = Y.curve ∨ InPosition X Y ∧ ¬ X.curve.IsHomotopicTo Y.curve

/-- A line which is not `X`, in general position to it, has its two ends on sides of `X`. -/
theorem exists_ends {σ : E → Bool} (hσ : IsSide p X.lift σ)
    (hX : ∀ z, ¬ LoopHomotopic X.curve.toFun fun _ => z) (h : IsGeneral X Y)
    (hne : Y.range ≠ X.range) :
    ∃ c c', (∀ᶠ t in atTop, Y.lift t ∉ X.range ∧ σ (Y.lift t) = c) ∧
      (∀ᶠ t in atBot, Y.lift t ∉ X.range ∧ σ (Y.lift t) = c') ∧
      (∀ u, ∀ᶠ n : ℕ in atTop, Y.elt ^ n • u ∉ X.range ∧ σ (Y.elt ^ n • u) = c) ∧
      ∀ u, ∀ᶠ n : ℕ in atTop, Y.elt⁻¹ ^ n • u ∉ X.range ∧ σ (Y.elt⁻¹ ^ n • u) = c' := by
  obtain ⟨o⟩ := M.nonempty_orientation
  by_cases hmeet : Disjoint Y.range X.range
  · -- the line is on one side
    have hside : ∀ t, Y.lift t ∉ X.range ∧ σ (Y.lift t) = σ (Y.lift 0) := fun t =>
      ⟨fun ht => disjoint_left.1 hmeet (mem_range_self t) ht,
        hσ.const (isPreconnected_range Y.lift.continuous) hmeet (mem_range_self t)
          (mem_range_self 0)⟩
    have hmove : ∀ j : ℤ, j ≠ 0 → Y.elt ^ j • X.lift 0 ∉ X.range := fun j hj hmem => by
      have h1 := X.smul_range_eq_of_mem hp (mem_range_self 0) hmem
      rcases h with h | ⟨h, hh⟩
      · obtain ⟨d, rfl⟩ := Line.exists_smul_eq hp hps (L := Y) h
        rw [Line.smul_range] at h1 hne
        exact hne (eq_of_zpow_smul_range_eq hp hps (h ▸ hX) d hj h1).symm
      · exact hh (isHomotopicTo_of_zpow_smul_range_eq hp h.not_null' h.not_null hj h1).symm
    refine ⟨σ (Y.lift 0), σ (Y.lift 0), .of_forall hside, .of_forall hside, ?_, ?_⟩
    · obtain ⟨b, hb⟩ := hσ.exists_eventually (g := Y.elt) hmove (X.smul_lift_zero_mem hp)
      suffices b = σ (Y.lift 0) from this ▸ hb
      obtain ⟨n, hn⟩ := (hb (Y.lift 0)).exists
      rw [← hn.2, ← zpow_natCast, ← Y.lift_add_int]
      exact (hside _).2
    · obtain ⟨b, hb⟩ := hσ.exists_eventually (g := Y.elt⁻¹)
        (fun j hj => by rw [inv_zpow']; exact hmove (-j) (by omega)) (X.smul_lift_zero_mem hp)
      suffices b = σ (Y.lift 0) from this ▸ hb
      obtain ⟨n, hn⟩ := (hb (Y.lift 0)).exists
      rw [← hn.2, ← zpow_natCast, inv_zpow', ← Y.lift_add_int]
      exact (hside _).2
  · -- the line crosses `X` once
    obtain ⟨_, ⟨t, rfl⟩, htX⟩ := not_disjoint_iff.1 hmeet
    rcases h with h | ⟨h, -⟩
    · exact absurd (Line.range_eq_of_mem hp h.symm htX (mem_range_self t)) hne
    obtain ⟨b, hb, hb', hγ, hγ'⟩ := h.exists_eventually o hp hps hσ htX
    exact ⟨b, !b, (eventually_gt_atTop t).mono hb, (eventually_lt_atBot t).mono hb', hγ, hγ'⟩

omit hp hps [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- General position is kept by translation of the second line. -/
theorem IsGeneral.smul (h : IsGeneral X Y) (d : Canon.deckTransformations p) :
    IsGeneral X (d • Y) :=
  h.imp id fun ⟨h, hh⟩ => ⟨⟨h.transverse, h.minimal, h.minimal', h.not_null, h.not_null'⟩, hh⟩

omit hp hps [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The number of integers `k` with `-k` between two bounds. -/
theorem ncard_neg_mem_Ioc (u v : ℤ) : {k : ℤ | v < -k ∧ -k ≤ u}.ncard = (u - v).toNat := by
  have : {k : ℤ | v < -k ∧ -k ≤ u} = Finset.Ico (-u) (-v) := by
    ext k
    simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
    omega
  rw [this, ncard_coe_finset, Int.card_Ico]
  congr 1
  ring

/-- **The twist of crossing lines.**  Let the lines `X` and `Y` cross the line `L`, all in minimal
position.  The twist of `Y` against `X` along `L` is the official relative twisting number of the
lift `Y` against the lift `X`, with respect to the deck transformation of `L`. -/
theorem relativeTwist_eq_lineTwist (hLX : InPosition L X) (hLY : InPosition L Y)
    (hXY : IsGeneral X Y) (hXL : (L.range ∩ X.range).Nonempty)
    (hYL : (L.range ∩ Y.range).Nonempty) :
    relativeTwist (L.elt : E ≃ₜ E) X.lift Y.lift = lineTwist L.elt X.range Y.elt := by
  obtain ⟨σ, b, hσ, hF, hγ⟩ := exists_forwardSide_iff hp hps hLX hXL
  have hpos : ∀ {g : Canon.deckTransformations p}, (g = Y.elt ∨ g = Y.elt⁻¹) → ∀ m : ℤ,
      ¬ SameEnds (L.elt ^ m • X.range) g L.elt⁻¹ ↔ m ≤ endPos L.elt X.range g := fun {g} hg =>
    (hLY.endsBeyond hp hps hYL hg).not_behind_iff hp hps hLX hXL
      ⟨hLX.transverse, hLX.minimal, hLX.minimal', hLX.not_null, hLX.not_null'⟩
  set u := endPos L.elt X.range Y.elt
  set v := endPos L.elt X.range Y.elt⁻¹
  have hconj : ∀ (k : ℤ) (g : Canon.deckTransformations p),
      SameEnds (L.elt ^ (-k) • X.range) g L.elt⁻¹ ↔
        SameEnds X.range (L.elt ^ k * g * (L.elt ^ k)⁻¹) L.elt⁻¹ := fun k g => by
    rw [behind_zpow_iff, neg_neg, zpow_neg]
  have hcoe : ∀ (k : ℤ) (t : ℝ), ((L.elt : E ≃ₜ E) ^ k) (Y.lift t) = (L.elt ^ k • Y).lift t :=
    fun k t => by
      rw [← Subgroup.coe_zpow]
      rfl
  -- the ends of a translate of the second line
  have key : ∀ k : ℤ,
      (((∀ᶠ t in atBot, ((L.elt : E ≃ₜ E) ^ k) (Y.lift t) ∉ forwardSide (L.elt : E ≃ₜ E) X.lift) ∧
        ∀ᶠ t in atTop, ((L.elt : E ≃ₜ E) ^ k) (Y.lift t) ∈ forwardSide (L.elt : E ≃ₜ E) X.lift) ↔
          v < -k ∧ -k ≤ u) ∧
      (((∀ᶠ t in atBot, ((L.elt : E ≃ₜ E) ^ k) (Y.lift t) ∈ forwardSide (L.elt : E ≃ₜ E) X.lift) ∧
        ∀ᶠ t in atTop, ((L.elt : E ≃ₜ E) ^ k) (Y.lift t) ∉ forwardSide (L.elt : E ≃ₜ E) X.lift) ↔
          u < -k ∧ -k ≤ v) := by
    intro k
    simp only [hcoe, hF]
    have hXYk := hXY.smul (L.elt ^ k)
    have hu := hpos (.inl rfl) (-k)
    have hv := hpos (.inr rfl) (-k)
    rw [hconj] at hu hv
    have helt : (L.elt ^ k • Y).elt = L.elt ^ k * Y.elt * (L.elt ^ k)⁻¹ := Line.smul_elt _ _
    have helt' : (L.elt ^ k • Y).elt⁻¹ = L.elt ^ k * Y.elt⁻¹ * (L.elt ^ k)⁻¹ := by
      rw [helt]
      group
    rw [← helt] at hu
    rw [← helt'] at hv
    generalize L.elt ^ k • Y = Z at *
    by_cases hne : Z.range = X.range
    · -- the translate is the first line
      have hmem : ∀ t, Z.lift t ∈ X.range := fun t => hne ▸ mem_range_self t
      have hno : ∀ {g : Canon.deckTransformations p}, (g = Z.elt ∨ g = Z.elt⁻¹) →
          ¬ SameEnds X.range g L.elt⁻¹ := fun {g} hg hs => by
        obtain ⟨n, hn⟩ := (hs.eventually_notMem (Z.lift 0)).exists
        refine hn ?_
        rcases hg with rfl | rfl
        · rw [← zpow_natCast, ← Z.lift_add_int]
          exact hmem _
        · rw [← zpow_natCast, inv_zpow', ← Z.lift_add_int]
          exact hmem _
      have h1 := hu.1 (hno (.inl rfl))
      have h2 := hv.1 (hno (.inr rfl))
      simp only [hmem, not_true_eq_false, false_and, eventually_false_iff_eq_bot, atTop_neBot.ne,
        atBot_neBot.ne, and_false, false_iff]
      exact ⟨by omega, by omega⟩
    · obtain ⟨c, c', hc, hc', he, he'⟩ := exists_ends hp hps hσ hLX.not_null' hXYk hne
      rw [hσ.sameEnds_iff he hγ] at hu
      rw [hσ.sameEnds_iff he' hγ] at hv
      have hev : ∀ {l : Filter ℝ} [l.NeBot] {c : Bool},
          (∀ᶠ t in l, Z.lift t ∉ X.range ∧ σ (Z.lift t) = c) →
          ((∀ᶠ t in l, Z.lift t ∉ X.range ∧ σ (Z.lift t) = b) ↔ c = b) ∧
          ((∀ᶠ t in l, ¬ (Z.lift t ∉ X.range ∧ σ (Z.lift t) = b)) ↔ c ≠ b) := fun {l} _ {c} h => by
        constructor
        · refine ⟨fun h' => ?_, fun h' => h' ▸ h⟩
          obtain ⟨t, h1, h2⟩ := (h.and h').exists
          exact h1.2.symm.trans h2.2
        · refine ⟨fun h' e => ?_, fun h' => h.mono fun t ht e => h' (ht.2.symm.trans e.2)⟩
          obtain ⟨t, h1, h2⟩ := (h.and h').exists
          exact h2 (e ▸ h1)
      rw [(hev hc).1, (hev hc).2, (hev hc').1, (hev hc').2]
      have hu' : c = b ↔ -k ≤ u := by rw [← hu]; cases b <;> cases c <;> simp
      have hv' : c' = b ↔ -k ≤ v := by rw [← hv]; cases b <;> cases c' <;> simp
      rw [ne_eq, ne_eq, hu', hv']
      omega
  rw [relativeTwist]
  simp only [key, ncard_neg_mem_Ioc, lineTwist]
  omega

end Published2.Links.AnnularTwist
