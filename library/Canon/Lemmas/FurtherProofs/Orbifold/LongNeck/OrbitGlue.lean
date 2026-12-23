/-
Connections glued from parts which correspond under automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JointGlue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LiftedStabilizers

/-!
# Glued connections whose parts correspond

Let automorphisms of the halves of a long neck carry two connections with the same limit on the neck
to two others.  If the automorphisms of the slice which keep the limit extend to one half and keep
the connection there, then both may be chosen such that they agree on the neck.  So an automorphism
of the whole carries the glued connections close to each other.

## Main results

* `FurtherProofs.Orbifold.LongNeck.eventually_exists_isClose_of_areSymmetric`: **glued connections
  whose parts correspond**.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {κ κ' : Type*} {K : SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}
  {B B₁ : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {B' B₁' : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **One neck**: pairs whose parts are gauge equivalent are jointly equivalent. -/
private theorem isJointlyEquivalent_of_isGaugeEquivalent [ConnectedSpace K.Slice]
    (ha : F'.IsConnection a) (hb : F''.IsConnection b) (hB : W'.IsAsymptotic a B)
    (hB' : W''.IsAsymptotic b B') (hBB' : B (.inl 0) = B' (.inl 0)) (hB₁ : W'.IsAsymptotic a₁ B₁)
    (hB₁' : W''.IsAsymptotic b₁ B₁') (hBB₁' : B₁ (.inl 0) = B₁' (.inl 0)) {C : ℝ≥0}
    (hC : K.bundle.HasGap (B (.inl 0)) C) (h : F'.IsGaugeEquivalent a a₁)
    (h' : F''.IsGaugeEquivalent b b₁) : W'.IsJointlyEquivalent W'' (a, b) (a₁, b₁) := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  obtain ⟨v, -, ς, h1, h2⟩ := hB.exists_neckLimit (d := 1) hB' ha hb (one_mem _)
    ((gaugeTransform_one _).trans hBB') hC hg hg' hB₁ hB₁' hBB₁'
  have key {q : L → ℍ[ℝ]} (hq : ∀ δ > 0, ∃ c, ∀ (t : ℝ) (y : K.Slice), c < t →
      ‖q ((W'.endAt (.inl 0)).map (t, y)) - v y‖ ≤ δ) : W'.HaveSameLimits W'' q g' := fun δ hδ => by
    obtain ⟨c, hc⟩ := hq _ (half_pos hδ)
    obtain ⟨c', hc'⟩ := h2 _ (half_pos hδ)
    refine ⟨max c c', fun k t t' y ht ht' => ?_⟩
    obtain rfl := Subsingleton.elim 0 k
    have h3 := hc t y ((le_max_left _ _).trans_lt ht)
    have h4 := hc' t' y ((le_max_right _ _).trans_lt ht')
    rw [norm_sub_rev] at h4
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v y) _).trans
      ((add_le_add h3 h4).trans_eq (add_halves δ))
  rcases Int.units_eq_one_or ς with rfl | rfl
  · exact ⟨g, hg, g', hg', key (by simpa using h1), rfl, rfl⟩
  · refine ⟨-g, neg_mem_gaugeGroup hg, g', hg', key fun δ hδ => ?_,
      funext fun x => gaugeTransform_neg (hg.1.isDiffAt x) a, rfl⟩
    obtain ⟨c, hc⟩ := h1 δ hδ
    refine ⟨c, fun t y ht => ?_⟩
    have h3 := hc t y ht
    rw [← norm_neg] at h3
    simpa [add_comm, sub_eq_add_neg] using h3

variable [T2Space L] [T2Space R] [SigmaCompactSpace L] [SigmaCompactSpace R] {s : L → ℝ}
  {s' : R → ℝ} {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  [Finite κ] [Finite κ']
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {GK Z : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Glued connections whose parts correspond** under automorphisms of the halves.  On long necks
automorphisms carry them close to each other. -/
theorem LongNeck.eventually_exists_isClose_of_areSymmetric [ConnectedSpace K.Slice]
    [∀ k, ConnectedSpace (N k).Slice] [∀ k, ConnectedSpace (N' k).Slice]
    (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i)) (hGK : K.IsUniformGroup GK)
    (hZ : K.IsStabilizer GK Z)
    (hG : ∀ k, (N k).IsUniformGroup (G k)) (hG' : ∀ k, (N' k).IsUniformGroup (G' k))
    (ha : F'.IsConnection a) (hb : F''.IsConnection b) (hB : W'.IsAsymptotic a B)
    (hB' : W''.IsAsymptotic b B') (hBB' : B (.inl 0) = B' (.inl 0)) (hB₁ : W'.IsAsymptotic a₁ B₁)
    (hB₁' : W''.IsAsymptotic b₁ B₁') (hBB₁' : B₁ (.inl 0) = B₁' (.inl 0))
    (hC : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).term.IsCritical (B k) ∧
      ∃ C, (Sum.elim (fun _ : Fin 1 => K) N k).bundle.HasGap (B k) C)
    (hC' : ∀ k, ∃ C, (Sum.elim (fun _ : Fin 1 => K) N' k).bundle.HasGap (B' k) C) {C₁ : ℝ≥0}
    (hC₁ : K.bundle.HasGap (B₁ (.inl 0)) C₁)
    (h : F'.AreSymmetric (W'.symmetries (Sum.rec (fun _ => GK) G)) a a₁)
    (h' : F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G')) b b₁)
    (hb' : W''.LiftsStabilizer (Sum.rec (fun _ => GK) G') (.inl 0) Z b) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∀ᶠ i in l, ∃ U ∈ (W i).symmetries (Sum.rec G G'), ∃ c,
      ∃ h : (F i).IsTurn (F i) U c, ∃ g ∈ (F i).gaugeGroup, (T i).IsClose univ
        ((F i).gaugeTransform g (h.carry ((X i).glue a b))) ((X i).glue a₁ b₁) δ := by
  have hcon : ∀ k, ConnectedSpace (Sum.elim (fun _ : Fin 1 => K) N k).Slice :=
    Sum.rec (fun _ => ‹_›) fun k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hcon' : ∀ k, ConnectedSpace (Sum.elim (fun _ : Fin 1 => K) N' k).Slice :=
    Sum.rec (fun _ => ‹_›) fun k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  have hGL (k) : (Sum.elim (fun _ : Fin 1 => K) N k).IsUniformGroup (k.rec
      (motive := fun k => Subgroup ((Sum.elim (fun _ : Fin 1 => K) N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
        (fun _ => GK) G) := by
    rcases k with k | k
    exacts [hGK, hG k]
  obtain ⟨U, hU, c, hc, hUa⟩ := h.exists_static (fun k => (hGL k).innerAutomorphisms_le) ha
  obtain ⟨V, d, hd, u, e, he, R₀, hV, hu, hVa, huB⟩ :=
    hB.exists_static hGL hU hc ha hB₁ hUa fun k => (hC k).2
  -- the automorphisms of the halves agree on the neck
  obtain ⟨V', d', hd', u', e', he', R₀', hV', hu', hVb, huB', h1⟩ := hB'.exists_static_eq
    (k := (.inl 0 : Fin 1 ⊕ κ')) (Sum.rec (fun _ => hGK) hG') hZ hb' hb hB₁'
      (hBB' ▸ (hC (.inl 0)).1) hC' h' (he (.inl 0)) (hu (.inl 0)).1
        ((congrArg _ hBB'.symm).trans ((huB (.inl 0)).trans hBB₁'))
  have h2 : W'.IsAsymptotic (hd.carry a) B₁ :=
    (funext huB : _ = B₁) ▸ (isAsymptotic_carry_iff hd he hV).2 hB
  have h3 : W''.IsAsymptotic (hd'.carry b) B₁' :=
    (funext huB' : _ = B₁') ▸ (isAsymptotic_carry_iff hd' he' hV').2 hB'
  have h4 := hd.isConnection_carry.2 ha
  have h5 := hd'.isConnection_carry.2 hb
  have hm (k : Fin 1) : B₁ (.inl k) = B₁' (.inl k) := by
    obtain rfl := Subsingleton.elim 0 k
    exact hBB₁'
  filter_upwards [eventually_exists_isClose_glue hr hX h4 h5 ⟨B₁, B₁', h2, h3, hm⟩
    ⟨B₁, B₁', hB₁, hB₁', hm⟩ (isJointlyEquivalent_of_isGaugeEquivalent h4 h5 h2 h3 hBB₁' hB₁ hB₁'
      hBB₁' hC₁ hVa hVb) hδ, hr.eventually_ge_atTop (2 * max R₀ R₀')] with i hi hri
  obtain ⟨U₁, hU₁, e, he, h6⟩ := (hX i).exists_isTurn (hW i) hd hd'
    (fun k p hp => hV k p ((le_max_left _ _).trans_lt hp))
    (fun k p hp => hV' k p ((le_max_right _ _).trans_lt hp))
    (fun k => by obtain rfl := Subsingleton.elim 0 k; exact h1.symm) (fun k => (hu (.inr k)).1)
    (fun k => hu' (.inr k)) hri
  obtain ⟨g, hg, h7⟩ := hi
  exact ⟨U₁, hU₁, e, he, g, hg, (h6 a b).symm ▸ h7⟩

end FurtherProofs.Orbifold
