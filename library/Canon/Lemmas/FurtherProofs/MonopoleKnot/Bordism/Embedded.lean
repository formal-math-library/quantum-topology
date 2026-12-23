/-
Open parts of four-manifolds are bordisms between framed three-manifolds.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Parts

/-!
# Parts of four-manifolds are bordisms

An open part of an oriented four-manifold, which looks like half cylinders near its ends, is a
bordism between framed three-manifolds for some metric.

## Main result

* `FurtherProofs.MonopoleKnot.HasEnds.exists_isEmbedded`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Metrics which are products on the ends.** -/
private theorem exists_isEndSystem {N : Type*} [TopologicalSpace N]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) N]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ N] [T2Space N] [SigmaCompactSpace N] {κ : Type*} [Finite κ]
    {Z : κ → FramedSlice} {ε : κ → ℝ} (hε : ∀ k, ε k * ε k = 1)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) N 4}
    {e : ∀ k, OpenPartialHomeomorph (ℝ × (Z k).Slice) N}
    (hs : ∀ k p, p ∈ (e k).source ↔ -2⁻¹ < ε k * p.1)
    (hpos : ∀ k, (Z k).metric.cylinder.IsPositive T (e k))
    (hC : ∀ k, IsClosed (e k '' {p | 0 ≤ ε k * p.1}))
    (hd : Pairwise (onFun Disjoint fun k => (e k).target))
    (hK : ∀ r, 0 ≤ r → IsCompact (⋃ k, e k '' {p | r < ε k * p.1})ᶜ) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) N 4) (Φ : ∀ k, (Z k).EndOf T₁ (ε k)) (τ : N → ℝ),
      T₁.IsPositive T (.refl N) ∧ (∀ k p, 0 < ε k * p.1 → (Φ k).map p = e k p) ∧
        IsEndSystem τ fun k => (Φ k).toEnd (hε k) := by
  have hC' (k : κ) : IsClosed (e k '' {p | -4⁻¹ ≤ ε k * p.1}) := by
    have h1 : {p : ℝ × (Z k).Slice | -4⁻¹ ≤ ε k * p.1} =
        {p | 0 ≤ ε k * p.1} ∪ {p | ε k * p.1 ∈ Icc (-4⁻¹) 0} := by
      ext p
      refine ⟨fun h => (le_total 0 (ε k * p.1)).imp id fun h' => ⟨h, h'⟩, fun h => ?_⟩
      rcases h with h | h
      exacts [(by norm_num : (-4⁻¹ : ℝ) ≤ 0).trans h, h.1]
    have h2 : {p : ℝ × (Z k).Slice | ε k * p.1 ∈ Icc (-4⁻¹) 0} =
        ((fun s => ε k * s) '' Icc (-4⁻¹) 0) ×ˢ univ := by
      ext p
      have h3 (s : ℝ) : ε k * (ε k * s) = s := by rw [← mul_assoc, hε, one_mul]
      refine ⟨fun h => ⟨⟨_, h, h3 _⟩, mem_univ _⟩, ?_⟩
      rintro ⟨⟨s, hs, h⟩, -⟩
      show ε k * p.1 ∈ Icc (-4⁻¹) 0
      rwa [← h, h3]
    rw [h1, image_union]
    refine (hC k).union (IsCompact.image_of_continuousOn (h2 ▸ (isCompact_Icc.image
      (continuous_const_mul _)).prod isCompact_univ) ((e k).continuousOn.mono fun p hp =>
        (hs k p).2 ?_)).isClosed
    exact (by norm_num : (-2⁻¹ : ℝ) < -4⁻¹).trans_le hp.1
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := exists_timeOnEnds (by norm_num : (0 : ℝ) < 4⁻¹)
    (fun k => (hpos k).contMDiffOn_symm) hd
    (fun k p hp => (hs k p).2 ((by norm_num : (-2⁻¹ : ℝ) < -4⁻¹).trans_le hp)) hC'
  have hCs (k : κ) : e k '' {p | 0 ≤ ε k * p.1} ⊆ (e k).target := by
    rintro - ⟨p, hp, rfl⟩
    exact (e k).map_source ((hs k p).2 ((by norm_num : (-2⁻¹ : ℝ) < 0).trans_le hp))
  obtain ⟨T₁, F₁, hF₁, hid⟩ := QuaternionBundle.exists_forall_isIdentification
    (F := .trivial T) (F' := fun k => .trivial (Z k).metric.cylinder)
    (fun k => ⟨hpos k, fun _ _ _ _ _ _ =>
      contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩) hd hC hCs
  choose s hso hCs hid using hid
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (Z k).Slice) N :=
    ((e k).restrOpen (s k) (hso k)).restrOpen {p | 0 < ε k * p.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hm (k : κ) (p : ℝ × (Z k).Slice) : p ∈ (m k).source ↔ 0 < ε k * p.1 := by
    refine ⟨fun h => h.2, fun h => ?_⟩
    have h1 := (hs k p).2 ((by norm_num : (-2⁻¹ : ℝ) < 0).trans h)
    have h2 := hCs k (mem_image_of_mem (e k) h.le)
    exact ⟨⟨h1, by simpa only [mem_preimage, (e k).left_inv h1] using h2.2⟩, h⟩
  refine ⟨T₁, fun k => ⟨m k, hm k, ((hid k).restrOpen _).toIsIdentification⟩, τ,
    hF₁.isPositive.symm, fun k p hp => rfl, hτ, fun R => ?_,
    fun k p hp => hτ1 k p ((hm k p).1 hp).le, ?_, fun k l hkl => ?_⟩
  · refine (hK (max R 0) (le_max_right _ _)).of_isClosed_subset
      (isClosed_le hτ.continuous continuous_const) fun x (hx : τ x ≤ R) => ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro k ⟨p, hp, rfl⟩
    have hp' : max R 0 < ε k * p.1 := hp
    rw [hτ1 k p ((le_max_right R 0).trans hp'.le)] at hx
    exact ((le_max_left R 0).trans_lt hp').not_ge hx
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      obtain ⟨p, hp, rfl⟩ := (m k).image_source_eq_target.symm ▸ hx
      have h1 := (hm k p).1 hp
      exact h1.trans_eq (hτ1 k p h1.le).symm
    · intro (hx : 0 < τ x)
      obtain ⟨k, p, hp, rfl⟩ := hτ2 x hx.le
      exact ⟨k, (m k).map_source ((hm k p).2 (hτ1 k p hp ▸ hx))⟩
  · exact (hd hkl).mono (fun _ hx => hx.1.1) fun _ hx => hx.1.1

/-- **Parts of four-manifolds are bordisms.** -/
theorem HasEnds.exists_isEmbedded {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [T2Space M] [SigmaCompactSpace M] {m n : ℕ}
    {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {U : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) M}
    {e' : ∀ i, OpenPartialHomeomorph (ℝ × (Y' i).Slice) M} (h : HasEnds T U e e')
    (hU : U.Nonempty) :
    ∃ (X : Bordism Y Y') (a : OpenPartialHomeomorph X.Space M),
      X.IsEmbedded T U (fun i => e i) (fun i => e' i) a := by
  let O : TopologicalSpace.Opens M := ⟨U, h.isOpen⟩
  have : Nonempty O := hU.to_subtype
  let a : OpenPartialHomeomorph O M := O.openPartialHomeomorphSubtypeCoe this
  have hj : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Subtype.val : O → M) := isLocalDiffeomorph_subtype_val O
  have ha : (T.pull hj).IsPositive T a := (T.isIdentification_pull hj fun _ _ => rfl).isPositive
  have hat : a.target = U := O.openPartialHomeomorphSubtypeCoe_target this
  let Z : Fin m ⊕ Fin n → FramedSlice := Sum.elim Y Y'
  let ε : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => -1) fun _ => 1
  have hε : ∀ k, ε k * ε k = 1 := by rintro (i | i) <;> simp [ε]
  let f : ∀ k, OpenPartialHomeomorph (ℝ × (Z k).Slice) M
    | .inl i => e i
    | .inr i => e' i
  have hs : ∀ k p, p ∈ (f k).source ↔ -2⁻¹ < ε k * p.1
    | .inl i, p => (h.source_incoming i ▸ Iff.rfl : p ∈ (e i).source ↔ p.1 < 2⁻¹).trans
        (by simp [ε])
    | .inr i, p => (h.source_outgoing i ▸ Iff.rfl : p ∈ (e' i).source ↔ -2⁻¹ < p.1).trans
        (by simp [ε])
  have hpos : ∀ k, (Z k).metric.cylinder.IsPositive T (f k)
    | .inl i => h.isPositive_incoming i
    | .inr i => h.isPositive_outgoing i
  have hfU : ∀ k, (f k).target ⊆ U
    | .inl i => h.target_incoming i
    | .inr i => h.target_outgoing i
  have hsource (k) : ((f k).trans a.symm).source = (f k).source :=
    inter_eq_left.2 fun p hp => by
      rw [a.symm_source, mem_preimage, hat]
      exact hfU k ((f k).map_source hp)
  have htarget (k) : ((f k).trans a.symm).target = Subtype.val ⁻¹' (f k).target := univ_inter _
  have happly (k) {p} (hp : p ∈ (f k).source) : (a.symm (f k p) : M) = f k p :=
    a.right_inv (hat ▸ hfU k ((f k).map_source hp))
  have himage (k) {s} (hs : s ⊆ (f k).source) :
      ((f k).trans a.symm) '' s = Subtype.val ⁻¹' (f k '' s) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (happly k (hs hp)).symm⟩
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, Subtype.ext ((happly k (hs hp)).trans hpx)⟩
  have := (𝓘(ℝ, ℝ).prod (𝓡 3)).secondCountableTopology
  have := (𝓘(ℝ, ℝ).prod (𝓡 3)).locallyCompactSpace
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M
  have : LocallyCompactSpace O :=
    ChartedSpace.locallyCompactSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) O
  have hs0 (k) {p : ℝ × (Z k).Slice} (hp : 0 ≤ ε k * p.1) : p ∈ (f k).source :=
    (hs k p).2 ((by norm_num : (-2⁻¹ : ℝ) < 0).trans_le hp)
  obtain ⟨T₁, Φ, τ, hT₁, hΦ, hτ⟩ := exists_isEndSystem hε (e := fun k => (f k).trans a.symm)
    (fun k p => by rw [hsource]; exact hs k p) (fun k => (hpos k).trans ha.symm)
    (fun k => by
      rw [himage k (s := {p | 0 ≤ ε k * p.1}) fun p hp => hs0 k hp]
      rcases k with i | i
      · show IsClosed (Subtype.val ⁻¹' (e i '' {p | 0 ≤ -1 * p.1}) : Set U)
        simpa using h.isClosed_incoming i
      · show IsClosed (Subtype.val ⁻¹' (e' i '' {p | 0 ≤ 1 * p.1}) : Set U)
        simpa using h.isClosed_outgoing i)
    (fun k l hkl => by
      show Disjoint ((f k).trans a.symm).target ((f l).trans a.symm).target
      rw [htarget, htarget]
      refine Disjoint.preimage _ ?_
      have h1 := h.disjoint hkl
      rcases k with i | i <;> rcases l with j | j <;> exact h1)
    fun r hr => by
      rw [Subtype.isCompact_iff]
      have h1 (k) := himage k (s := {p | r < ε k * p.1}) fun p hp => hs0 k (hr.trans hp.le)
      simp only [h1, ← preimage_iUnion, ← preimage_compl]
      refine (Subtype.image_preimage_coe U _).symm ▸ ?_
      rw [iUnion_sum]
      show IsCompact (U \ ((⋃ i, e i '' {p | r < -1 * p.1}) ∪ ⋃ i, e' i '' {p | r < 1 * p.1}))
      simpa only [neg_one_mul, one_mul, lt_neg] using h.isCompact r hr
  have hpre (k) : IsPreconnected (f k).source := by
    have h1 : (f k).source = ((fun t => ε k * t) '' Ioi (-2⁻¹)) ×ˢ univ := by
      ext p
      have h2 (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hε, one_mul]
      refine (hs k p).trans ⟨fun h => ⟨⟨_, h, h2 _⟩, mem_univ _⟩, ?_⟩
      rintro ⟨⟨t, ht, h3⟩, -⟩
      rwa [← h3, h2]
    exact h1 ▸ (isPreconnected_Ioi.image _ (continuous_const_mul _).continuousOn).prod
      isPreconnected_univ
  refine ⟨{
    Space := O
    frame := T₁
    incoming := fun i => Φ (.inl i)
    outgoing := fun i => Φ (.inr i)
    time := τ
    isEndSystem := by
      convert hτ using 2 with k
      rcases k with i | i <;> rfl
    exists_pos := fun x => by
      obtain ⟨y, hy, h1⟩ := h.exists_mem_target x x.2
      rw [connectedComponentIn_eq_image (show (x : M) ∈ U from x.2)] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨k, hk⟩ : ∃ k, y ∈ ((f k).trans a.symm).target := by
        simp only [htarget]
        rcases h1 with ⟨i, hi⟩ | ⟨i, hi⟩
        exacts [⟨.inl i, hi⟩, ⟨.inr i, hi⟩]
      let p : ℝ × (Z k).Slice := (ε k, (((f k).trans a.symm).symm y).2)
      have h2 : 0 < ε k * p.1 := (hε k).symm ▸ one_pos
      have h3 : (Φ k).map p ∈ ((f k).trans a.symm).target :=
        hΦ k p h2 ▸ ((f k).trans a.symm).map_source (hsource k ▸ hs0 k h2.le)
      have h4 : IsPreconnected ((f k).trans a.symm).target :=
        ((f k).trans a.symm).image_source_eq_target ▸
          (hsource k ▸ hpre k).image _ ((f k).trans a.symm).continuousOn
      exact ⟨_, connectedComponent_eq hy ▸ h4.subset_connectedComponent hk h3,
        h2.trans_eq (hτ.apply_map k p (((Φ k).mem_source_map p).2 h2)).symm⟩ }, a, ?_⟩
  have h1 := hT₁.trans ha
  rw [OpenPartialHomeomorph.refl_trans] at h1
  refine ⟨h1, rfl, hat, fun i p hp => ?_, fun i p hp => ?_⟩
  · have h2 : 0 < ε (.inl i) * p.1 := by simpa [ε] using hp
    exact (congrArg a (hΦ (.inl i) p h2)).trans (happly (.inl i) (hs0 (.inl i) h2.le))
  · have h2 : 0 < ε (.inr i) * p.1 := by simpa [ε] using hp
    exact (congrArg a (hΦ (.inr i) p h2)).trans (happly (.inr i) (hs0 (.inr i) h2.le))

end FurtherProofs.MonopoleKnot
