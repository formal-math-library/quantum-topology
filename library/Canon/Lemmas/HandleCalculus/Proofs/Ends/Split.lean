/-
Splittings by the index on four-manifolds with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthCuts

/-!
# Splittings by the index

A splitting of a standard pseudo-gradient is a pair of nested standard cuts which leave below
them the zeros of index at most one and those of index at most two: it splits a cobordism into
the part of index at most one, the two-handles and the rest.  Two splittings are equivalent if an
isotopy of compact support carries the cuts to the cuts.  All splittings of one field are
equivalent; unlike the nodes they do not see slides of two-handles over two-handles.

## Main definitions

* `HandleCalculus.Ends.IsSplit`, `IsSplitOf`: splittings of a field and of a function;
* `HandleCalculus.Ends.SplitEquiv`: equivalence of pairs of cuts.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_isSplit`: existence;
* `HandleCalculus.Ends.IsGradient.splitEquiv`: any two splittings of one field are equivalent.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (E : Ends 4 M)

/-- Two nested standard cuts of a field with the zeros of index at most one below the first and
those of index at most two below the second. -/
structure IsSplit (X : M → EuclideanSpace ℝ (Fin 4)) (c : (M → ℝ) × (M → ℝ)) : Prop where
  /-- The first cut is crossed upwards. -/
  isFlowCut_fst : IsFlowCut X c.1
  /-- The first cut is standard. -/
  isStdCut_fst : E.IsStdCut c.1
  /-- The second cut is crossed upwards. -/
  isFlowCut_snd : IsFlowCut X c.2
  /-- The second cut is standard. -/
  isStdCut_snd : E.IsStdCut c.2
  /-- The zeros below the first cut. -/
  neg_fst : ∀ p i, IsLinearZero X p i → (c.1 p < 0 ↔ i ≤ 1)
  /-- The zeros below the second cut. -/
  neg_snd : ∀ p i, IsLinearZero X p i → (c.2 p < 0 ↔ i ≤ 2)
  /-- The first cut lies below the second. -/
  nested : ∀ x, c.1 x ≤ 0 → c.2 x < 0

/-- The pair of cuts is a splitting of a standard pseudo-gradient of `f` with linear zeros. -/
def IsSplitOf (f : M → ℝ) (c : (M → ℝ) × (M → ℝ)) : Prop :=
  ∃ X, E.IsGradient f X ∧ (∀ p, X p = 0 → ∃ i, IsLinearZero X p i) ∧ E.IsSplit X c

omit [IsManifold (𝓡 4) ∞ M] in
/-- An isotopy of compact support carries the cuts of one pair, with their lower sides, to those
of the other. -/
def SplitEquiv (c d : (M → ℝ) × (M → ℝ)) : Prop :=
  ∃ ψ : M → M, IsFlowMap ψ ∧
    (∀ x, (d.1 (ψ x) < 0 ↔ c.1 x < 0) ∧ (d.1 (ψ x) = 0 ↔ c.1 x = 0)) ∧
    ∀ x, (d.2 (ψ x) < 0 ↔ c.2 x < 0) ∧ (d.2 (ψ x) = 0 ↔ c.2 x = 0)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Equivalence of pairs of cuts is reflexive. -/
theorem SplitEquiv.refl (c : (M → ℝ) × (M → ℝ)) : SplitEquiv c c :=
  ⟨id, .id, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Equivalence of pairs of cuts is symmetric. -/
theorem SplitEquiv.symm {c d : (M → ℝ) × (M → ℝ)} (h : SplitEquiv c d) : SplitEquiv d c := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := h
  obtain ⟨χ, hχ, -, hr⟩ := hψ.exists_inverse
  refine ⟨χ, hχ, fun y => ?_, fun y => ?_⟩
  · have := h₁ (χ y)
    rw [hr y] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · have := h₂ (χ y)
    rw [hr y] at this
    exact ⟨this.1.symm, this.2.symm⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Equivalence of pairs of cuts is transitive. -/
theorem SplitEquiv.trans {c d e : (M → ℝ) × (M → ℝ)} (h : SplitEquiv c d) (h' : SplitEquiv d e) :
    SplitEquiv c e := by
  obtain ⟨ψ, hψ, h₁, h₂⟩ := h
  obtain ⟨χ, hχ, k₁, k₂⟩ := h'
  exact ⟨χ ∘ ψ, hχ.comp hψ, fun x => ⟨(k₁ _).1.trans (h₁ x).1, (k₁ _).2.trans (h₁ x).2⟩,
    fun x => ⟨(k₂ _).1.trans (h₂ x).1, (k₂ _).2.trans (h₂ x).2⟩⟩

variable {E} [T2Space M] {f h k : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

namespace IsGradient

variable (hX : E.IsGradient f X) (hf : E.IsMorse f) (hφ : IsFlowOf φ X)
include hX hf hφ

omit [T2Space M] hX hf in
/-- A shift of a cut along the flow is a cut. -/
theorem isFlowCut_comp_flow (hh : IsFlowCut X h) (T : ℝ) : IsFlowCut X fun x => h (φ T x) := by
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => h (φ T x) :=
    hh.contMDiff.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨hs, fun x hx => ?_⟩
  rw [hφ.differential_eq_of_hasDerivAt hs (d := differential (𝓡 4) 𝓘(ℝ, ℝ) h (φ T x) (X (φ T x)))]
  · exact hh.pos _ hx
  · have hd := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) (φ T x) 0
    rw [hφ.map_zero] at hd
    exact hd.congr_of_eventuallyEq
      (Eventually.of_forall fun t => congrArg h (by rw [← hφ.map_add, add_comm, hφ.map_add]))

/-- A cut is shifted below another one which has all zeros of the first below it. -/
theorem exists_shift_below (hh : IsFlowCut X h) (hhs : E.IsStdCut h) (hk : IsFlowCut X k)
    (hks : E.IsStdCut k) (hz : ∀ p, X p = 0 → h p < 0 → k p < 0) :
    ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ x, h (φ T x) ≤ 0 → k x < 0 := by
  have hc := hh.contMDiff.continuous
  have hkc := hk.contMDiff.continuous
  -- below the second cut at some time and so at all earlier ones
  have hdown : ∀ {x : M} {s t : ℝ}, s ≤ t → k (φ t x) < 0 → k (φ s x) < 0 := fun {x s t} hst ht =>
    not_le.1 fun hge => by
      rcases hst.eq_or_lt with rfl | hlt
      · exact ht.not_ge hge
      · exact (hk.pos_of_lt hφ hge hlt).not_gt ht
  -- each point of the level gets below the second cut
  have hlev : ∀ x, h x = 0 → ∃ t, k (φ (-t) x) < 0 := fun x hx => by
    suffices hev : ∀ᶠ t in atBot, k (φ t x) < 0 by
      obtain ⟨s, hs⟩ := hev.exists
      exact ⟨-s, by rwa [neg_neg]⟩
    rcases hX.backward_limit hf hφ x with ⟨a, ha, hta⟩ | hta
    · refine ((hkc.tendsto a).comp hta).eventually (eventually_lt_nhds (hz a ha ?_))
      refine (hh.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right fun hgt => ?_
      obtain ⟨s, hs, hs0⟩ := ((((hc.tendsto a).comp hta).eventually (eventually_gt_nhds hgt)).and
        (eventually_lt_atBot 0)).exists
      have := hh.pos_of_lt hφ (le_of_lt hs) hs0
      rw [hφ.map_zero, hx] at this
      exact this.false
    · exact hta.eventually hks.neg
  have hcov : {x | h x = 0} ⊆ ⋃ t : ℝ, {x | k (φ (-t) x) < 0} := fun x hx =>
    mem_iUnion.2 (hlev x hx)
  obtain ⟨S, hS⟩ := (hhs.isCompact_level hc).elim_finite_subcover _
    (fun t => isOpen_lt (hkc.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id)))
      continuous_const) hcov
  obtain ⟨T₀, hT₀⟩ := S.finite_toSet.bddAbove
  refine ⟨T₀, fun T hT x hx => ?_⟩
  have hlevel : ∀ y, h y = 0 → ∀ t ≤ -T, k (φ t y) < 0 := fun y hy t ht => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hS hy)
    exact hdown (ht.trans (neg_le_neg ((hT₀ hs).trans hT))) hys
  by_cases hcr : ∃ s, 0 ≤ s ∧ h (φ s (φ T x)) = 0
  · obtain ⟨s, hs, hsx⟩ := hcr
    have := hlevel _ hsx (-(s + T)) (by linarith)
    rwa [← hφ.map_add s, ← hφ.map_add, show -(s + T) + (s + T) = 0 by ring, hφ.map_zero] at this
  · simp only [not_exists, not_and] at hcr
    have hneg : ∀ s, 0 ≤ s → h (φ s (φ T x)) < 0 := fun s hs => not_le.1 fun hge => by
      have hcs : Continuous fun s => h (φ s (φ T x)) :=
        hc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
      obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hs hcs.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hφ.map_zero]; exact hx, hge⟩)
      exact hcr u hu.1 hu0
    by_contra hge
    rcases hX.forward_limit hf hφ (φ T x) with ⟨b, hb, htb⟩ | htb
    · have hb0 : h b ≤ 0 := le_of_tendsto ((hc.tendsto b).comp htb)
        ((eventually_ge_atTop 0).mono fun s hs => (hneg s hs).le)
      obtain ⟨s, hsk, hs⟩ := ((((hkc.tendsto b).comp htb).eventually (eventually_lt_nhds
        (hz b hb (hb0.lt_of_ne (hh.ne_zero_of_field_eq_zero hb))))).and
          (eventually_ge_atTop (-T))).exists
      refine hge ?_
      have := hdown (x := x) (s := 0) (t := s + T) (by linarith) (by rwa [hφ.map_add])
      rwa [hφ.map_zero] at this
    · obtain ⟨s, hsp, hs⟩ := ((htb.eventually hhs.pos).and (eventually_ge_atTop 0)).exists
      exact hsp.not_gt (hneg s hs)

/-- **Existence.**  A standard pseudo-gradient with linear zeros and without orbits which descend
in the index has a splitting. -/
theorem exists_isSplit [SigmaCompactSpace M] (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hno : ∀ x p q i j, IsLinearZero X p i → IsLinearZero X q j → j ≤ i →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ c, E.IsSplit X c := by
  have hL : ∀ m : ℕ, ∃ h, IsFlowCut X h ∧ E.IsStdCut h ∧
      ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ m) := fun m => by
    have hnc : HasNoConnection X φ {p | ∃ i ≤ m, IsLinearZero X p i} := by
      rintro x a b ha - haL ⟨j, hj, hb⟩ hbot htop
      obtain ⟨i, hi⟩ := hlin a ha
      have him : m < i := not_le.1 fun hle => haL ⟨i, hle, hi⟩
      have e := hno x a b i j hi hb (by omega) hbot htop
      have hfix : Tendsto (fun t => φ t x) atBot (𝓝 b) := tendsto_const_nhds.congr fun t => by
        rw [e, hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hb.field_eq_zero]
      have := (tendsto_nhds_unique hfix hbot ▸ hb).unique hi
      omega
    obtain ⟨h, hh, hhs, hz, -⟩ := hX.exists_isFlowCut hf hφ hnc
    refine ⟨h, hh, hhs, fun p i hp => ?_⟩
    rw [hz p hp.field_eq_zero]
    exact ⟨fun ⟨j, hj, hj'⟩ => (hp.unique hj').trans_le hj, fun hi => ⟨i, hi, hp⟩⟩
  obtain ⟨h₁, hh₁, hs₁, hn₁⟩ := hL 1
  obtain ⟨h₂, hh₂, hs₂, hn₂⟩ := hL 2
  obtain ⟨T, hT⟩ := hX.exists_shift_below hf hφ hh₁ hs₁ hh₂ hs₂ fun p hp hlt => by
    obtain ⟨i, hi⟩ := hlin p hp
    exact (hn₂ p i hi).2 (le_trans ((hn₁ p i hi).1 hlt) one_le_two)
  refine ⟨(fun x => h₁ (φ T x), h₂), isFlowCut_comp_flow hφ hh₁ T,
    hs₁.comp_flow hh₁.contMDiff.continuous hφ T, hh₂, hs₂, fun p i hp => ?_, hn₂,
    fun x hx => hT T le_rfl x hx⟩
  show h₁ (φ T p) < 0 ↔ i ≤ 1
  rw [hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hp.field_eq_zero, hn₁ p i hp]

omit [T2Space M] hX hf in
/-- Between two points of one orbit below a cut the orbit stays below. -/
theorem segment_neg (hk : IsFlowCut X k) {x : M} {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : k x < 0) (h1 : k (φ T x) < 0) : k (φ (u * T) x) < 0 := by
  refine not_le.1 fun hge => ?_
  rcases lt_or_ge (u * T) T with hlt | hge'
  · exact (hk.pos_of_lt hφ hge hlt).not_gt h1
  rcases lt_or_ge (u * T) 0 with hlt | hge''
  · have := hk.pos_of_lt hφ hge hlt
    rw [hφ.map_zero] at this
    exact this.not_gt h0
  rcases hge'.eq_or_lt with e | hlt
  · rw [e] at h1; exact h1.not_ge hge
  rcases hge''.eq_or_lt with e | hlt'
  · rw [← e, hφ.map_zero] at hge; exact h0.not_ge hge
  rcases le_total 0 T with hT | hT <;> nlinarith [hu.1, hu.2]

omit [T2Space M] hX hf in
/-- Between two points of one orbit above a cut the orbit stays above. -/
theorem segment_pos (hk : IsFlowCut X k) {x : M} {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : 0 < k x) (h1 : 0 < k (φ T x)) : 0 < k (φ (u * T) x) := by
  rcases le_total 0 T with hT | hT
  · rcases (mul_nonneg hu.1 hT).eq_or_lt with e | hlt
    · rwa [← e, hφ.map_zero]
    · exact hk.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero]; exact h0.le) hlt
  · rcases (show T ≤ u * T by nlinarith [hu.2]).eq_or_lt with e | hlt
    · rwa [← e]
    · exact hk.pos_of_lt hφ h1.le hlt

variable [SigmaCompactSpace M]

/-- Changing the first cut of a splitting. -/
theorem splitEquiv_fst {h' : M → ℝ} (hh : IsFlowCut X h) (hhs : E.IsStdCut h)
    (hh' : IsFlowCut X h') (hhs' : E.IsStdCut h') (hk : IsFlowCut X k)
    (hz : ∀ p, X p = 0 → (h' p < 0 ↔ h p < 0)) (hn : ∀ x, h x ≤ 0 → k x < 0)
    (hn' : ∀ x, h' x ≤ 0 → k x < 0) : SplitEquiv (h, k) (h', k) := by
  have hkc := hk.contMDiff.continuous
  obtain ⟨ψ, Y, -, hψ, hψm, hlevel, hlow, hcross, hfix⟩ := hX.exists_flow_crossPoint_within hf hφ
    hh hhs hh' hhs' hz (O := {x | k x < 0}) (isOpen_lt hkc continuous_const) fun x hx u hu => by
      refine segment_neg hφ hk hu (hn x hx.le) (hn' _ ?_)
      have hx' : x ∈ IsFlowCut.crossed φ h' := by
        rw [← hX.crossed_eq hf hφ hh hhs hh' hhs' fun p hp => (hz p hp).symm]
        exact ⟨0, by rwa [hφ.map_zero]⟩
      rw [hh.crossTime_eq hφ (x := x) (t := 0) (by simpa [hφ.map_zero] using hx), zero_sub]
      exact (IsFlowCut.apply_crossTime hx').le
  refine ⟨ψ 1, hψm, fun x => ⟨hlow x, hlevel x⟩, fun x => ?_⟩
  rcases lt_or_ge (k x) 0 with hlt | hge
  · have : k (ψ 1 x) < 0 := not_le.1 fun hge => by
      have := congrArg (ψ (-1)) (hfix (ψ 1 x) hge.not_gt)
      rw [hψ.neg_apply, hψ.neg_apply] at this
      exact hlt.not_ge (this ▸ hge)
    exact ⟨iff_of_true this hlt, iff_of_false this.ne hlt.ne⟩
  · rw [hfix x hge.not_gt]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Changing the second cut of a splitting. -/
theorem splitEquiv_snd {k' : M → ℝ} (hk : IsFlowCut X k) (hks : E.IsStdCut k)
    (hk' : IsFlowCut X k') (hks' : E.IsStdCut k') (hh : IsFlowCut X h)
    (hz : ∀ p, X p = 0 → (k' p < 0 ↔ k p < 0)) (hn : ∀ x, h x ≤ 0 → k x < 0)
    (hn' : ∀ x, h x ≤ 0 → k' x < 0) : SplitEquiv (h, k) (h, k') := by
  have hhc := hh.contMDiff.continuous
  obtain ⟨ψ, Y, -, hψ, hψm, hlevel, hlow, -, hfix⟩ := hX.exists_flow_crossPoint_within hf hφ
    hk hks hk' hks' hz (O := {x | 0 < h x}) (isOpen_lt continuous_const hhc) fun x hx u hu => by
      refine segment_pos hφ hh hu (not_le.1 fun hle => (hn x hle).ne hx) (not_le.1 fun hle => ?_)
      have hx' : x ∈ IsFlowCut.crossed φ k' := by
        rw [← hX.crossed_eq hf hφ hk hks hk' hks' fun p hp => (hz p hp).symm]
        exact ⟨0, by rwa [hφ.map_zero]⟩
      have := hn' _ hle
      rw [hk.crossTime_eq hφ (x := x) (t := 0) (by simpa [hφ.map_zero] using hx), zero_sub] at this
      exact this.ne (IsFlowCut.apply_crossTime hx')
  refine ⟨ψ 1, hψm, fun x => ?_, fun x => ⟨hlow x, hlevel x⟩⟩
  rcases lt_or_ge 0 (h x) with hpos | hle
  · have : 0 < h (ψ 1 x) := not_le.1 fun hle => by
      have := congrArg (ψ (-1)) (hfix (ψ 1 x) hle.not_gt)
      rw [hψ.neg_apply, hψ.neg_apply] at this
      exact hpos.not_ge (this ▸ hle)
    exact ⟨iff_of_false this.not_gt hpos.not_gt, iff_of_false this.ne' hpos.ne'⟩
  · rw [hfix x hle.not_gt]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Uniqueness.**  Any two splittings of one standard pseudo-gradient are equivalent. -/
theorem splitEquiv (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {c d : (M → ℝ) × (M → ℝ)}
    (hc : E.IsSplit X c) (hd : E.IsSplit X d) : SplitEquiv c d := by
  have hzero : ∀ p, X p = 0 → ∀ T, c.1 (φ T p) = c.1 p := fun p hp T => by
    rw [hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hp]
  have hz₁ : ∀ p, X p = 0 → (d.1 p < 0 ↔ c.1 p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := hlin p hp
    rw [hd.neg_fst p i hi, hc.neg_fst p i hi]
  have hz₂ : ∀ p, X p = 0 → (d.2 p < 0 ↔ c.2 p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := hlin p hp
    rw [hd.neg_snd p i hi, hc.neg_snd p i hi]
  have hup : ∀ p, X p = 0 → c.1 p < 0 → c.2 p < 0 := fun p hp h =>
    hc.nested p h.le
  obtain ⟨S, hS⟩ := hX.exists_shift_below hf hφ hc.isFlowCut_fst hc.isStdCut_fst hc.isFlowCut_snd
    hc.isStdCut_snd hup
  obtain ⟨S', hS'⟩ := hX.exists_shift_below hf hφ hc.isFlowCut_fst hc.isStdCut_fst hd.isFlowCut_snd
    hd.isStdCut_snd fun p hp h => (hz₂ p hp).2 (hup p hp h)
  set T := max S S'
  set g : M → ℝ := fun x => c.1 (φ T x)
  have hg : IsFlowCut X g := isFlowCut_comp_flow hφ hc.isFlowCut_fst T
  have hgs : E.IsStdCut g := hc.isStdCut_fst.comp_flow hc.isFlowCut_fst.contMDiff.continuous hφ T
  have hgc : ∀ x, g x ≤ 0 → c.2 x < 0 := hS T (le_max_left _ _)
  have hgd : ∀ x, g x ≤ 0 → d.2 x < 0 := hS' T (le_max_right _ _)
  have hgz : ∀ p, X p = 0 → g p = c.1 p := fun p hp => hzero p hp T
  exact ((hX.splitEquiv_fst hf hφ hc.isFlowCut_fst hc.isStdCut_fst hg hgs hc.isFlowCut_snd
    (fun p hp => by rw [hgz p hp]) hc.nested hgc).trans
      (hX.splitEquiv_snd hf hφ hc.isFlowCut_snd hc.isStdCut_snd hd.isFlowCut_snd hd.isStdCut_snd
        hg hz₂ hgc hgd)).trans
    (hX.splitEquiv_fst hf hφ hg hgs hd.isFlowCut_fst hd.isStdCut_fst hd.isFlowCut_snd
      (fun p hp => by rw [hz₁ p hp, hgz p hp]) hgd hd.nested)

end IsGradient

end Ends

end HandleCalculus

end
