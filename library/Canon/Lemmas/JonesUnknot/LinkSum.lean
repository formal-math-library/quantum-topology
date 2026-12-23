/-
A connected sum of links seen from above, and its Jones polynomial.
-/
import Canon.Lemmas.JonesUnknot.SumNumbering
import Canon.Lemmas.Knot.LinkSumCard
import Canon.Lemmas.Knot.SumPositionCodes
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesLinkSum

/-!
# The Jones polynomial of a connected sum of links

Links in sum position are seen from above as a sum of two link diagrams: on each side of the wall
the sum runs with one of the summands, and the arc and the caps in the wall meet nothing.  A small
shear makes the three projections regular at once.  So a connected sum of links has a diagram that
is a sum of diagrams of the summands, and the Jones polynomial is multiplicative.

## Main results

* `Diagram.PlaneDiagram.isLinkSum_of_isSumPosition`
* `JonesUnknot.exists_isLinkSum_of_isConnectedSum`
* `JonesUnknot.jones_eq_mul_of_isConnectedSum`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Diagram.PlaneDiagram

open Knot

variable {m n : ℕ} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D' : PlaneDiagram m} {D : PlaneDiagram n}

/-- One side of a link in sum position, seen from above.  Let the components of `M` be those of `K`
in the half-space `0 < σ x`, except that the component `a` follows one of `K` where `0 < σ cos t`
and the unit circle of the plane `z = 0` elsewhere.  Then the crossings of `M` are those of `K` in
the half-plane `0 < σ x`. -/
theorem followsAtCrossings_of_side (hM : D'.IsProjectionOf M) (hK : D.IsProjectionOf K)
    {e : Fin m ↪ Fin n} {a : Fin m} {σ : ℝ}
    (hoff : ∀ b, b ≠ a → K (e b) = M b ∧ ∀ t, 0 < σ * M b t 0)
    (hpos : ∀ t, 0 < σ * Real.cos t → K (e a) t = M a t ∧ 0 < σ * M a t 0)
    (hcap : ∀ t, σ * Real.cos t ≤ 0 → M a t = !₂[Real.cos t, Real.sin t, 0])
    (hall : ∀ j t, 0 < σ * K j t 0 → ∃ b, e b = j ∧ K j t = M b t) :
    D.FollowsAtCrossings D' e ∧ (∀ p, p ∈ D'.crossings ↔ p ∈ D.crossings ∧ 0 < σ * p 0) ∧
      ∀ t, D' a t ∈ D'.crossings → 0 < σ * Real.cos t := by
  have hM0 : ∀ b t, D' b t 0 = M b t 0 := fun b t => by rw [hM.1]; rfl
  have hK0 : ∀ j t, D j t 0 = K j t 0 := fun j t => by rw [hK.1]; rfl
  have hcos : ∀ t, 0 < σ * M a t 0 → 0 < σ * Real.cos t := fun t ht => by
    by_contra hcon
    rw [hcap t (not_lt.1 hcon)] at ht
    exact hcon ht
  -- near its points in the half-space, the link `M` is a part of `K`
  have hnear : ∀ b t, 0 < σ * M b t 0 → K (e b) =ᶠ[𝓝 t] M b := by
    intro b t ht
    by_cases hb : b = a
    · subst hb
      exact Filter.eventually_of_mem ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun u : ℝ => σ * Real.cos u)).mem_nhds (hcos t ht)) fun u hu => (hpos u hu).1
    · exact .of_forall fun u => congrFun (hoff b hb).1 u
  have hside : ∀ p ∈ D'.crossings, 0 < σ * p 0 := by
    rintro p ⟨b, b', s, s', hs, hs', hne⟩
    by_contra hcon
    have key : ∀ b t, D' b t = p → b = a ∧ M a t = !₂[Real.cos t, Real.sin t, 0] := by
      intro b t ht
      have h0 : ¬ 0 < σ * M b t 0 := by rwa [← hM0, ht]
      have hb : b = a := by_contra fun hb => h0 ((hoff b hb).2 t)
      exact ⟨hb, hcap t (not_lt.1 fun hc => h0 (hb ▸ (hpos t hc).2))⟩
    obtain ⟨rfl, h1⟩ := key b s hs
    obtain ⟨rfl, h2⟩ := key b' s' hs'
    have h3 := hs.trans hs'.symm
    rw [hM.1, hM.1, h1, h2] at h3
    exact hne ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq
      (by simpa [vertProj] using congrArg (fun v => v 0) h3)
      (by simpa [vertProj] using congrArg (fun v => v 1) h3)⟩
  have hev : ∀ b t, D' b t ∈ D'.crossings → K (e b) =ᶠ[𝓝 t] M b := fun b t ht =>
    hnear b t (by rw [← hM0]; exact hside _ ht)
  have hD : ∀ b t, D' b t ∈ D'.crossings → D (e b) =ᶠ[𝓝 t] D' b := fun b t ht =>
    (hev b t ht).mono fun u hu => by rw [hK.1, hM.1, hu]
  refine ⟨fun b t ht => ⟨(hD b t ht).eq_of_nhds, (hD b t ht).deriv_eq, ?_⟩, fun p => ⟨fun hp => ?_,
    fun ⟨hp, h0⟩ => ?_⟩, fun t ht => hcos t (by rw [← hM0]; exact hside _ ht)⟩
  · obtain ⟨b', t', h', hne⟩ := D'.exists_not_sameParam_of_mem_crossings ht
    have ht' : D' b' t' ∈ D'.crossings := h' ▸ ht
    rw [hM.2 b b' t t' h'.symm hne, hK.2 (e b) (e b') t t'
      (by rw [(hD b t ht).eq_of_nhds, (hD b' t' ht').eq_of_nhds, h'])
      fun hs => hne ⟨e.injective hs.1, hs.2⟩, (hev b t ht).eq_of_nhds, (hev b' t' ht').eq_of_nhds]
  · refine ⟨?_, hside p hp⟩
    obtain ⟨b, b', s, s', hs, hs', hne⟩ := id hp
    exact ⟨e b, e b', s, s', (hD b s (hs ▸ hp)).eq_of_nhds.trans hs,
      (hD b' s' (hs' ▸ hp)).eq_of_nhds.trans hs', fun h => hne ⟨e.injective h.1, h.2⟩⟩
  · obtain ⟨j, j', s, s', hs, hs', hne⟩ := hp
    obtain ⟨b, rfl, hb⟩ := hall j s (by rwa [← hK0, hs])
    obtain ⟨b', rfl, hb'⟩ := hall j' s' (by rwa [← hK0, hs'])
    exact ⟨b, b', s, s', by rw [← hs, hM.1, hK.1, hb], by rw [← hs', hM.1, hK.1, hb'],
      fun h => hne ⟨congrArg e h.1, h.2⟩⟩

/-- Links in sum position are seen from above as a sum of diagrams. -/
theorem isLinkSum_of_isSumPosition {n₁ n₂ : ℕ} {k₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {D₁ : PlaneDiagram n₁} {D₂ : PlaneDiagram n₂} {D : PlaneDiagram n} (h₁ : D₁.IsProjectionOf k₁)
    (h₂ : D₂.IsProjectionOf k₂) (h : D.IsProjectionOf k) {e₁ : Fin n₁ ↪ Fin n} {e₂ : Fin n₂ ↪ Fin n}
    {i₁ : Fin n₁} {i₂ : Fin n₂} (he : e₁ i₁ = e₂ i₂)
    (hsum : IsSumPosition (k₁ i₁) (k₂ i₂) (k (e₁ i₁)))
    (hoff₁ : ∀ b, b ≠ i₁ → k (e₁ b) = k₁ b ∧ ∀ t, k₁ b t 0 < 0)
    (hoff₂ : ∀ c, c ≠ i₂ → k (e₂ c) = k₂ c ∧ ∀ t, 0 < k₂ c t 0)
    (hcover : ∀ j, (∃ b, e₁ b = j) ∨ ∃ c, e₂ c = j) (hn : n + 1 = n₁ + n₂) :
    IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂ := by
  -- a component of the sum is the common one or lies on one side
  have hcase : ∀ j, j = e₁ i₁ ∨ (∃ b, b ≠ i₁ ∧ e₁ b = j) ∨ ∃ c, c ≠ i₂ ∧ e₂ c = j := by
    intro j
    rcases hcover j with ⟨b, rfl⟩ | ⟨c, rfl⟩
    · by_cases hb : b = i₁
      exacts [.inl (hb ▸ rfl), .inr (.inl ⟨b, hb, rfl⟩)]
    · by_cases hc : c = i₂
      exacts [.inl (hc ▸ he.symm), .inr (.inr ⟨c, hc, rfl⟩)]
  have hneg : ∀ t, k (e₁ i₁) t 0 < 0 ↔ Real.cos t < 0 := fun t => by
    rw [← not_le, ← not_le, hsum.apply_zero_nonneg_iff]
  have hpos : ∀ t, 0 < k (e₁ i₁) t 0 ↔ 0 < Real.cos t := fun t => by
    rw [← not_le, ← not_le, hsum.apply_zero_nonpos_iff]
  obtain ⟨f₁, c₁, p₁⟩ := followsAtCrossings_of_side h₁ h (e := e₁) (a := i₁) (σ := -1)
    (fun b hb => ⟨(hoff₁ b hb).1, fun t => by linarith [(hoff₁ b hb).2 t]⟩)
    (fun t ht => ⟨hsum.2.2.2 t (by linarith), by
      linarith [hsum.1.apply_zero_neg (t := t) (by linarith)]⟩)
    (fun t ht => hsum.1.eq_circle (by linarith)) fun j t ht => by
      rcases hcase j with rfl | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact ⟨i₁, rfl, hsum.2.2.2 t ((hneg t).1 (by linarith)).le⟩
      · exact ⟨b, rfl, congrFun (hoff₁ b hb).1 t⟩
      · rw [(hoff₂ c hc).1] at ht
        linarith [(hoff₂ c hc).2 t]
  obtain ⟨f₂, c₂, p₂⟩ := followsAtCrossings_of_side h₂ h (e := e₂) (a := i₂) (σ := 1)
    (fun b hb => ⟨(hoff₂ b hb).1, fun t => by linarith [(hoff₂ b hb).2 t]⟩)
    (fun t ht => ⟨he ▸ hsum.2.2.1 t (by linarith), by
      linarith [hsum.2.1.apply_zero_pos (t := t) (by linarith)]⟩)
    (fun t ht => hsum.2.1.eq_circle (by linarith)) fun j t ht => by
      rcases hcase j with rfl | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact ⟨i₂, he.symm, hsum.2.2.1 t ((hpos t).1 (by linarith)).le⟩
      · rw [(hoff₁ b hb).1] at ht
        linarith [(hoff₁ b hb).2 t]
      · exact ⟨c, rfl, congrFun (hoff₂ c hc).1 t⟩
  refine ⟨f₁, f₂, ?_, ?_, fun b c => ⟨fun hbc => ?_, ?_⟩, hn, fun t ht => by linarith [p₁ t ht],
    fun t ht => by linarith [p₂ t ht]⟩
  · ext p
    rw [mem_union, c₁, c₂]
    refine ⟨fun hp => ?_, fun hp => hp.elim And.left And.left⟩
    rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
    · exact .inl ⟨hp, by linarith⟩
    · exfalso
      obtain ⟨j, j', s, s', hs, hs', hne⟩ := hp
      have key : ∀ j t, D j t = p → j = e₁ i₁ ∧ Real.cos t = 0 := by
        intro j t ht
        have h3 : k j t 0 = 0 := by rw [← h0, ← ht, h.1]; rfl
        rcases hcase j with rfl | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
        · exact ⟨rfl, (hsum.apply_zero_eq_zero_iff t).1 h3⟩
        · rw [(hoff₁ b hb).1] at h3
          exact absurd h3 ((hoff₁ b hb).2 t).ne
        · rw [(hoff₂ c hc).1] at h3
          exact absurd h3 ((hoff₂ c hc).2 t).ne'
      obtain ⟨rfl, hc⟩ := key j s hs
      obtain ⟨rfl, hc'⟩ := key j' s' hs'
      have h3 := hs.trans hs'.symm
      rw [h.1, h.1] at h3
      rcases hsum.cos_neg_or_cos_pos_of_vertProj_eq h3 fun hm => hne ⟨rfl, hm⟩ with h4 | h4
      exacts [h4.1.ne hc, h4.1.ne' hc]
    · exact .inr ⟨hp, by linarith⟩
  · exact disjoint_left.2 fun p hp hp' => by linarith [((c₁ p).1 hp).2, ((c₂ p).1 hp').2]
  · by_cases hb : b = i₁
    · exact ⟨hb, (e₂.injective (he ▸ hb ▸ hbc)).symm⟩
    · by_cases hc : c = i₂
      · exact ⟨e₁.injective (he ▸ hc ▸ hbc), hc⟩
      · have h3 := (hoff₁ b hb).2 0
        rw [← (hoff₁ b hb).1, hbc, (hoff₂ c hc).1] at h3
        exact absurd h3 ((hoff₂ c hc).2 0).not_gt
  · rintro ⟨rfl, rfl⟩
    exact he

end Diagram.PlaneDiagram

namespace JonesUnknot

open Knot Diagram RegularProjection PlaneDiagram

variable {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Small shears keep finitely many closed curves in the half-space `0 < σ x`. -/
theorem exists_forall_shear_pos {m : ℕ} (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {a : Fin m} {σ : ℝ} (h : ∀ b, b ≠ a → ∀ t, 0 < σ * M b t 0) :
    ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε → ∀ b, b ≠ a → ∀ t,
      0 < σ * shear w 1 (M b t) 0 := by
  have key : ∀ b, ∃ ε > 0, ∀ w : EuclideanSpace ℝ (Fin 3), |w 0| < ε → b ≠ a → ∀ t,
      0 < σ * shear w 1 (M b t) 0 := by
    intro b
    by_cases hb : b = a
    · exact ⟨1, one_pos, fun _ _ h => absurd hb h⟩
    obtain ⟨ε, hε, hs⟩ := exists_forall_shear_apply_zero_neg (k := fun t => (-σ) • M b t)
      (a := fun _ => 0) (by have := (M.contDiff b).continuous; fun_prop) continuous_const
      (fun t => by simp only [M.periodic b t]) (fun _ => rfl) fun t _ => by
        have := h b hb t
        simpa using this
    refine ⟨ε, hε, fun w hw _ t => ?_⟩
    have := hs w hw t le_rfl
    rw [map_smul] at this
    simpa using this
  choose ε hε hs using key
  have : Nonempty (Fin m) := ⟨a⟩
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min ε
  exact ⟨ε b₀, hε b₀, fun w hw b => hs b w (hw.trans_le (hb₀ b))⟩

/-- **Diagrams of a connected sum of links.**  A connected sum of links has a diagram that is a sum
of diagrams of the two summands. -/
theorem exists_isLinkSum_of_isConnectedSum (h : L₁.IsConnectedSum L₂ L) :
    ∃ (D₁ : PlaneDiagram n₁) (D₂ : PlaneDiagram n₂) (D : PlaneDiagram n) (e₁ : Fin n₁ ↪ Fin n)
      (e₂ : Fin n₂ ↪ Fin n) (i₁ : Fin n₁) (i₂ : Fin n₂), D₁.IsDiagramOf L₁ ∧ D₂.IsDiagramOf L₂ ∧
        D.IsDiagramOf L ∧ IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂ := by
  obtain ⟨l₁, l₂, l, e₁, e₂, i₁, i₂, h₁, h₂, hl, he, hsum, hleft, hright, -, hcover, -, -⟩ :=
    exists_isSumPosition_of_isConnectedSum h
  obtain ⟨ε, hε, s⟩ := hsum.exists_shear (l₁.contDiff i₁).continuous (l₂.contDiff i₂).continuous
    (l₁.periodic i₁) (l₂.periodic i₂)
  obtain ⟨ε₁, hε₁, s₁⟩ := exists_forall_shear_pos l₁ (a := i₁) (σ := -1) fun b hb t => by
    linarith [(hleft b hb).2 t]
  obtain ⟨ε₂, hε₂, s₂⟩ := exists_forall_shear_pos l₂ (a := i₂) (σ := 1) fun b hb t => by
    linarith [(hright b hb).2 t]
  -- a direction close to the vertical that is regular for the three links at once
  let ι := Fin n₁ ⊕ Fin n₂ ⊕ Fin n
  let γ : ι → ℝ → EuclideanSpace ℝ (Fin 3) := Sum.elim l₁ (Sum.elim l₂ l)
  let φ := Fintype.equivFin ι
  have hγ : ∀ i, ContDiff ℝ 2 (γ (φ.symm i)) := by
    intro i
    rcases φ.symm i with j | j | j
    exacts [(l₁.contDiff j).of_le (WithTop.coe_le_coe.2 le_top),
      (l₂.contDiff j).of_le (WithTop.coe_le_coe.2 le_top),
      (l.contDiff j).of_le (WithTop.coe_le_coe.2 le_top)]
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 2 ∧ |v 0| < min ε (min ε₁ ε₂) * v 2} :=
    (isOpen_lt continuous_const (coord 2).continuous).inter
      (isOpen_lt (continuous_abs.comp (coord 0).continuous)
        (continuous_const.mul (coord 2).continuous))
  obtain ⟨v, ⟨hv2, hv0⟩, hv1, hv2', hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen
      ⟨EuclideanSpace.single 2 1, by simp, by simpa using ⟨hε, hε₁, hε₂⟩⟩
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw0 : |w 0| < min ε (min ε₁ ε₂) := by
    have : w 0 = v 0 / v 2 := by simp [hw]
    rw [this, abs_div, abs_of_pos hv2, div_lt_iff₀ hv2]
    exact hv0
  have key : ∀ {m : ℕ} (X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (f : Fin m → ι),
      (∀ j, X j = γ (f j)) → ∃ (X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (D : PlaneDiagram m),
        X.IsotopicB X' ∧ (∀ j, X' j = fun t => shear w 1 (X j t)) ∧ D.IsProjectionOf X' := by
    intro m X f hX
    have hX' : ∀ j, X j = γ (φ.symm (φ (f j))) := fun j => by rw [φ.symm_apply_apply, hX]
    obtain ⟨X', hiso, happ, a1, a2, a3⟩ := exists_isotopic_shear_regular X hv2.ne'
      (fun i t => by rw [hX' i]; exact hv1 _ t)
      (fun i i' s t r hr => by rw [hX' i, hX' i']; exact hv2' _ _ s t r hr)
      (fun i i' i'' s t u a b ha hb hab => by
        rw [hX' i, hX' i', hX' i'']; exact hv3 _ _ _ s t u a b ha hb hab)
    exact ⟨X', PlaneDiagram.ofLink X' a1 a2 a3, hiso, fun j => funext fun t => happ j t,
      PlaneDiagram.isProjectionOf_ofLink X' a1 a2 a3⟩
  obtain ⟨k₁, D₁, iso₁, app₁, hD₁⟩ := key l₁ Sum.inl fun _ => rfl
  obtain ⟨k₂, D₂, iso₂, app₂, hD₂⟩ := key l₂ (Sum.inr ∘ Sum.inl) fun _ => rfl
  obtain ⟨k, D, iso, app, hD⟩ := key l (Sum.inr ∘ Sum.inr) fun _ => rfl
  refine ⟨D₁, D₂, D, e₁, e₂, i₁, i₂, ⟨k₁, h₁.symm.trans iso₁, hD₁⟩, ⟨k₂, h₂.symm.trans iso₂, hD₂⟩,
    ⟨k, hl.symm.trans iso, hD⟩, isLinkSum_of_isSumPosition hD₁ hD₂ hD he ?_
      (fun b hb => ⟨?_, fun t => ?_⟩) (fun c hc => ⟨?_, fun t => ?_⟩) hcover h.card_eq⟩
  · rw [app₁, app₂, app]
    exact s w (hw0.trans_le (min_le_left _ _))
  · rw [app, app₁, (hleft b hb).1]
  · rw [app₁]
    linarith [s₁ w (hw0.trans_le ((min_le_right _ _).trans (min_le_left _ _))) b hb t]
  · rw [app, app₂, (hright c hc).1]
  · rw [app₂]
    linarith [s₂ w (hw0.trans_le ((min_le_right _ _).trans (min_le_right _ _))) c hc t]

/-- **The Jones polynomial of a connected sum of links** is the product of the Jones polynomials of
the summands. -/
theorem jones_eq_mul_of_isConnectedSum (h : L₁.IsConnectedSum L₂ L) {P₁ P₂ P : PD}
    {o₁ : P₁.Orientation} {o₂ : P₂.Orientation} {o : P.Orientation} (h₁ : P₁.IsDiagramOf o₁ L₁)
    (h₂ : P₂.IsDiagramOf o₂ L₂) (hP : P.IsDiagramOf o L) :
    LinkPoly.jones P o = LinkPoly.jones P₁ o₁ * LinkPoly.jones P₂ o₂ := by
  obtain ⟨D₁, D₂, D, e₁, e₂, i₁, i₂, d₁, d₂, d, hsum⟩ := exists_isLinkSum_of_isConnectedSum h
  obtain ⟨Q₁, q₁, hQ₁⟩ := PD.exists_presents D₁
  obtain ⟨Q₂, q₂, hQ₂⟩ := PD.exists_presents D₂
  obtain ⟨Q, q, hQ, hj⟩ := hsum.exists_presents_jones_eq hQ₁ hQ₂
  rw [LinkPoly.jones_eq_of_isDiagramOf hP ⟨D, hQ, d⟩, hj,
    LinkPoly.jones_eq_of_isDiagramOf h₁ ⟨D₁, hQ₁, d₁⟩,
    LinkPoly.jones_eq_of_isDiagramOf h₂ ⟨D₂, hQ₂, d₂⟩]

end JonesUnknot
