/-
Sublevels of cuts with zeros of index at most one below.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Separated
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LevelCharts
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.MorseSublevel

/-!
# Sublevels of cuts with handles of index at most one

For a pseudo-gradient with linear zeros on a connected closed oriented four-manifold, the sublevel
of a cut with exactly the zeros of index at most one below is the image of a model: the function is
replaced by one that is negative at these zeros only, and its sublevel is moved onto that of the cut
by flows.

## Main results

* `HandleCalculus.Trisect.exists_model_image_of_isFlowCut`: the sublevel.
* `HandleCalculus.Trisect.exists_model_image_superlevel`: the same for the superlevel of a cut with
  exactly the zeros of index at most two below.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- The closed sublevel of a cut is the closure of the open one. -/
theorem closure_lt_of_isFlowCut {X : M → E4} {φ : ℝ → M → M} {h : M → ℝ} (hh : IsFlowCut X h)
    (hφ : IsFlowOf φ X) : closure {x | h x < 0} = {x | h x ≤ 0} := by
  refine subset_antisymm (closure_lt_subset_le hh.contMDiff.continuous continuous_const)
    fun x (hx : h x ≤ 0) => ?_
  rcases hx.lt_or_eq with h0 | h0
  · exact subset_closure h0
  have hlim : Tendsto (fun t => φ t x) (𝓝[<] (0 : ℝ)) (𝓝 x) :=
    (((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
      (hφ.map_zero x))).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  show h (φ t x) < 0
  by_contra hcon
  have := hh.pos_of_lt hφ (not_lt.1 hcon) ht
  rw [hφ.map_zero] at this
  linarith

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {f h : M → ℝ} {X : M → E4}

/-- The sublevel of a cut with exactly the zeros of index at most one below is the image of a
model. -/
theorem exists_model_image_of_isFlowCut (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hh : IsFlowCut X h)
    (hlow : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1)) :
    ∃ (k : ℕ) (g : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | h x ≤ 0} := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  -- values below zero exactly at the zeros below the cut, all different, increasing along orbits
  set C := hf.finite_setOf_isCriticalPoint.toFinset
  have hC : ∀ q, q ∈ C ↔ IsCriticalPoint (𝓡 4) f q := fun q => Set.Finite.mem_toFinset _
  set r : M → ℕ := fun q =>
    (C.filter fun q' => f q' < f q).card * C.card + C.toList.idxOf q
  have hidxlt : ∀ q ∈ C, C.toList.idxOf q < C.card := fun q hq => by
    rw [← Finset.length_toList]
    exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 hq)
  have hmono : ∀ a b, IsCriticalPoint (𝓡 4) f a → f a < f b → r a < r b := fun a b ha hab => by
    have h1 : (C.filter fun q' => f q' < f a).card < (C.filter fun q' => f q' < f b).card := by
      refine Finset.card_lt_card ⟨fun q hq => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.trans hab⟩
      · have := hs (Finset.mem_filter.2 ⟨(hC a).2 ha, hab⟩)
        simp at this
    have h2 := hidxlt a ((hC a).2 ha)
    simp only [r]
    nlinarith
  have hrlt : ∀ q ∈ C, r q < (C.card + 1) * C.card := fun q hq => by
    have h1 := Finset.card_filter_le C fun q' => f q' < f q
    have h2 := hidxlt q hq
    simp only [r]
    nlinarith
  have hrinj : ∀ a ∈ C, ∀ b ∈ C, r a = r b → a = b := fun a ha b hb e => by
    have e' := congrArg (fun m => m % C.card) e
    simp only [r, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hidxlt a ha),
      Nat.mod_eq_of_lt (hidxlt b hb)] at e'
    exact (List.idxOf_inj (Finset.mem_toList.2 ha)).1 e'
  set v : M → ℝ := fun q =>
    if h q < 0 then (r q : ℝ) - ((C.card + 1) * C.card : ℕ) else (r q : ℝ) + 1
  have hsign : ∀ q ∈ C, (h q < 0 → v q < 0) ∧ (¬h q < 0 → 0 < v q) := fun q hq => by
    refine ⟨fun hq' => ?_, fun hq' => ?_⟩ <;> simp only [v]
    · rw [if_pos hq', sub_neg]
      exact Nat.cast_lt.2 (hrlt q hq)
    · rw [if_neg hq']
      positivity
  obtain ⟨g, hg, hgX, hgiff, ε, -, hgv⟩ := exists_prescribed_criticalValues hf hX hφ v
    fun x a b ha hb hab h1 h2 => by
      have hxc : ¬IsCriticalPoint (𝓡 4) f x := fun hc => hab (by
        simp only [hX.flow_eq_self hφ hc, tendsto_const_nhds_iff] at h1 h2
        rw [← h1, ← h2])
      have hsm := hX.strictMono_height hφ hf.1 hxc
      have hfab : f a < f b :=
        ((hsm.monotone.le_of_tendsto ((hf.1.continuous.tendsto a).comp h1) (-1)).trans_lt
          (hsm (show (-1 : ℝ) < 0 by norm_num))).trans_le
          (hsm.monotone.ge_of_tendsto ((hf.1.continuous.tendsto b).comp h2) 0)
      have hlt : (r a : ℝ) < r b := Nat.cast_lt.2 (hmono a b ha hfab)
      by_cases hb' : h b < 0
      · have ha' : h a < 0 := by
          by_contra hcon
          have ha0 : 0 < h a := lt_of_le_of_ne (not_lt.1 hcon)
            (hh.ne_zero_of_field_eq_zero (hX.eq_zero a ha)).symm
          obtain ⟨s, hs⟩ := (((hh.contMDiff.continuous.tendsto a).comp h1).eventually
            (eventually_gt_nhds ha0)).exists
          obtain ⟨t, ht, hts⟩ := ((((hh.contMDiff.continuous.tendsto b).comp h2).eventually
            (eventually_lt_nhds hb')).and (eventually_gt_atTop s)).exists
          exact lt_irrefl _ ((hh.pos_of_lt hφ hs.le hts).trans ht)
        simp only [v, if_pos ha', if_pos hb']
        linarith
      · by_cases ha' : h a < 0
        · exact ((hsign a ((hC a).2 ha)).1 ha').trans ((hsign b ((hC b).2 hb)).2 hb')
        · simp only [v, if_neg ha', if_neg hb']
          linarith
  have hgval : ∀ q, IsCriticalPoint (𝓡 4) g q → g q = v q := fun q hq =>
    (hgv q ((hgiff q).1 hq)).1
  have hg0 : ∀ q, IsCriticalPoint (𝓡 4) g q → g q ≠ 0 ∧ (g q < 0 ↔ h q < 0) := fun q hq => by
    obtain ⟨h1, h2⟩ := hsign q ((hC q).2 ((hgiff q).1 hq))
    rw [hgval q hq]
    by_cases hq' : h q < 0
    · exact ⟨(h1 hq').ne, iff_of_true (h1 hq') hq'⟩
    · exact ⟨(h2 hq').ne', iff_of_false (h2 hq').le.not_gt hq'⟩
  -- Morse charts at all critical points, keeping the zero level and hence the sublevel
  obtain ⟨f', hf', hiff, hkeep, hside⟩ :=
    exists_morseCharts_keep_sign hg fun q hq => (hg0 q hq).1
  have hcrit : ∀ q, IsCriticalPoint (𝓡 4) f' q → g q ≠ 0 ∧ (g q < 0 ↔ h q < 0) ∧ f' q = g q :=
    fun q hq => ⟨(hg0 q ((hiff q).1 hq)).1, (hg0 q ((hiff q).1 hq)).2,
      (hkeep q ((hiff q).1 hq)).1⟩
  have hindex : ∀ q, IsCriticalPoint (𝓡 4) f' q →
      ∃ i, IsLinearZero X q i ∧ HasMorseIndex 4 f' q i := fun q hq => by
    have hqg := (hiff q).1 hq
    obtain ⟨i, hi⟩ := hlin q (hgX.eq_zero q hqg)
    obtain ⟨-, hhess, j, hj, χ, hχ⟩ := hkeep q hqg
    obtain rfl := Cerf.eq_of_isLinearZero hg.1 hgX hi hf'.1 hhess hχ hj
    exact ⟨_, hi, hj, χ, hχ⟩
  obtain ⟨k, G, hG, hGi, hGe⟩ := exists_model_image_of_morse o hf'
    (fun a ha b hb e => by
      rw [(hcrit a ha).2.2, (hcrit b hb).2.2, hgval a ((hiff a).1 ha),
        hgval b ((hiff b).1 hb)] at e
      have haC := (hC a).2 ((hgiff a).1 ((hiff a).1 ha))
      have hbC := (hC b).2 ((hgiff b).1 ((hiff b).1 hb))
      by_cases ha' : h a < 0 <;> by_cases hb' : h b < 0
      · simp only [v, if_pos ha', if_pos hb'] at e
        exact hrinj a haC b hbC (Nat.cast_injective (sub_left_injective e))
      · exact absurd e ((hsign a haC).1 ha' |>.trans ((hsign b hbC).2 hb')).ne
      · exact absurd e ((hsign b hbC).1 hb' |>.trans ((hsign a haC).2 ha')).ne'
      · simp only [v, if_neg ha', if_neg hb'] at e
        exact hrinj a haC b hbC (Nat.cast_injective (add_left_injective _ e)))
    (fun q hq => let ⟨i, _, hi⟩ := hindex q hq; ⟨i, hi⟩)
    fun q i hq hi => by
      obtain ⟨j, hj, hj'⟩ := hindex q hq
      obtain rfl := hi.unique hj'
      rw [(hcrit q hq).2.2]
      exact ⟨(hcrit q hq).1, (hcrit q hq).2.1.trans (hlow q i hj)⟩
  -- move the sublevel onto that of the cut
  have hgcut : IsFlowCut X g := ⟨hg.1, fun x hx => hgX.pos x fun hc => (hg0 x hc).1 hx⟩
  obtain ⟨D, hD⟩ : ∃ D : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, D '' {x | g x < 0} = {x | h x < 0} := by
    suffices ∀ {U V : Set M}, IsFlowMovable 4 U V → ∃ D : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, D '' U = V from
      this (hgX.isFlowMovable hg hgcut hh fun q hq => (hg0 q hq).2)
    intro U V hmv
    induction hmv with
    | refl => exact ⟨Diffeomorph.refl (𝓡 4) M ∞, by simp⟩
    | tail _ hs ih =>
      obtain ⟨D, hD⟩ := ih
      obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
      exact ⟨D.trans (hψ.timeDiffeo 1), by rw [← hD, ← image_comp]; rfl⟩
  have hDle : D '' {x | f' x ≤ 0} = {x | h x ≤ 0} := by
    have e : {x | f' x ≤ 0} = {x | g x ≤ 0} := by
      ext x
      rcases lt_trichotomy (g x) 0 with h' | h' | h'
      · exact iff_of_true ((hside x).1 h').le h'.le
      · exact iff_of_true ((hside x).2.2 h').le h'.le
      · exact iff_of_false ((hside x).2.1 h').not_ge h'.not_ge
    rw [e, ← closure_lt_of_isFlowCut hgcut hφ, ← closure_lt_of_isFlowCut hh hφ, ← hD]
    exact D.toHomeomorph.image_closure _
  refine ⟨k, D ∘ G, fun q => (hG q).comp (K := 𝓡 4) (P := M) (g := D)
    (hg := D.isLocalDiffeomorph _), D.injective.comp_injOn hGi, ?_⟩
  rw [image_comp, hGe, hDle]

/-- The superlevel of a cut with exactly the zeros of index at most two below is the image of a
model. -/
theorem exists_model_image_superlevel (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hh : IsFlowCut X h)
    (hlow : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 2)) :
    ∃ (k : ℕ) (g : E4 → M), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k) ∧
      InjOn g (Trisection.model k) ∧ g '' Trisection.model k = {x | 0 ≤ h x} := by
  have hd : ∀ (u : M → ℝ) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u z) x (-X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x (X x) := fun u x => by
    have e : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (-u) x = -mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x := mfderiv_neg
    change mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (-u) x (-X x) = _
    rw [e]
    exact (congrArg Neg.neg (map_neg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x) (X x))).trans (neg_neg _)
  obtain ⟨k, g, hg, hgi, hge⟩ := exists_model_image_of_isFlowCut (X := fun x => -X x)
    (h := fun x => -h x) o hf.neg
    ⟨hX.contMDiff_field.neg_section,
      fun p hp => neg_eq_zero.2 (hX.eq_zero p (isCriticalPoint_neg_iff.1 hp)),
      fun x hx => (hX.pos x fun hc => hx (isCriticalPoint_neg_iff.2 hc)).trans_eq (hd f x).symm⟩
    (fun p hp => let ⟨i, hi⟩ := hlin p (neg_eq_zero.1 hp); ⟨4 - i, hi.neg⟩)
    ⟨hh.contMDiff.neg, fun x hx => (hh.pos x (neg_eq_zero.1 hx)).trans_eq (hd h x).symm⟩
    fun p i hp => by
      have hp' : IsLinearZero X p (4 - i) := by simpa using hp.neg
      have hne := hh.ne_zero_of_field_eq_zero hp'.field_eq_zero
      have := hlow p (4 - i) hp'
      have hi := hp.1
      rw [neg_lt_zero]
      constructor
      · intro h0
        by_contra hcon
        exact h0.not_gt (this.2 (by omega))
      · intro h1
        exact lt_of_le_of_ne (not_lt.1 fun h0 => absurd (this.1 h0) (by omega)) hne.symm
  exact ⟨k, g, hg, hgi, hge.trans (Set.ext fun _ => neg_nonpos (α := ℝ))⟩

end HandleCalculus.Trisect

end
