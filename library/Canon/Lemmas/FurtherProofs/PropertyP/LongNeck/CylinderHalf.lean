/-
Identifications of framed manifolds are continued along cylinders.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Cylinder

/-!
# Identifications along cylinders

Let two framed manifolds be cylinders over the same slice.  If the parts in front of the cylinders
are identified already, the identification is continued along the cylinders.

## Main results

* `FurtherProofs.PropertyP.IsCylinder.exists_extension`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  {ι : Type*} {G : Type*} [Group G] [MulAction G M] [MulAction G L]
  {r : P → P → Prop} {a : G → P → P} {w : ι → P → ℝ × F}
  {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {Φ : ℝ × P → M}
  {e' : ι → (x : L) → TangentSpace I x} {s : L → ℝ} {Φ' : ℝ × P → L}

/-- **Identifications extend along cylinders**: if the far parts of `L` and `M` are identified by
`l`, and both manifolds are cylinders over the same slice next to them, the identification extends
along the cylinders. -/
theorem IsCylinder.exists_extension [Nonempty L] [Nonempty M] {b c d : ℝ} (hb : b < 0)
    (hc : 0 < c + d) (h : IsCylinder J r a w e σ Φ (Ioo (b - d) c))
    (h' : IsCylinder J r a w e' s Φ' (Ioi b)) (hs : ∀ (g : G) x, s (g • x) = s x)
    {l : OpenPartialHomeomorph L M} (hl : IsFrameIdentification e' e l)
    (hls : l.source = {x | s x < 0})
    (hlt : l.target = {y | σ y < -d}) (hl1 : ∀ x, s x < 0 → σ (l x) = s x - d)
    (hlg : ∀ (g : G) x, s x < 0 → l (g • x) = g • l x)
    (hlΦ : ∀ t ∈ Ioo b 0, ∀ y, l (Φ' (t, y)) = Φ (t - d, y)) :
    ∃ i : OpenPartialHomeomorph L M, IsFrameIdentification e' e i ∧
      i.source = {x | s x < c + d} ∧ i.target = {y | σ y < c} ∧
      (∀ x, s x < c + d → σ (i x) = s x - d) ∧
      (∀ (g : G) x, s x < c + d → i (g • x) = g • i x) ∧ (∀ x, s x < 0 → i x = l x) ∧
      ∀ t ∈ Ioo b (c + d), ∀ y, i (Φ' (t, y)) = Φ (t - d, y) := by
  let R : L → M → Prop := fun x y => s x < c + d ∧ ((s x < 0 ∧ l x = y) ∨
    (b < s x ∧ ∃ p, Φ' (s x, p) = x ∧ Φ (s x - d, p) = y))
  have hR : ∀ {x y}, R x y → σ y = s x - d := by
    rintro x y ⟨h1, ⟨h2, rfl⟩ | ⟨h2, p, hp, rfl⟩⟩
    · exact hl1 x h2
    · exact h.height _ _ ⟨by linarith, by linarith⟩
  have hm : ∀ {t}, b < t → t < c + d → t - d ∈ Ioo (b - d) c := fun h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hRl : ∀ {x y}, R x y → s x < 0 → l x = y := by
    rintro x y ⟨h1, ⟨h2, h3⟩ | ⟨h2, p, hp, h3⟩⟩ h0
    · exact h3
    · rw [← h3, ← hlΦ _ ⟨h2, h0⟩, hp]
  have hRc : ∀ {x y}, R x y → b < s x → ∀ p, Φ' (s x, p) = x → Φ (s x - d, p) = y := by
    rintro x y ⟨h1, ⟨h2, h3⟩ | ⟨h2, p', hp', h3⟩⟩ h0 p hp
    · rw [← h3, ← hlΦ _ ⟨h0, h2⟩, hp]
    · rw [← h3, h.eq_iff _ _ _ (hm h0 h1), ← h'.eq_iff (s x) _ _ h0, hp, hp']
  have hcase : ∀ x, s x < 0 ∨ b < s x := fun x => by
    rcases lt_or_ge (s x) 0 with h1 | h1
    exacts [Or.inl h1, Or.inr (by linarith)]
  have hR1 : ∀ x y y', R x y → R x y' → y = y' := fun x y y' h1 h2 => by
    rcases hcase x with h3 | h3
    · rw [← hRl h1 h3, hRl h2 h3]
    · obtain ⟨p, hp⟩ := h'.exists_eq x h3
      rw [← hRc h1 h3 p hp, hRc h2 h3 p hp]
  have hR2 : ∀ x x' y, R x y → R x' y → x = x' := fun x x' y h1 h2 => by
    have h0 : s x = s x' := by linarith [hR h1, hR h2]
    rcases hcase x with h3 | h3
    · refine l.injOn (by rwa [hls]) (by rw [hls]; show s x' < 0; rwa [← h0]) ?_
      rw [hRl h1 h3, hRl h2 (h0 ▸ h3)]
    · obtain ⟨p, hp⟩ := h'.exists_eq x h3
      obtain ⟨p', hp'⟩ := h'.exists_eq x' (h0 ▸ h3)
      rw [← hp, ← hp', ← h0, h'.eq_iff _ _ _ h3, ← h.eq_iff _ _ _ (hm h3 h1.1), hRc h1 h3 p hp, h0,
        hRc h2 (h0 ▸ h3) p' hp']
  obtain ⟨i, hi, hi1, hi2⟩ := exists_isFrameIdentification_of_relation (e := e') (e' := e)
    hR1 hR2 (fun x y hxy => by
      rcases hcase x with h3 | h3
      · have hx : x ∈ l.source := by rwa [hls]
        refine ⟨l, hl.contMDiffOn.contMDiffAt (l.open_source.mem_nhds hx), ?_, hl.mfderiv_eq x hx⟩
        filter_upwards [l.open_source.mem_nhds hx] with z hz
        rw [hls] at hz
        exact ⟨lt_trans hz (by linarith), Or.inl ⟨hz, rfl⟩⟩
      · obtain ⟨p, hp⟩ := h'.exists_eq x h3
        obtain ⟨f, hf, -, hf2, hf3⟩ := h.exists_transfer (c := -d) h' h3 (hm h3 hxy.1) p
          (O := {q | b < q.1 ∧ q.1 < c + d}) (((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨h3, hxy.1⟩)
        rw [hp] at hf hf2 hf3
        refine ⟨f, hf, hf2.mono ?_, hf3⟩
        rintro z ⟨⟨t, q⟩, ⟨hq, hq'⟩, rfl, hqz⟩
        have h4 := h'.height t q hq
        exact ⟨by rwa [h4], Or.inr ⟨by rwa [h4], q, by rw [h4], by rw [h4]; exact hqz⟩⟩)
    fun x y hxy => by
      rcases hcase x with h3 | h3
      · have hx : x ∈ l.source := by rwa [hls]
        obtain rfl := hRl hxy h3
        refine ⟨l.symm, hl.contMDiffOn_symm.contMDiffAt (l.open_target.mem_nhds (l.map_source hx)),
          ?_⟩
        filter_upwards [l.open_target.mem_nhds (l.map_source hx)] with z hz
        have h4 := l.map_target hz
        rw [hls] at h4
        exact ⟨lt_trans h4 (by linarith), Or.inl ⟨h4, l.right_inv hz⟩⟩
      · obtain ⟨p, hp⟩ := h'.exists_eq x h3
        have h4 := hm h3 hxy.1
        obtain ⟨f, hf, -, hf2, -⟩ := h'.exists_transfer (c := d) h h4
          (by rw [sub_add_cancel]; exact h3) p (O := {q | b - d < q.1 ∧ q.1 < c})
          (((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).mem_nhds h4)
        rw [hRc hxy h3 p hp] at hf hf2
        refine ⟨f, hf, hf2.mono ?_⟩
        rintro z ⟨⟨t, q⟩, ⟨hq, hq'⟩, rfl, hqz⟩
        have h5 : b < t + d := by linarith [show b - d < t from hq]
        have h6 := h'.height (t + d) q h5
        rw [← hqz]
        refine ⟨?_, Or.inr ⟨?_, q, ?_, ?_⟩⟩
        · rw [h6]
          linarith [show t < c from hq']
        · rwa [h6]
        · rw [h6]
        · rw [h6, add_sub_cancel_right]
  have hR3 : ∀ t, b < t → t < c + d → ∀ p, R (Φ' (t, p)) (Φ (t - d, p)) := fun t ht ht' p => by
    have h3 := h'.height t p ht
    exact ⟨by rwa [h3], Or.inr ⟨by rwa [h3], p, by rw [h3], by rw [h3]⟩⟩
  have hR4 : ∀ x, s x < c + d → R x (i x) := fun x hx => by
    rcases hcase x with h3 | h3
    · have h4 : R x (l x) := ⟨hx, Or.inl ⟨h3, rfl⟩⟩
      rwa [hi2 _ _ h4]
    · obtain ⟨p, hp⟩ := h'.exists_eq x h3
      have h4 := hR3 _ h3 hx p
      rw [hp] at h4
      rwa [hi2 _ _ h4]
  have hi3 : i.source = {x | s x < c + d} := by
    rw [hi1]
    exact Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy.1, fun hx => ⟨_, hR4 x hx⟩⟩
  refine ⟨i, hi, hi3, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun x hx => hR (hR4 x hx),
    fun g x hx => hi2 _ _ ?_, fun x hx => hi2 _ _ ⟨by linarith, Or.inl ⟨hx, rfl⟩⟩,
    fun t ht p => hi2 _ _ (hR3 t ht.1 ht.2 p)⟩
  · have h3 := i.map_target hy
    rw [hi3] at h3
    have h4 := hR (hR4 _ h3)
    rw [i.right_inv hy] at h4
    show σ y < c
    linarith [show s (i.symm y) < c + d from h3]
  · have hy' : σ y < c := hy
    obtain ⟨x, hx⟩ : ∃ x, R x y := by
      rcases lt_or_ge (σ y) (-d) with h3 | h3
      · have h4 : y ∈ l.target := by rwa [hlt]
        have h5 := l.map_target h4
        rw [hls] at h5
        exact ⟨l.symm y, lt_trans h5 (by linarith), Or.inl ⟨h5, l.right_inv h4⟩⟩
      · obtain ⟨p, hp⟩ := h.exists_eq y ⟨by linarith, hy'⟩
        have h4 := hR3 (σ y + d) (by linarith) (by linarith) p
        rw [add_sub_cancel_right, hp] at h4
        exact ⟨_, h4⟩
    rw [← hi2 _ _ hx]
    exact i.map_source (by rw [hi1]; exact ⟨y, hx⟩)
  · obtain ⟨-, ⟨h3, h4⟩ | ⟨h3, p, hp, h4⟩⟩ := hR4 x hx
    · exact ⟨by rwa [hs], Or.inl ⟨by rwa [hs], by rw [hlg g x h3, h4]⟩⟩
    · refine ⟨by rwa [hs], Or.inr ⟨by rwa [hs], a g p, ?_, ?_⟩⟩
      · rw [hs, ← h'.smul g _ p h3, hp]
      · rw [hs, ← h.smul g _ p (hm h3 hx), h4]

end FurtherProofs.PropertyP
