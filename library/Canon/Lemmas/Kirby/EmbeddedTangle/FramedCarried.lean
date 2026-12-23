/-
Framed tangles carried by an isotopy of the box.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Carried
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Framed tangles carried by an isotopy of the box

An isotopy with compact support in the open box carries a framed tangle, with its framing vectors,
to a framed tangle.

## Main results

* `Kirby.exists_framedCarries`: the framed tangle.
* `Kirby.Carries.isMoved`: its half planes are carried along.
-/

open Filter Function Metric Set TangleB Manifold Topology

noncomputable section

namespace Kirby

variable {a c : ℕ} {T T₁ : FramedTangleB a c} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A map that fixes the boundary of the box keeps the direction of the `y`-axis at the end
lines. -/
theorem fderiv_apply_of_mem_endLines {w h : ℝ} (hh : 0 < h) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : Differentiable ℝ Φ) (hfr : ∀ x ∈ frontier (closedBox w h), Φ x = x) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines w h) : fderiv ℝ Φ p (0, -1, 0) = (0, -1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) (0, -1, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add p
  have h2 := (hΦ (p + (0 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds neg_one_lt_zero (zero_lt_one (α := ℝ))] with t ht
  obtain ⟨x, y, z⟩ := p
  obtain ⟨h3, h4, rfl : y = 0, h5⟩ := hp
  have e : (x, (0 : ℝ), z) + t • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (x, -t, z) := by simp
  refine hfr _ ?_
  simp only
  rw [e, frontier_closedBox, Set.mem_sdiff, mem_closedBox]
  refine ⟨⟨h3.le, h4.le, by linarith [ht.2], by linarith [ht.1], ?_, ?_⟩, fun hq => ?_⟩
  · rcases h5 with h5 | h5 <;> simp only at h5 <;> linarith
  · rcases h5 with h5 | h5 <;> simp only at h5 <;> linarith
  · obtain ⟨-, -, -, -, h6, h7⟩ := hq
    rcases h5 with h5 | h5 <;> simp only at h5 h6 h7 <;> linarith

/-- An isotopy of the box carries every framed tangle in it to a framed tangle. -/
theorem exists_framedCarries (hΘ : IsSupportedFamily (openBox T.width T.height) Θ) :
    ∃ T₁ : FramedTangleB a c, Carries Θ T.toTangleB T₁.toTangleB ∧
      T₁.framing = pushPair (Θ 1) '' T.framing := by
  have hfr : ∀ x ∈ frontier (closedBox T.width T.height), Θ 1 x = x := fun x hx =>
    hΘ.eq_of_notMem 1 (by rw [← interior_closedBox]; exact hx.2)
  have hd := fun p hp => fderiv_apply_of_mem_endLines (p := p) T.height_pos
    ((hΘ.contDiff 1).differentiable (by simp)) hfr hp
  have h : T.IsCarriedBy (Θ 1) fun q => fderiv ℝ (Θ 1) q.1 q.2 :=
    { toTangleB := isCarriedBy_of_isSupportedFamily hΘ
      contDiff := (((hΘ.contDiff 1).fderiv_right (by simp)).comp contDiff_fst).clm_apply
        contDiff_snd
      not_tangent := fun p ν v hν hv r e => T.ne_smul_of_mem_framing hν hv r
        ((hΘ.bijective_fderiv 1 p).1 (e.trans (map_smul _ _ _).symm))
      arc_zero := fun i => hd _ (T.arc_zero_mem i)
      arc_one := fun i => hd _ (T.arc_one_mem i) }
  exact ⟨h.image, ⟨hΘ, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, h.framing_image⟩

/-- The directions are carried along. -/
theorem Carries.orientedCarrier_eq {T T₁ : TangleB a c} (h : Carries Θ T T₁) :
    T₁.orientedCarrier = pushPair (Θ 1) '' T.orientedCarrier := by
  have e : T₁ = (isCarriedBy_of_isSupportedFamily h.isSupportedFamily).image :=
    TangleB.ext_of h.width_eq h.height_eq (fun i t => congrFun (h.arc_eq i) t)
      fun j t => congrFun (h.circle_eq j) t
  rw [e, IsCarriedBy.orientedCarrier_image]
  rfl

/-- The half planes are carried along. -/
theorem Carries.isMoved (h : Carries Θ T.toTangleB T₁.toTangleB)
    (hf : T₁.framing = pushPair (Θ 1) '' T.framing) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) :
    IsMoved T 𝒟 T₁ ((Θ 1 '' ·) '' 𝒟) := by
  refine ⟨h.width_eq, h.height_eq, Θ, h.isSupportedFamily, h.orientedCarrier_eq.symm, ?_, rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨ν, v, hν, hv, s, r, hs, e⟩, rfl⟩
    refine ⟨_, _, hf ▸ mem_image_of_mem _ hν, h.orientedCarrier_eq ▸ mem_image_of_mem _ hv, s, r,
      hs, ?_⟩
    simp only [pushPair, e, map_add, map_smul]
  · rintro ⟨p, u⟩ ⟨ν, v, hν, hv, s, r, hs, e⟩
    rw [hf] at hν
    rw [h.orientedCarrier_eq] at hv
    obtain ⟨⟨q, ν⟩, hν, eν⟩ := hν
    obtain ⟨⟨q', v⟩, hv, ev⟩ := hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eν
    obtain ⟨e', rfl⟩ := Prod.mk.inj ev
    obtain rfl := (h.isSupportedFamily.bijective 1).1 e'
    refine ⟨(q', s • ν + r • v), ⟨ν, v, hν, hv, s, r, hs, rfl⟩, ?_⟩
    rw [pushPair, map_add, map_smul, map_smul]
    exact Prod.ext rfl e.symm

/-- **Levels which the moved points avoid.**  Near them a tangle remains vertical, and its framing
remains flat. -/
theorem Carries.isVerticalAt_and_isFlatAt (h : Carries Θ T.toTangleB T₁.toTangleB)
    (hf : T₁.framing = pushPair (Θ 1) '' T.framing) {A : Set (ℝ × ℝ × ℝ)} (hA : IsCompact A)
    (hΘA : ∀ p ∈ T.carrier, Θ 1 p ∈ A ∨ ∀ᶠ y in 𝓝 p, Θ 1 y = y) {z : ℝ}
    (hz : ∀ p ∈ A, p.2.2 ≠ z) :
    (T.toTangleB.IsVerticalAt z → T₁.toTangleB.IsVerticalAt z) ∧
    (T.IsFlatAt z → T₁.IsFlatAt z) := by
  obtain ⟨δ, hδ, hfar⟩ := exists_pos_forall_le_abs_sub hA (f := fun p : ℝ × ℝ × ℝ => p.2.2)
    continuous_snd.snd.continuousOn hz
  have h1 : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ T.carrier →
      |(pushPair (Θ 1) q).1.2.2 - z| < δ → pushPair (Θ 1) q = q := fun q hq hqz => by
    have hev := (hΘA q.1 hq).resolve_left fun h => not_le.2 hqz (hfar _ h)
    have hd : fderiv ℝ (Θ 1) q.1 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
      (EventuallyEq.fderiv_eq (f := fun y => y) hev).trans fderiv_fun_id
    rw [pushPair, hev.self_of_nhds, hd]
    rfl
  constructor
  · rintro ⟨δ', hδ', h2⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun j hj hjz => ?_⟩
    obtain ⟨q, hq, rfl⟩ := h.mem_jets_iff.1 hj
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hjz
    have e : (Θ 1 q.1, fderiv ℝ (Θ 1) q.1 q.2) = q :=
      h1 q (T.carrier_eq_image_jets ▸ mem_image_of_mem _ hq) h3
    rw [e] at h4 ⊢
    exact h2 q hq h4
  · rintro ⟨δ', hδ', h2⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun q' hq' hz' => ?_⟩
    rw [hf] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hz'
    rw [h1 q (T.fst_mem_carrier_of_mem_framing hq) h3] at h4 ⊢
    exact h2 q hq h4

/-- Near its bottom and its top a tangle remains vertical, and its framing remains flat. -/
theorem Carries.isVerticalAt_and_isFlatAt_of_notMem (h : Carries Θ T.toTangleB T₁.toTangleB)
    (hf : T₁.framing = pushPair (Θ 1) '' T.framing) {z : ℝ} (hz : z ∉ Ioo 0 T.height) :
    (T.toTangleB.IsVerticalAt z → T₁.toTangleB.IsVerticalAt z) ∧
    (T.IsFlatAt z → T₁.IsFlatAt z) := by
  have hinj := (h.isSupportedFamily.bijective 1).1
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := h.isSupportedFamily
  refine h.isVerticalAt_and_isFlatAt hf hC (fun p _ => or_iff_not_imp_left.2 fun hp => ?_)
    fun p hp h0 => hz ?_
  · refine eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds fun hp' => hp ?_) fun y hy =>
      hid 1 y hy
    rwa [hinj (hid 1 _ hp)]
  · obtain ⟨-, -, -, -, h5, h6⟩ := hCO hp
    exact h0 ▸ ⟨h5, h6⟩

end Kirby

end
