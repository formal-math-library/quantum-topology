/-
Ribbons of framed tangles carried by maps of space.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.LevelCut

/-!
# The ribbon of the image of a framed tangle

Let a map of space and a rule for framing vectors carry a framed tangle.  When the map carries the
short segments along the framing vectors to such segments, it carries the ribbon of the tangle to
the ribbon of its image.

## Main results

* `FurtherNotions.RelativeHandlebody.IsThin.image`: the ribbon of the image is an embedded strip.
* `FurtherNotions.RelativeHandlebody.mem_ribbon_image_iff`: it is the image of the ribbon.
-/

open Set Function TangleB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c : ℕ} {S : FramedTangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {ε : ℝ}

/-- The ribbon of the image consists of the images of the points of the ribbon. -/
theorem mem_ribbon_image_iff (h : S.IsCarriedBy Φ F)
    (hlin : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε → Φ (q.1 + r • q.2) = Φ q.1 + r • F q) {p : Space} :
    p ∈ ribbon ε h.image ↔ ∃ p' ∈ ribbon ε S, (p 0, p 1, p 2) = Φ (p' 0, p' 1, p' 2) := by
  constructor
  · rintro ⟨q, hq, r, hr, e⟩
    rw [h.framing_image] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    refine ⟨!₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1, (q.1 + r • q.2).2.2],
      ⟨q, hq, r, hr, rfl⟩, ?_⟩
    rw [e]
    exact (hlin q hq r hr).symm
  · rintro ⟨p', ⟨q, hq, r, hr, e'⟩, e⟩
    refine ⟨_, (h.framing_image ▸ mem_image_of_mem _ hq :), r, hr, ?_⟩
    rw [e, e']
    exact hlin q hq r hr

/-- The differential of the map carries framing vectors to framing vectors, on the whole ribbon. -/
theorem fderiv_apply_of_mem_framing (hε : 0 < ε) (hΦ : ContDiff ℝ ∞ Φ)
    (hlin : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε → Φ (q.1 + r • q.2) = Φ q.1 + r • F q)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ S.framing) {r : ℝ} (hr : |r| ≤ ε) :
    fderiv ℝ Φ (q.1 + r • q.2) q.2 = F q := by
  have h1 : HasDerivAt (fun r : ℝ => q.1 + r • q.2) q.2 r := by
    simpa using ((hasDerivAt_id r).smul_const q.2).const_add q.1
  have h2 := ((hΦ.differentiable (by simp)) (q.1 + r • q.2)).hasFDerivAt.comp_hasDerivAt r h1
  have h3 : HasDerivAt (fun r : ℝ => Φ q.1 + r • F q) (F q) r := by
    simpa using ((hasDerivAt_id r).smul_const (F q)).const_add (Φ q.1)
  rw [← h2.deriv, ← h3.deriv]
  exact Curve.deriv_eq_of_eqOn_Icc (a := -ε) (b := ε) (by linarith) (abs_le.1 hr)
    h2.differentiableAt h3.differentiableAt fun r hr => hlin q hq r (abs_le.2 hr)

/-- The velocity of the curves parallel to a component of the tangle and to its image. -/
theorem fderiv_apply_of_eqOn {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hγ' : ContDiff ℝ ∞ γ') (hν' : ContDiff ℝ ∞ ν')
    {r α β : ℝ} (hαβ : α < β)
    (h : ∀ t ∈ Icc α β, Φ (γ t + r • ν t) = γ' t + r • ν' t) {t : ℝ} (ht : t ∈ Icc α β) :
    fderiv ℝ Φ (γ t + r • ν t) (deriv γ t + r • deriv ν t) = deriv γ' t + r • deriv ν' t := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : ∀ {γ ν : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ν →
      HasDerivAt (fun t => γ t + r • ν t) (deriv γ t + r • deriv ν t) t := fun hγ hν =>
    (hγ.differentiable hn t).hasDerivAt.add ((hν.differentiable hn t).hasDerivAt.const_smul r)
  have h2 := (hΦ.differentiable hn (γ t + r • ν t)).hasFDerivAt.comp_hasDerivAt t (key hγ hν)
  rw [← h2.deriv, ← (key hγ' hν').deriv]
  exact Curve.deriv_eq_of_eqOn_Icc hαβ ht h2.differentiableAt (key hγ' hν').differentiableAt h

/-- **The ribbon of the image of a framed tangle** is an embedded strip when the map is an embedding
of space that carries the segments along the framing vectors to such segments. -/
theorem IsThin.image (hS : IsThin ε S) (h : S.IsCarriedBy Φ F) (hinj : Injective Φ)
    (hd : ∀ p, Injective (fderiv ℝ Φ p))
    (hlin : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε → Φ (q.1 + r • q.2) = Φ q.1 + r • F q)
    (hbox : ∀ p : ℝ × ℝ × ℝ, 0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ S.height →
      0 < (Φ p).1 ∧ (Φ p).1 < S.width ∧ |(Φ p).2.1| < 1 ∧ 0 ≤ (Φ p).2.2 ∧ (Φ p).2.2 ≤ S.height) :
    IsThin ε h.image := by
  have hΦ := h.toTangleB.contDiff
  refine ⟨hS.pos, fun p hp => ?_, fun q hq q' hq' r r' hr hr' e => ?_, fun i t ht r hr x e => ?_,
    fun j t r hr x e => ?_⟩
  · obtain ⟨p', hp', e⟩ := (mem_ribbon_image_iff h hlin).1 hp
    have := hbox (p' 0, p' 1, p' 2) (hS.mem_box p' hp')
    rwa [← e] at this
  · rw [h.framing_image] at hq hq'
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨q', hq', rfl⟩ := hq'
    obtain ⟨rfl, rfl⟩ := hS.injective q hq q' hq' r r' hr hr'
      (hinj ((hlin q hq r hr).trans (e.trans (hlin q' hq' r' hr').symm)))
    exact ⟨rfl, rfl⟩
  · refine hS.arc_immersed i t ht r hr x (hd (S.arc i t + r • S.arcFrame i t) ?_)
    rw [fderiv_apply_of_eqOn hΦ (S.arc_contDiff i) (S.arcFrame_contDiff i)
      (h.image.arc_contDiff i) (h.image.arcFrame_contDiff i) zero_lt_one
      (fun t ht => hlin _ (S.mem_framing_arc i ht) r hr) ht, e, map_smul]
    exact congrArg (x • ·)
      (fderiv_apply_of_mem_framing hS.pos hΦ hlin (S.mem_framing_arc i ht) hr).symm
  · refine hS.circle_immersed j t r hr x (hd (S.circle j t + r • S.circleFrame j t) ?_)
    rw [fderiv_apply_of_eqOn hΦ (S.circle_contDiff j) (S.circleFrame_contDiff j)
      (h.image.circle_contDiff j) (h.image.circleFrame_contDiff j) (α := t) (β := t + 1)
      (by linarith) (fun t _ => hlin _ (S.mem_framing_circle j t) r hr) ⟨le_rfl, by linarith⟩, e,
      map_smul]
    exact congrArg (x • ·)
      (fderiv_apply_of_mem_framing hS.pos hΦ hlin (S.mem_framing_circle j t) hr).symm

/-! ### The ends of the image -/

/-- The points of a tangle on the bottom and on the top face are the end points of its arcs. -/
theorem mem_carrier_iff_of_face (T : TangleB a c) {p : ℝ × ℝ × ℝ}
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) : p ∈ T.carrier ↔ ∃ i, T.arc i 0 = p ∨ T.arc i 1 = p := by
  rw [← T.image_fst_orientedCarrier]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, t, rfl | rfl, e, -⟩ := (T.mem_orientedCarrier_face_iff hz).1 hq
    · exact ⟨i, Or.inl e⟩
    · exact ⟨i, Or.inr e⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨_, T.mem_orientedCarrier_arc i ⟨le_rfl, zero_le_one⟩ one_pos, rfl⟩
    · exact ⟨_, T.mem_orientedCarrier_arc i ⟨zero_le_one, le_rfl⟩ one_pos, rfl⟩

/-- The image of a placed framed tangle is placed when it is in normal form near its ends. -/
theorem IsPlaced.image {s t m : ℕ} {k : ℕ → ℕ} (hS : IsPlaced s t m k S) (h : S.IsCarriedBy Φ F)
    (h0 : h.image.toTangleB.IsVerticalAt 0 ∧ h.image.IsFlatAt 0)
    (h1 : h.image.toTangleB.IsVerticalAt S.height ∧ h.image.IsFlatAt S.height) :
    IsPlaced s t m k h.image := by
  have hface : ∀ {p : ℝ × ℝ × ℝ}, p.2.2 = 0 ∨ p.2.2 = S.height →
      (p ∈ h.image.carrier ↔ p ∈ S.carrier) := fun {p} hz => by
    rw [mem_carrier_iff_of_face h.image.toTangleB hz, mem_carrier_iff_of_face S.toTangleB hz]
    refine exists_congr fun i => ?_
    rw [← h.toTangleB.arc_zero i, ← h.toTangleB.arc_one i]
    rfl
  obtain ⟨δ₀, hδ₀, H₀⟩ := h0.2
  obtain ⟨δ₁, hδ₁, H₁⟩ := h1.2
  refine ⟨hasVerticalEnds_of_isVerticalAt h0.1 h1.1,
    FramedTangleB.hasBlackboardEnds_of_forall_mem_framing (lt_min hδ₀ hδ₁) fun q hq hz => ?_,
    fun x => (hface (Or.inl rfl)).trans (hS.bottom x),
    fun x => (hface (Or.inr rfl)).trans (hS.top x)⟩
  have hq' : 0 ≤ q.1.2.2 ∧ q.1.2.2 ≤ h.image.height := by
    obtain ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩ := hq
    · exact h.image.toTangleB.arc_snd_snd_mem_Icc i ht
    · exact Ioo_subset_Icc_self (h.image.toTangleB.circle_snd_snd_mem_Ioo j t)
  obtain hz | hz := hz
  · exact H₀ q hq (by
      rw [sub_zero, abs_of_nonneg hq'.1]
      exact hz.trans_le (min_le_left _ _))
  · refine H₁ q hq (abs_lt.2 ⟨?_, ?_⟩)
    · have := min_le_right δ₀ δ₁
      have e : h.image.height = S.height := rfl
      linarith
    · have e : h.image.height = S.height := rfl
      linarith

end FurtherNotions.RelativeHandlebody

end
