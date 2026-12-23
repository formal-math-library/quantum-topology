/-
Time reversal of link cobordisms.
-/
import Canon.Knot.CobordismReverse
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Isotopy

/-!
# Time reversal of link cobordisms

A link cobordism `S` from `L₀` to `L₁`, seen backwards in time, is a link cobordism from `L₁` to
`L₀`: its surface is the image of the surface of `S` under `(x, t) ↦ (x, 1 - t)`, with the
opposite of the orientation carried over by this reflection, so that the two links keep their
directions.

The reflection and the reversed cobordism are `Knot.timeFlip` of
`Canon.Lemmas.Knot.Cobordism.TimeFlip` and `Knot.LinkCobordism.reverse` of
`Canon.Knot.CobordismReverse`.

## Main results

* `Knot.LinkCobordism.reverse_reverse`: reversing twice gives the cobordism back.
* `Knot.LinkCobordism.IsotopicB.reverse`: isotopic cobordisms have isotopic reverses.
* `Knot.LinkCobordism.reverse_cylinder`: a product cobordism is its own reverse.
* `Knot.LinkCobordism.isotopic_reverse_stack`: the reverse of a stack is isotopic to the stack of
  the reverses, in the opposite order.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- Two link cobordisms with the same points and the same pair of forms are equal. -/
theorem ext_carrier_coframe {S S' : LinkCobordism L₀ L₁} (hc : S.carrier = S'.carrier)
    (hf : S.coframe = S'.coframe) : S = S' := by
  cases S
  cases S'
  simp only at hc hf
  subst hc hf
  rfl

/-- The points of the reversed cobordism. -/
theorem mem_reverse_carrier (S : LinkCobordism L₀ L₁) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ S.reverse.carrier ↔ (x, 1 - t) ∈ S.carrier := Iff.rfl

/-- The points of the reversed cobordism are the images of the points of the cobordism under
the reflection of the time. -/
theorem reverse_carrier (S : LinkCobordism L₀ L₁) :
    S.reverse.carrier = timeFlip '' S.carrier := (image_timeFlip _).symm

/-- The pair of forms of the reversed cobordism. -/
theorem reverse_coframe (S : LinkCobordism L₀ L₁) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    S.reverse.coframe p = rescaleCoframe (-1) (S.coframe (p.1, 1 - p.2)) := rfl

/-- Reversing a link cobordism twice gives the cobordism back. -/
theorem reverse_reverse (S : LinkCobordism L₀ L₁) : S.reverse.reverse = S := by
  refine ext_carrier_coframe ?_ ?_
  · ext p
    show (p.1, 1 - (1 - p.2)) ∈ S.carrier ↔ p ∈ S.carrier
    rw [sub_sub_cancel]
  · funext p
    show rescaleCoframe (-1) (rescaleCoframe (-1) (S.coframe (p.1, 1 - (1 - p.2)))) = _
    rw [rescaleCoframe_rescaleCoframe, sub_sub_cancel]
    norm_num [rescaleCoframe_one]

/-- The surface of the reversed cobordism is the image of the surface of the cobordism under
the reflection of the time. -/
theorem reverse_surface (S : LinkCobordism L₀ L₁) : S.reverse.surface = timeFlip '' S.surface := by
  show S.reverse.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
    timeFlip '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})
  rw [image_timeFlip]
  ext p
  constructor
  · rintro ⟨hp, h0, h1⟩
    exact ⟨hp, by show (0 : ℝ) ≤ 1 - p.2; linarith, by show 1 - p.2 ≤ 1; linarith⟩
  · rintro ⟨hp, h0, h1⟩
    have h0' : (0 : ℝ) ≤ 1 - p.2 := h0
    have h1' : 1 - p.2 ≤ 1 := h1
    exact ⟨hp, by linarith, by linarith⟩

/-- A positive parametrized piece of a link cobordism gives one of the reversed cobordism. -/
theorem isPositiveChart_reverse {S : LinkCobordism L₀ L₁} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (h : IsPositiveChart S.carrier S.coframe V φ) :
    IsPositiveChart S.reverse.carrier S.reverse.coframe (Prod.swap ⁻¹' V)
      (timeFlip ∘ φ ∘ Prod.swap) :=
  h.timeFlip

/-- Isotopic link cobordisms have isotopic reverses: the isotopy is conjugated by the reflection
of the time. -/
theorem IsotopicB.reverse {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    S.reverse.IsotopicB S'.reverse := by
  obtain ⟨ψ, hψc, hψ0, hψfix, hψim, hψch⟩ := h
  let τ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    timeAffineDiffeo (-1) 1 (by norm_num)
  have hτ : ∀ p, τ p = timeFlip p := fun p => rfl
  have hΞ : ∀ u p, ((τ.trans (ψ u)).trans τ) p = timeFlip (ψ u (timeFlip p)) := fun u p => rfl
  refine ⟨fun u => (τ.trans (ψ u)).trans τ, ?_, fun p => ?_, fun u p hp => ?_, ?_,
    fun V φ hφ => ?_⟩
  · show ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      timeFlip (ψ p.1 (timeFlip p.2))
    exact contDiff_timeFlip.comp
      (hψc.comp (contDiff_fst.prodMk (contDiff_timeFlip.comp contDiff_snd)))
  · rw [hΞ, hψ0, timeFlip_timeFlip]
  · rw [hΞ, hψfix u (timeFlip p) ?_, timeFlip_timeFlip]
    rw [timeFlip_apply]
    rcases hp with hp | hp
    · exact Or.inr (by show (1 : ℝ) ≤ 1 - p.2; linarith)
    · exact Or.inl (by show 1 - p.2 ≤ 0; linarith)
  · rw [reverse_carrier, reverse_carrier, ← hψim]
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨ψ 1 q, ⟨q, hq, rfl⟩, by rw [hΞ, timeFlip_timeFlip]⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨timeFlip q, ⟨q, hq, rfl⟩, by rw [hΞ, timeFlip_timeFlip]⟩
  · have h1 := isPositiveChart_reverse hφ
    rw [reverse_reverse] at h1
    have h2 := isPositiveChart_reverse (hψch _ _ h1)
    have hV : Prod.swap ⁻¹' (Prod.swap ⁻¹' V) = V := by
      ext q
      show q.swap.swap ∈ V ↔ q ∈ V
      rw [Prod.swap_swap]
    have hf : timeFlip ∘ (ψ 1 ∘ timeFlip ∘ φ ∘ Prod.swap) ∘ Prod.swap =
        ((τ.trans (ψ 1)).trans τ) ∘ φ := by
      funext q
      show timeFlip (ψ 1 (timeFlip (φ q.swap.swap))) = _
      rw [Prod.swap_swap]
      rfl
    rw [hV, hf] at h2
    exact h2

/-- The product cobordism of a link is its own reverse. -/
theorem reverse_cylinder {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (cylinder L).reverse = cylinder L := by
  refine ext_carrier_coframe rfl ?_
  funext p
  show rescaleCoframe (-1) (collarCoframe (L.velocityAt p.1)) = collarCoframe (L.velocityAt p.1)
  exact rescaleCoframe_collarCoframe (by norm_num) _

/-- The reverse of a stack of two link cobordisms is isotopic to the stack of their reverses,
in the opposite order. -/
theorem isotopic_reverse_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    (S.stack S').reverse.IsotopicB (S'.reverse.stack S.reverse) := by
  refine isotopic_of_timeChange id contDiff_id (fun t => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun t x => ?_) (fun t x hx => ?_)
  · rw [deriv_id]
    exact one_pos
  · show ((x, t).2 ≤ 1 / 2 ∧ (x, 1 - 2 * t) ∈ S'.carrier ∨
        1 / 2 ≤ (x, t).2 ∧ (x, 1 - (2 * t - 1)) ∈ S.carrier) ↔
      ((x, 1 - t).2 ≤ 1 / 2 ∧ (x, 2 * (1 - t)) ∈ S.carrier ∨
        1 / 2 ≤ (x, 1 - t).2 ∧ (x, 2 * (1 - t) - 1) ∈ S'.carrier)
    have e1 : 2 * (1 - t) - 1 = 1 - 2 * t := by ring
    have e2 : 2 * (1 - t) = 1 - (2 * t - 1) := by ring
    rw [e1, e2]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨by show (1 : ℝ) / 2 ≤ 1 - t; have : t ≤ 1 / 2 := h1; linarith, h2⟩
      · exact Or.inl ⟨by show 1 - t ≤ 1 / 2; have : 1 / 2 ≤ t := h1; linarith, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨by show (1 : ℝ) / 2 ≤ t; have : 1 - t ≤ 1 / 2 := h1; linarith, h2⟩
      · exact Or.inl ⟨by show t ≤ 1 / 2; have : 1 / 2 ≤ 1 - t := h1; linarith, h2⟩
  · rw [deriv_id, rescaleCoframe_one]
    show rescaleCoframe (-1) (if (1 - t) ≤ 1 / 2 then rescaleCoframe 2 (S.coframe (x, 2 * (1 - t)))
        else rescaleCoframe 2 (S'.coframe (x, 2 * (1 - t) - 1))) =
      if t ≤ 1 / 2 then rescaleCoframe 2 (rescaleCoframe (-1) (S'.coframe (x, 1 - 2 * t)))
        else rescaleCoframe 2 (rescaleCoframe (-1) (S.coframe (x, 1 - (2 * t - 1))))
    have e1 : 2 * (1 - t) - 1 = 1 - 2 * t := by ring
    have e2 : 2 * (1 - t) = 1 - (2 * t - 1) := by ring
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [if_neg (by linarith), if_pos ht.le, rescaleCoframe_rescaleCoframe,
        rescaleCoframe_rescaleCoframe, e1]
      norm_num
    · subst ht
      rw [if_pos (by norm_num), if_pos le_rfl, rescaleCoframe_rescaleCoframe,
        rescaleCoframe_rescaleCoframe]
      have hx1 : (x, (1 : ℝ)) ∈ S.carrier := by
        have hx' : (x, 1 - (1 / 2 : ℝ)) ∈ (S.stack S').carrier := hx
        rcases hx' with ⟨-, h⟩ | ⟨-, h⟩
        · have e : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
          have h' : (x, (2 : ℝ) * (1 - 1 / 2)) ∈ S.carrier := h
          rwa [e] at h'
        · have e : (2 : ℝ) * (1 - 1 / 2) - 1 = 0 := by norm_num
          have h' : (x, (2 : ℝ) * (1 - 1 / 2) - 1) ∈ S'.carrier := h
          rw [e] at h'
          exact (mem_carrier_one_iff_mem_carrier_zero S S' x).2 h'
      obtain ⟨ε, hε, htop⟩ := S.top'
      obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((htop 1 (by linarith)).1 x).1 hx1)
      have e3 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
      have e4 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
      rw [e3, e4, coframe_one_eq_coframe_zero S S' i s]
      norm_num
    · rw [if_pos (by linarith), if_neg (by linarith), rescaleCoframe_rescaleCoframe,
        rescaleCoframe_rescaleCoframe, e2]
      norm_num

end LinkCobordism

end Knot
