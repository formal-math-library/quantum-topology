/-
The track of an isotopy has an inverse in the category of link cobordisms.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismReverse
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy

/-!
# The inverse of a track

The track of an isotopy followed by its reverse sweeps out the isotopy there and back, which
shrinks to rest, so the stack is isotopic to the product cobordism; likewise the other way round.
Only the points of the levels are compared, so the parametrisation at which the isotopy arrives
plays no part.

## Main results

* `FloerLinks.Ball.isotopicB_of_homotopic_carriers`: cobordisms swept by homotopic families
  are isotopic, wherever the families begin.
* `FloerLinks.Ball.isotopicB_stack_reverse`, `FloerLinks.Ball.isotopicB_reverse_stack`:
  a track and its reverse are inverse.
-/

open scoped Manifold ContDiff
open Knot Set

noncomputable section

namespace FloerLinks.Ball

variable {n n₀ n₁ : ℕ}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Cobordisms whose levels are the points of two members of a homotopy of families of links that
does not move near the ends are isotopic. -/
theorem isotopicB_of_homotopic_carriers (S S' : LinkCobordism K K')
    {H : ℝ → ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2)
    {ε : ℝ} (hε : 0 < ε) (hend : ∀ r r' t, t < ε ∨ 1 - ε < t → H r t = H r' t) (a b : ℝ)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (H a t).carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (H b t).carrier) : S.IsotopicB S' := by
  obtain ⟨ψ, hψ, hψ0, -, hψfix, hψ1⟩ := exists_diffeomorph_family_timePreserving
    (F := fun r t i s => H r t i s) hH (fun r t i => (H r t).periodic i)
    (fun r t i s => (H r t).deriv_ne_zero i s) (fun r t _ _ _ _ h => (H r t).injective h) hε
    (fun r r' t ht => by rw [hend r r' t ht]) a b
  have him : ψ 1 '' S.carrier = S'.carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hy, hyx⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS u y).1 hy)
      rw [hψ1 u i s, Prod.mk.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      exact (hS' _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS' t x).1 hx)
      exact ⟨_, (hS _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), hψ1 t i s⟩
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H a p.1 i p.2 := fun i =>
    (hH i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  refine S.isotopicB_of_image_eq S' ψ hψ hψ0 hψfix him ?_
  rintro ⟨x, t⟩ hp
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS t x).1 hp)
  exact S.exists_plane_of_family (Φ := fun u => H a u) (hsm i)
    (fun t s => (hS _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)) t s

variable {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : Link.Isotopy L L'}
  {S : LinkCobordism K K'}

/-- Below the time `0` the level of a track is the link at which it begins. -/
theorem mem_carrier_bottom (h : S.IsTrackOf f) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (f.toFun 0).carrier ↔ x ∈ K.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  exact (h.2 0 x).symm.trans ((hb 0 hε).1 x)

/-- Above the time `1` the level of a track is the link at which it ends. -/
theorem mem_carrier_top (h : S.IsTrackOf f) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (f.toFun 1).carrier ↔ x ∈ K'.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  exact (h.2 1 x).symm.trans ((hb 1 (by linarith)).1 x)

/-- An isotopy, read along a smooth function of the homotopy parameter and the time, is a smooth
family of links. -/
theorem contDiff_toFun_comp (f : Link.Isotopy L L') {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin n) : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => f.toFun (g q.1) i q.2 :=
  (f.contDiff_apply i).comp ((hg.comp contDiff_fst).prodMk contDiff_snd)

/-- The isotopy rests near both ends for a common time, and a stopped change of time does not
disturb it. -/
theorem exists_stopped (f : Link.Isotopy L L') :
    ∃ (ε : ℝ) (θ : ℝ → ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ ContDiff ℝ ∞ θ ∧ (∀ t ≤ ε / 3, θ t = 0) ∧
      (∀ t, 1 - ε / 3 ≤ t → θ t = 1) ∧ ∀ t, f.toFun (θ t) = f.toFun t := by
  obtain ⟨ε₀, hε₀, h0⟩ := f.start'
  obtain ⟨ε₁, hε₁, h1⟩ := f.finish'
  have hε : 0 < min (min ε₀ ε₁) (1 / 2) := lt_min (lt_min hε₀ hε₁) (by norm_num)
  obtain ⟨θ, hθ, hθ0, hθ1, hθf⟩ := exists_timeStop hε (min_le_right _ _)
  refine ⟨_, θ, hε, min_le_right _ _, hθ, hθ0, hθ1, hθf f.toFun L (f.toFun 1) (fun t ht => ?_)
    fun t ht => ?_⟩
  · exact h0 t (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · refine h1 t (lt_of_le_of_lt ?_ ht)
    linarith [(min_le_left (min ε₀ ε₁) (1 / 2)).trans (min_le_right ε₀ ε₁)]

/-- A track followed by its reverse is isotopic to the product cobordism. -/
theorem isotopicB_stack_reverse (h : S.IsTrackOf f) :
    (LinkCobordism.cylinder K).IsotopicB (S.stack S.reverse) := by
  obtain ⟨ε, θ, hε, hε2, hθ, hθ0, hθ1, hθf⟩ := exists_stopped f
  refine isotopicB_of_homotopic_carriers _ _
    (H := fun r t => f.toFun (r * (θ (2 * t) * θ (2 - 2 * t))))
    (fun i => contDiff_toFun_comp f (g := fun p : ℝ × ℝ => p.1 * (θ (2 * p.2) * θ (2 - 2 * p.2)))
      (contDiff_fst.mul ((hθ.comp (contDiff_const.mul contDiff_snd)).mul
        (hθ.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))))) i)
    (ε := ε / 6) (by positivity) ?_ 0 1 (fun t x => ?_) fun t x => ?_
  · rintro r r' t (ht | ht)
    · simp [hθ0 (2 * t) (by linarith)]
    · simp [hθ0 (2 - 2 * t) (by linarith)]
  · show x ∈ K.carrier ↔ x ∈ (f.toFun (0 * (θ (2 * t) * θ (2 - 2 * t)))).carrier
    rw [zero_mul, mem_carrier_bottom h]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨
        1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ S.carrier) ↔
      x ∈ (f.toFun (1 * (θ (2 * t) * θ (2 - 2 * t)))).carrier
    rw [one_mul, h.2, h.2, show 1 - (2 * t - 1) = 2 - 2 * t by ring]
    rcases le_total t (1 / 2) with ht | ht
    · rw [hθ1 (2 - 2 * t) (by linarith), mul_one, hθf]
      refine ⟨?_, fun hx => Or.inl ⟨ht, hx⟩⟩
      rintro (⟨-, hx⟩ | ⟨ht', hx⟩)
      · exact hx
      · rwa [show 2 * t = 2 - 2 * t by linarith]
    · rw [hθ1 (2 * t) (by linarith), one_mul, hθf]
      refine ⟨?_, fun hx => Or.inr ⟨ht, hx⟩⟩
      rintro (⟨ht', hx⟩ | ⟨-, hx⟩)
      · rwa [show 2 - 2 * t = 2 * t by linarith]
      · exact hx

/-- The reverse of a track followed by the track is isotopic to the product cobordism. -/
theorem isotopicB_reverse_stack (h : S.IsTrackOf f) :
    (LinkCobordism.cylinder K').IsotopicB (S.reverse.stack S) := by
  obtain ⟨ε, θ, hε, hε2, hθ, hθ0, hθ1, hθf⟩ := exists_stopped f
  refine isotopicB_of_homotopic_carriers _ _
    (H := fun r t => f.toFun (1 - r * ((1 - θ (1 - 2 * t)) * (1 - θ (2 * t - 1)))))
    (fun i => contDiff_toFun_comp f
      (g := fun p : ℝ × ℝ => 1 - p.1 * ((1 - θ (1 - 2 * p.2)) * (1 - θ (2 * p.2 - 1))))
      (contDiff_const.sub (contDiff_fst.mul
        ((contDiff_const.sub (hθ.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd)))).mul
          (contDiff_const.sub
            (hθ.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))))) i)
    (ε := ε / 6) (by positivity) ?_ 0 1 (fun t x => ?_) fun t x => ?_
  · rintro r r' t (ht | ht)
    · simp [hθ1 (1 - 2 * t) (by linarith)]
    · simp [hθ1 (2 * t - 1) (by linarith)]
  · show x ∈ K'.carrier ↔
      x ∈ (f.toFun (1 - 0 * ((1 - θ (1 - 2 * t)) * (1 - θ (2 * t - 1))))).carrier
    rw [zero_mul, sub_zero, mem_carrier_top h]
  · show (t ≤ 1 / 2 ∧ (x, 1 - 2 * t) ∈ S.carrier ∨
        1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S.carrier) ↔
      x ∈ (f.toFun (1 - 1 * ((1 - θ (1 - 2 * t)) * (1 - θ (2 * t - 1))))).carrier
    rw [one_mul, h.2, h.2]
    rcases le_total t (1 / 2) with ht | ht
    · rw [hθ0 (2 * t - 1) (by linarith), sub_zero, mul_one, sub_sub_cancel, hθf]
      refine ⟨?_, fun hx => Or.inl ⟨ht, hx⟩⟩
      rintro (⟨-, hx⟩ | ⟨ht', hx⟩)
      · exact hx
      · rwa [show 1 - 2 * t = 2 * t - 1 by linarith]
    · rw [hθ0 (1 - 2 * t) (by linarith), sub_zero, one_mul, sub_sub_cancel, hθf]
      refine ⟨?_, fun hx => Or.inr ⟨ht, hx⟩⟩
      rintro (⟨ht', hx⟩ | ⟨-, hx⟩)
      · rwa [show 2 * t - 1 = 1 - 2 * t by linarith]
      · exact hx

end FloerLinks.Ball

end
