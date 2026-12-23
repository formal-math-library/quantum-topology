/-
A track may start half a unit of time later.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.LevelHomotopy

/-!
# Products slide past tracks

A track waiting in a product before it moves and the same track waiting after it has moved are
two members of a family of levels that is still near the ends, so the cobordisms are isotopic.
This is all that associativity of the product of separated links needs of the theory of tracks.

* `KhovanovStudies.LasagnaAlgebra.isotopicB_product_stack`: **a product slides past a track.**
-/

open Knot
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

variable {a a' b b' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
  {A' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a'} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
  {B' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b'}

/-- **A product slides past a track.** -/
theorem isotopicB_product_stack {T : LinkCobordism A B} (hT : T.IsTrack)
    {C : LinkCobordism A A'} (hC : ∀ t x, (x, t) ∈ C.carrier ↔ x ∈ A.carrier)
    {T' : LinkCobordism A' B'} (hT' : T'.carrier = T.carrier) {I : LinkCobordism B B'}
    (hI : ∀ t x, (x, t) ∈ I.carrier ↔ x ∈ B.carrier) :
    (C.stack T').IsotopicB (T.stack I) := by
  obtain ⟨e, f, hf⟩ := hT.exists_isotopy
  subst e
  obtain ⟨δ₀, h₀, hstart⟩ := f.start'
  obtain ⟨δ₁, h₁, hfinish⟩ := f.finish'
  have hA : ∀ u < δ₀, (f.toFun u).carrier = A.carrier := fun u hu => by rw [hstart u hu]
  have hB : ∀ u > 1 - δ₁, (f.toFun u).carrier = B.carrier := fun u hu => by
    rw [hfinish u hu, f.carrier_toFun_one]
  -- at delay `r` the track starts at time `(1 - r) / 2`
  let delay : ℝ → ℝ → ℝ := fun r t => 2 * t + (Real.smoothTransition r - 1)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ =>
      f.toFun (delay q.1.1 q.1.2) i q.2 := fun i =>
    (f.contDiff_apply i).comp ((((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).add
      ((Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).sub
        contDiff_const))).prodMk contDiff_snd)
  have hlo : ∀ r, 0 ≤ Real.smoothTransition r := Real.smoothTransition.nonneg
  have hhi : ∀ r, Real.smoothTransition r ≤ 1 := Real.smoothTransition.le_one
  have hearly : ∀ r, ∀ t < min δ₀ δ₁ / 2, f.toFun (delay r t) = A := fun r t ht =>
    hstart _ (by simp only [delay]; linarith [hhi r, min_le_left δ₀ δ₁])
  have hlate : ∀ r, ∀ t > 1 - min δ₀ δ₁ / 2, f.toFun (delay r t) = f.toFun 1 := fun r t ht =>
    hfinish _ (by simp only [delay]; linarith [hlo r, min_le_right δ₀ δ₁])
  refine LinkCobordism.isotopicB_of_homotopic_levels _ _ (H := fun r t => f.toFun (delay r t))
    hsmooth (half_pos (lt_min h₀ h₁)) (fun r r' t ht => ?_) 0 1 (fun t x => ?_) (fun t x => ?_)
    fun t ht i => ⟨i, fun s => by
      rw [hearly 0 t (ht.trans (half_pos (lt_min h₀ h₁)))]⟩
  · rcases ht with ht | ht
    · rw [hearly r t ht, hearly r' t ht]
    · rw [hlate r t ht, hlate r' t ht]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ T'.carrier) ↔
      x ∈ (f.toFun (2 * t + (Real.smoothTransition 0 - 1))).carrier
    rw [Real.smoothTransition.zero, zero_sub, ← sub_eq_add_neg, hC, hT', hf.2]
    rcases le_or_gt t (1 / 2) with ht | ht
    · have e := hA (2 * t - 1) (by linarith)
      rw [e]
      exact ⟨fun h => h.elim And.right And.right, fun h => .inl ⟨ht, h⟩⟩
    · exact ⟨fun h => h.elim (fun h => absurd h.1 (not_le.2 ht)) And.right,
        fun h => .inr ⟨ht.le, h⟩⟩
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ T.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ I.carrier) ↔
      x ∈ (f.toFun (2 * t + (Real.smoothTransition 1 - 1))).carrier
    rw [Real.smoothTransition.one, sub_self, add_zero, hI, hf.2]
    rcases le_or_gt (1 / 2) t with ht | ht
    · have e := hB (2 * t) (by linarith)
      rw [e]
      exact ⟨fun h => h.elim And.right And.right, fun h => .inr ⟨ht, h⟩⟩
    · exact ⟨fun h => h.elim And.right (fun h => absurd h.1 (not_le.2 ht)),
        fun h => .inl ⟨ht.le, h⟩⟩

end KhovanovStudies.LasagnaAlgebra

end
