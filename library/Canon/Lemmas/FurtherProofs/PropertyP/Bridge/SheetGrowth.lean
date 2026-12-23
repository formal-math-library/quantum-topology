/-
Insertions of surfaces with several parallel sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Stacks

/-!
# Surfaces with several parallel sheets

If insertions along the fibres of a map to the circle before the holes of a cylinder count zero,
then those along the fibres of its product with the `m`-th power of another map `z` count as `m` of
those of `z`.  So the numbers with many of them grow `m` times as fast.

## Main results

* `FurtherProofs.PropertyP.HasGrowth.pow_mul`
* `FurtherProofs.PropertyP.IsStack.number_replicate_pow_mul`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The growth with the powers of a number as factors. -/
theorem HasGrowth.pow_mul {r : ℝ} {u : ℕ → ℂ} (h : HasGrowth r u) {m : ℕ} (hm : 0 < m) :
    HasGrowth (m * r) fun k => (m : ℂ) ^ k * u k := fun s hs hsr h' => by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine h (s / m) (by positivity) ((div_lt_iff₀' hm').2 hsr) ?_
  have h1 : (fun k => (m : ℂ)⁻¹ ^ k * ((m : ℂ) ^ k * u k)) =O[Filter.atTop]
      fun k => ((m : ℝ)⁻¹) ^ k * s ^ k :=
    (Asymptotics.IsBigO.of_norm_eventuallyLE (.of_forall fun k => by simp)).mul h'
  refine (h1.congr_left fun k => ?_).congr_right fun k => ?_
  · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_pow, one_mul]
  · rw [← mul_pow, div_eq_inv_mul]

namespace IsStack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : Counting} {a b : N → ℂ}
  {L : List (ℝ × (N → ℂ))} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- **Surfaces with several parallel sheets**: if insertions of `u` count zero, then one of
`z ^ m * u` counts as `m` of `z`. -/
theorem number_replicate_pow_mul (hn : IsInvariant n) (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j) (hX : X.IsConnected)
    (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {u z G : {E : N → ℂ // IsCircleMap E}} {m : ℕ} {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ)
    (hG : ∀ y, z.1 y ^ m * u.1 y = G.1 y * Complex.exp (φ y * Complex.I))
    (hu : ∀ w, H.number hf n hj l (u :: w) = 0) (k : ℕ) (w : List {E : N → ℂ // IsCircleMap E}) :
    H.number hf n hj l (w ++ List.replicate k G) =
      m ^ k * H.number hf n hj l (w ++ List.replicate k z) := by
  have hfree : ((H.slab hf).map hj.isPart).IsFree l (slotTime (4 * 0)) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have h1 (w) : H.number hf n hj l (G :: w) = m * H.number hf n hj l (z :: w) := by
    have h2 (E : {E : N → ℂ // IsCircleMap E}) (x) :
        (H.angle hf hj E : X.toPiece → ℂ) (j x) = E.1 ((H.cylinder hf).base x).2 :=
      hj.isPart.injective.extend_apply (fun x => E.1 ((H.cylinder hf).base x).2) 0 x
    have h3 : ((H.slab hf).map hj.isPart).IsHomotopic (H.angle hf hj G)
        (H.angle hf hj z ^ m * H.angle hf hj u) := H.isHomotopic_angle hf hj hφ fun x => by
      show (H.angle hf hj z : X.toPiece → ℂ) (j x) ^ m * (H.angle hf hj u : X.toPiece → ℂ) (j x) = _
      rw [h2, h2]
      exact hG _
    refine (hn.places_congr hX (k := 0) (List.Forall₂.cons h3 (List.forall₂_same.2 fun E _ =>
      ⟨fun _ => 0, contMDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp⟩)) hl hfree).trans ?_
    refine (hn.places_pow_mul hX (k := 0) _ _ m _ hl hfree).trans ?_
    rw [show n X (((H.slab hf).map hj.isPart).places 0
      (H.angle hf hj u :: w.map (H.angle hf hj)) ++ l) = 0 from hu w, add_zero]
    rfl
  have h2 {w w' : List {E : N → ℂ // IsCircleMap E}} (h : w.Perm w') :
      H.number hf n hj l w = H.number hf n hj l w' :=
    hn.places_perm hX (h.map _) hl hfree
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, h2 List.perm_middle, h1, ← List.cons_append, ih, pow_succ', mul_assoc,
      List.replicate_succ, List.cons_append, h2 List.perm_middle]

end IsStack

end FurtherProofs.PropertyP
