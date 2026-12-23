/-
Parallel copies of the sheets of a product before two holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ProductTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SliceNeck

/-!
# Copies of sheets before two holes

The product of a surface and a circle has two holes along the sheet `u * z`.  Between the holes the
torus over a fibre of `u` is odd.  So there the sheets `z` and `u * z` count the same.  As both pass
the first hole, they also count the same before the holes.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.number_replicate_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {J : S × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- **Copies of `z` and of `u * z`** before two holes along `u * z` count the same. -/
theorem IsCircleProduct.number_replicate_eq {n : Counting} (hn : IsInvariant n)
    (hv : VanishesOnTori n) (hJ : IsCircleProduct J) {p : N → S} {z : N → ℂ}
    (hp : ∀ q, p (J q) = q.1) (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (hzc : IsCircleMap z) (o : Manifold.Orientation (𝓡 2) S) {u l r : S → ℂ} (hg : IsCrossing u r)
    (hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ l) (hl1 : ∀ s, ‖l s‖ = 1) (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r)
    (hr1 : ∀ s, ‖r s‖ = 1) {m : ℤ} (hm : circlePairing o u l = m) (hme : Even m)
    (hxc : IsCircleMap fun y => u (p y) * z y) {t t' : ℝ} (htt' : t < t')
    (H : IsStack (fun y => l (p y)) (fun y => r (p y) * z y)
      [(t, fun y => u (p y) * z y), (t', fun y => u (p y) * z y)]) {X : TwistedSpace}
    (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    (k : ℕ) : H.number hf n hj [] (List.replicate k ⟨z, hzc⟩) =
      H.number hf n hj [] (List.replicate k ⟨fun y => u (p y) * z y, hxc⟩) := by
  have huc : IsCircleMap fun y => u (p y) :=
    ⟨hg.contMDiff.comp (hJ.contMDiff_proj hp), fun _ => hg.norm_eq_one _⟩
  -- the slab between the holes
  have ht0 : (0 : ℝ) ≤ t := (H.hole _ List.mem_cons_self).1.1
  have ht1 : t' < 1 := (H.hole _ (List.mem_cons_of_mem _ List.mem_cons_self)).1.2
  have h₂ : ∀ s ∈ Ioo t t', ∀ y, (s, y) ∈ (H.cylinder hf).part := fun s hs y =>
    ⟨⟨⟨by linarith [hs.1], hs.2.trans ht1⟩, trivial⟩,
      stackHole_ne_zero (fun q hq => (H.hole q hq).2) fun q hq h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        exacts [hs.1.ne h, hs.2.ne' h]⟩
  let T := ((H.cylinder hf).slab htt' h₂).map hj.isPart
  let E₂ (E : {E : N → ℂ // IsCircleMap E}) : T.angles :=
    ⟨_, ((H.cylinder hf).isAngle_slab htt' h₂ E.2).map hj.isPart⟩
  -- the copies pass the first hole
  have hpass (E : {E : N → ℂ // IsCircleMap E}) (hE : E.1 = z ∨ E.1 = (fun y => u (p y)) * z) :
      H.number hf n hj [] (List.replicate k E) =
        n X (T.places 0 (List.replicate k (E₂ E)) ++ []) := by
    have h1 := H.places_eq_of_isPassed (w := List.replicate k E) (k := 0) (l := []) hn hv hX hj
      (by simpa using htt'.ne) (neg_one_lt_zero (R := ℝ)) ht0 htt'
      (fun _ ht y => H.mem_part hf ht y) h₂ (fun q hq _ F hF => ?_) .nil (by simp [Slab.IsFree])
      (by simp [Slab.IsFree]) (by simp)
    · rw [List.map_replicate, List.map_replicate] at h1
      rw [IsStack.number, List.map_replicate]
      exact h1
    · rw [List.eq_of_mem_replicate hF]
      refine hJ.isPassed H hf (by simpa using htt'.ne) (fun s t => hz (s, t)) (g := u)
        (u := fun y => u (p y)) (fun s t => by rw [hp]) (by simpa [hp, hz] using hg) hq (.inr ?_) hE
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
  rw [hpass _ (.inl rfl), hpass _ (.inr rfl)]
  -- between the holes the torus is odd
  have hus := hg.contMDiff
  have hu1 := hg.norm_eq_one
  have huu := circlePairing_swap o hus hu1 hus hu1
  obtain ⟨c, hc⟩ := hJ.exists_isSliceTorus hp hz o (l := fun s => l s * u s) (i := 1) (j := 1)
    (m := m) ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hl.prodMk_space hus))
    (fun s => by rw [norm_mul, hl1, hu1, one_mul]) hr hr1 hg
    (by linarith [circlePairing_mul_right o hl hl1 hus hu1 hus hu1])
    (by simpa [Int.odd_add] using hme)
  simp only [pow_one] at hc
  have ha : IsSquareTimes {q : ℝ × N | q.1 ∈ Ioo t t'} (fun q => l (p q.2) * u (p q.2) * z q.2)
      fun q => l (p q.2) *
        stackHole [(t, fun y => u (p y) * z y), (t', fun y => u (p y) * z y)] q := by
    obtain ⟨ρ, hρ, hρ1⟩ := (isSquareTimes_earlierHoles (U := {q : ℝ × N | q.1 ∈ Ioo t t'})
      continuousOn_fst continuousOn_snd (L := [(t, fun y => u (p y) * z y)])
      (List.forall_mem_singleton.2 ⟨hxc, fun q hq => hq.1⟩)).mul
        (isSquareTimes_stackHole continuousOn_fst continuousOn_snd
          (L := [(t', fun y => u (p y) * z y)])
          (List.forall_mem_singleton.2 ⟨hxc, fun q hq => hq.2⟩))
    refine ⟨ρ, hρ, fun q hq => ⟨(hρ1 q hq).1, ?_⟩⟩
    have h1 := (hρ1 q hq).2
    simp only [stackHole, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one] at h1 ⊢
    linear_combination l (p q.2) * h1
  -- so the sheets are exchanged
  have hE : E₂ ⟨_, hxc⟩ = E₂ ⟨_, huc⟩ * E₂ ⟨z, hzc⟩ := Subtype.ext (by
    have h1 := Function.extend_mul j (fun x => u (p ((H.cylinder hf).base x).2))
      (fun x => z ((H.cylinder hf).base x).2) 0 0
    rw [mul_zero] at h1
    exact h1)
  have h1 (w : List T.angles) : n X (T.places 0 (E₂ ⟨_, hxc⟩ :: w) ++ []) =
      n X (T.places 0 (E₂ ⟨z, hzc⟩ :: w) ++ []) := by
    rw [hE, hn.places_mul hX _ _ _ .nil (by simp [Slab.IsFree])]
    exact add_eq_right.2 (hv.places_cons_eq_zero hn hc huc H hf htt' h₂ ha hj hX .nil (by simp) w)
  have h2 {w w' : List T.angles} (h : w.Perm w') :
      n X (T.places 0 w ++ []) = n X (T.places 0 w' ++ []) :=
    hn.places_perm hX h .nil (by simp [Slab.IsFree])
  have key (w : List T.angles) : n X (T.places 0 (w ++ List.replicate k (E₂ ⟨z, hzc⟩)) ++ []) =
      n X (T.places 0 (w ++ List.replicate k (E₂ ⟨_, hxc⟩)) ++ []) := by
    clear hpass
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, h2 List.perm_middle, h2 List.perm_middle, h1,
        ← List.cons_append, ← List.cons_append, ih]
  exact key []

end FurtherProofs.PropertyP
