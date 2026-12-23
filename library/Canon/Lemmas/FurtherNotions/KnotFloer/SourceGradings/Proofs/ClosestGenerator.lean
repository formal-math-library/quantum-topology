/-
Closest generators of the zero surgery on a winding frame.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.TopGenerator
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.SURG.ConeTriangle
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Basic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LoopShift

/-!
# Closest generators

In each band of a winding frame a lower circle is a radius, which crosses the core and the circle of
the zero surgery.  The band holds a small triangle between these two points and a given common point
of the core and the circle, and in the band of the meridian it stays between two turns of the wound
longitude, so off the radius of the basepoints.  These triangles join every generator of the frame
to one of the zero surgery.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_coneSquare`: the small triangle in a band.
* `FurtherNotions.KnotFloer.exists_isClosest_zeroFamily`: every generator has a closest one.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- A common point of a core and the circle of the zero surgery in its band. -/
theorem eq_of_mem_core_zeroFamily {i j : Fin d} {θ : S} (hb : θ ∈ range (F.core j))
    (hc : θ ∈ range (F.zeroFamily i)) : i = j ∧
      ((j ≠ F.μ ∧ ∃ r, translateHeight r = 0 ∧ θ = F.band j (r, 0)) ∨
        j = F.μ ∧ θ = F.band F.μ (F.s₀ + loopShift 0, 0)) := by
  rw [range_zeroFamily] at hc
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := hb
  obtain ⟨rfl, s, r, rfl, rfl, h⟩ := wound_core_cases isShift_loopShift (hu.trans hv.symm)
  refine ⟨rfl, h.imp (fun ⟨h1, h2, _⟩ => ⟨h1, s, h2, ?_⟩) fun ⟨h1, h2, _⟩ => ⟨h1, ?_⟩⟩
  · rw [← hu, F.wound_exp _ h1, h2]
  · subst h1 h2
    rw [← hu, F.wound_self_exp _ (by simp)]

/-- **The small triangle in a band** as a square with a collapsed side. -/
theorem exists_coneSquare {i j : Fin d} {p θ : S} (ha : p ∈ range (F.lower i))
    (hp : p ∈ range (F.core j)) (hb : θ ∈ range (F.core j)) (hc : θ ∈ range (F.zeroFamily j)) :
    ∃ g : ℝ × ℝ → S, ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, g (0, τ) = g (0, 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g (x, 0) ∈ range (F.lower i)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g (x, 1) ∈ range (F.core j)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, g (1, τ) ∈ range (F.zeroFamily j)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g r ∉ ({F.wPoint, F.zPoint} : Set S)) ∧
      g (0, 0) = p ∧ g (1, 1) = θ := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨q, -, hq⟩ := F.exists_core_eq j v
  have hqp : F.band j (q, 0) = p := hq.symm.trans hv
  have hl : q ∈ F.level j i := ((F.isRadial j).mem_iff i (q, 0) (by simp)).1 (hqp ▸ ha)
  have hcore : ∀ s : ℝ, F.band j (s, 0) ∈ range (F.core j) := fun s => ⟨_, F.core_exp j s⟩
  have hlow : ∀ t : ℝ, |t| < 1 → F.band j (q, t) ∈ range (F.lower i) := fun t ht =>
    ((F.isRadial j).mem_iff i (q, t) ht).2 hl
  have hcont := (F.isBand j).contMDiff.continuous
  have hsmall : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ s, |x * translateHeight s| < 1 := fun h0 h1 s => by
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [translateHeight_spec.2.2 s, abs_nonneg (translateHeight s)]
  rcases (F.eq_of_mem_core_zeroFamily hb hc).2 with ⟨hj, r, hr, rfl⟩ | ⟨rfl, rfl⟩
  · set ℓ : ℝ → ℝ := fun τ => (1 - τ) * q + τ * r with hℓ
    refine ⟨fun x => F.band j (q + x.1 * (ℓ x.2 - q), x.1 * translateHeight (ℓ x.2)),
      (hcont.comp ?_).continuousOn, fun τ _ => by simp, fun x hx => ?_, fun x _ => ?_,
      fun τ _ => ?_, fun x hx hm => ?_, by simp [hqp], by simp [hℓ, hr]⟩
    · have := translateHeight_spec.1.continuous
      fun_prop
    · have h1 : ℓ 0 = q := by simp [hℓ]
      simp only [h1, sub_self, mul_zero, add_zero]
      exact hlow _ (hsmall hx.1 hx.2 _)
    · have h1 : ℓ 1 = r := by simp [hℓ]
      simp only [h1, hr, mul_zero]
      exact hcore _
    · simp only [one_mul, add_sub_cancel]
      rw [range_zeroFamily]
      exact ⟨_, F.wound_exp _ hj _⟩
    · have hlt := hsmall hx.1.1 hx.1.2 (ℓ x.2)
      rcases hm with e | e <;> exact hj (F.band_disjoint j F.μ _ _ hlt (by norm_num [abs_of_pos]) e)
  · -- the lift of the angle next to the core
    set v := (F.s₀ - q) / (2 * π) with hv
    have hπ := Real.two_pi_pos
    have hqv : q = F.s₀ - 2 * π * v := by rw [hv]; field_simp; ring
    set k : ℤ := ⌊v⌋ - 1 with hk
    have hv1 : v - k ∈ Ioo (1 : ℝ) 2 := by
      rw [hk]
      push_cast
      refine ⟨?_, by linarith [Int.lt_floor_add_one v]⟩
      have h1 := Int.floor_le v
      rcases h1.lt_or_eq with h | h
      · linarith
      · exact absurd (by push_cast; rw [h]; linarith) (F.level_ne i hl (-(2 * ⌊v⌋)))
    obtain ⟨t, ht, htv⟩ := exists_loopTurns_eq (v := v - k)
      ⟨by linarith [hv1.1], by linarith [hv1.2]⟩
    have ht1 : |t| < 1 / 2 := abs_lt.2 ht
    have hper : ∀ y : ℝ,
        F.band F.μ (F.s₀ - 2 * π * loopTurns t, y) = F.band F.μ (q, y) := fun y => by
      rw [← (F.isBand F.μ).periodic_int k q, htv, hqv]
      congr 2
      ring
    have hmid : ∀ τ ∈ Icc (0 : ℝ) 1, loopTurns ((1 - τ) * t) ∈ Ioo (1 : ℝ) 2 := fun τ hτ => by
      have h0 := loopTurns_mem_middle (t := 0) (by norm_num)
      have hI : ∀ {y : ℝ}, |y| ≤ |t| → y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hy =>
        abs_le.1 (hy.trans ht1.le)
      have hy : |(1 - τ) * t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        nlinarith [abs_nonneg t, hτ.1]
      have hm := strictMonoOn_loopTurns.monotoneOn
      rw [← htv] at hv1
      rcases le_total 0 t with h | h
      · exact ⟨h0.1.trans_le (hm (hI (by simp)) (hI hy) (by nlinarith [hτ.2])),
          (hm (hI hy) (hI le_rfl) (by nlinarith [hτ.1])).trans_lt hv1.2⟩
      · exact ⟨hv1.1.trans_le (hm (hI le_rfl) (hI hy) (by nlinarith [hτ.1])),
          (hm (hI hy) (hI (by simp)) (by nlinarith [hτ.2])).trans_lt h0.2⟩
    set A : ℝ × ℝ → ℝ := fun x => (1 - x.1) * loopTurns t + x.1 * loopTurns ((1 - x.2) * t) with hA
    refine ⟨fun x => F.band F.μ (F.s₀ - 2 * π * A x, x.1 * ((1 - x.2) * t)),
      (hcont.comp ?_).continuousOn, fun τ _ => by simp [hA], fun x hx => ?_, fun x _ => ?_,
      fun τ hτ => ?_, fun x hx hm => ?_, ?_, ?_⟩
    · have := contDiff_loopTurns.continuous
      fun_prop
    · have h1 : A (x, 0) = loopTurns t := by simp only [hA, sub_zero, one_mul]; ring
      simp only [h1, hper, sub_zero, one_mul]
      refine hlow _ ?_
      rw [abs_mul, abs_of_nonneg hx.1]
      nlinarith [abs_nonneg t, hx.2]
    · simp only [sub_self, zero_mul, mul_zero]
      exact hcore _
    · have h1 : A (1, τ) = loopTurns ((1 - τ) * t) := by simp [hA]
      simp only [h1, one_mul]
      rw [range_zeroFamily]
      refine ⟨_, (F.wound_self_exp loopShift (θ := (1 - τ) * t) ?_).trans ?_⟩
      · rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        nlinarith [abs_nonneg t, hτ.1]
      · rw [loopShift, ← sub_eq_add_neg]
    · have h1 := hmid 0 (by simp)
      have h2 := hmid x.2 hx.2
      rw [sub_zero, one_mul] at h1
      have h3 : |x.1 * ((1 - x.2) * t)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx.1.1, abs_of_nonneg (by linarith [hx.2.2])]
        have : x.1 * (1 - x.2) ≤ 1 := by nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
        nlinarith [abs_nonneg t]
      have h4 : A x ∈ Ioo (1 : ℝ) 2 :=
        convex_Ioo (1 : ℝ) 2 h1 h2 (sub_nonneg.2 hx.1.2) hx.1.1 (sub_add_cancel _ _)
      obtain ⟨y, hy, e⟩ : ∃ y : ℝ, |y| < 1 ∧
          F.band F.μ (F.s₀ - 2 * π * A x, x.1 * ((1 - x.2) * t)) = F.band F.μ (F.s₀, y) := by
        rcases hm with e | e
        exacts [⟨_, by norm_num [abs_of_pos], e⟩, ⟨_, by norm_num [abs_of_pos], e⟩]
      obtain ⟨-, l, hl⟩ := (F.isBand F.μ).injective _ _ h3 hy e
      simp only at hl
      have h5 : A x = ((-l : ℤ) : ℝ) := by
        push_cast
        refine mul_left_cancel₀ hπ.ne' ?_
        linarith
      rw [h5] at h4
      have h6 : (1 : ℤ) < -l := by exact_mod_cast h4.1
      have h7 : -l < (2 : ℤ) := by exact_mod_cast h4.2
      omega
    · have h1 : A (0, 0) = loopTurns t := by simp [hA]
      simp only [h1, hper, zero_mul, hqp]
    · have h1 : A (1, 1) = loopTurns 0 := by simp [hA]
      simp only [h1, sub_self, zero_mul, mul_zero, loopShift, ← sub_eq_add_neg]

end FloerAnalysis.Surgery.WindingFrame

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **Closest generators.**  The small triangles through the top generator join every generator of
the frame to one of the zero surgery, off both basepoints. -/
theorem exists_isClosest_zeroFamily (F : WindingFrame S d) {n : ℕ}
    (hF : IsTwoHandleTriple F.lower F.core F.zeroFamily F.wPoint n) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :
    ∃ v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.zeroFamily),
      IsClosest F.lower F.core F.zeroFamily F.wPoint F.zPoint x v := by
  obtain ⟨θ, hθ⟩ := AdditionalLemmas.AbsoluteGrading.exists_isTopIntersectionPoint F.μ.pos hF
  obtain ⟨⟨p', hp', hpx⟩, p, hp, rfl⟩ := hx
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hpx.symm
  obtain ⟨⟨t, ht, hte⟩, t', ht', rfl⟩ := id hθ.1
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hte
  obtain rfl : τ = 1 := Equiv.ext fun k =>
    (F.eq_of_mem_core_zeroFamily (ht (τ k)) (ht' k)).1.symm
  choose g hgc hg0 hga hgb hgz hgZ g00 g11 using fun k =>
    F.exists_coneSquare (i := σ.symm k) (by simpa using hp' (σ.symm k)) (hp k) (ht k) (ht' k)
  have hoff : ∀ y ∈ ({F.wPoint, F.zPoint} : Set S), ∃ s : ℝ, (|s| ≤ 1 / 4 ∧ s ≠ 0) ∧
      y = F.band F.μ (F.s₀, s) := by
    rintro _ (rfl | rfl)
    exacts [⟨_, by norm_num [abs_of_pos], rfl⟩, ⟨_, by norm_num [abs_of_pos], rfl⟩]
  have hψ : ∃ ψ : TriangleClass (torus ((range ∘ F.lower) ∘ σ.symm)) (torus (range ∘ F.core))
      (torus (range ∘ F.zeroFamily)) (SymmetricProductSpace.mk fun k => g k (0, 0))
      (SymmetricProductSpace.mk fun k => g k (1, 1)) (SymmetricProductSpace.mk fun k => g k (1, 0)),
      ∀ p ∈ ({F.wPoint, F.zPoint} : Set S), IsTriangleMultiplicity p ψ 0 :=
    exists_coneTriangle g hgc hg0 hga hgb hgz (fun y hy k => by
      obtain ⟨s, ⟨hs, hs0⟩, rfl⟩ := hoff y hy
      exact ⟨fun h => F.notMem_lower (hs.trans_lt (by norm_num)) (mem_iUnion.2 ⟨_, h⟩),
        fun h => F.notMem_core (hs.trans_lt (by norm_num)) hs0 (mem_iUnion.2 ⟨_, h⟩),
        fun h => F.notMem_loopShift hs (F.circleSet_zeroFamily ▸ mem_iUnion.2 ⟨_, h⟩)⟩) hgZ
  have hv : (SymmetricProductSpace.mk fun k => g k (1, 0)) ∈
      torus ((range ∘ F.lower) ∘ σ.symm) ∩ torus (range ∘ F.zeroFamily) :=
    ⟨⟨_, fun k => hga k 1 (by simp), rfl⟩, ⟨_, fun k => hgz k 0 (by simp), rfl⟩⟩
  rw [torus_comp_perm] at hψ hv
  rw [show (fun k => g k (0, 0)) = p from funext g00, funext g11] at hψ
  obtain ⟨ψ, hψ⟩ := hψ
  exact ⟨_, hv, _, ψ, hθ, hψ _ (mem_insert _ _), hψ _ (mem_insert_of_mem _ rfl)⟩

end FurtherNotions.KnotFloer

end
