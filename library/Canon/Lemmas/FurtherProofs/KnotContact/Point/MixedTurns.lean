/-
The turns of discs over a thin knot with one boundary arc on a fibre.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EdgedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Reading

/-!
# Turns of mixed discs over a thin knot

A disc of the model with a chord from the centre to a thin knot on top stays in its slice if it runs
down to another such chord.  If its last end is a chord from the knot back to the centre, it turns
by half a turn at most, always in the same direction.

## Main result

* `KnotContact.Thin.IsSteep.eventually_mixed_turns`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

section Ends

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {f : S.FramedChord}

/-- The ends of a framed chord over a cylinder. -/
theorem LinkCoordinates.FramedChord.IsOver.curve_ends {e : LinkChord K p} {b : Bool}
    (hf : f.IsOver (e.cylinder b)) : f.curve Real.pi = (bif b then e.start else e.finish) ∧
      f.curve 0 = bif b then e.finish else e.start := by
  have h1 : ‖e.start.2‖ = 1 := (Compactness.Chord.ofLinkChord e).norm_start
  have h2 := (hf 0 (by simp [endStrip, Real.pi_pos.le])).2
  have h3 := (hf (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
  cases b <;>
    simp [LinkChord.cylinder, flowCylinder, unitCovector, h1, Real.pi_ne_zero] at h2 h3 <;>
    simp [← h2, ← h3, LinkChord.finish, reebFlow]

/-- The coordinates of the left end, off the point. -/
theorem LinkCoordinates.FramedChord.torusPoint_left (f : S.FramedChord)
    (h : (f.curve Real.pi).1 ≠ p) (A : Fin 3 → ℤ) :
    torusPoint K S.normal ((f.left + turns A) 0) ((f.left + turns A) 1) = f.curve Real.pi := by
  refine ((f.left_mem.add_turns h A).resolve_left fun h' => h h'.1).1.trans ?_
  rw [unitCovector, f.norm_eq_one _ ⟨Real.pi_pos.le, le_rfl⟩, inv_one, one_smul]

end Ends

namespace Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ}

/-- **The turns of mixed discs over a thin knot.**  The disc has a chord from the origin to the knot
at infinity, and its last boundary arc lies over the origin. -/
theorem IsSteep.eventually_mixed_turns (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) : ∃ B : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) →
      (if b (Fin.last l) then (e (Fin.last l)).IsFromKnot else (e (Fin.last l)).IsToKnot) →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder (b i))) →
      S.HasClasses u x g f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (g i.castSucc).right) →
      t = (fun j => (g j).left + turns (A j.castSucc)) →
      ∃ (w : ℂ → Fin 3 → ℂ) (lift : ℝ → Fin 3 → ℝ) (Λ : (Fin 3 → ℝ) → ℂ) (Ψ : (Fin 3 → ℝ) → ℝ),
        IsEdgedPath w x (fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))) lift s t ∧
        HasAngles m (fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))) Λ Ψ
          (fun v => n * v 0) ∧
        (∀ j, Real.sin (2 * m * (n * s j 0)) = 0 ∧ Real.sin (2 * m * (n * t j 0)) = 0) ∧
        (∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) ∧
        (∀ v, ‖Λ v - (Θ v + Real.arsinh ((1 + ε * (r i₀ (n * v 0) + z i₀ (n * v 0) * Complex.I)) *
            Complex.exp (-Θ v * Complex.I)).im * Complex.I)‖ ≤ B * ε ^ 2 ∧
          (Real.sin (2 * m * (n * v 0)) = 0 → (Λ v).re = Θ v ∧
            |(Λ v).im - Real.arsinh (-Real.sin (Θ v))| ≤ B * ε)) ∧
        ((b (Fin.last l) = false ∨ ∃ i : Fin l, 1 ≤ (e i.castSucc).length) →
          (b (Fin.last l) = false → ∀ i : Fin l, (e i.castSucc).length < 1) ∧
          |∑ j, (Θ (t j) - Θ (s j))| < 1 ∧
          (∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m)) ∧
          ∀ y ∈ upperHalf, doubled (x (Fin.last l)) (fun z => w z 2) y ^ 2 ≠ 1) ∧
        (b (Fin.last l) = true → (∀ i : Fin l, (e i.castSucc).length < 1) → ∃ σ δ : ℤˣ,
          |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 ∧
          (∀ i j, -(Real.pi / (2 * m)) ≤ σ * ∑ l ∈ Finset.Icc i j, n * (t l 0 - s l 0)) ∧
          ∀ i, σ * ∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0) ≤ Real.pi + Real.pi / (2 * m)) ∧
        (∀ y < x (Fin.last l), (∀ i, y ≠ x i) → K 0 (lift y 0) = (u y).1) ∧
        ∃ σ : ℤˣ, ∀ i, ∀ y ∈ cutArc x i.castSucc,
          σ * (∑ j ∈ Finset.Iio i, n * (t j 0 - s j 0) + (Ψ (lift y) - n * s i 0)) ∈
            Icc (-(Real.pi / (2 * m))) (σ * ∑ j, n * (t j 0 - s j 0) + Real.pi / (2 * m)) := by
  obtain ⟨B, hB⟩ := IsSteep.exists_hasAngles n hm C
  refine ⟨B, ?_⟩
  filter_upwards [hB, IsSteep.eventually_ends (n := n) hm C (show (0 : ℝ) < 1 / 9 by norm_num),
    IsSteep.eventually_level (n := n) (m := m) C (show (0 : ℝ) < 1 / 8 by norm_num),
    IsSteep.eventually_sin_eq_zero (n := n) (m := m) C]
    with ε hang hends hlevel hsin ρ r z h hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b hu hc hpure hlast f g
    A
      hf hg hA s t hs ht
  obtain ⟨hK2, hang⟩ := hang h K 0 i₀ hK
  obtain ⟨Λ, Ψ, hΛ, hΛ'⟩ := hang S Θ hΘ hΘ'
  -- the ends over the knot
  have hne {q : Phase} (hq : q ∈ unitConormal K) : q.1 ≠ 0 := fun h0 => by
    obtain ⟨s, hs, -⟩ := hq
    exact S.ne s (hs.trans h0)
  have hg' (i : Fin l) := (hg i.castSucc).curve_ends
  simp only [(hpure _).2, cond_false] at hg'
  have hpt : (f.curve Real.pi).1 ≠ 0 ∧ (∀ i, ((g i).curve Real.pi).1 ≠ 0) ∧
      ((g (Fin.last l)).curve 0).1 = 0 := by
    obtain ⟨h2, h3⟩ := (hg (Fin.last l)).curve_ends
    refine ⟨hf.curve_ends.1 ▸ hne hc.2, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [h2]
        cases hb : b (Fin.last l) <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at hlast
        · exact hne hlast.2
        · exact hne hlast.1
      | cast i => exact (hg' i).1 ▸ hne (hpure i).1.2
    · rw [h3]
      cases hb : b (Fin.last l) <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at hlast
      · exact hlast.1.1
      · exact hlast.2.1
  have hshape (i) (hi : b i = true) : (i : ℕ) + 1 = l + 1 ∧ c.IsToKnot ∧ (e i).IsFromKnot ∧
      ∀ j, j ≠ i → (e j).IsPure := by
    induction i using Fin.lastCases with
    | last => exact ⟨rfl, hc, by simpa [hi] using hlast,
        Fin.lastCases (fun h => absurd rfl h) fun j _ => (hpure j).1⟩
    | cast i => simp [(hpure i).2] at hi
  obtain ⟨w, lift, hw, hw1, -, hwK⟩ := hu.exists_isEdgedPath hk hk₀ zero_le_two hK2
    (fun a ha => h1 a (by linarith)) hshape hf hg hpt.2.1 hpt.2.2 hA
  rw [← hs, ← ht] at hw
  have hrad {v : Fin 3 → ℝ} {q : Phase} {a : ℝ} (hv : torusPoint K S.normal (v 0) (v 1) = q)
      (hq : ‖q.2‖ = 1) (ha : q.1 = a • q.2) : Real.sin (2 * m * (n * v 0)) = 0 ∧
        (0 < a → ∃ ψ, |ψ| < 1 / 8 ∧ ∃ k : ℤ, Θ v = ψ + 2 * Real.pi * k) ∧
          (a < 0 → ∃ ψ, |ψ| < 1 / 8 ∧ ∃ k : ℤ, Θ v = Real.pi - ψ + 2 * Real.pi * k) := by
    have h2 : point r z ε i₀ (n * v 0) = a • q.2 := by
      rw [← hK, ← ha, ← hv]
      rfl
    refine ⟨hcrit i₀ _ ?_, hlevel h i₀ _ _ a q.2 hq (hv ▸ hΘ' v) h2⟩
    have h3 := inner_torusPoint_deriv S.isSeifertNormal (v 0) (v 1)
    have h4 : IsAt r z ε K (v 0) i₀ (n * v 0) := funext fun x => by rw [hK, sub_self, add_zero]
    rw [h4.deriv, real_inner_smul_right, hv] at h3
    rw [h2, real_inner_smul_left,
      (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 i₀.pos.ne'), mul_zero]
  -- the level ends
  have hstart (d : LinkChord K 0) : ‖d.start.2‖ = 1 := (Chord.ofLinkChord d).norm_start
  have hto {d : LinkChord K 0} (hd : d.IsToKnot) : d.finish.1 = d.length • d.finish.2 := by
    show d.start.1 + d.length • d.start.2 = _
    rw [hd.1.1, zero_add]
    rfl
  have hfrom {d : LinkChord K 0} (hd : d.IsFromKnot) : d.start.1 = -d.length • d.start.2 := by
    have h2 : d.start.1 + d.length • d.start.2 = 0 := hd.2.1
    rw [neg_smul, eq_neg_iff_add_eq_zero, h2]
  have htop := hrad (v := f.left) (q := c.finish) (by
      have h2 := f.torusPoint_left hpt.1 0
      rwa [turns_zero, add_zero, hf.curve_ends.1, cond_false] at h2) (hstart c) (hto hc)
  have hbot : Real.sin (2 * m * (n * t (Fin.last l) 0)) = 0 ∧ ∃ ψ, |ψ| < 1 / 8 ∧ ∃ k : ℤ,
      Θ (t (Fin.last l)) = (bif b (Fin.last l) then Real.pi - ψ else ψ) + 2 * Real.pi * k := by
    have h2 : torusPoint K S.normal (t (Fin.last l) 0) (t (Fin.last l) 1) =
        bif b (Fin.last l) then (e (Fin.last l)).start else (e (Fin.last l)).finish := by
      rw [ht]
      exact ((g (Fin.last l)).torusPoint_left (hpt.2.1 _) _).trans (hg _).curve_ends.1
    cases hb : b (Fin.last l) <;>
      simp only [hb, if_true, Bool.false_eq_true, if_false, cond_true, cond_false] at hlast h2 ⊢
    · obtain ⟨h3, h4, -⟩ := hrad h2 (hstart _) (hto hlast)
      exact ⟨h3, h4 (e _).length_pos⟩
    · obtain ⟨h3, -, h4⟩ := hrad h2 (hstart _) (hfrom hlast)
      exact ⟨h3, h4 (neg_neg_of_pos (e _).length_pos)⟩
  -- the chords of the knot
  have hover (i : Fin l) : (g i.castSucc).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i).1), false)) := by
    have h2 := hg i.castSucc
    rwa [(hpure i).2] at h2
  have hst (j) : Real.sin (2 * m * (n * s j 0)) = 0 ∧ Real.sin (2 * m * (n * t j 0)) = 0 := by
    have h2 (i : Fin l) := hsin h K i₀ hK ((e i.castSucc).toReebChord (hpure i).1)
    subst hs ht
    constructor
    · induction j using Fin.cases with
      | zero => exact htop.1
      | succ i => exact h2 i _ (.inl (congrArg Prod.fst (torusPoint_ends (hover i)).1))
    · induction j using Fin.lastCases with
      | last => exact hbot.1
      | cast i => exact h2 i _ (.inr (congrArg Prod.fst ((hover i).torusPoint_eq _).2))
  -- an angle that is no end
  obtain ⟨q, hq, hqT⟩ := (Ioo_infinite (show (1 / 2 : ℝ) < 1 by norm_num)).exists_notMem_finite
    ((finite_range fun j => |Real.sin (Λ (s j)).re|).union
      (finite_range fun j => |Real.sin (Λ (t j)).re|))
  have hα : Real.sin (Real.arcsin q) = q := Real.sin_arcsin (by linarith [hq.1]) hq.2.le
  have hα₀ : 0 < Real.arcsin q := Real.arcsin_pos.2 (by linarith [hq.1])
  obtain ⟨N, N', hN, hN', hzero, hturn⟩ := hw.exists_turns hm hw1 hΛ hst hq fun j =>
    ⟨fun h2 => hqT (.inl ⟨j, h2⟩), fun h2 => hqT (.inr ⟨j, h2⟩)⟩
  simp only [fun j => ((hΛ' (s j)).2 (hst j).1).1, fun j => ((hΛ' (t j)).2 (hst j).2).1] at hN hN'
  obtain ⟨P, hP, hP'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  obtain ⟨ψ₀, hψ₀, hs0⟩ := htop.2.1 c.length_pos
  obtain ⟨ψ₁, hψ₁, ht1⟩ := hbot.2
  have hQ (i : Fin l) : ¬ 1 ≤ (e i.castSucc).length ∧
      (∃ k : ℤ, Θ (t i.castSucc) = Θ (s i.succ) + 2 * Real.pi * k) ∨ 1 ≤ (e i.castSucc).length ∧
        ∃ ψ, |ψ| < 1 / 8 ∧ (∃ k : ℤ, Θ (t i.castSucc) = ψ + 2 * Real.pi * k) ∧
          ∃ k : ℤ, Θ (s i.succ) = Real.pi - ψ + 2 * Real.pi * k := by
    subst hs ht
    obtain ⟨a, ha⟩ := hP' (A i.castSucc.castSucc 0, A i.castSucc.castSucc 1)
    rw [hP, ha, Fin.cons_succ]
    obtain ⟨-, -, ⟨h2, -, q, hq⟩ | ⟨h2, -, ψ, hψ, ⟨q, hq⟩, q', hq'⟩⟩ :=
      hends h K 0 i₀ hK S Θ hΘ' _ (g i.castSucc) (hover i)
    · exact .inl ⟨not_le.2 h2, q + a, by push_cast; linarith⟩
    · exact .inr ⟨one_le_two.trans h2.1, ψ, hψ.trans_lt (by norm_num),
        ⟨q + a, by push_cast; linarith⟩, q', by linarith⟩
  obtain ⟨h2, h3⟩ := half_turns_of_level (Real.arcsin_le_pi_div_two q) (η := 1 / 8)
    (by linarith [hq.1, Real.sin_le hα₀.le, hα]) hψ₀ hψ₁ (by rw [hs]; exact hs0) ht1 hQ hN hN'
  have h4 : (bif b (Fin.last l) then 1 else 0 : ℕ) ≤ 1 := by cases b (Fin.last l) <;> simp
  obtain ⟨σ, M, hM, hM1, hM2, hM3⟩ := hturn (by omega)
  simp only [← mul_sub] at hM1 hM2 hM3
  refine ⟨w, lift, Λ, Ψ, hw, hΛ, hst, hw1, hΛ', fun h5 => ?_, fun h5 h6 => ?_, hwK, σ, hM3⟩
  · have h6 : N + N' = 0 ∧ (b (Fin.last l) = false → ∀ i : Fin l, (e i.castSucc).length < 1) := by
      rcases h5 with h5 | ⟨i, hi⟩
      · rw [h5, cond_false] at h3
        refine ⟨by omega, fun _ i => not_le.1 fun hi => ?_⟩
        have h6 := (Finset.sum_eq_zero_iff.1 (by omega : (∑ i : Fin l,
          if 1 ≤ (e i.castSucc).length then 1 else 0) = 0)) i (Finset.mem_univ i)
        rw [if_pos hi] at h6
        exact one_ne_zero h6
      · have h6 : 1 ≤ ∑ i : Fin l, if 1 ≤ (e i.castSucc).length then 1 else 0 :=
          (if_pos hi).symm.le.trans (Finset.single_le_sum
            (f := fun i : Fin l => if 1 ≤ (e i.castSucc).length then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        refine ⟨by omega, fun h7 => ?_⟩
        rw [h7, cond_false] at h3
        omega
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ N' = 0 := by omega
    obtain rfl : M = 0 := by omega
    refine ⟨h6.2, lt_of_le_of_lt ?_ (show (4 * (1 / 8) : ℝ) < 1 by norm_num),
      fun i => ?_, hzero rfl⟩
    · simpa using h2
    · have h7 := hM1 0 i
      have h8 := hM2 i
      rw [show Finset.Icc 0 i = Finset.Iic i by ext; simp] at h7
      rw [Nat.cast_zero, mul_zero, zero_add] at h8
      have h9 := abs_le.2 ⟨h7, h8⟩
      rwa [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 σ.isUnit, Int.cast_one, one_mul] at h9
  · rw [h5, cond_true, Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (h6 i)), add_zero] at h3
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, ((δ : ℤ) : ℝ) = N - N' := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : N = 1 ∧ N' = 0 ∨ N = 0 ∧ N' = 1 := by omega
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    refine ⟨σ, δ, lt_of_le_of_lt ?_ (show (4 * (1 / 8) : ℝ) < 1 by norm_num), hM1, fun i => ?_⟩
    · rwa [hδ, mul_comm]
    · have h7 : (M : ℝ) ≤ 1 := by exact_mod_cast hM.trans h3.le
      have h8 := mul_le_mul_of_nonneg_left h7 Real.pi_pos.le
      linarith [hM2 i]

end Thin

end KnotContact
