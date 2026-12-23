/-
Connectedness of the sum of two sets along a tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedFibre.Model
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of a sum along a tube

## Main results

* `HandleCalculus.Gompf.isPreconnected_replace`: a part of a connected set is replaced by a
  connected set.
* `HandleCalculus.Gompf.isPreconnected_tubeSum`: two sets joined by a tube.
-/

open Set Metric Function Filter
open scoped Topology

namespace HandleCalculus.Gompf

section Replace

variable {X : Type*} [TopologicalSpace X]

/-- The part `K` of a connected set `A` is replaced by a connected set `C` that contains the points
of `A` near `K`. -/
theorem isPreconnected_replace {A C K O : Set X} (hA : IsPreconnected A) (hC : IsPreconnected C)
    (hCn : C.Nonempty) (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) (hAO : (A ∩ O).Nonempty)
    (hc : (A ∩ O) \ K ⊆ C) : IsPreconnected (A \ K ∪ C) := by
  classical
  refine isPreconnected_of_forall_constant fun φ hφ => ?_
  obtain ⟨c₀, hc₀⟩ := hCn
  have hφC : ∀ x ∈ C, φ x = φ c₀ := fun x hx =>
    hC.constant (hφ.mono subset_union_right) hx hc₀
  let φ' : X → Bool := fun x => if x ∈ O then φ c₀ else φ x
  have hφ' : ContinuousOn φ' A := fun x hx => by
    by_cases hxO : x ∈ O
    · refine (continuousWithinAt_const (b := φ c₀)).congr_of_eventuallyEq ?_ (if_pos hxO)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)] with y hy using if_pos hy
    · have hxK : x ∉ K := fun h => hxO (hKO h)
      have h1 : ContinuousWithinAt φ (A \ K) x := (hφ x (Or.inl ⟨hx, hxK⟩)).mono subset_union_left
      have h2 : ContinuousWithinAt φ A x := h1.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hxK)))
      refine h2.congr_of_eventuallyEq ?_ (if_neg hxO)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hK.isOpen_compl.mem_nhds hxK)] with y hy hyK
      by_cases hyO : y ∈ O
      · exact (if_pos hyO).trans (hφC y (hc ⟨⟨hy, hyO⟩, hyK⟩)).symm
      · exact if_neg hyO
  obtain ⟨a₀, ha₀, ha₀O⟩ := hAO
  have hall : ∀ x ∈ A \ K ∪ C, φ x = φ c₀ := by
    rintro x (⟨hx, hxK⟩ | hx)
    · by_cases hxO : x ∈ O
      · exact hφC x (hc ⟨⟨hx, hxO⟩, hxK⟩)
      · exact (if_neg hxO).symm.trans ((hA.constant hφ' hx ha₀).trans (if_pos ha₀O))
    · exact hφC x hx
  exact fun x hx y hy => (hall x hx).trans (hall y hy).symm

/-- Connected sets that all meet one connected set have a connected union with it. -/
theorem isPreconnected_union_iUnion {ι : Type*} {B : Set X} {C : ι → Set X} (hB : IsPreconnected B)
    (hC : ∀ i, IsPreconnected (C i)) (hm : ∀ i, (B ∩ C i).Nonempty) :
    IsPreconnected (B ∪ ⋃ i, C i) := by
  refine isPreconnected_of_forall_constant fun φ hφ => ?_
  have key : ∀ x ∈ B ∪ ⋃ i, C i, ∃ b ∈ B, φ x = φ b := by
    rintro x (hx | hx)
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨b, hb, hbi⟩ := hm i
      exact ⟨b, hb, (hC i).constant
        (hφ.mono ((subset_iUnion C i).trans subset_union_right)) hi hbi⟩
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := key x hx
  obtain ⟨b, hb, hyb⟩ := key y hy
  rw [hxa, hyb]
  exact hB.constant (hφ.mono subset_union_left) ha hb

end Replace

/-- The section of the tube by a half plane is connected. -/
theorem isPreconnected_tubeSection {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ) :
    IsPreconnected {p : ℝ × ℝ | p.2 ∈ Ico 0 ρ ∧ p.1 ^ 2 + tubeProfile r p.2 = 1} := by
  have hc := continuous_tubeProfile r
  let I : Set ℝ := {x | x ∈ Ico 0 ρ ∧ tubeProfile r x ≤ 1}
  have hI : IsPreconnected I := OrdConnected.isPreconnected ⟨fun x hx y hy z hz =>
    ⟨⟨hx.1.1.trans hz.1, hz.2.trans_lt hy.1.2⟩,
      (antitoneOn_tubeProfile r hx.1.1 (hx.1.1.trans hz.1) hz.1).trans hx.2⟩⟩
  obtain ⟨x₀, hx₀, h1⟩ : (1 : ℝ) ∈ tubeProfile r '' Icc 0 r := by
    refine intermediate_value_Icc' hr.le hc.continuousOn ?_
    rw [tubeProfile_zero, tubeProfile_of_le hr le_rfl]
    exact ⟨zero_le_one, one_le_two⟩
  have hx₀I : x₀ ∈ I := ⟨⟨hx₀.1, hx₀.2.trans_lt hρ⟩, h1.le⟩
  have himg : ∀ ε : ℝ, IsPreconnected ((fun x => (ε * √(1 - tubeProfile r x), x)) '' I) := fun ε =>
    hI.image _ (Continuous.continuousOn (by fun_prop))
  have heq : {p : ℝ × ℝ | p.2 ∈ Ico 0 ρ ∧ p.1 ^ 2 + tubeProfile r p.2 = 1} =
      (fun x => (1 * √(1 - tubeProfile r x), x)) '' I ∪
        (fun x => (-1 * √(1 - tubeProfile r x), x)) '' I := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨u, x⟩ ⟨hx, hu⟩
      have h2 : √(1 - tubeProfile r x) = |u| := by
        rw [← Real.sqrt_sq_eq_abs]
        congr 1
        exact (eq_sub_of_add_eq hu).symm
      have hxI : x ∈ I := ⟨hx, by nlinarith [sq_nonneg u, show u ^ 2 + tubeProfile r x = 1 from hu]⟩
      rcases abs_choice u with h | h
      · exact Or.inl ⟨x, hxI, Prod.ext (by simp [h2, h]) rfl⟩
      · exact Or.inr ⟨x, hxI, Prod.ext (by simp [h2, h]) rfl⟩
    · rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨hx.1, ?_⟩
        show (1 * √(1 - tubeProfile r x)) ^ 2 + _ = 1
        rw [one_mul, Real.sq_sqrt (sub_nonneg.2 hx.2), sub_add_cancel]
      · refine ⟨hx.1, ?_⟩
        show (-1 * √(1 - tubeProfile r x)) ^ 2 + _ = 1
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hx.2)]
        simp
  rw [heq]
  exact IsPreconnected.union (0, x₀) ⟨x₀, hx₀I, by simp [h1]⟩ ⟨x₀, hx₀I, by simp [h1]⟩ (himg 1)
    (himg (-1))

/-- **The sum along a tube.**  Let `σ` be a map whose restrictions to `u = -1` and `u = 1` are
sheets of `A` and `B`.  If `B` remains connected without the disc of radius `r`, the union of `A`
and `B` without the two discs and of the tube between them is connected. -/
theorem isPreconnected_tubeSum {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : k ≠ 0)
    {σ : ℝ × EuclideanSpace ℝ (Fin k) → X} {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (hσ : ContinuousOn σ (Icc (-1 : ℝ) 1 ×ˢ ball 0 ρ)) {A B' O : Set X} (hA : IsPreconnected A)
    (hO : IsOpen O) (hK : IsClosed (σ '' ({-1} ×ˢ closedBall 0 r)))
    (hAO : A ∩ O = σ '' ({-1} ×ˢ ball 0 ρ)) (hB' : IsPreconnected B')
    (hBσ : ∀ t, r < ‖t‖ → ‖t‖ < ρ → σ (1, t) ∈ B') :
    IsPreconnected (A \ σ '' ({-1} ×ˢ closedBall 0 r) ∪
      (B' ∪ σ '' {p | ‖p.2‖ < ρ ∧ p.1 ^ 2 + tubeProfile r ‖p.2‖ = 1})) := by
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  -- the tube is a union of arcs
  let S : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → Set X := fun s =>
    (fun p : ℝ × ℝ => σ (p.1, p.2 • (s : EuclideanSpace ℝ (Fin k)))) ''
      {p : ℝ × ℝ | p.2 ∈ Ico 0 ρ ∧ p.1 ^ 2 + tubeProfile r p.2 = 1}
  have hn : ∀ (s : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (x : ℝ), 0 ≤ x →
      ‖x • (s : EuclideanSpace ℝ (Fin k))‖ = x := fun s x hx => by
    rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_eq_abs, abs_of_nonneg hx]
  have hu1 : ∀ {u x : ℝ}, u ^ 2 + tubeProfile r x = 1 → u ∈ Icc (-1 : ℝ) 1 := fun {u x} h =>
    abs_le.1 (by
      rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow]
      linarith [tubeProfile_nonneg r x])
  have hS : ∀ s, IsPreconnected (S s) := fun s => (isPreconnected_tubeSection hr hρ).image _ (by
    refine hσ.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hu1 hp.2, ?_⟩
    rw [mem_ball_zero_iff, hn s _ hp.1.1]
    exact hp.1.2)
  have htube : σ '' {p | ‖p.2‖ < ρ ∧ p.1 ^ 2 + tubeProfile r ‖p.2‖ = 1} = ⋃ s, S s := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, ⟨ht, hu⟩, rfl⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        have h1 : u ^ 2 + tubeProfile r ‖(0 : EuclideanSpace ℝ (Fin k))‖ = 1 := hu
        rw [norm_zero, tubeProfile_zero] at h1
        nlinarith [sq_nonneg u]
      refine mem_iUnion.2 ⟨⟨‖t‖⁻¹ • t, by simp [norm_smul, ht0]⟩, (u, ‖t‖),
        ⟨⟨norm_nonneg _, ht⟩, hu⟩, ?_⟩
      simp [smul_smul, ht0]
    · refine iUnion_subset fun s => ?_
      rintro _ ⟨⟨u, x⟩, ⟨hx, hu⟩, rfl⟩
      refine ⟨(u, x • (s : EuclideanSpace ℝ (Fin k))), ⟨?_, ?_⟩, rfl⟩
      · show ‖x • (s : EuclideanSpace ℝ (Fin k))‖ < ρ
        rw [hn s x hx.1]
        exact hx.2
      · show u ^ 2 + tubeProfile r ‖x • (s : EuclideanSpace ℝ (Fin k))‖ = 1
        rw [hn s x hx.1]
        exact hu
  have hmid : r < (r + ρ) / 2 ∧ (r + ρ) / 2 < ρ := ⟨by linarith, by linarith⟩
  have hC : IsPreconnected (B' ∪ ⋃ s, S s) := isPreconnected_union_iUnion hB' hS fun s =>
    ⟨σ (1, ((r + ρ) / 2) • (s : EuclideanSpace ℝ (Fin k))), hBσ _ (by
      rw [hn s _ (by linarith)]
      exact hmid.1) (by
      rw [hn s _ (by linarith)]
      exact hmid.2), (1, (r + ρ) / 2), ⟨⟨by linarith, hmid.2⟩, by
        simp [tubeProfile_of_le hr hmid.1.le]⟩, rfl⟩
  rw [htube]
  refine isPreconnected_replace hA hC ?_ hK hO ?_ ?_ ?_
  · refine ⟨σ (1, ((r + ρ) / 2) • e), Or.inl (hBσ _ ?_ ?_)⟩ <;>
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exacts [hmid.1, hmid.2]
  · refine (image_mono (prod_mono_right (closedBall_subset_ball hρ))).trans ?_
    rw [← hAO]
    exact inter_subset_right
  · rw [hAO]
    exact ⟨σ (-1, 0), (-1, 0), ⟨rfl, mem_ball_self (by linarith)⟩, rfl⟩
  · rw [hAO, ← htube]
    rintro _ ⟨⟨⟨u, t⟩, ⟨rfl, ht⟩, rfl⟩, h2⟩
    have ht' : r < ‖t‖ := not_le.1 fun h => h2 ⟨(-1, t), ⟨rfl, mem_closedBall_zero_iff.2 h⟩, rfl⟩
    exact Or.inr ⟨(-1, t), ⟨mem_ball_zero_iff.1 ht, by
      simp [tubeProfile_of_le hr ht'.le]⟩, rfl⟩

end HandleCalculus.Gompf
