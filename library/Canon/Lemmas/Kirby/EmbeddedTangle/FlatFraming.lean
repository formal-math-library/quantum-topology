/-
The framing of a tangle near given levels.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Tangle.LevelStraighten

/-!
# Flat framings near given levels

Other framing vectors in the same half planes make the framing of a tangle equal to `(0, -1, 0)`
near levels where its horizontal part is `(0, -1)`.

## Main results

* `Kirby.exists_isFlatAt`: the framed tangle with this framing.
-/

open Function Filter Manifold Metric Set TangleB Topology
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c m : ℕ}

/-- Framings that differ by multiples of the velocity have the same half planes. -/
theorem halfPlanes_eq_of_framing {T T₁ : FramedTangleB a c} (h : T₁.toTangleB = T.toTangleB)
    (hf : ∀ q ∈ T₁.framing, ∃ ν v, (q.1, ν) ∈ T.framing ∧ (q.1, v) ∈ T.orientedCarrier ∧
      ∃ r : ℝ, q.2 = ν + r • v) : halfPlanes T₁ = halfPlanes T := by
  have ho : T₁.orientedCarrier = T.orientedCarrier := by rw [h]
  ext ⟨p, w⟩
  constructor
  · rintro ⟨ν₁, v₁, hν₁, hv₁, s, r, hs, e⟩
    obtain ⟨ν, v, hν, hv, r', e'⟩ := hf _ hν₁
    obtain ⟨k, -, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv (ho ▸ hv₁)
    refine ⟨ν, v, hν, hv, s, s * r' + r * k, hs, ?_⟩
    simp only at e e'
    rw [e, e']
    module
  · rintro ⟨ν, v, hν, hv, s, r, hs, e⟩
    obtain ⟨ν₁, hν₁⟩ : ∃ ν₁, (p, ν₁) ∈ T₁.framing := by
      rcases ho ▸ hv with ⟨i, t, ht, k, -, e'⟩ | ⟨j, t, k, -, e'⟩ <;>
        obtain ⟨rfl, -⟩ := Prod.mk.inj e'
      exacts [⟨_, T₁.mem_framing_arc i ht⟩, ⟨_, T₁.mem_framing_circle j t⟩]
    obtain ⟨ν', v', hν', hv', r', e'⟩ := hf _ hν₁
    obtain rfl : ν' = ν := (Prod.mk.inj (T.eq_of_mem_framing_of_fst_eq hν' hν rfl)).2
    obtain ⟨k, -, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv hv'
    refine ⟨ν₁, v, hν₁, ho ▸ hv, s, r - s * r' * k, hs, ?_⟩
    simp only at e e'
    rw [e, e']
    module

/-- **Flat framings.** -/
theorem exists_isFlatAt {T : FramedTangleB a c} {H : Fin m → ℝ} (hHI : ∀ i, H i ∈ Ioo 0 T.height)
    (hv : ∀ i, T.toTangleB.IsVerticalAt (H i))
    (hf : ∀ i, ∃ δ > 0, ∀ q ∈ T.framing, |q.1.2.2 - H i| < δ → q.2.1 = 0 ∧ q.2.2.1 = -1) :
    ∃ T₁ : FramedTangleB a c, T₁.toTangleB = T.toTangleB ∧ halfPlanes T₁ = halfPlanes T ∧
      (∀ i, T₁.IsFlatAt (H i)) ∧ ∀ z, T.IsFlatAt z → T₁.IsFlatAt z := by
  choose δ hδ hδv using hv
  choose δ' hδ' hδf using hf
  let U : Set ℝ := Ioo 0 T.height ∩ ⋃ i, ball (H i) (min (δ i) (δ' i))
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_iUnion fun i => isOpen_ball)
  obtain ⟨β, hβ, hβI, hβ1, C, hC, hCU, hβ0⟩ := exists_contDiff_eq_one_near
    (finite_range H).isCompact hU (by
      rintro _ ⟨i, rfl⟩
      exact ⟨hHI i, mem_iUnion.2 ⟨i, mem_ball_self (lt_min (hδ i) (hδ' i))⟩⟩)
  have hβU : ∀ {z}, β z ≠ 0 → ∃ i, |z - H i| < δ i ∧ |z - H i| < δ' i := fun {z} hz => by
    have h1 : z ∈ U := hCU (by_contra fun h => hz (hβ0 z h))
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1.2
    exact ⟨i, lt_min_iff.1 hi⟩
  obtain ⟨T₁, hT₁, -, hfr⟩ := T.exists_reframe_framing (B := fun p => β p.2.2)
    (C := fun _ => (0, -1, 0)) (hβ.comp contDiff_snd.snd) contDiff_const (fun p => hβI _)
    (fun p hp => hβ0 _ fun h => by
      have h1 := (hCU h).1
      rcases hp.2.2.2 with h0 | h0
      exacts [h1.1.ne' h0, h1.2.ne h0])
    (fun q hq j hj e hne u _ r he => by
      obtain ⟨i, h1, h2⟩ := hβU hne
      have h3 := (hδv i j hj (by rwa [e])).2.2
      have h4 := (hδf i q hq h2).2
      have h5 : (1 - u) * q.2.2.1 + u * (-1) = r * j.2.2.1 := congrArg (fun w => w.2.1) he
      rw [h3, h4] at h5
      linarith)
  refine ⟨T₁, hT₁, halfPlanes_eq_of_framing hT₁ fun q' hq' => ?_, fun i => ?_, fun z hz => ?_⟩
  · obtain ⟨q, hq, e1, e2⟩ := hfr q' hq'
    obtain ⟨j, hj, e, hj0, -⟩ := T.exists_mem_jets_of_mem_framing hq
    rw [e1, e2]
    refine ⟨q.2, j.2, hq, e ▸ T.jets_subset_orientedCarrier hj, ?_⟩
    by_cases h : β q.1.2.2 = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨i, h1, h2⟩ := hβU h
      obtain ⟨-, h3, h4⟩ := hδv i j hj (by rwa [e])
      obtain ⟨h5, h6⟩ := hδf i q hq h2
      have h7 : j.2.2.2 ≠ 0 := fun h0 => hj0 (Prod.ext h3 (Prod.ext h4 h0))
      refine ⟨-β q.1.2.2 * q.2.2.2 / j.2.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · simp [h3, h5]
      · show (1 - β q.1.2.2) * q.2.2.1 + β q.1.2.2 * (-1) = q.2.2.1 + _ * j.2.2.1
        rw [h4, h6]
        ring
      · show (1 - β q.1.2.2) * q.2.2.2 + β q.1.2.2 * 0 =
          q.2.2.2 + -β q.1.2.2 * q.2.2.2 / j.2.2.2 * j.2.2.2
        rw [div_mul_cancel₀ _ h7]
        ring
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      (hβ1.filter_mono (nhds_le_nhdsSet (mem_range_self i)))
    refine ⟨ε, hε, fun q' hq' hz => ?_⟩
    obtain ⟨q, hq, e1, e2⟩ := hfr q' hq'
    rw [e1] at hz
    rw [e2, h hz, sub_self, zero_smul, zero_add, one_smul]
  · obtain ⟨η, hη, h⟩ := hz
    refine ⟨η, hη, fun q' hq' hz => ?_⟩
    obtain ⟨q, hq, e1, e2⟩ := hfr q' hq'
    rw [e1] at hz
    rw [e2, h q hq hz, ← add_smul, sub_add_cancel, one_smul]

end Kirby

end
