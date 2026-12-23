/-
The loops beside the last lower circle of a frame of a binding surgery.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.AngleLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DiscFamily

/-!
# Loops about the tunnels

The last lower circle of a frame of a binding surgery lies in the page of angle `π`.  From a point
of the meridian's band just below it a loop leads along it to each tunnel, over the upper half of
the tunnel's side, and back.  On this half it crosses its lower circle and its disc circle, and it
meets no other circle.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_isLoopSystem`: the loops.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FarFloer.LensSpace
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)}

/-- The angle on the sides of the tunnels. -/
theorem angle_side (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {j : Fin B.number} {z s : ℝ}
    {p : B.Surface} (hp : B.inclusion p = B.tunnel j (sidePoint z (Circle.exp s))) :
    A p = Circle.exp (-Real.arctan (√(sideSq z) * Real.cos s)) := by
  refine Circle.ext ?_
  have h1 : sidePoint z (Circle.exp s) 0 = √(sideSq z) * Real.cos s := by
    simp [Surgery.sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [hA, hp, B.angle_tunnel, h1, map_neg, neg_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- **The loops of a disc family.** -/
theorem IsDiscFamily.exists_isLoopSystem {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    (hF : B.IsFrame F) (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {t : ℝ} (ht : t ∈ Ioo (1 / 64) 1)
    {Z : Set B.Surface} (hZ : IsClosed Z)
    (hZl : Disjoint Z (range (F.lower (Fin.last B.number)))) :
    ∀ᶠ s in 𝓝[<] (0 : ℝ), ∃ g χ a, IsLoopSystem (E := ℂ) g (F.band F.μ (s, t)) χ a T ∧
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (∀ i, g k u ∈ range (F.lower i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧
        (∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧ g k u ∉ range F.long ∧
        (A (g k u) : ℂ).im < 0 ∧ (g k u ∉ Z ∨ ∃ s ∈ Ioo (-(π / 2)) (π / 2),
          B.inclusion (g k u) = B.tunnel k (sidePoint (h k) (Circle.exp s))) := by
  obtain ⟨δ, σ, hF⟩ := hF.exists_isTubeFrame
  choose N hN hNι using fun j => exists_sideBand B.isCollar B.isTunnelCharts B.toLevel j
  replace hNι : ∀ k (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (N k p) = B.tunnel k (sidePoint (p.2 / 2) (Circle.exp p.1)) := hNι
  obtain ⟨c, hc⟩ : ∃ c : Fin B.number → ℝ, ∀ k, c k = 2 * h k := ⟨_, fun _ => rfl⟩
  have hh : ∀ k, |h k| < 1 := fun k => by
    rw [abs_of_pos (hV.height_mem k).1]
    linarith [(hV.height_mem k).2]
  have hc1 : ∀ k, |c k| < 1 := fun k => by
    rw [hc, abs_of_pos (by linarith [(hV.height_mem k).1])]
    linarith [(hV.height_mem k).2]
  have hNh : ∀ k s, B.inclusion (N k (s, c k)) = B.tunnel k (sidePoint (h k) (Circle.exp s)) :=
    fun k s => by
      have h1 := hNι k (s, c k) (hc1 k)
      rwa [show (s, c k).2 / 2 = h k by simp [hc]] at h1
  -- the angle on the sides
  have hedge : ∀ k z, |z| < 1 → A (N k (-(π / 2), z)) = 1 ∧ A (N k (π / 2, z)) = 1 := fun k z hz =>
    ⟨by rw [angle_side hAρ (hNι k (-(π / 2), z) hz)]; simp,
      by rw [angle_side hAρ (hNι k (π / 2, z) hz)]; simp⟩
  have hneg : ∀ k, ∀ s ∈ Ioo (-(π / 2)) (π / 2), (A (N k (s, c k)) : ℂ).im < 0 := fun k s hs => by
    rw [angle_side hAρ (hNh k s), Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      neg_lt_zero, Real.sin_arctan_pos]
    exact mul_pos (Real.sqrt_pos.2 (sideSq_pos (hh k).le)) (Real.cos_pos_of_mem_Ioo hs)
  have hside : ∀ k s, ∀ q : ℝ × ℝ, |q.2| < 1 → N k (s, c k) ≠ F.band F.μ q := fun k s q hq he => by
    have h1 := hNh k s
    rw [he, hF.level_band q hq, B.backTube_eq_rimPoint] at h1
    exact B.tunnel_notMem_torus k (hh k) _ _ h1.symm
  have hlast : ∀ p, (A p : ℂ).im < 0 → p ∉ range (F.lower (Fin.last B.number)) := fun p hp h1 => by
    rw [(hA.eq_one_iff p).2 h1] at hp
    simp at hp
  -- what the loops avoid near the circle
  have := F.isOfType.compactSpace
  have hcl : ∀ {e : Circle → B.Surface}, Continuous e → IsClosed (range e) := fun h =>
    (isCompact_range h).isClosed
  have hloops := hA.exists_isLoopSystem hN (fun i k p q hp hq he => ?_) hc1 hV.angle_mem
    (fun k => ?_) hneg (fun k t ht => ⟨hside k _ _ ht, hside k _ _ ht⟩) hV.isLocalDiffeomorphAt
    (fun k => ⟨1, one_pos, ?_⟩) (Z := Z ∪ range F.long ∪
      ((⋃ i : Fin B.number, range (F.lower i.castSucc)) ∪ ⋃ i, range (V i)))
    ((hZ.union (hcl F.isRadius.isSmoothEmbedding.contMDiff.continuous)).union
      ((isClosed_iUnion_of_finite fun i =>
        hcl (F.lower_isSmoothEmbedding _).contMDiff.continuous).union
          (isClosed_iUnion_of_finite fun i => hcl (hV.isSmoothEmbedding i).contMDiff.continuous)))
    (t₀ := -(1 / 2)) (t₁ := 1 / 64) (by norm_num) (by norm_num) ht.1 ht.2 fun p hp hp1 => ?_
  · filter_upwards [hloops] with s ⟨g, χ, a, hg, hgu⟩
    refine ⟨g, χ, a, hg, fun k u hu => ?_⟩
    have hT : g k (1 / 2) = N k (x k, c k) := by
      obtain ⟨b, -, hb⟩ := hg.exists_apply_half k
      have h1 := hb.self_of_nhds
      rw [add_zero, mul_zero] at h1
      have h2 := hV.strip_middle k 0
      rw [add_zero] at h2
      exact h1.trans (B.injective_inclusion (h2.trans (hNh k _).symm))
    have hxI := Ioo_subset_Icc_self (hV.angle_mem k)
    rcases hgu k u hu with ⟨h1, h2⟩ | ⟨s', hs', h1, h2⟩
    · simp only [mem_union, mem_iUnion, not_or, not_exists] at h1
      obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h1
      have h7 : u ≠ 1 / 2 := by
        rintro rfl
        exact h5 k (hT ▸ (hV.mem_lower_iff k k _ _ hxI (hNh k _)).2 ⟨rfl, rfl⟩)
      refine ⟨fun i => iff_of_false ?_ fun h => h7 h.2,
        fun i => iff_of_false (h6 i) fun h => h7 h.2, h4, h2, Or.inl h3⟩
      rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
      · exact h5 i
      · exact hlast _ h2
    · have h3 : s' = x k ↔ u = 1 / 2 := ⟨h2, fun h => by
        rw [h, hT] at h1
        have h4 := (hN k).eq_of_abs_lt (hc1 k) (hc1 k) h1 (abs_lt.2
          ⟨by simp only; linarith [hxI.1, hs'.2, Real.pi_pos],
            by simp only; linarith [hxI.2, hs'.1, Real.pi_pos]⟩)
        exact (Prod.mk.inj h4).1.symm⟩
      have h4 := hNh k s'
      rw [← h1] at h4
      have h5 := hneg k s' hs'
      rw [← h1] at h5
      refine ⟨fun i => ?_, fun i => ?_, ?_, h5, Or.inr ⟨s', hs', h4⟩⟩
      · rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
        · rw [hV.mem_lower_iff i k _ _ (Ioo_subset_Icc_self hs') h4, h3, Fin.castSucc_inj]
        · exact iff_of_false (hlast _ h5) fun h => (Fin.castSucc_ne_last k) h.1.symm
      · rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
        · rw [hV.mem_iff i k _ _ (Ioo_subset_Icc_self hs') h4, h3, Fin.castSucc_inj]
        · refine iff_of_false ?_ fun h => (Fin.castSucc_ne_last k) h.1.symm
          rw [hV.last_eq]
          rintro ⟨v, hv⟩
          exact hside k s' _ (by simp; norm_num) (h1.symm.trans hv.symm)
      · rintro ⟨v, hv⟩
        obtain ⟨a, ha⟩ := hF.level_long.subset (mem_range_self v)
        simp only at ha
        rw [hv, h4, B.backTube_eq_rimPoint] at ha
        exact B.tunnel_notMem_torus k (hh k) _ _ ha.symm
  · by_contra hne
    have h1 := congrArg B.inclusion he
    rw [hNι i p hp, hNι k q hq] at h1
    exact disjoint_left.1 (B.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, h1.symm⟩
  · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (hc1 k))] with z hz
    exact hedge k z hz
  · exact Eventually.of_forall fun s => B.injective_inclusion (by
      rw [hNh, one_mul, hV.strip_middle])
  · have hp2 := (hA.eq_one_iff p).1 hp1
    rcases hp with (hp | ⟨v, rfl⟩) | hp | hp
    · exact absurd hp2 (disjoint_left.1 hZl hp)
    · exact absurd hp2 (hA.long_notMem v)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact absurd hp2 (disjoint_left.1 (F.lower_disjoint (Fin.castSucc_ne_last i)) hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
      · obtain ⟨u, hu, rfl⟩ := hV.inter_last_subset i ⟨hi, hp2⟩
        exact ⟨u, ⟨hu.1.le, by linarith [hu.2]⟩, rfl⟩
      · rw [hV.last_eq, range_graphCircle ((F.isBand F.μ).periodic_graph fun _ => rfl)] at hi
        obtain ⟨s, rfl⟩ := hi
        refine ⟨1 / 64, by norm_num, ?_⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 ((hA.band_eq_one_iff (by norm_num [abs_lt])).1 hp1)
        simp only
        rw [hm, ← (F.isBand F.μ).periodic_int m 0 (1 / 64), zero_add]

end FurtherProofs.ContactClass.BookFrame
