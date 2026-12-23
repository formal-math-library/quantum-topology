/-
Band coordinates about circles some of which are graphs, and their parts off the graphs.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Bands about circles and graphs

Circles which miss a point are middles of bands off it.  Where some of them are graphs in given
bands the bands about them may be taken sheared about the graphs.  The part of a band at a
positive distance from a graph is a compact set without points of the graph.

## Main results

* `FloerTheory.NegativeDefinite.exists_coreBands`: the middles.
* `FloerTheory.NegativeDefinite.exists_graphBands`: sheared about the graphs.
* `FloerTheory.NegativeDefinite.isCompact_awayPart`: the part off a graph.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis.Isotopy HeegaardFloer

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
private theorem isBand_shear {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

/-- A point of a strip is in its image of one period. -/
theorem mem_image_strip {G : ℝ × ℝ → S} (hG : IsBand G) {Y : Set ℝ} {t y : ℝ} (hy : y ∈ Y) :
    G (t, y) ∈ G '' (Icc 0 (2 * π) ×ˢ Y) := by
  obtain ⟨t', ht', e⟩ := (show Periodic (fun u => G (u, y)) (2 * π) from
    fun u => hG.periodic u y).exists_mem_Ico₀ Real.two_pi_pos t
  exact ⟨(t', y), ⟨Ico_subset_Icc_self ht', hy⟩, e.symm⟩

/-- **Bands off a point.** -/
theorem exists_coreBands [RiemannSurface S] [SigmaCompactSpace S] {g : ℕ}
    {A : Fin g → Circle → S} (hA : CurveFamily.IsCurveFamily A)
    (hAs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => A i (Circle.exp θ)) {z : S}
    (hz : ∀ i, z ∉ range (A i)) :
    ∃ G : Fin g → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i θ, A i (Circle.exp θ) = G i (θ, 0)) ∧ (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j := by
  have hr : ∀ i, (range fun θ : ℝ => A i (Circle.exp θ)) = range (A i) := fun i =>
    Circle.exp_surjective.range_comp (A i)
  obtain ⟨G, h1, h2, h3, h4⟩ := FloerAnalysis.Isotopy.exists_isBand
    (γ := fun i θ => A i (Circle.exp θ)) hAs
    (fun i θ => by simp only [Circle.periodic_exp θ])
    (fun i θ => by
      rw [FloerAnalysis.RegionIndex.curveVelocity_comp_exp (hA.contMDiff i)]
      exact hA.velocity_ne_zero i _)
    (fun i θ θ' e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hA.injective i e)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range fun θ : ℝ => A i (Circle.exp θ))
        (range fun θ : ℝ => A j (Circle.exp θ))
      rw [hr, hr]
      exact hA.disjoint hij)
    (isClosed_singleton (x := z))
    fun i => by
      rw [hr]
      exact disjoint_singleton_right.2 (hz i)
  exact ⟨G, h1, fun i θ => (h2 i θ).symm, h3, h4⟩

variable {κ : Type*} {Γ : κ → ℝ × ℝ → S} {k : κ → ℝ → ℝ} {b h : κ → ℝ}

/-- **Bands sheared about the graphs.** -/
theorem exists_graphBands [RiemannSurface S] [SigmaCompactSpace S] {g : ℕ}
    {A : Fin g → Circle → S} (hA : CurveFamily.IsCurveFamily A)
    (hAs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => A i (Circle.exp θ)) {z : S}
    (hz : ∀ i, z ∉ range (A i)) (hΓ : ∀ j, IsBand (Γ j)) {i₀ : κ → Fin g} (hi₀ : Injective i₀)
    (hk : ∀ j, ContDiff ℝ ∞ (k j)) (hkp : ∀ j, Periodic (k j) (2 * π)) (hb : ∀ j, 0 < b j)
    (hkb : ∀ j t, |k j t| + b j ≤ 1)
    (hgraph : ∀ j t, A (i₀ j) (Circle.exp t) = Γ j (t, k j t)) :
    ∃ G : Fin g → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i θ, A i (Circle.exp θ) = G i (θ, 0)) ∧
      (∀ j, G (i₀ j) = fun p => Γ j (p.1, k j p.1 + b j * p.2)) ∧
      ∀ i ∉ range i₀, ∀ p : ℝ × ℝ, |p.2| < 1 → G i p ≠ z ∧
        ∀ l φ, G i p = A l φ → p.2 = 0 := by
  obtain ⟨G₀, h4, h5, h6, h7⟩ := exists_coreBands hA hAs hz
  have hG : ∀ j, extend i₀ (fun j p => Γ j (p.1, k j p.1 + b j * p.2)) G₀ (i₀ j) =
      fun p => Γ j (p.1, k j p.1 + b j * p.2) := fun j => hi₀.extend_apply _ _ j
  have hclean : ∀ i ∉ range i₀, ∀ p : ℝ × ℝ, |p.2| < 1 →
      extend i₀ (fun j p => Γ j (p.1, k j p.1 + b j * p.2)) G₀ i p ≠ z ∧
        ∀ l φ, extend i₀ (fun j p => Γ j (p.1, k j p.1 + b j * p.2)) G₀ i p = A l φ → p.2 = 0 :=
    fun i hi p hp => by
    rw [extend_apply' _ _ _ hi]
    refine ⟨h6 i p hp, fun l φ e => ?_⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective φ
    rw [h5 l θ] at e
    obtain rfl := h7 i l p (θ, 0) hp (by simp) e
    exact ((h4 i).injective p (θ, 0) hp (by simp) e).1
  refine ⟨extend i₀ (fun j p => Γ j (p.1, k j p.1 + b j * p.2)) G₀, fun i => ?_, fun i θ => ?_,
    hG, hclean⟩ <;> by_cases hij : ∃ j, i₀ j = i
  · obtain ⟨j, rfl⟩ := hij
    rw [hG]
    exact isBand_shear (hΓ j) (hk j) (hkp j) (hb j) (hkb j)
  · rw [extend_apply' _ _ _ hij]
    exact h4 i
  · obtain ⟨j, rfl⟩ := hij
    rw [hG]
    simpa using hgraph j θ
  · rw [extend_apply' _ _ _ hij]
    exact h5 i θ

/-- The points of the bands at least `d` from the graphs, in the scales `b`, and at most `h`
from the middles. -/
def awayPart (Γ : κ → ℝ × ℝ → S) (k : κ → ℝ → ℝ) (b h : κ → ℝ) (d : ℝ) : Set S :=
  ⋃ j, Γ j '' ((Icc 0 (2 * π) ×ˢ Icc (-h j) (h j)) ∩ {p | b j * d ≤ |p.2 - k j p.1|})

/-- It is compact. -/
theorem isCompact_awayPart [Finite κ] (hΓ : ∀ j, IsBand (Γ j)) (hk : ∀ j, Continuous (k j))
    {d : ℝ} : IsCompact (awayPart Γ k b h d) :=
  isCompact_iUnion fun j => ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by
      have := hk j
      fun_prop))).image (hΓ j).contMDiff.continuous

/-- Its members. -/
theorem mem_awayPart (hΓ : ∀ j, IsBand (Γ j)) (hkp : ∀ j, Periodic (k j) (2 * π)) {d : ℝ} {j : κ}
    {θ u : ℝ} (hu : |u| ≤ h j) (hu' : b j * d ≤ |u - k j θ|) :
    Γ j (θ, u) ∈ awayPart Γ k b h d := by
  refine mem_iUnion.2 ⟨j, ?_⟩
  have hp : Periodic (fun θ => (Γ j (θ, u), k j θ)) (2 * π) := fun θ =>
    Prod.ext ((hΓ j).periodic θ u) (hkp j θ)
  obtain ⟨θ', hθ', e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine ⟨(θ', u), ⟨⟨Ico_subset_Icc_self hθ', abs_le.1 hu⟩, ?_⟩, e1.symm⟩
  show b j * d ≤ |u - k j θ'|
  exact (congrArg (fun a => b j * d ≤ |u - a|) e2).mp hu'

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of the bands on the graphs only is not a member. -/
theorem notMem_awayPart {d : ℝ} (hb : ∀ j, 0 < b j) (hd : 0 < d) {p : S}
    (hp : ∀ j τ u, |u| ≤ h j → p = Γ j (τ, u) → u = k j τ) : p ∉ awayPart Γ k b h d := fun hmem =>
        by
  obtain ⟨j, ⟨τ, u⟩, ⟨⟨-, hu⟩, hu'⟩, e⟩ := mem_iUnion.1 hmem
  simp only [mem_ofPred_eq] at hu'
  rw [hp j τ u (abs_le.2 hu) e.symm, sub_self, abs_zero] at hu'
  linarith [mul_pos (hb j) hd]

end FloerTheory.NegativeDefinite

end
