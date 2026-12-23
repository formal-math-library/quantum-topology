/-
Framed curves which represent several tangles of bands by one rule.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CommonPush
import Canon.Lemmas.Links2.Proofs.StatedTangle.CrossPoints

/-!
# One rule for the framed curves of several tangles

Let several tangles of bands run along one of them outside a compact set in the interior.  They are
represented by framed curves whose framed points are given by one rule: the framed point of a
transversal depends on the transversal alone.  So the framed curves agree where the bands agree.

## Main results

* `Published2.Links.StatedTangle.exists_commonCurves`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **One rule for the framed curves of several tangles.**  The rule `R` gives the framed point of a
transversal.  Over a compact set `K` in the interior and a closed set `C` this is the middle point
with a multiple of the velocity of the transversal, after the change of height; no other transversal
has a framed point over these sets. -/
theorem exists_commonCurves {ι : Type*} [Finite ι] (k₀ : ι) {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ}
    (h : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k)) {K C : Set (F × ℝ)}
    (hK : IsCompact K) (hKb : ∀ p ∈ K, p.1 ∉ (𝓡∂ 2).boundary F) (hC : IsClosed C)
    (hCa : ∀ k j b, a k j (endTime b, 0) ∈ C → (bandVel (a k j) (endTime b, 0)).1 0 ≠ 0)
    (hrun : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ K →
      (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F →
        RunsAlongAt (c k) (a k) (c k₀) (a k₀) x s) {w : ℝ} (hw : 0 < w) :
    ∃ (α : ∀ k, (Fin (m k) → Bool → ℤˣ) → Canon.Skein.StatedTangle F)
      (R : (ℝ → F × ℝ) → FramedPoint F),
      (∀ τ τ' : ℝ → F × ℝ, (∀ t ∈ Icc (-1 : ℝ) 1, τ t = τ' t) → R τ = R τ') ∧
      (∀ τ, τ 0 ∈ K ∪ C → R τ = crossPoint fun t => squashMap (τ (w * t))) ∧
      (∀ τ, τ 0 ∉ K ∪ C → (R τ).proj ∉ squashMap '' (K ∪ C)) ∧
      ∀ k σ, Represents (α k σ) (StatedTangle.ofParam (h k) σ) ∧
        (α k σ).support = {z | ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
          z = R fun t => Sum.elim (c k) (a k) x (s, t)} ∧
        (α k σ).statedEnds = {q | ∃ j b, q = (squashMap (a k j (endTime b, 0)), σ j b)} := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨P, A, hPK, hPn, hPe, hA⟩ := exists_commonPush k₀ h hK hKb hC hCa hrun
  have hg : ∀ k, IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (A k 1) := fun k =>
    (hA k).2.1.isTangleGerm h11
  have ht : ∀ k, IsTallTangle (fun i => loopCurve (thinBand w (c k) i))
      fun j => arcCurve (thinBand w (A k 1) j) := fun k =>
    isTallTangle_core ((hg k).thinBand hw) ((hA k).2.2.1.thinBand (hg k).contMDiffOn w)
  have hnear : ∀ {b : ℝ}, 0 < b → ∀ᶠ t : ℝ in 𝓝 0, |w * t| ≤ b := fun {b} hb =>
    ((show Continuous fun t : ℝ => |w * t| by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hb)).mono fun _ => le_of_lt
  refine ⟨fun k σ => lower (ht k) σ, fun τ => crossPoint fun t => squashMap (P (τ 0) (τ (w * t))),
    fun τ τ' e => crossPoint_congr ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun k σ =>
    ⟨represents_lower_core (h k) σ (hA k).1 (hA k).2.1 (hA k).2.2.1 hw (ht k), ?_, ?_⟩⟩
  · filter_upwards [hnear one_pos] with t ht
    rw [e 0 h0, e _ (abs_le.1 ht)]
  · show crossPoint (fun t => squashMap (P (τ 0) (τ (w * t)))) = _
    rw [hPK _ hτ]
    rfl
  · rintro ⟨z, hz, e⟩
    have e' : squashMap z = squashMap (P (τ 0) (τ 0)) := by simpa [crossPoint] using e
    exact hPn _ hτ (injective_squashMap e' ▸ hz)
  · rw [support_lower_core (hg k) hw (ht k)]
    have key : ∀ x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        crossPoint (fun t => squashMap (Sum.elim (c k) (A k 1) x (s, w * t))) =
          crossPoint fun t => squashMap (P (Sum.elim (c k) (a k) x (s, 0))
            (Sum.elim (c k) (a k) x (s, w * t))) := fun x s hs => crossPoint_congr <| by
      filter_upwards [hnear one_half_pos] with t ht
      rw [(hA k).2.2.2 x s hs _ ht, core_eq_elim]
    ext z
    exact exists_congr fun x => exists_congr fun s => and_congr_right fun hs => by rw [key x s hs]
  · have hend : ∀ j b, A k 1 j (endTime b, 0) = a k j (endTime b, 0) := fun j b => by
      have e := (hA k).2.2.2 (.inr j) (endTime b) (endTime_mem_Icc b) 0 (by norm_num)
      exact e.trans (congrFun (hPe k j b) _)
    rw [statedEnds_lower_core]
    simp only [hend]

end Published2.Links.StatedTangle
