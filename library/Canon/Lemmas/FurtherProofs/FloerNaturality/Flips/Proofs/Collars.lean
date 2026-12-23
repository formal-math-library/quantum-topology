/-
The boundary of every side has a collar given by a flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Lens
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.ScaledFunction

/-!
# Collars of sides

Every side of a based three-manifold is the sublevel of an ordered function. A multiple of that
function has no critical value near `0`, and its field can be scaled there to raise it at unit
speed. So near the boundary of the side the function is the time of the flow.

## Main results

* `FurtherProofs.FloerNaturality.exists_isCollared`: the collar.
-/

noncomputable section

open Set HandleCalculus Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Over values at which the height rises at unit speed it changes along an orbit by the time, also
backwards. -/
private theorem apply_flow_eq_add {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {Z : M → E3} {Φ : ℝ → M → M}
    (hZ : IsPseudoGradient f Z) (hΦ : IsFlowOf Φ Z) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hone : ∀ x, f x ∈ Icc a b → differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) = 1) {x : M} {t : ℝ}
    (hx : f x ∈ Ico a b) (ht : f x + t ∈ Icc a b) : f (Φ t x) = f x + t := by
  have hmono := monotone_height hZ hΦ hf
  have hup : ∀ y, a ≤ f y → ∀ s ∈ Icc 0 (b - f y), f (Φ s y) = f y + s := fun y hy s hs =>
    height_eq_add hZ hΦ hf (fun z hz => hone z ⟨hy.trans hz.1, hz.2⟩) rfl hs
  rcases le_total 0 t with h0 | h0
  · exact hup x hx.1 t ⟨h0, by linarith [ht.2]⟩
  have hback : ∀ s ≤ 0, a ≤ f (Φ s x) → f (Φ s x) = f x + s := fun s hs ha => by
    have e : Φ (-s) (Φ s x) = x := by rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
    rcases le_total (-s) (b - f (Φ s x)) with h | h
    · have := hup _ ha (-s) ⟨neg_nonneg.2 hs, h⟩
      rw [e] at this
      linarith
    · have hle : f (Φ s x) ≤ f x := by simpa [hΦ.map_zero] using hmono x hs
      have h1 := hup _ ha _ ⟨by linarith [hx.2], le_rfl⟩
      have h2 : f (Φ (b - f (Φ s x)) (Φ s x)) ≤ f (Φ (-s) (Φ s x)) := hmono _ h
      rw [e] at h2
      linarith [hx.2]
  by_contra hne
  have hlt : f (Φ t x) < a := lt_of_not_ge fun h => hne (hback t h0 h)
  have hc : Continuous fun s => f (Φ s x) := continuous_iff_continuousAt.2 fun s =>
    (hΦ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x s).continuousAt
  obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc h0 hc.continuousOn
    (show a ∈ Icc (f (Φ t x)) (f (Φ 0 x)) from ⟨hlt.le, by rw [hΦ.map_zero]; exact hx.1⟩)
  have hsa' : f (Φ s x) = a := hsa
  have := hback s hs.2 hsa'.ge
  exact hlt.ne (by rw [← hsa', le_antisymm (by linarith [ht.1]) hs.1])

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {f : M → ℝ} {Z : M → E3} {Φ : ℝ → M → M}

/-- Positive multiples of an ordered function and its field. -/
theorem isOrdered_mul_smul (h : IsOrdered f Z) {c : ℝ} (hc : 0 < c) {ρ : M → ℝ}
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ x, 0 < ρ x) :
    IsOrdered (fun x => c * f x) fun x => ρ x • Z x := by
  have hd := h.morse.1.mdifferentiable (by simp)
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) (fun z => c * f z) x ↔ IsCriticalPoint (𝓡 3) f x :=
    fun x => by simpa using isCriticalPoint_affine_iff (hd x) 0 hc.ne'
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => c * f z := contMDiff_const.mul h.morse.1
  have hpos : ∀ x, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => c * f z) x (ρ x • Z x) := fun x hx => by
    have e : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => c * f z) x (Z x) =
        c * differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) :=
      DFunLike.congr_fun ((hd x).hasMFDerivAt.const_smul c).mfderiv _
    rw [map_smul, e]
    exact mul_pos (hρ0 x) (mul_pos hc hx)
  have hZ := h.splitting.pseudoGradient
  refine ⟨⟨hcs, fun p hp => ?_⟩, ⟨hρ.smul_section hZ.contMDiff_field, fun p hp => ?_,
    fun x hx => hpos x (hZ.pos x fun h => hx ((hcrit x).2 h))⟩,
    ⟨hcs, fun x hx => hpos x (h.splitting.cut.pos x ((mul_eq_zero.1 hx).resolve_left hc.ne'))⟩,
    fun p hp => ?_⟩
  · simpa using isNondegenerateCriticalPoint_affine (h.morse.2 p ((hcrit p).1 hp)) 0 hc.ne'
  · rw [hZ.eq_zero p ((hcrit p).1 hp), smul_zero]
  · rw [SmallFacts.isLowCritical_const_mul_iff (hd p) hc]
    exact (smul_neg_iff_of_pos_left hc).trans (h.splitting.neg_iff p ((hcrit p).1 hp))

variable [CompactSpace M] [T2Space M]

/-- **Ordered functions have collars**: a multiple of the function is the time of the flow of a
multiple of its field. -/
theorem exists_isCollared_of_isOrdered (h : IsOrdered f Z) :
    ∃ (c : ℝ) (ρ : M → ℝ) (Φ : ℝ → M → M), 0 < c ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      IsCollared (fun x => c * f x) (fun x => ρ x • Z x) Φ := by
  -- a multiple without critical values near `0`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (h.morse.finite_setOf_isCriticalPoint.image f).isClosed.isOpen_compl 0
    fun ⟨p, hp, h0⟩ => (h.splitting.cut.pos p h0).ne' (DFunLike.congr_fun hp.2 _)
  obtain ⟨c, hc, hcε⟩ : ∃ c : ℝ, 0 < c ∧ 17 < c * ε :=
    ⟨18 / ε, by positivity, by field_simp; norm_num⟩
  have h₁ := isOrdered_mul_smul h hc (ρ := fun _ => 1) contMDiff_const fun _ => one_pos
  simp only [one_smul] at h₁
  obtain ⟨ρ, hρ, hρ0, hZ, hone, -⟩ := exists_unitField (K := Icc (-17) 17) (A := ∅) h₁.morse.1
    h₁.splitting.pseudoGradient h₁.morse.finite_setOf_isCriticalPoint isClosed_Icc
    (fun p hp hpI => by
      have h1 : c * |f p| < c * ε := by
        rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
        exact (abs_le.2 hpI).trans_lt hcε
      have h2 : f p ∈ Metric.ball 0 ε := by simpa using lt_of_mul_lt_mul_left h1 hc.le
      exact hball h2 (mem_image_of_mem f (by
        simpa using (isCriticalPoint_affine_iff (h.morse.1.mdifferentiable (by simp) p) 0 hc.ne').1
          (by simpa using hp)))) isClosed_empty (empty_disjoint _)
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOf hZ.contMDiff_field
  refine ⟨c, ρ, Φ, hc, hρ, hρ0, isOrdered_mul_smul h hc hρ hρ0, hΦ, fun x hx t ht => ?_,
    fun x hx => ?_⟩
  · have := apply_flow_eq_add hZ hΦ h₁.morse.1 hone (x := x) (t := t) (by rw [hx]; norm_num)
      (by rw [hx]; constructor <;> linarith [ht.1, ht.2])
    rwa [hx, zero_add] at this
  · have := apply_flow_eq_add hZ hΦ h₁.morse.1 hone (x := x) (t := -(c * f x))
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by norm_num)
    rwa [add_neg_cancel] at this

end

/-- **The boundary of every side has a collar** in which an ordered function with the side as its
sublevel is the time of a flow. -/
theorem exists_isCollared {X : BasedThreeManifold} (V : BasedSide X) :
    ∃ (f : X.carrier → ℝ) (Z : X.carrier → E3) (Φ : ℝ → X.carrier → X.carrier),
      IsCollared f Z Φ ∧ V.carrier = {x | f x < 0} := by
  obtain ⟨g, hg, Y, h, hs, hV⟩ := V.exists_isSplittingSet
  have hw : h X.basepoint = 0 :=
    frontier_lt_subset_eq hs.cut.contMDiff.continuous continuous_const (hV ▸ V.mem_frontier)
  obtain ⟨f, hf, hfh, -⟩ := exists_isOrdered hg hs hs.cut.contMDiff hw
    (fun hc => (hs.cut.pos _ hw).ne' (DFunLike.congr_fun hc.2 _)) (.of_forall fun _ => Iff.rfl)
  obtain ⟨c, ρ, Φ, hc, -, -, hΦ⟩ := exists_isCollared_of_isOrdered hf
  exact ⟨_, _, Φ, hΦ, Set.ext fun x => by
    rw [← hV, mem_ofPred, ← hfh]
    exact (smul_neg_iff_of_pos_left hc).symm⟩

end FurtherProofs.FloerNaturality

end
