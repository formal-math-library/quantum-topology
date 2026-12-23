/-
Existence of nodes of pseudo-gradients on four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Every field without bad connections has a node

A pseudo-gradient with linear zeros and without orbits from zeros of index at least two to other
zeros of index at most two has a cut with exactly the zeros of index at most one below it.  For
any such cut the descending circles of the zeros of index two cross the level, so narrow boxes
there give tubes and the cut with these tubes is a node.

## Main results

* `HandleCalculus.Cerf.exists_isFieldNode_of_cut`: a node on a given cut.
* `HandleCalculus.Cerf.exists_isFieldNode`: a node of a field without bad connections.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- Every cut with exactly the zeros of index at most one below it which is crossed by the
descending circles of the zeros of index two is the cut of a node. -/
theorem exists_isFieldNode_of_crossed
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hfin : {p | IsLinearZero X p 2}.Finite) {h : M → ℝ}
    (hh : IsFlowCut X h) (hneg : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q)
    (hcross : ∀ {c : ℂ × ℂ → M}, IsFlowBox φ c → IsLinearZero X (c 0) 2 → ∀ {u : ℂ}, ‖u‖ = 1 →
      c (u, 0) ∈ IsFlowCut.crossed φ h) :
    ∃ N : Node M, N.cut = h ∧ IsFieldNode X φ N := by
  obtain ⟨m, c, hc, hdis, hcen⟩ := exists_flowBoxes hX hφ hfin
  obtain ⟨δ, hδ, hδ1, hcr, honce⟩ := exists_good_scale hh hφ hc hdis fun i u hu =>
    hcross (hc i) ((hcen _).2 ⟨i, rfl⟩) hu
  set c' : Fin m → ℂ × ℂ → M := fun i p => c i (p.1, δ • p.2)
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < δ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hq
  have hc' : ∀ i, IsFlowBox φ (c' i) := fun i => isFlowBox_scale (hc i) hδ hδ1
  have hs : ∀ i, IsCrossedSide φ h (c' i) := fun i q h1 h2 => hcr i (q.1, δ • q.2) h1 (hlt q h2)
  have htubes := isTubeSystem_sideTube hh hφ hc' hs fun i j q q' h1 h2 h1' h2' t ht => by
    obtain ⟨hij, e⟩ := honce i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hlt q h2) h1' (hlt q' h2') t ht
    simp only [Prod.mk.injEq] at e
    exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  refine ⟨⟨h, m, fun i => sideTube φ h (c' i)⟩, rfl, hX, hφ, hlin, hh, hneg, hno,
    htubes, c', hc', fun i j hij => ?_, fun p => ?_, fun i s w => ⟨_, rfl⟩⟩
  · refine (hdis hij).mono ?_ ?_ <;>
    · rintro _ ⟨q, hq, rfl⟩
      refine mem_image_of_mem (c _) ⟨hq.1, ?_⟩
      show ‖δ • q.2‖ < 2
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans_lt hq.2
  · simpa [c', Prod.mk_zero_zero] using hcen p

variable [CompactSpace M]

/-- The descending circle of a box at a zero of index two crosses a cut with exactly the zeros of
index at most one below it, if no orbit comes to that zero from one of index at least two. -/
theorem box_core_crossed (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hφ : IsFlowOf φ X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {h : M → ℝ}
    (hh : IsFlowCut X h) (hneg : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q)
    {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) (hc2 : IsLinearZero X (c 0) 2) {u : ℂ} (hu : ‖u‖ = 1) :
    c (u, 0) ∈ IsFlowCut.crossed φ h := by
  have hψ := hX.isLyapunovFlow hf hφ
  have htop := box_tendsto_center hc (x := u) (by linarith)
  obtain ⟨p, hp, hpl⟩ := hψ.reverse.exists_tendsto (c (u, 0))
  have hbot : Tendsto (fun t => φ t (c (u, 0))) atBot (𝓝 p) := by
    simpa [comp_def] using hpl.comp tendsto_neg_atBot_atTop
  obtain ⟨i, hi⟩ := hlin p hp
  have hq0 : X (c 0) = 0 := hc2.field_eq_zero
  have hpos : 0 < h (c 0) := (hh.ne_zero_of_field_eq_zero hq0).lt_or_gt.resolve_left fun hlt =>
    absurd ((hneg _ 2 hc2).1 hlt) (by norm_num)
  refine (hh.mem_crossed_iff hφ hp hq0 hbot htop).2 ⟨(hneg p i hi).2 ?_, hpos⟩
  by_contra hgt
  have e := hno _ p (c 0) i hi (by omega) hc2 hbot htop
  have e' := hc.injOn (show ((u, 0) : ℂ × ℂ) ∈ boxDomain from ⟨by linarith, by simp⟩)
    (show (0 : ℂ × ℂ) ∈ boxDomain from ⟨by simp, by simp⟩) e
  have e0 : u = 0 := congrArg Prod.fst e'
  simp [e0] at hu

/-- Every cut with exactly the zeros of index at most one below it, of a pseudo-gradient without
orbits from zeros of index at least two into zeros of index two, is the cut of a node. -/
theorem exists_isFieldNode_of_cut (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hφ : IsFlowOf φ X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {h : M → ℝ}
    (hh : IsFlowCut X h) (hneg : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ N : Node M, N.cut = h ∧ IsFieldNode X φ N :=
  exists_isFieldNode_of_crossed hX.contMDiff_field hφ hlin
    ((hX.isLyapunovFlow hf hφ).finite.subset fun _ hp => IsLinearZero.field_eq_zero hp) hh hneg hno
    (box_core_crossed hX hf hφ hlin hh hneg hno)

/-- A pseudo-gradient with linear zeros and no orbit from a zero of index at least two to another
zero of index at most two has a node. -/
theorem exists_isFieldNode (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hφ : IsFlowOf φ X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hnc : ∀ x p q i j, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q j → j ≤ 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ N : Node M, IsFieldNode X φ N := by
  set L : Set M := {p | ∃ i, i ≤ 1 ∧ IsLinearZero X p i}
  have hno : HasNoConnection X φ L := by
    rintro x a b ha - haL ⟨j, hj, hb⟩ hbot htop
    obtain ⟨i, hi⟩ := hlin a ha
    have hi2 : 2 ≤ i := by
      by_contra hlt
      exact haL ⟨i, by omega, hi⟩
    have e := hnc x a b i j hi hi2 hb (by omega) hbot htop
    have hfix : Tendsto (fun t => φ t x) atBot (𝓝 b) := tendsto_const_nhds.congr fun t => by
      rw [e, hφ.eq_self_of_field_eq_zero hX.contMDiff_field hb.field_eq_zero]
    have := (tendsto_nhds_unique hfix hbot ▸ hb).unique hi
    omega
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨h, hh, hz, -, -⟩ := hno.exists_isFlowCut hX.contMDiff_field hφ hψ.finite
    hψ.continuous_height hψ.strictMono
  obtain ⟨N, -, hN⟩ := exists_isFieldNode_of_cut hX hf hφ hlin hh (fun p i hp => by
      rw [hz p hp.field_eq_zero]
      exact ⟨fun ⟨j, hj, hj'⟩ => (hp.unique hj').trans_le hj, fun hi => ⟨i, hi, hp⟩⟩)
    fun x p q i hp hi hq => hnc x p q i 2 hp hi hq le_rfl
  exact ⟨N, hN⟩

end HandleCalculus.Cerf

end
