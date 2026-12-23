/-
Paths above and below a level of a tame Morse function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Reverse
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bands
import Canon.Lemmas.Manifold.HomotopicAvoidThin

/-!
# Paths above and below a level

If the zeros of a standard pseudo-gradient below a regular value have index at most one, the
points whose orbits stay below the value lie on countably many curves.  So two paths above the
value which are homotopic in the manifold are homotopic off these curves and, moved up along the
flow, above the value.  Upside down: if the zeros above a regular value have index at least three,
paths below it which are homotopic in the manifold are homotopic below it.

## Main results

* `HandleCalculus.Ends.IsGradient.homotopic_of_forall_le`: paths above a level;
* `HandleCalculus.Ends.IsGradient.homotopic_of_forall_ge`: paths below a level.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics HandleCalculus.Cerf
open scoped Manifold ContDiff Topology unitInterval

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

namespace IsGradient

variable (hX : E.IsGradient f X) (hf : E.IsMorse f) (hφ : IsFlowOf φ X)
  (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {c : ℝ}
  (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
include hX hf hφ hlin hc

/-- **Injectivity above a level.**  Two paths above a regular value below which the indices are
at most one, homotopic in the manifold with fixed ends, are homotopic above the value. -/
theorem homotopic_of_forall_le (hlow : ∀ p i, IsLinearZero X p i → f p < c → i ≤ 1)
    {x y : M} {p q : Path x y} (hp : ∀ t, p t ∈ f ⁻¹' Ici c) (hq : ∀ t, q t ∈ f ⁻¹' Ici c)
    (h : p.Homotopic q) : (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  set D : Set M := {z | ∃ t, c ≤ f (φ t z)}
  have hcont := hf.isMorse.1.continuous
  have horbit : ∀ z, Continuous fun t => f (φ t z) := fun z =>
    hcont.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hk : IsFlowCut X fun z => f z - c := isFlowCut_sub_const hf.isMorse.1 hX.pseudo hc
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun z ⟨t, ht⟩ => by
    rcases ht.eq_or_lt with e | h1
    · exact mem_of_superset ((isOpen_crossed hk hφ).mem_nhds ⟨t, sub_eq_zero.2 e.symm⟩)
        fun w ⟨s, hs⟩ => ⟨s, (sub_eq_zero.1 hs).ge⟩
    · exact mem_of_superset
        ((isOpen_Ioi.preimage (hcont.comp (hφ.continuous.comp
          (continuous_const.prodMk continuous_id)))).mem_nhds (show c < f (φ t z) from h1))
        fun w hw => ⟨t, le_of_lt hw⟩
  -- the orbits which stay below tend to zeros of index at most one
  obtain ⟨m, g, W, hW, hg, hcov⟩ := hX.exists_thin_cover_of_index hf hφ (j := 1) (j' := 4)
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1))
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1))
    (fun i hi v hv => ⟨v 0, by
      ext l
      fin_cases l <;> simp [hv 1 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 2 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 3 (if_neg (not_lt.2 (hi.trans (by decide))))]⟩)
    (fun i hi v hv => ⟨0, by
      ext l
      simp [hv l (if_pos (lt_of_lt_of_le l.2 hi))]⟩)
  have hthin : Dᶜ ⊆ ⋃ z, g z '' W z := fun z hz => by
    have hle : ∀ t, f (φ t z) ≤ c := fun t => le_of_not_ge fun ht => hz ⟨t, ht⟩
    rcases hX.forward_limit hf hφ z with ⟨b, hb, htb⟩ | htop
    · obtain ⟨i, hi⟩ := hlin b hb
      have hbc : f b < c := lt_of_le_of_ne
        (le_of_tendsto ((hcont.tendsto b).comp htb) (Eventually.of_forall hle))
        fun e => hk.ne_zero_of_field_eq_zero hb (sub_eq_zero.2 e)
      exact hcov z b i hi (.inl ⟨hlow b i hi hbc, htb⟩)
    · obtain ⟨t, ht⟩ := ((hf.isTame.tendsto_top.comp htop).eventually_gt_atTop c).exists
      exact absurd (hle t) (not_le.2 ht)
  -- the retraction moves the points below up to the level
  have hbelow : ∀ z ∈ D, f z ≤ c → z ∈ IsFlowCut.crossed φ fun w => f w - c :=
    fun z ⟨t, ht⟩ hz => by
      obtain ⟨u, hu⟩ := intermediate_value_univ 0 t (horbit z)
        (show c ∈ Icc (f (φ 0 z)) (f (φ t z)) from ⟨by rwa [hφ.map_zero], ht⟩)
      exact ⟨u, sub_eq_zero.2 hu⟩
  have hfix : ∀ z, f z = c → crossPoint φ (fun w => f w - c) z = z := fun z hz =>
    (crossPoint_eq_of_flow_eq hk hφ (hφ.map_zero z) (sub_eq_zero.2 hz)).2
  let R : ↥D → M := fun z => if f z ≤ c then crossPoint φ (fun w => f w - c) z else z
  have hRc : Continuous R :=
    continuous_if_le (hcont.comp continuous_subtype_val) continuous_const
      (fun z hz => ((contMDiffAt_crossPoint hk hφ (hbelow z z.2 hz)).continuousAt.comp
        continuous_subtype_val.continuousAt).continuousWithinAt)
      continuous_subtype_val.continuousOn fun z hz => hfix z hz
  have hRmem : ∀ z, R z ∈ f ⁻¹' Ici c := fun z => by
    simp only [R]
    split_ifs with h1
    · exact (sub_eq_zero.1 (apply_crossPoint (h := fun w => f w - c) (hbelow z z.2 h1))).ge
    · exact (not_le.1 h1).le
  have hRid : ∀ z : ↥D, c ≤ f z → R z = z := fun z hz => by
    simp only [R]
    split_ifs with h1
    · exact hfix z (le_antisymm h1 hz)
    · rfl
  have hmem : ∀ z, c ≤ f z → z ∈ D := fun z hz => ⟨0, by rwa [hφ.map_zero]⟩
  have hD := Manifold.homotopic_of_thin (P := ℝ) (by simp) hW hg hDo hthin
    (fun t => hmem _ (hp t)) (fun t => hmem _ (hq t)) h
  let R' : C(↥D, ↥(f ⁻¹' Ici c)) := ⟨fun z => ⟨R z, hRmem z⟩, hRc.subtype_mk hRmem⟩
  exact Path.Homotopic.of_forall_eq
    (p' := (p.subtypeMk fun t => hmem _ (hp t)).map R'.continuous)
    (q' := (q.subtypeMk fun t => hmem _ (hq t)).map R'.continuous)
    (fun t => Subtype.ext (hRid ⟨p t, hmem _ (hp t)⟩ (hp t)).symm)
    (fun t => Subtype.ext (hRid ⟨q t, hmem _ (hq t)⟩ (hq t)).symm)
    (hD.map R')

/-- **Injectivity below a level.**  Two paths below a regular value above which the indices are
at least three, homotopic in the manifold with fixed ends, are homotopic below the value. -/
theorem homotopic_of_forall_ge (hhigh : ∀ p i, IsLinearZero X p i → c < f p → 3 ≤ i)
    {x y : M} {p q : Path x y} (hp : ∀ t, p t ∈ f ⁻¹' Iic c) (hq : ∀ t, q t ∈ f ⁻¹' Iic c)
    (h : p.Homotopic q) : (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  have hneg : ∀ z, IsCriticalPoint (𝓡 4) (fun w => -f w) z → -f z ≠ -c := fun z hz e =>
    hc z (isCriticalPoint_neg_iff.1 hz) (neg_injective e)
  have hp' : ∀ t, p t ∈ (fun w => -f w) ⁻¹' Ici (-c) := fun t =>
    mem_Ici.2 (neg_le_neg (show f (p t) ≤ c from hp t))
  have hq' : ∀ t, q t ∈ (fun w => -f w) ⁻¹' Ici (-c) := fun t =>
    mem_Ici.2 (neg_le_neg (show f (q t) ≤ c from hq t))
  have hr := hX.reverse.homotopic_of_forall_le hf.reverse hφ.reverse
    (fun z hz => by
      obtain ⟨i, hi⟩ := hlin z (neg_eq_zero.1 hz)
      exact ⟨4 - i, hi.neg⟩)
    hneg (fun z i hz hlt => by
      have h3 := hhigh z (4 - i) ((isLinearZero_neg_iff hz.1).1 hz) (by linarith)
      omega)
    (p := p) (q := q) hp' hq' h
  let T : C(↥((fun w => -f w) ⁻¹' Ici (-c)), ↥(f ⁻¹' Iic c)) :=
    ⟨fun z => ⟨z, show f z ≤ c from le_of_neg_le_neg (show -c ≤ -f z from z.2)⟩, continuous_subtype_val.subtype_mk _⟩
  exact Path.Homotopic.of_forall_eq (p' := (p.subtypeMk hp').map T.continuous)
    (q' := (q.subtypeMk hq').map T.continuous) (fun t => rfl) (fun t => rfl) (hr.map T)

end IsGradient

end Ends

end HandleCalculus

end
