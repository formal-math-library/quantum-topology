/-
Paths on one side of a level deform into the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Arc
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Reverse
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bands

/-!
# Paths deformed into a level

If the zeros of a standard pseudo-gradient below a regular value have index at most two, the
points below it which do not flow up to the level lie in countably many smooth images of planes.
So a path with both ends in the level which stays below the critical values above is homotopic
with fixed ends to one avoiding them and, along the flow, to a path in the level.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_homotopic_level_of_le`: paths from below;
* `HandleCalculus.Ends.IsGradient.exists_homotopic_level_of_ge`: paths from above.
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

/-- **From below.**  A path with ends in a regular level, below which the indices are at most two,
and with values less than every critical value above the level is homotopic with fixed ends to a
path in the level. -/
theorem exists_homotopic_level_of_le (hlow : ∀ p i, IsLinearZero X p i → f p < c → i ≤ 2)
    {x y : M} (γ : Path x y) (hx : f x = c) (hy : f y = c)
    (hγ : ∀ t p, X p = 0 → c < f p → f (γ t) < f p) :
    ∃ δ : Path x y, (∀ t, f (δ t) = c) ∧ γ.Homotopic δ := by
  have hcont := hf.isMorse.1.continuous
  have hk : IsFlowCut X fun z => f z - c := isFlowCut_sub_const hf.isMorse.1 hX.pseudo hc
  set O : Set M := {z | ∀ p, X p = 0 → c < f p → f z < f p}
  have hOo : IsOpen O := by
    have : O = ⋂ p ∈ {p | X p = 0 ∧ c < f p}, {z | f z < f p} := by
      ext z
      simp [O]
    rw [this]
    exact ((hX.finite_setOf_eq_zero hf).subset fun p hp => hp.1).isOpen_biInter
      fun p _ => isOpen_lt hcont continuous_const
  obtain ⟨m, g, W, hW, hg, hcov⟩ := hX.exists_thin_cover_of_index hf hφ (j := 2) (j' := 4)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
    (fun i hi v hv => ⟨(v 0, v 1), by
      ext l
      fin_cases l <;> simp [hv 2 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 3 (if_neg (not_lt.2 (hi.trans (by decide))))]⟩)
    (fun i hi v hv => ⟨0, by
      ext l
      simp [hv l (if_pos (lt_of_lt_of_le l.2 hi))]⟩)
  -- in the open set the points which do not cross tend forwards to zeros below
  have hthin : O \ IsFlowCut.crossed φ (fun z => f z - c) ⊆ ⋃ z, g z '' W z := fun z hz => by
    by_contra hno
    refine hz.2 ((hX.mem_crossed_iff hf hφ hk (hf.isTame.isStdCut_sub_const c) z).2
      ⟨fun a ha hta => ?_, fun b hb htb => ?_⟩)
    · refine (hk.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right fun hpos => ?_
      have hle : f a ≤ f z := le_of_tendsto ((hcont.tendsto a).comp hta)
        ((eventually_le_atBot 0).mono fun t ht => by
          have := monotone_height hX.pseudo hφ hf.isMorse.1 z ht
          simpa only [comp_apply, hφ.map_zero] using this)
      exact (hz.1 a ha (sub_pos.1 hpos)).not_ge hle
    · refine (hk.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hneg => hno ?_
      obtain ⟨i, hi⟩ := hlin b hb
      exact hcov z b i hi (.inl ⟨hlow b i hi (sub_neg.1 hneg), htb⟩)
  have hfix : ∀ z, f z = c → z ∈ IsFlowCut.crossed φ (fun w => f w - c) ∧
      crossPoint φ (fun w => f w - c) z = z := fun z hz =>
    crossPoint_eq_of_flow_eq hk hφ (hφ.map_zero z) (sub_eq_zero.2 hz)
  obtain ⟨γ', hγ', hh⟩ := Manifold.exists_homotopic_path_avoid_of_isOpen (P := ℝ × ℝ) hOo
    (by simp) hW hg hthin γ (fun t p hp hpc => hγ t p hp hpc) (hfix x hx).1 (hfix y hy).1
  obtain ⟨δ, hδ, hh'⟩ := exists_homotopic_orbitPath hk hφ γ' fun t => (hγ' t).2
  have horbit : ∀ {z : M} (hz : f z = c), orbitPath hφ (fun w => f w - c) z =
      (Path.refl z).cast rfl (hfix z hz).2 := fun {z} hz => by
    ext t
    have h0 : IsFlowCut.crossTime φ (fun w => f w - c) z = 0 :=
      hk.crossTime_eq hφ (by rw [neg_zero, hφ.map_zero]; exact sub_eq_zero.2 hz)
    simp [orbitPath, h0, hφ.map_zero]
  refine ⟨δ.cast (hfix x hx).2.symm (hfix y hy).2.symm, fun t => sub_eq_zero.1 (hδ t), ?_⟩
  refine hh.trans (hh'.trans (Path.Homotopic.Quotient.exact ?_))
  rw [horbit hx, horbit hy]
  have key : ∀ {a b a' b' : M} (ha : a' = a) (hb : b' = b) (p : Path a' b'),
      Path.Homotopic.Quotient.mk ((((Path.refl a).cast rfl ha).trans p).trans
        ((Path.refl b).cast rfl hb).symm) = Path.Homotopic.Quotient.mk (p.cast ha.symm hb.symm) := by
    intro a b a' b' ha hb p
    subst ha hb
    simp
  exact key _ _ δ

/-- **From above.**  A path with ends in a regular level, above which the indices are at least
two, and with values greater than every critical value below the level is homotopic with fixed
ends to a path in the level. -/
theorem exists_homotopic_level_of_ge (hhigh : ∀ p i, IsLinearZero X p i → c < f p → 2 ≤ i)
    {x y : M} (γ : Path x y) (hx : f x = c) (hy : f y = c)
    (hγ : ∀ t p, X p = 0 → f p < c → f p < f (γ t)) :
    ∃ δ : Path x y, (∀ t, f (δ t) = c) ∧ γ.Homotopic δ := by
  obtain ⟨δ, hδ, hh⟩ := hX.reverse.exists_homotopic_level_of_le hf.reverse hφ.reverse
    (fun z hz => by
      obtain ⟨i, hi⟩ := hlin z (neg_eq_zero.1 hz)
      exact ⟨4 - i, hi.neg⟩)
    (c := -c) (fun z hz e => hc z (isCriticalPoint_neg_iff.1 hz) (neg_injective e))
    (fun z i hz hlt => by
      have h2 := hhigh z (4 - i) ((isLinearZero_neg_iff hz.1).1 hz) (by linarith)
      omega)
    γ (neg_inj.2 hx) (neg_inj.2 hy) fun t p hp hlt =>
      neg_lt_neg (hγ t p (neg_eq_zero.1 hp) (neg_lt_neg_iff.1 hlt))
  exact ⟨δ, fun t => neg_injective (hδ t), hh⟩

end IsGradient

end Ends

end HandleCalculus

end
