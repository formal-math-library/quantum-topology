/-
The half turn about the crossing of two curves that cross once.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Reparam
import Canon.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Trisection.Proofs.Loose.SlideBand

/-!
# The half turn about a crossing

Two curves that cross once are exchanged by an orientation preserving diffeomorphism which moves
no point outside a given connected open set about them.  Its square keeps both curves and, since
the exchange reverses the frames of the two curves at the crossing, it runs each of them
backwards.

## Main results

* `HandleCalculus.exists_preserves_carry_pair_of_isPreconnected`: pairs of curves crossing once
  are carried to one another inside a connected open set.
* `HandleCalculus.exists_halfTurn`: the half turn.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [T2Space F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- Pairs of curves that cross once in a connected open set are carried to one another by an
orientation preserving diffeomorphism which moves no point outside the set. -/
theorem exists_preserves_carry_pair_of_isPreconnected (o : Manifold.Orientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) (hc : IsPreconnected U) {x y x₀ y₀ : SimpleClosedCurve (𝓡 2) F}
    (h : x.MeetsOnce y) (h₀ : x₀.MeetsOnce y₀) (hx : x.range ⊆ U) (hy : y.range ⊆ U)
    (hx₀ : x₀.range ⊆ U) (hy₀ : y₀.range ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ EqOn φ id Uᶜ ∧ φ '' x.range = x₀.range ∧
      φ '' y.range = y₀.range := by
  have hodd : ∀ {u v : SimpleClosedCurve (𝓡 2) F}, u.MeetsOnce v → u.range ⊆ U → v.range ⊆ U →
      IsPreconnected (U \ v.range) := fun huv hu hv =>
    isPreconnected_diff_of_odd o.toOther hU hc hv hu huv.symm.1 (huv.symm.2 ▸ odd_one)
  obtain ⟨_, hT, hTU, hTy⟩ := isTwistEquivalentIn_of_isPreconnected_diff o.toOther hU hc hy hy₀
    (hodd h hx hy) (hodd h₀ hx₀ hy₀)
  obtain ⟨s, rfl, -⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  have hxs : (x.mapDiffeomorph s).range = s '' x.range := x.range_mapDiffeomorph s
  obtain ⟨u, hu, k, hk, hky, hkx⟩ := CarriedKeeping.of_meetsOnce o.toOther hU hy₀
    (hxs ▸ (image_mono hx).trans (image_eq_of_eqOn_compl s.bijective hTU).subset) hx₀
    (SimpleClosedCurve.MeetsOnce.of_image h s hxs hTy.symm) h₀
  obtain ⟨φ, hφ, hφo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    ((IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId).comp
      ((TwistWord.isTwistGenerated_toDiffeomorph u).comp hT))
  obtain ⟨huU, huy⟩ := toDiffeomorph_keeps hu
  refine ⟨φ, hφo, fun p hp => ?_, ?_, ?_⟩
  · show φ p = p
    rw [hφ, comp_apply, comp_apply, hTU hp, id, huU hp, id, hk.apply_of_notMem hp]
  · rw [hφ, image_comp, image_comp, ← hxs, hkx]
  · rw [hφ, image_comp, image_comp, hTy, huy, hky]

omit [T2Space F] [ConnectedSpace F] in
/-- An orientation preserving diffeomorphism keeps the frames of two curves at a common point. -/
theorem isPositivePair_mapDiffeomorph_iff {o : ManifoldOrientation (𝓡 2) F}
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsOrientationPreserving o o φ) {a b : SimpleClosedCurve (𝓡 2) F}
    {s t : ℝ} {p : F} (hs : a s = p) (ht : b t = p) :
    IsPositivePair o (φ p) ((a.mapDiffeomorph φ).velocity s) ((b.mapDiffeomorph φ).velocity t) ↔
      IsPositivePair o p (a.velocity s) (b.velocity t) := by
  have hv : ∀ (c : SimpleClosedCurve (𝓡 2) F) u, (c.mapDiffeomorph φ).velocity u =
      differential (𝓡 2) (𝓡 2) φ (c u) (c.velocity u) := fun c u =>
    velocity_of_map (fun _ => rfl) (φ.mdifferentiable (by simp) _)
  rw [IsPositivePair, IsPositivePair, hv, hv, hs, ht]
  obtain ⟨e, he⟩ := hφ p
  rw [he]
  refine iff_of_eq (congrArg _ (funext fun r => ?_))
  simp only [frameMap, comp_apply]
  rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
    Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
  generalize Fin.cast finrank_euclideanSpace_fin r = u
  fin_cases u <;> rfl

/-- **The half turn.**  Two curves that cross once are each run backwards by an orientation
preserving diffeomorphism which moves no point outside a connected open set about them. -/
theorem exists_halfTurn (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (hc : IsPreconnected U) {a b : SimpleClosedCurve (𝓡 2) F} (h : a.MeetsOnce b)
    (ha : a.range ⊆ U) (hb : b.range ⊆ U) :
    ∃ (ρ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (f : ℝ → ℝ), o.Preserves o ρ ∧ EqOn ρ id Uᶜ ∧
      ρ '' a.range = a.range ∧ ρ '' b.range = b.range ∧ Continuous f ∧ StrictAnti f ∧
      ∀ t, ρ (a t) = a (f t) := by
  obtain ⟨k, hk, hkU, hka, hkb⟩ :=
    exists_preserves_carry_pair_of_isPreconnected o hU hc h h.symm ha hb hb ha
  obtain ⟨f, R, hf, hfd, -, hf0, hfR, -⟩ := exists_reparam
    (((a.range_mapDiffeomorph k).trans hka).le)
  obtain ⟨g, S, hg, hgd, -, hg0, hgS, -⟩ := exists_reparam
    (((b.range_mapDiffeomorph k).trans hkb).le)
  have hf' : ∀ t, k (a t) = b (f t) := fun t => (hf t).symm
  have hg' : ∀ t, k (b t) = a (g t) := fun t => (hg t).symm
  -- the crossing is fixed
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h.2
  obtain ⟨⟨s, hs⟩, t, ht⟩ : p ∈ a.range ∩ b.range := hp ▸ rfl
  have hkp : k p = p := by
    have : k p ∈ a.range ∩ b.range := ⟨by rw [← ht, hg']; exact ⟨_, rfl⟩,
      by rw [← hs, hf']; exact ⟨_, rfl⟩⟩
    rwa [hp] at this
  have hfv : (a.mapDiffeomorph k).velocity s = deriv f s • b.velocity t := by
    obtain ⟨m, hm⟩ := b.injective_mod t (f s) (by rw [ht, ← hf', hs, hkp])
    rw [velocity_of_comp hfd hf, hm, b.velocity_add_int]
  have hgv : (b.mapDiffeomorph k).velocity t = deriv g t • a.velocity s := by
    obtain ⟨m, hm⟩ := a.injective_mod s (g t) (by rw [hs, ← hg', ht, hkp])
    rw [velocity_of_comp hgd hg, hm, a.velocity_add_int]
  have hspan := h.1 s t (hs.trans ht.symm)
  -- one of the two curves is reversed
  have hRS : R = !S := by
    have h₁ := isPositivePair_mapDiffeomorph_iff ((o.preserves_toOther_iff o k).2 hk) hs ht
    rw [hkp, hfv, hgv, IsPositivePair, isPositiveFrame_pair_smul_iff (by rwa [pair_comm])
      (hf0 s).1 (hg0 t).1] at h₁
    have h₂ := isPositivePair_swap o.toOther p hspan
    rw [IsPositivePair] at h₂
    rw [h₂] at h₁
    have hle : ¬0 < deriv f s * deriv g t := by tauto
    obtain ⟨hf1, hf2⟩ := hf0 s
    obtain ⟨hg1, hg2⟩ := hg0 t
    rcases hf1.lt_or_gt with h3 | h3 <;> rcases hg1.lt_or_gt with h4 | h4
    · exact absurd (mul_pos_of_neg_of_neg h3 h4) hle
    · rw [hf2.2 h3, eq_comm, Bool.not_eq_true', ← Bool.not_eq_true, hg2]
      exact h4.le.not_gt
    · rw [hg2.2 h4, Bool.not_true, ← Bool.not_eq_true, hf2]
      exact h3.le.not_gt
    · exact absurd (mul_pos h3 h4) hle
  have hkd := k.mdifferentiable (by simp)
  refine ⟨k.trans k, g ∘ f, hk.comp hk hkd hkd, fun z hz => ?_, ?_, ?_,
    hgd.continuous.comp hfd.continuous, fun x y hxy => ?_, fun x => ?_⟩
  · show k (k z) = z
    rw [hkU hz, id, hkU hz, id]
  · show (k ∘ k) '' a.range = a.range
    rw [image_comp, hka, hkb]
  · show (k ∘ k) '' b.range = b.range
    rw [image_comp, hkb, hka]
  · rw [comp_apply, comp_apply, hgS, hfR, hfR, hRS]
    cases S <;> simpa using hxy
  · show k (k (a x)) = a (g (f x))
    rw [hf', hg']

end HandleCalculus

end
