/-
Families of disjoint simple curves on a marked surface and the official crossingless multicurves.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Shear
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SimpleCurve

/-!
# Families of disjoint simple curves

The proofs about bracelets use finite families of simple curves on a marked surface that are
disjoint away from the marked points.  These are the official multicurves without crossings whose
curves touch the boundary at marked points only.

## Main results

* `Published2.Links.MarkedSurface.isCrossingless_family_iff`: the crossings of a family of curves.
* `Published2.Links.MarkedSurface.isSimpleFamily_iff`: the comparison.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon.MarkedSurface (paramDomain innerDomain IsSimpleFamily IsSimpleCurve)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

attribute [local instance] finrank_plane

variable {S : Canon.MarkedSurface} {k : ℕ}

/-- **Crossings of a family.**  A family of official curves is crossingless as a multicurve when a
point outside the marked points lies on one of its curves only, at one parameter only. -/
theorem isCrossingless_family_iff
    {c : Fin k → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} :
    Published2.MarkedSurface.IsCrossingless (Finset.univ.val.map c) ↔
      ∀ p ∉ S.marked, ∀ i, ∀ s ∈ MarkedCurve.params (c i).loop, (c i).toFun s = p →
        ∀ j, ∀ t ∈ MarkedCurve.params (c j).loop, (c j).toFun t = p → i = j ∧ s = t := by
  classical
  let e : Fin k ≃ (Finset.univ.val.map c : Multiset _) :=
    (Equiv.ofBijective (fun i => Multiset.mkToType (Finset.univ.val : Multiset (Fin k)) i
      ⟨0, Multiset.count_pos.2 (Finset.mem_univ i)⟩)
      ⟨fun _ _ h => congrArg Sigma.fst h, fun ⟨i, k, hk⟩ => ⟨i, by
        obtain rfl : k = 0 :=
          Nat.lt_one_iff.1 (hk.trans_le (Multiset.nodup_iff_count_le_one.1 Finset.univ.nodup i))
        rfl⟩⟩).trans (Multiset.mapEquiv _ c)
  have he : ∀ i, (e i).1 = c i := fun i => Multiset.mapEquiv_apply _ _ _
  have hmem : ∀ i s p, (e i, s) ∈ multicurveStrands (Finset.univ.val.map c) p ↔
      s ∈ MarkedCurve.params (c i).loop ∧ (c i).toFun s = p := fun i s p => by
    rw [← he]
    rfl
  constructor
  · intro h p hp i s hs hsp j t ht htp
    have := h p hp ((hmem i s p).2 ⟨hs, hsp⟩) ((hmem j t p).2 ⟨ht, htp⟩)
    exact ⟨e.injective (congrArg Prod.fst this), congrArg Prod.snd this⟩
  · rintro h p hp ⟨x, s⟩ hs ⟨y, t⟩ ht
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [hmem] at hs ht
    obtain ⟨rfl, rfl⟩ := h p hp i s hs.1 hs.2 j t ht.1 ht.2
    rfl

/-- **Simple families.**  On a surface whose marked points lie on the boundary, a family of curves
is a family of disjoint simple curves in the sense of the proofs exactly when its curves, at their
parameters, are those of a crossingless official multicurve and no inner point of a curve lies on
the boundary. -/
theorem isSimpleFamily_iff (hS : S.BoundaryMarked) {a : Fin k → Bool}
    {γ : Fin k → ℝ → S.carrier} :
    IsSimpleFamily S a γ ↔
      (∃ c : Fin k → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier),
        (∀ i, (c i).loop = !a i ∧ EqOn (c i).toFun (γ i) (paramDomain (a i))) ∧
          Published2.MarkedSurface.IsCrossingless (Finset.univ.val.map c)) ∧
      ∀ i, ∀ t ∈ innerDomain (a i), (𝓡∂ 2).IsInteriorPoint (γ i t) := by
  have hparams : ∀ a, MarkedCurve.params (!a) ⊆ paramDomain a := fun a => by
    cases a <;> simp [MarkedCurve.params, paramDomain]
  constructor
  · intro h
    let c : Fin k → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) := fun i =>
      simpleCurve (h.curve i) fun t ht => (h.curve i).notMem_marked hS ht
    have hc : ∀ i, (c i).loop = !a i ∧ EqOn (c i).toFun (γ i) (paramDomain (a i)) := fun i =>
      ⟨rfl, fun t ht => extended_apply ht⟩
    refine ⟨⟨c, hc, isCrossingless_family_iff.2 fun p hp i s hs hsp j t ht htp => ?_⟩,
      fun i => (h.curve i).interior⟩
    have hin : ∀ i, ∀ s ∈ MarkedCurve.params (c i).loop, (c i).toFun s = p →
        s ∈ innerDomain (a i) ∧ γ i s = p := fun i s hs hsp => by
      rw [(hc i).1] at hs
      rw [(hc i).2 (hparams _ hs)] at hsp
      refine ⟨(Canon.MarkedSurface.mem_innerDomain_or_eq_endParam (hparams _ hs)).resolve_right ?_,
        hsp⟩
      rintro ⟨hi, b, rfl⟩
      exact hp (hsp ▸ (h.curve i).end_mem hi b)
    obtain ⟨hs1, hs2⟩ := hin i s hs hsp
    obtain ⟨ht1, ht2⟩ := hin j t ht htp
    obtain rfl := h.disjoint i j s hs1 t ht1 (hs2.trans ht2.symm)
    obtain ⟨n, hn⟩ := (h.curve i).simple s hs1 t ht1 (hs2.trans ht2.symm)
    have hico : ∀ u ∈ MarkedCurve.params (c i).loop, u ∈ innerDomain (a i) → u ∈ Ico (0 : ℝ) 1 := by
      intro u hu hu'
      rw [(hc i).1] at hu
      cases hi : a i
      · simpa [hi, MarkedCurve.params] using hu
      · rw [hi] at hu'
        exact Ioo_subset_Ico_self hu'
    have h1 := hico s hs hs1
    have h2 := hico t ht ht1
    have h3 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have h4 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [h1.2, h2.1]
    rw [Int.cast_lt] at h3 h4
    obtain rfl : n = 0 := by omega
    exact ⟨rfl, by simpa using hn.symm⟩
  · rintro ⟨⟨c, hc, h⟩, hint⟩
    rw [isCrossingless_family_iff] at h
    -- an inner point lies on one curve at one parameter, up to periods
    have hinner : ∀ i, ∀ s ∈ innerDomain (a i), γ i s ∉ S.marked ∧
        ∃ n : ℤ, s + n ∈ MarkedCurve.params (c i).loop ∧ (c i).toFun (s + n) = γ i s := by
      intro i s hs
      have hs' := Canon.MarkedSurface.innerDomain_subset _ hs
      rw [← (hc i).2 hs', (hc i).1]
      cases hi : a i
      · refine ⟨(c i).2.2.2.2.2.2 s (.inl ((hc i).1.trans (by rw [hi]; rfl))), -⌊s⌋, ?_, ?_⟩
        · rw [Int.cast_neg, ← sub_eq_add_neg]
          exact ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
        · have hp : Function.Periodic (c i).toFun 1 := (c i).2.1 ((hc i).1.trans (by rw [hi]; rfl))
          simpa using hp.int_mul (-⌊s⌋) s
      · rw [hi] at hs
        have hs'' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
        exact ⟨(c i).2.2.2.2.2.2 s (.inr hs), 0, by simpa [MarkedCurve.params] using hs'', by simp⟩
    have key : ∀ i, ∀ s ∈ innerDomain (a i), ∀ j, ∀ t ∈ innerDomain (a j), γ i s = γ j t →
        i = j ∧ ∃ n : ℤ, t = s + n := by
      intro i s hs j t ht e
      obtain ⟨hp, m, hm, hm'⟩ := hinner i s hs
      obtain ⟨-, n, hn, hn'⟩ := hinner j t ht
      obtain ⟨rfl, h'⟩ := h _ hp i _ hm hm' j _ hn (hn'.trans e.symm)
      exact ⟨rfl, m - n, by push_cast; linarith⟩
    refine ⟨fun i => ⟨fun hi => ?_, ?_, ?_, ?_, hint i, fun s hs t ht e => (key i s hs i t ht e).2⟩,
      fun i j s hs t ht e => (key i s hs j t ht e).1⟩
    · have hp : Function.Periodic (c i).toFun 1 := (c i).2.1 ((hc i).1.trans (by rw [hi]; rfl))
      have hu : ∀ t, (c i).toFun t = γ i t := fun t => (hc i).2 (by rw [hi]; exact mem_univ t)
      exact fun t => by rw [← hu, ← hu, hp]
    · have := (c i).2.2.2.1
      rw [show (c i).1.1 = !a i from (hc i).1, domain_not_eq] at this
      exact this.congr fun t ht => ((hc i).2 ht).symm
    · intro t ht h0
      have := (c i).2.2.2.2.1
      rw [show (c i).1.1 = !a i from (hc i).1, domain_not_eq] at this
      refine this t ht (ContinuousLinearMap.ext_ring ?_)
      rw [Canon.MarkedSurface.curveVelocityWithin,
        ← mfderivWithin_congr_of_mem (fun t ht => (hc i).2 ht) ht] at h0
      exact h0
    · intro hi b
      have := (c i).2.2.2.2.2.1 ((hc i).1.trans (by rw [hi]; rfl))
      rw [← (hc i).2 (hi ▸ Canon.MarkedSurface.endParam_mem_paramDomain b)]
      cases b
      exacts [this.1, this.2]

end Published2.Links.MarkedSurface
