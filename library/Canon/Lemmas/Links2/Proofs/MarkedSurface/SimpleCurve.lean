/-
Simple curves of the proofs as official curves without crossings.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Curves
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Multicurve
import Canon.Published2.MarkedSurface.Crossingless

/-!
# Simple curves

The proofs call a curve of a marked surface simple if it is smooth, does not meet itself inside and
runs in the interior of the surface.  Apart from the last condition these are the official curves
that are crossingless, each as a multicurve with one member.

## Main definition and result

* `Published2.Links.MarkedSurface.simpleCurve`: a simple curve as an official curve.
* `Published2.Links.MarkedSurface.isSimpleCurve_iff`: the two notions agree.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon.MarkedSurface (IsSimpleCurve paramDomain innerDomain)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

attribute [local instance] finrank_plane

variable {S : Canon.MarkedSurface} {a : Bool} {γ : ℝ → S.carrier}

/-- The parameters of an official curve. -/
theorem domain_not_eq (a : Bool) : MarkedCurve.domain (!a) = paramDomain a := by
  cases a <;> simp [MarkedCurve.domain, paramDomain]

/-- A simple curve with no marked point inside, as an official curve. -/
def simpleCurve (h : IsSimpleCurve S a γ) (hm : ∀ t ∈ innerDomain a, γ t ∉ S.marked) :
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
  ⟨(!a, extended a γ), by
    have heq : ∀ t ∈ paramDomain a, extended a γ t = γ t := fun t ht => extended_apply ht
    refine ⟨fun ha => ?_, fun ha t => ?_, ?_, ?_, fun ha => ?_, fun t ht => ?_⟩
    · obtain rfl : a = false := by simpa using ha
      exact h.periodic rfl
    · obtain rfl : a = true := by simpa using ha
      simp [extended]
    · rw [domain_not_eq]
      exact h.contMDiffOn.congr heq
    · rw [domain_not_eq]
      intro t ht h0
      refine h.velocity_ne t ht ?_
      rw [Canon.MarkedSurface.curveVelocityWithin, ← mfderivWithin_congr_of_mem heq ht]
      exact congrArg (fun f => f (1 : ℝ)) h0
    · obtain rfl : a = true := by simpa using ha
      have hend : ∀ b, extended true γ (Canon.MarkedSurface.endParam b) ∈
          (S.marked : Set S.carrier) := fun b => by
        rw [heq _ (Canon.MarkedSurface.endParam_mem_paramDomain b)]
        exact h.end_mem rfl b
      exact ⟨hend false, hend true⟩
    · have ht' : t ∈ innerDomain a := by
        cases a
        · trivial
        · simpa [innerDomain] using ht
      change extended a γ t ∉ _
      rw [heq t (Canon.MarkedSurface.innerDomain_subset _ ht')]
      exact hm t ht'⟩

/-- A multicurve with one member is crossingless if the curve passes only once through every point
that is not marked. -/
theorem isCrossingless_singleton_iff
    {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} :
    Published2.MarkedSurface.IsCrossingless {c} ↔ ∀ s ∈ MarkedCurve.params c.loop,
      ∀ t ∈ MarkedCurve.params c.loop, c.toFun s = c.toFun t → c.toFun s ∉ S.marked → s = t := by
  classical
  have : Subsingleton ({c} : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))) :=
    Fintype.card_le_one_iff_subsingleton.1 (by simp)
  have hx : ∀ x : ({c} : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))),
      x.1 = c := fun x => Multiset.mem_singleton.1 Multiset.coe_mem
  constructor
  · intro h s hs t ht hst hp
    let x : ({c} : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))) :=
      Multiset.mkToType _ c ⟨0, by simp⟩
    exact congrArg Prod.snd (h (c.toFun s) hp (x := (x, s)) ⟨hs, rfl⟩ (y := (x, t)) ⟨ht, hst.symm⟩)
  · rintro h p hp ⟨x, s⟩ ⟨hs, hs'⟩ ⟨y, t⟩ ⟨ht, ht'⟩
    simp only [hx] at hs hs' ht ht'
    exact Prod.ext (Subsingleton.elim x y) (h s hs t ht (hs'.trans ht'.symm) (hs' ▸ hp))

/-- **Simple curves agree** with the official curves without crossings that run in the interior: a
loop or an arc `γ` with no marked point inside is simple exactly if it is an official curve which
is crossingless, as a multicurve with one member, and its inner points are interior points. -/
theorem isSimpleCurve_iff :
    IsSimpleCurve S a γ ∧ (∀ t ∈ innerDomain a, γ t ∉ S.marked) ↔
      ∃ c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier), c.loop = !a ∧
        EqOn c.toFun γ (paramDomain a) ∧ Published2.MarkedSurface.IsCrossingless {c} ∧
          ∀ t ∈ innerDomain a, (𝓡∂ 2).IsInteriorPoint (γ t) := by
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨simpleCurve h hm, rfl, fun t ht => extended_apply ht, ?_, h.interior⟩
    rw [isCrossingless_singleton_iff]
    intro s hs t ht e hp
    change s ∈ MarkedCurve.params (!a) at hs
    change t ∈ MarkedCurve.params (!a) at ht
    change extended a γ s = extended a γ t at e
    change extended a γ s ∉ _ at hp
    have key : ∀ r ∈ MarkedCurve.params (!a), extended a γ r ∉ S.marked →
        r ∈ innerDomain a ∧ r ∈ Ico (0 : ℝ) 1 ∧ extended a γ r = γ r := fun r hr hp => by
      cases a
      · exact ⟨trivial, by simpa [MarkedCurve.params] using hr, rfl⟩
      · have hr' : r ∈ paramDomain true := by
          simpa [MarkedCurve.params, paramDomain] using hr
        have e := extended_apply (c := γ) hr'
        rcases Canon.MarkedSurface.mem_innerDomain_or_eq_endParam hr' with hr | ⟨-, b, rfl⟩
        · exact ⟨hr, Ioo_subset_Ico_self hr, e⟩
        · exact absurd (h.end_mem rfl b) (e ▸ hp)
    obtain ⟨hs, hs', es⟩ := key s hs hp
    obtain ⟨ht, ht', et⟩ := key t ht (e ▸ hp)
    obtain ⟨k, rfl⟩ := h.simple s hs t ht (es.symm.trans (e.trans et))
    have hk : k = 0 := by
      have h3 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs'.1, ht'.2]
      have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs'.2, ht'.1]
      rw [Int.cast_lt] at h3 h4
      omega
    rw [hk, Int.cast_zero, add_zero]
  · rintro ⟨c, hc, hγ, hX, hi⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := c.2
    change c.loop = true → Function.Periodic c.toFun 1 at h1
    change ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (MarkedCurve.domain c.loop) at h3
    change ∀ t ∈ MarkedCurve.domain c.loop, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun
      (MarkedCurve.domain c.loop) t ≠ 0 at h4
    change c.loop = false → c.toFun 0 ∈ (S.marked : Set S.carrier) ∧
      c.toFun 1 ∈ (S.marked : Set S.carrier) at h5
    change ∀ t, (c.loop = true ∨ t ∈ Ioo 0 1) → c.toFun t ∉ (S.marked : Set S.carrier) at h6
    rw [isCrossingless_singleton_iff] at hX
    rw [hc] at h1 h3 h4 h5 h6 hX
    rw [domain_not_eq] at h3 h4
    have hm : ∀ t ∈ innerDomain a, γ t ∉ S.marked := fun t ht => by
      rw [← hγ (Canon.MarkedSurface.innerDomain_subset _ ht)]
      refine h6 t ?_
      cases a
      · exact Or.inl rfl
      · exact Or.inr ht
    refine ⟨⟨?_, h3.congr fun t ht => (hγ ht).symm, fun t ht h0 => h4 t ht ?_, ?_, hi, ?_⟩, hm⟩
    · rintro rfl
      exact (funext fun t => hγ trivial : c.toFun = γ) ▸ h1 rfl
    · rw [mfderivWithin_congr_of_mem hγ ht]
      exact ContinuousLinearMap.ext_ring h0
    · rintro rfl b
      rw [← hγ (Canon.MarkedSurface.endParam_mem_paramDomain b)]
      cases b
      · exact (h5 rfl).1
      · exact (h5 rfl).2
    · intro s hs t ht e
      have hs' := hm s hs
      rw [← hγ (Canon.MarkedSurface.innerDomain_subset _ hs)] at e hs'
      rw [← hγ (Canon.MarkedSurface.innerDomain_subset _ ht)] at e
      cases a
      · have hp : ∀ r : ℝ, c.toFun (Int.fract r) = c.toFun r := fun r => by
          have := (h1 rfl).int_mul (-⌊r⌋) r
          rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg] at this
        have hI : ∀ r : ℝ, Int.fract r ∈ MarkedCurve.params (!false) := fun r => by
          simpa [MarkedCurve.params] using Int.fract_lt_one r
        have h := hX _ (hI s) _ (hI t) ((hp s).trans (e.trans (hp t).symm)) (hp s ▸ hs')
        refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
        rw [Int.fract, Int.fract] at h
        push_cast
        linarith
      · have hI : ∀ r ∈ innerDomain true, r ∈ MarkedCurve.params (!true) := fun r hr => by
          simpa [MarkedCurve.params] using Ioo_subset_Icc_self hr
        exact ⟨0, by rw [hX s (hI s hs) t (hI t ht) e hs', Int.cast_zero, add_zero]⟩

end Published2.Links.MarkedSurface
