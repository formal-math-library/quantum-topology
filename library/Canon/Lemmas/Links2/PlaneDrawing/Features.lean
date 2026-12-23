import Canon.Published2.PlaneDrawing.Morse
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The heights of the features of a drawing

The features of a drawing are the extrema of the height along the strands, the crossings and the
vertices.  So that distinct features have different heights is one condition for each two of these
kinds.  In a drawing in general position the extrema are the critical points of the height.

## Main results

* `Published2.PlaneDrawing.IsGeneric.of_heights`: a drawing with these conditions is in general
  position.
* `Published2.PlaneDrawing.isGeneric_iff_of_regular`: the case without extrema and crossings.
-/

open Function Set
open scoped ContDiff Topology

namespace Published2.PlaneDrawing

variable {ι ν : Type*} {K : ι → Set ℝ} {c : ι → ℝ → ℝ × ℝ} {v : ν → Set (ℝ × ℝ)}

/-- Two pairs of points of the strands are equal as features exactly when they are equal. -/
theorem inl_pair_eq_iff {a a' b b' : ι × ℝ} :
    ({.inl a, .inl a'} : Set (ι × ℝ ⊕ ν)) = {.inl b, .inl b'} ↔ ({a, a'} : Set _) = {b, b'} := by
  rw [← image_pair, ← image_pair, Sum.inl_injective.image_injective.eq_iff]

/-- The derivative of the height is the height of the velocity. -/
theorem deriv_height {f : ℝ → ℝ × ℝ} {s : ℝ} (hf : ContDiffAt ℝ ∞ f s) :
    (deriv fun r => (f r).2) =ᶠ[𝓝 s] fun r => (deriv f r).2 := by
  have h1 : ContDiffAt ℝ 1 f s := hf.of_le (by simp)
  filter_upwards [h1.eventually (by simp)] with r hr
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
    (hr.differentiableAt one_ne_zero).hasDerivAt).deriv

namespace IsGeneric

variable (h : IsGeneric K c v) {a a' b b' : ι × ℝ}

include h

theorem contDiffAt (i : ι) (s : ℝ) (hs : s ∈ K i) : ContDiffAt ℝ ∞ (c i) s := h.1 i s hs

theorem immersed : IsImmersed K c := h.2.1

/-- The critical points of the height are nondegenerate. -/
theorem nondegenerate (i : ι) (s : ℝ) (hs : s ∈ K i) (h0 : (deriv (c i) s).2 = 0) :
    deriv (fun r => (deriv (c i) r).2) s ≠ 0 := by
  have h1 := deriv_height (h.contDiffAt i s hs)
  exact h1.deriv_eq ▸ h.2.2.1 i s hs (h1.eq_of_nhds.trans h0)

theorem transverse (a b : ι × ℝ) (hab : IsDoublePoint K c a b) (hv : ∀ j, c a.1 a.2 ∉ v j) :
    LinearIndependent ℝ ![deriv (c a.1) a.2, deriv (c b.1) b.2] := h.2.2.2.1 a b hab hv

/-- The critical points of the height are features. -/
theorem isFeature_critical (ha : a.2 ∈ K a.1) (ha0 : (deriv (c a.1) a.2).2 = 0) :
    IsFeature K c v {.inl a} := by
  have h0 : deriv (fun r => (c a.1 r).2) a.2 = 0 :=
    (deriv_height (h.contDiffAt _ _ ha)).eq_of_nhds.trans ha0
  have hc : ContinuousAt (fun r => (c a.1 r).2) a.2 := (h.contDiffAt _ _ ha).continuousAt.snd
  refine .inl ⟨a, ha, ?_, rfl⟩
  rcases lt_or_gt_of_ne (h.2.2.1 _ _ ha h0) with h1 | h1
  exacts [.inr (isLocalMax_of_deriv_deriv_neg h1 h0 hc),
    .inl (isLocalMin_of_deriv_deriv_pos h1 h0 hc)]

/-- Two critical points of one height are equal. -/
theorem eq_of_critical (ha : a.2 ∈ K a.1) (ha0 : (deriv (c a.1) a.2).2 = 0) (hb : b.2 ∈ K b.1)
    (hb0 : (deriv (c b.1) b.2).2 = 0) (he : (c a.1 a.2).2 = (c b.1 b.2).2) : a = b :=
  Sum.inl_injective (singleton_injective (h.2.2.2.2 _ _ (h.isFeature_critical ha ha0)
    (h.isFeature_critical hb hb0) _ rfl _ rfl _ rfl _ rfl he))

/-- No critical point has the height of a crossing. -/
theorem critical_ne_double (ha : a.2 ∈ K a.1) (ha0 : (deriv (c a.1) a.2).2 = 0)
    (hb : IsDoublePoint K c b b') (hv : ∀ j, c b.1 b.2 ∉ v j) :
    (c a.1 a.2).2 ≠ (c b.1 b.2).2 := fun he => by
  have h1 := h.2.2.2.2 _ _ (h.isFeature_critical ha ha0) (.inr (.inl ⟨b, b', hb, hv, rfl⟩)) _ rfl _
    (.inl rfl) _ rfl _ rfl he
  have h2 : (.inl b : ι × ℝ ⊕ ν) = .inl a := h1.symm.subset (.inl rfl)
  have h3 : (.inl b' : ι × ℝ ⊕ ν) = .inl a := h1.symm.subset (.inr rfl)
  exact hb.2.2.1 (Sum.inl_injective (h2.trans h3.symm))

/-- Two crossings of one height are equal. -/
theorem pair_eq_pair (ha : IsDoublePoint K c a a') (hav : ∀ j, c a.1 a.2 ∉ v j)
    (hb : IsDoublePoint K c b b') (hbv : ∀ j, c b.1 b.2 ∉ v j)
    (he : (c a.1 a.2).2 = (c b.1 b.2).2) : ({a, a'} : Set (ι × ℝ)) = {b, b'} :=
  inl_pair_eq_iff.1 (h.2.2.2.2 _ _ (.inr (.inl ⟨a, a', ha, hav, rfl⟩))
    (.inr (.inl ⟨b, b', hb, hbv, rfl⟩)) _ (.inl rfl) _ (.inl rfl) _ rfl _ rfl he)

/-- Distinct vertices have no height in common. -/
theorem eq_of_vertex {j j' : ν} {p q : ℝ × ℝ} (hp : p ∈ v j) (hq : q ∈ v j') (he : p.2 = q.2) :
    j = j' :=
  Sum.inr_injective (singleton_injective (h.2.2.2.2 _ _ (.inr (.inr ⟨j, rfl⟩))
    (.inr (.inr ⟨j', rfl⟩)) _ rfl _ rfl p hp q hq he))

/-- No critical point has the height of a vertex. -/
theorem critical_ne_vertex (ha : a.2 ∈ K a.1) (ha0 : (deriv (c a.1) a.2).2 = 0) {j : ν}
    {p : ℝ × ℝ} (hp : p ∈ v j) : (c a.1 a.2).2 ≠ p.2 := fun he =>
  Sum.inl_ne_inr (singleton_injective (h.2.2.2.2 _ _ (h.isFeature_critical ha ha0)
    (.inr (.inr ⟨j, rfl⟩)) _ rfl _ rfl _ rfl p hp he))

/-- No crossing has the height of a vertex. -/
theorem double_ne_vertex (ha : IsDoublePoint K c a a') (hav : ∀ j, c a.1 a.2 ∉ v j) {j : ν}
    {p : ℝ × ℝ} (hp : p ∈ v j) : (c a.1 a.2).2 ≠ p.2 := fun he =>
  Sum.inl_ne_inr (show (.inl a : ι × ℝ ⊕ ν) = .inr j from
    (h.2.2.2.2 _ _ (.inr (.inl ⟨a, a', ha, hav, rfl⟩)) (.inr (.inr ⟨j, rfl⟩)) _ (.inl rfl) _ rfl _
      rfl p hp he).subset (.inl rfl))

omit h in
/-- **Heights of the features.**  A smooth immersed drawing with nondegenerate extrema and
transversal crossings is in general position when the critical points, the crossings and the
vertices have different heights. -/
theorem of_heights (hs : ∀ i, ∀ s ∈ K i, ContDiffAt ℝ ∞ (c i) s) (himm : IsImmersed K c)
    (hnd : ∀ i, ∀ s ∈ K i, (deriv (c i) s).2 = 0 → deriv (fun r => (deriv (c i) r).2) s ≠ 0)
    (htr : ∀ a b, IsDoublePoint K c a b → (∀ j, c a.1 a.2 ∉ v j) →
      LinearIndependent ℝ ![deriv (c a.1) a.2, deriv (c b.1) b.2])
    (hcc : ∀ a b : ι × ℝ, a.2 ∈ K a.1 → (deriv (c a.1) a.2).2 = 0 → b.2 ∈ K b.1 →
      (deriv (c b.1) b.2).2 = 0 → (c a.1 a.2).2 = (c b.1 b.2).2 → a = b)
    (hcd : ∀ a b b' : ι × ℝ, a.2 ∈ K a.1 → (deriv (c a.1) a.2).2 = 0 →
      IsDoublePoint K c b b' → (∀ j, c b.1 b.2 ∉ v j) → (c a.1 a.2).2 ≠ (c b.1 b.2).2)
    (hdd : ∀ a a' b b', IsDoublePoint K c a a' → (∀ j, c a.1 a.2 ∉ v j) →
      IsDoublePoint K c b b' → (∀ j, c b.1 b.2 ∉ v j) →
        (c a.1 a.2).2 = (c b.1 b.2).2 → ({a, a'} : Set (ι × ℝ)) = {b, b'})
    (hv : ∀ j j', ∀ p ∈ v j, ∀ q ∈ v j', p.2 = q.2 → j = j')
    (hcv : ∀ a : ι × ℝ, a.2 ∈ K a.1 → (deriv (c a.1) a.2).2 = 0 → ∀ j, ∀ p ∈ v j,
      (c a.1 a.2).2 ≠ p.2)
    (hdv : ∀ a b, IsDoublePoint K c a b → (∀ j, c a.1 a.2 ∉ v j) → ∀ j, ∀ p ∈ v j,
      (c a.1 a.2).2 ≠ p.2) : IsGeneric K c v := by
  refine ⟨hs, himm, fun i s hs' h0 => ?_, htr, ?_⟩
  · have h1 := deriv_height (hs i s hs')
    exact h1.deriv_eq.trans_ne (hnd i s hs' (h1.eq_of_nhds.symm.trans h0))
  have he : ∀ {a : ι × ℝ}, a.2 ∈ K a.1 → IsLocalExtr (fun s => (c a.1 s).2) a.2 →
      (deriv (c a.1) a.2).2 = 0 := fun {a} ha h0 =>
    (deriv_height (hs _ _ ha)).eq_of_nhds.symm.trans h0.deriv_eq_zero
  have hp' : ∀ {a a' : ι × ℝ}, IsDoublePoint K c a a' →
      ∀ x ∈ ({.inl a, .inl a'} : Set (ι × ℝ ⊕ ν)), ∀ p ∈ Sum.elim (fun a => {c a.1 a.2}) v x,
        p.2 = (c a.1 a.2).2 := by
    rintro a a' ha _ (rfl | rfl) p rfl
    exacts [rfl, congrArg Prod.snd ha.2.2.2.symm]
  rintro _ _ (⟨a, ha, ha0, rfl⟩ | ⟨a, a', ha, hav, rfl⟩ | ⟨j, rfl⟩)
    (⟨b, hb, hb0, rfl⟩ | ⟨b, b', hb, hbv, rfl⟩ | ⟨j', rfl⟩) x hx y hy p hpx q hqy hpq
  · obtain rfl := hx
    obtain rfl := hy
    obtain rfl := hpx
    obtain rfl := hqy
    rw [hcc a b ha (he ha ha0) hb (he hb hb0) hpq]
  · obtain rfl := hx
    obtain rfl := hpx
    exact absurd (hpq.trans (hp' hb y hy q hqy)) (hcd a b b' ha (he ha ha0) hb hbv)
  · obtain rfl := hx
    obtain rfl := hy
    obtain rfl := hpx
    exact absurd hpq (hcv a ha (he ha ha0) j' q hqy)
  · obtain rfl := hy
    obtain rfl := hqy
    exact absurd (hpq.symm.trans (hp' ha x hx p hpx)) (hcd b a a' hb (he hb hb0) ha hav)
  · exact inl_pair_eq_iff.2 (hdd a a' b b' ha hav hb hbv
      ((hp' ha x hx p hpx).symm.trans (hpq.trans (hp' hb y hy q hqy))))
  · obtain rfl := hy
    exact absurd ((hp' ha x hx p hpx).symm.trans hpq) (hdv a a' ha hav j' q hqy)
  · obtain rfl := hx
    obtain rfl := hy
    obtain rfl := hqy
    exact absurd hpq.symm (hcv b hb (he hb hb0) j p hpx)
  · obtain rfl := hx
    exact absurd ((hp' hb y hy q hqy).symm.trans hpq.symm) (hdv b b' hb hbv j p hpx)
  · obtain rfl := hx
    obtain rfl := hy
    rw [hv j j' p hpx q hqy hpq]

end IsGeneric

/-- A smooth drawing in which the height has no critical points and the strands meet in vertices
only is in general position exactly when the vertices have no heights in common. -/
theorem isGeneric_iff_of_regular (hs : ∀ i, ∀ s ∈ K i, ContDiffAt ℝ ∞ (c i) s)
    (hc : ∀ i, ∀ s ∈ K i, (deriv (c i) s).2 ≠ 0)
    (hd : ∀ a b, IsDoublePoint K c a b → ∃ j, c a.1 a.2 ∈ v j) :
    IsGeneric K c v ↔ ∀ j j', ∀ p ∈ v j, ∀ q ∈ v j', p.2 = q.2 → j = j' := by
  have hd' : ∀ a b, IsDoublePoint K c a b → ¬ ∀ j, c a.1 a.2 ∉ v j := fun a b hab h =>
    (hd a b hab).elim h
  exact ⟨fun h _ _ _ hp _ => h.eq_of_vertex hp, fun h =>
    .of_heights hs (fun i s hs' h => hc i s hs' (congrArg Prod.snd h))
      (fun i s hs' h => absurd h (hc i s hs')) (fun a b hab h => absurd h (hd' a b hab))
      (fun a _ ha h => absurd h (hc _ _ ha)) (fun a _ _ ha h => absurd h (hc _ _ ha))
      (fun a a' _ _ ha h => absurd h (hd' a a' ha)) h (fun a ha h => absurd h (hc _ _ ha))
      fun a b hab h => absurd h (hd' a b hab)⟩

end Published2.PlaneDrawing
