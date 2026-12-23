/-
The part of a generic closed curve between the two passages through a double point.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.Bend
import Canon.Lemmas.FurtherNotions.LoopClass.CornerChart
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The two parts of a closed curve at a double point

A generic closed curve that passes through a double point at the parameters `s < t` is divided
there into two closed curves.  Each has a corner at the double point; when the corner is rounded
off, a generic closed curve is left.

* `FurtherNotions.LoopClass.continuous_wrap`: the periodic extension of a path with equal ends.
* `FurtherNotions.LoopClass.IsGenericLoop.transfer`: a closed curve that locally runs along a generic
  closed curve, except in a closed set in which it is injective, is generic.
* `FurtherNotions.LoopClass.IsGenericLoop.subloop`: one of the two parts with its corner rounded off.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

variable {S : Type*} [TopologicalSpace S]

/-! ### Periodic extensions -/

/-- The periodic extension of a path with equal ends is continuous. -/
theorem continuous_wrap {f : ℝ → S} {a L : ℝ} (hL : 0 < L) (hf : ContinuousOn f (Icc a (a + L)))
    (hfa : f a = f (a + L)) : Continuous fun u => f (toIcoMod hL a u) := by
  have : Fact (0 < L) := ⟨hL⟩
  have h1 := (AddCircle.liftIco_continuous hfa hf).comp (AddCircle.continuous_mk' L)
  refine h1.congr fun u => ?_
  have h2 : ((toIcoMod hL a u : ℝ) : AddCircle L) = (u : AddCircle L) := by
    rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
  change AddCircle.liftIco L a f (u : AddCircle L) = _
  rw [← h2, AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico hL a u)]

/-- Away from the ends of the interval, the parameter reduced to an interval moves with the
parameter. -/
theorem eventually_toIcoMod {a L u : ℝ} (hL : 0 < L) (hu : a < toIcoMod hL a u) :
    ∀ᶠ y in 𝓝 u, toIcoMod hL a y = toIcoMod hL a u + (y - u) := by
  have h1 := (toIcoMod_mem_Ico hL a u).2
  have h2 : ∀ᶠ y in 𝓝 u, toIcoMod hL a u + (y - u) ∈ Ioo a (a + L) := by
    have h3 : ContinuousAt (fun y => toIcoMod hL a u + (y - u)) u := by fun_prop
    exact h3.eventually_mem (by simpa using Ioo_mem_nhds hu h1)
  filter_upwards [h2] with y hy
  refine (toIcoMod_eq_iff hL).2 ⟨⟨hy.1.le, hy.2⟩, toIcoDiv hL a u, ?_⟩
  have h3 := toIcoMod_add_toIcoDiv_zsmul hL a u
  linarith

/-! ### Closed curves that run along a generic one -/

/-- A closed curve `c'` that runs along a generic closed curve `c`, except in a set `Q` in which
it is injective, is generic. -/
theorem IsGenericLoop.transfer {c c' : ℝ → S} {T T' : ℝ} (h : IsGenericLoop c T) (hT' : 0 < T')
    (hc' : Continuous c') (hp : Function.Periodic c' T') {Q : Set S} {φ ε : ℝ → ℝ}
    (hloc : ∀ u, c' u ∉ Q → ∀ᶠ y in 𝓝 u, c' y = c (φ u + ε u * (y - u)))
    (hcong : ∀ u v, c' u ∉ Q → c' v ∉ Q → Congruent T (φ u) (φ v) → Congruent T' u v)
    (hQ : ∀ u v, c' u ∈ Q → c' u = c' v → Congruent T' u v) : IsGenericLoop c' T' := by
  have happ : ∀ u, c' u ∉ Q → c' u = c (φ u) := fun u hu => by
    simpa using (hloc u hu).self_of_nhds
  have htend : ∀ u, Filter.Tendsto (fun y => φ u + ε u * (y - u)) (𝓝 u) (𝓝 (φ u)) := fun u => by
    have h1 : Continuous fun y => φ u + ε u * (y - u) := by fun_prop
    simpa using h1.tendsto u
  refine ⟨hT', hc', hp, fun s t hst hn => ?_, h.finite.subset ?_⟩
  · have hs : c' s ∉ Q := fun h1 => hn (hQ s t h1 hst)
    have ht : c' t ∉ Q := hst ▸ hs
    have h1 : c (φ s) = c (φ t) := by rw [← happ s hs, ← happ t ht, hst]
    obtain ⟨h2, e, he, he0, him, hre⟩ := h.double _ _ h1 fun h2 => hn (hcong s t hs ht h2)
    refine ⟨fun u hu => ?_, e, ?_, ?_, ?_, ?_⟩
    · have hu' : c' u ∉ Q := hu ▸ hs
      exact (h2 (φ u) (by rw [← happ u hu', hu, happ s hs])).imp (hcong u s hu' hs)
        (hcong u t hu' ht)
    · rwa [happ s hs]
    · rw [happ s hs, he0]
    · filter_upwards [hloc s hs, (htend s).eventually him] with y hy hy'
      rw [hy, hy']
    · filter_upwards [hloc t ht, (htend t).eventually hre] with y hy hy'
      rw [hy, hy']
  · rintro p ⟨s, t, rfl, hst, hn⟩
    have hs : c' s ∉ Q := fun h1 => hn (hQ s t h1 hst.symm)
    have ht : c' t ∉ Q := hst ▸ hs
    exact ⟨φ s, φ t, (happ s hs).symm, by rw [← happ t ht, hst],
      fun h2 => hn (hcong s t hs ht h2)⟩

/-- The centre of a corner chart lies in its closed square. -/
theorem IsCornerChart.mem_closedSquare {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}
    (he : IsCornerChart c T s t e η) : c s ∈ closedSquare e :=
  ⟨he.mem, by simp [he.apply_eq, norm₁]⟩

/-- The part of the closed curve `c` between the parameters `a` and `b` runs in the chart `e` at
the double point `c s` along the two half axes of the quadrant with the signs `ε₁`, `ε₂`; it is in
the double point only at its ends. -/
structure IsPart (c : ℝ → S) (T s : ℝ) (e : OpenPartialHomeomorph S ℂ) (a b ε₁ ε₂ : ℝ) : Prop where
  abs_left : |ε₁| = 1
  abs_right : |ε₂| = 1
  pos : 0 < b - a
  le : b ≤ a + T
  left : c a = c s
  right : c b = c s
  mem_corner : ∀ u ∈ Ico a b, c u ∈ e.source → e (c u) ∈ corner ε₁ ε₂
  eq : ∀ u ∈ Ico a b, c u = c s → u = a
  exists_of_mem : ∀ x ∈ e.source, e x ∈ corner ε₁ ε₂ → ∃ u ∈ Ico a b, c u = x

section

variable {c : ℝ → S} {T s t η : ℝ} {e : OpenPartialHomeomorph S ℂ}

/-- The part between the two passages through the double point leaves it to the right and comes
back from above. -/
theorem IsCornerChart.isPart (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η) :
    IsPart c T s e s t 1 1 := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  refine ⟨abs_one, abs_one, by linarith, by linarith, rfl, he.double.symm, fun u hu hue => ?_,
    fun u hu hus => ?_, fun x hx hxc => ?_⟩
  · rcases he.cases h hue with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, h0, -⟩
    · exact Or.inl ⟨him, by linarith⟩
    · exact (hc.false_of_lt (by linarith [hb.1, hu.1]) (by linarith [hb.2, hu.2])).elim
    · exact Or.inr ⟨hre, by linarith⟩
    · exact (hc.symm.false_of_lt (by linarith [hb.1, hu.2]) (by linarith [hb.2, hu.1])).elim
    · exact Or.inl (by simp [h0])
  · rcases he.cases h (hus ▸ he.mem) with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, -, hc | hc⟩
    iterate 4
      rw [hus, he.apply_eq] at hre him
      simp at hre him
    · exact hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · exact (hc.symm.false_of_lt hu.2 (by linarith [hu.1])).elim
  · obtain ⟨v, rfl⟩ := (he.mem_range_iff x hx).2 (hxc.elim (fun h1 => Or.inr h1.1)
      fun h1 => Or.inl h1.1)
    rcases he.cases h hx with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨hc, -, -⟩
    · exact ⟨s + b, ⟨by linarith [hb.1], by linarith [hb.2]⟩, (h.apply_eq hc).symm⟩
    · rcases hxc with h1 | h1
      · linarith [h1.2]
      · linarith [h1.1]
    · exact ⟨t - b, ⟨by linarith [hb.2], by linarith [hb.1]⟩, (h.apply_eq hc).symm⟩
    · rcases hxc with h1 | h1
      · linarith [h1.1]
      · linarith [h1.2]
    · exact ⟨s, ⟨le_rfl, by linarith⟩, hc.symm⟩

/-- The part after the second passage through the double point leaves it downwards and comes back
from the left. -/
theorem IsCornerChart.isPart' (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η) :
    IsPart c T s e t (s + T) (-1) (-1) := by
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  have h1' : |(-1 : ℝ)| = 1 := by simp
  refine ⟨h1', h1', by linarith, by linarith, he.double.symm, h.periodic s, fun u hu hue => ?_,
    fun u hu hus => ?_, fun x hx hxc => ?_⟩
  · rcases he.cases h hue with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, h0, -⟩
    · exact (hc.false_of_lt (by linarith [hb.2, hu.1]) (by linarith [hb.1, hu.2])).elim
    · exact Or.inl ⟨him, by linarith⟩
    · exact (hc.false_of_lt (by linarith [hb.1, hu.1]) (by linarith [hb.2, hu.2])).elim
    · exact Or.inr ⟨hre, by linarith⟩
    · exact Or.inl (by simp [h0])
  · rcases he.cases h (hus ▸ he.mem) with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨-, -, hc | hc⟩
    iterate 4
      rw [hus, he.apply_eq] at hre him
      simp at hre him
    · exact (hc.false_of_lt (by linarith [hu.1]) hu.2).elim
    · exact hc.eq_of_abs_sub_lt h.pos (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · obtain ⟨v, rfl⟩ := (he.mem_range_iff x hx).2 (hxc.elim (fun h1 => Or.inr h1.1)
      fun h1 => Or.inl h1.1)
    rcases he.cases h hx with ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ |
      ⟨b, hb, hc, hre, him⟩ | ⟨b, hb, hc, hre, him⟩ | ⟨hc, -, -⟩
    · rcases hxc with h1 | h1
      · linarith [h1.2]
      · linarith [h1.1]
    · exact ⟨s - b + T, ⟨by linarith [hb.2], by linarith [hb.1]⟩,
        (h.periodic _).trans (h.apply_eq hc).symm⟩
    · rcases hxc with h1 | h1
      · linarith [h1.1]
      · linarith [h1.2]
    · exact ⟨t + b, ⟨by linarith [hb.1], by linarith [hb.2]⟩, (h.apply_eq hc).symm⟩
    · exact ⟨t, ⟨le_rfl, by linarith⟩, he.double.symm.trans hc.symm⟩

end

/-- **One of the two parts of a closed curve at a double point,** with its corner rounded off, is
a generic closed curve. -/
theorem IsGenericLoop.subloop [T2Space S] {c : ℝ → S} {T s t η : ℝ}
    {e : OpenPartialHomeomorph S ℂ} (h : IsGenericLoop c T) (he : IsCornerChart c T s t e η)
    {a b ε₁ ε₂ : ℝ} (hp : IsPart c T s e a b ε₁ ε₂) :
    IsGenericLoop (fun u => bend e ε₁ ε₂ (c (toIcoMod hp.pos a u))) (b - a) := by
  obtain ⟨h₁, h₂, hab, hbT, ha, hb, hcorner, hne, -⟩ := hp
  have hab' : a + (b - a) = b := by ring
  have hcont : Continuous fun u => c (toIcoMod hab a u) := continuous_wrap hab
    h.continuous.continuousOn (by rw [hab', ha, hb])
  have hmod : ∀ u, toIcoMod hab a u ∈ Ico a b := fun u =>
    ⟨(toIcoMod_mem_Ico hab a u).1, by linarith [(toIcoMod_mem_Ico hab a u).2]⟩
  have hcong : ∀ u v, toIcoMod hab a u = toIcoMod hab a v → Congruent (b - a) u v := by
    intro u v huv
    have h3 := toIcoMod_add_toIcoDiv_zsmul hab a u
    have h4 := toIcoMod_add_toIcoDiv_zsmul hab a v
    refine ⟨toIcoDiv hab a u - toIcoDiv hab a v, ?_⟩
    rw [huv] at h3
    rw [zsmul_eq_mul] at h3 h4
    push_cast
    linarith
  have hcong' : ∀ u v, Congruent T (toIcoMod hab a u) (toIcoMod hab a v) →
      Congruent (b - a) u v := fun u v huv => hcong u v (huv.eq_of_abs_sub_lt h.pos (abs_lt.2
        ⟨by linarith [(hmod u).1, (hmod v).2], by linarith [(hmod u).2, (hmod v).1]⟩))
  have hout : ∀ x, bend e ε₁ ε₂ x ∉ closedSquare e → x ∉ closedSquare e := fun x hx hx' =>
    hx (apply_bend he.square h₁ h₂ hx').1
  have hin : ∀ x, bend e ε₁ ε₂ x ∈ closedSquare e → x ∈ closedSquare e := fun x hx => by
    by_contra hcon
    exact hcon (by rwa [bend_of_notMem hcon] at hx)
  refine h.transfer hab ((continuous_bend he.square h₁ h₂).comp hcont) (fun u => ?_)
    (Q := closedSquare e) (φ := fun u => toIcoMod hab a u) (ε := fun _ => 1) (fun u hu => ?_)
    (fun u v _ _ => hcong' u v) fun u v hu huv => ?_
  · rw [toIcoMod_add_right]
  · have h3 := hout _ hu
    have h4 : a < toIcoMod hab a u := lt_of_le_of_ne (hmod u).1 fun h5 => h3 (by
      rw [← h5, ha]
      exact he.mem_closedSquare)
    filter_upwards [eventually_toIcoMod hab h4,
      hcont.continuousAt ((isCompact_closedSquare he.square).isClosed.isOpen_compl.mem_nhds h3)]
      with y hy hy'
    have hy'' : c (toIcoMod hab a y) ∉ closedSquare e := hy'
    change bend e ε₁ ε₂ (c (toIcoMod hab a y)) = _
    rw [bend_of_notMem hy'', hy, one_mul]
  · have hku := hin _ hu
    have hkv := hin _ (huv ▸ hu)
    have h3 : e (c (toIcoMod hab a u)) = e (c (toIcoMod hab a v)) := by
      refine eq_of_bendPlane_eq h₁ h₂ (hcorner _ (hmod u) hku.1) (hcorner _ (hmod v) hkv.1) ?_
      rw [← (apply_bend he.square h₁ h₂ hku).2, ← (apply_bend he.square h₁ h₂ hkv).2, huv]
    have h4 := e.injOn hku.1 hkv.1 h3
    by_cases h5 : c (toIcoMod hab a u) = c s
    · exact hcong u v ((hne _ (hmod u) h5).trans (hne _ (hmod v) (h4 ▸ h5)).symm)
    · exact hcong' u v (he.inj _ _ hku.1 h5 h4)

end FurtherNotions.LoopClass
