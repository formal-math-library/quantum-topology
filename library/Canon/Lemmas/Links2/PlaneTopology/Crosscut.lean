import Canon.Published2.PlaneTopology.Crosscut

/-!
# Crosscuts with a parameter

A simple arc that is given by a parametrisation is a crosscut of a set exactly when its two ends lie
on the boundary of the set and the other points in the interior.

## Main results

* `Published2.PlaneTopology.ends_eq_of_range_eq`: a simple arc determines its two ends.
* `Published2.PlaneTopology.isCrosscut_image_iff`: the parametrised crosscuts.
-/

open Set unitInterval

namespace Published2.PlaneTopology

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two injective paths with the same image have the same two ends. -/
theorem ends_eq_of_range_eq {a b c d : X} {p : Path a b} {q : Path c d}
    (hp : Function.Injective p) (hq : Function.Injective q) (h : range p = range q) :
    ({a, b} : Set X) = {c, d} := by
  have hq' := (q.continuous.isClosedEmbedding hq).isEmbedding
  let f : I → I := fun t => hq'.toHomeomorph.symm ⟨p t, h ▸ mem_range_self t⟩
  have hf : ∀ t, q (f t) = p t := fun t =>
    congrArg Subtype.val (hq'.toHomeomorph.apply_symm_apply ⟨p t, h ▸ mem_range_self t⟩)
  have hfc : Continuous f := hq'.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk _)
  have hfi : Function.Injective f := fun s t hst => hp (by rw [← hf, hst, hf])
  have hfs : Function.Surjective f := fun t => by
    obtain ⟨s, hs⟩ : q t ∈ range p := h ▸ mem_range_self t
    exact ⟨s, hq ((hf s).trans hs)⟩
  obtain ⟨s₀, h₀⟩ := hfs 0
  obtain ⟨s₁, h₁⟩ := hfs 1
  have ha : q (f 0) = a := (hf 0).trans p.source
  have hb : q (f 1) = b := (hf 1).trans p.target
  rcases hfc.strictMono_of_inj hfi with hm | hm
  · have e₀ : f 0 = 0 := le_antisymm ((hm.monotone nonneg').trans_eq h₀) nonneg'
    have e₁ : f 1 = 1 := le_antisymm le_one' (h₁.symm.trans_le (hm.monotone le_one'))
    rw [← ha, ← hb, e₀, e₁, q.source, q.target]
  · have e₀ : f 0 = 1 := le_antisymm le_one' (h₁.symm.trans_le (hm.antitone nonneg'))
    have e₁ : f 1 = 0 := le_antisymm ((hm.antitone le_one').trans_eq h₀) nonneg'
    rw [← ha, ← hb, e₀, e₁, q.source, q.target, pair_comm]

/-- A simple arc is a crosscut of the set `D` exactly when its ends lie on the boundary of `D` and
its other points in the interior. -/
theorem isCrosscut_image_iff {D : Set X} {γ : ℝ → X} (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) : IsCrosscut D (γ '' Icc 0 1) ↔
      γ 0 ∈ frontier D ∧ γ 1 ∈ frontier D ∧ MapsTo γ (Ioo 0 1) (interior D) := by
  let p : Path (γ 0) (γ 1) :=
    ⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 hc⟩, rfl, rfl⟩
  have hp : Function.Injective p := injOn_iff_injective.1 hi
  have hr : range p = γ '' Icc 0 1 := (image_eq_range γ (Icc 0 1)).symm
  constructor
  · rintro ⟨a, b, q, hq, hq', ha, hb, hin⟩
    have he := ends_eq_of_range_eq hp hq (hr.trans hq'.symm)
    have hfr : ∀ x ∈ ({γ 0, γ 1} : Set X), x ∈ frontier D := by
      rw [he]
      rintro x (rfl | rfl) <;> assumption
    refine ⟨hfr _ (.inl rfl), hfr _ (.inr rfl), fun t ht =>
      hin ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩⟩
    rw [← he]
    rintro (h | h)
    · exact ht.1.ne' (hi (Ioo_subset_Icc_self ht) (by simp) h)
    · exact ht.2.ne (hi (Ioo_subset_Icc_self ht) (by simp) h)
  · rintro ⟨h0, h1, h⟩
    refine ⟨γ 0, γ 1, p, hp, hr, h0, h1, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
    exact h ⟨ht.1.lt_of_ne fun e => hne (.inl (by rw [e])),
      ht.2.lt_of_ne fun e => hne (.inr (by rw [e]; rfl))⟩

end Published2.PlaneTopology
