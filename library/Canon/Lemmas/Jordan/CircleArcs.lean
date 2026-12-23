/-
Arcs on a Jordan curve through given parts of it.
-/
import Canon.Lemmas.Jordan.Theta
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs on a Jordan curve

## Main results

* `Jordan.IsJordanCurve.exists_isArc_disjoint`: an arc through one part which avoids another.
* `Jordan.exists_eq_image_Icc`: the compact connected parts of an arc.
-/

open Set Topology

namespace Jordan

/-- **Arcs on a Jordan curve**: a compact part of it, with more than one point, lies on an arc which
avoids a given connected part of the rest. -/
theorem IsJordanCurve.exists_isArc_disjoint {X : Type*} [TopologicalSpace X] [T2Space X]
    {J A B : Set X} (hJ : IsJordanCurve J) (hA : IsCompact A) (hA' : A.Nontrivial) (hAJ : A ⊆ J)
    (hB : IsPreconnected B) (hB' : B.Nonempty) (hBJ : B ⊆ J) (hd : Disjoint A B) :
    ∃ C p q, IsArc C p q ∧ A ⊆ C ∧ C ⊆ J ∧ Disjoint C B := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨z, hz⟩ := hB'
  obtain ⟨w, rfl⟩ := hBJ hz
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  let f : ℝ → X := fun t => γ (Circle.exp (θ + t))
  have hf : Continuous f := by fun_prop
  have hfi : ∀ {a b : ℝ}, b - a < 2 * Real.pi → InjOn f (Icc a b) := fun {a b} hab s hs t ht h => by
    have := Circle.exp_injOn_Icc (a := θ + a) (b := θ + b) (by linarith)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (hγi h)
    linarith
  have hper : ∀ t, f (t + 2 * Real.pi) = f t := fun t => by
    show γ (Circle.exp (θ + (t + 2 * Real.pi))) = _
    rw [← add_assoc, Circle.periodic_exp]
  have hsurj : ∀ a, ∀ x ∈ range γ, ∃ t ∈ Ico a (a + 2 * Real.pi), f t = x := by
    rintro a _ ⟨u, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, ht, hst⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s (θ + a)
    exact ⟨t - θ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      show γ (Circle.exp (θ + (t - θ))) = _
      rw [add_sub_cancel, hst]⟩
  have h0 : f 0 ∉ A := fun h => disjoint_left.1 hd h (by simpa [f] using hz)
  have hT : IsCompact (Icc 0 (2 * Real.pi) ∩ f ⁻¹' A) :=
    isCompact_Icc.inter_right (hA.isClosed.preimage hf)
  have hmem : ∀ x ∈ A, ∃ t ∈ Icc 0 (2 * Real.pi) ∩ f ⁻¹' A, f t = x := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := hsurj 0 x (hAJ hx)
    exact ⟨t, ⟨⟨ht.1, by linarith [ht.2]⟩, hx⟩, rfl⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hA'
  obtain ⟨s, hs, rfl⟩ := hmem x hx
  obtain ⟨t, ht, rfl⟩ := hmem y hy
  obtain ⟨a, haT, ha⟩ := hT.exists_isLeast ⟨s, hs⟩
  obtain ⟨b, hbT, hb⟩ := hT.exists_isGreatest ⟨s, hs⟩
  have hab : a < b := lt_of_le_of_ne (ha hbT) fun h => hxy (by
    rw [le_antisymm (hb hs) (h ▸ ha hs), le_antisymm (hb ht) (h ▸ ha ht)])
  have ha0 : 0 < a := lt_of_le_of_ne haT.1.1 fun h => h0 (h ▸ haT.2)
  have hb0 : b < 2 * Real.pi := lt_of_le_of_ne hbT.1.2 fun h => h0 (by
    have h1 := hbT.2
    rwa [h, mem_preimage, ← zero_add (2 * Real.pi), hper] at h1)
  refine ⟨f '' Icc a b, f a, f b, IsArc.of_Icc hab hf.continuousOn (hfi (by linarith)),
    fun x hx => ?_, ?_, disjoint_left.2 ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hmem x hx
    exact ⟨t, ⟨ha ht, hb ht⟩, rfl⟩
  · rintro _ ⟨t, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨s, hs, rfl⟩ hsB
    obtain ⟨_, huB, ⟨s₁, hs₁, rfl⟩, s₂, hs₂, he⟩ := isPreconnected_closed_iff.1 hB (f '' Icc a b)
      (f '' Icc b (a + 2 * Real.pi)) (isCompact_Icc.image hf).isClosed
      (isCompact_Icc.image hf).isClosed (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := hsurj a x (hBJ hx)
        rcases le_total t b with h | h
        exacts [Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩, Or.inr ⟨t, ⟨h, ht.2.le⟩, rfl⟩])
      ⟨_, hsB, s, hs, rfl⟩ ⟨_, hz, 2 * Real.pi, ⟨hb0.le, by linarith⟩, by
        rw [← zero_add (2 * Real.pi), hper]; simp [f]⟩
    rcases eq_or_ne s₂ (a + 2 * Real.pi) with rfl | hne
    · rw [hper] at he
      exact disjoint_left.1 hd haT.2 (he ▸ huB)
    · have h2 : s₂ < a + 2 * Real.pi := lt_of_le_of_ne hs₂.2 hne
      have h3 : s₁ = s₂ := hfi (a := a) (b := max s₂ b) (by
        rw [max_eq_left hs₂.1]; linarith) ⟨hs₁.1, hs₁.2.trans (le_max_right _ _)⟩
        ⟨hab.le.trans hs₂.1, le_max_left _ _⟩ he.symm
      rw [le_antisymm hs₁.2 (h3 ▸ hs₂.1)] at huB
      exact disjoint_left.1 hd hbT.2 huB

/-- A compact connected part of an arc is an interval of it. -/
theorem exists_eq_image_Icc {X : Type*} [TopologicalSpace X] [T2Space X] {c : ℝ → X} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b)) {A : Set X} (hA : IsClosed A)
    (hA' : IsConnected A) (hAc : A ⊆ c '' Icc a b) :
    ∃ x y, a ≤ x ∧ x ≤ y ∧ y ≤ b ∧ A = c '' Icc x y := by
  let f : Icc a b → X := fun t => c t
  have hf : Topology.IsClosedEmbedding f :=
    hc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)
  have hr : range f = c '' Icc a b := range_domRestrict c _
  have hT : IsConnected (Subtype.val '' (f ⁻¹' A)) :=
    (hA'.preimage_of_isClosedMap hf.injective hf.isClosedMap (hr ▸ hAc)).image _
      continuous_subtype_val.continuousOn
  have hTc : IsCompact (Subtype.val '' (f ⁻¹' A)) :=
    (hA.preimage hf.continuous).isCompact.image continuous_subtype_val
  have hTi := eq_Icc_of_connected_compact hT hTc
  have hs := hTc.sInf_mem hT.nonempty
  have hS := hTc.sSup_mem hT.nonempty
  have hsub : Subtype.val '' (f ⁻¹' A) ⊆ Icc a b := by
    rintro _ ⟨t, -, rfl⟩
    exact t.2
  refine ⟨_, _, (hsub hs).1, (hTi.subset hs).2, (hsub hS).2, ?_⟩
  rw [← hTi, image_image]
  exact (image_preimage_eq_of_subset (hr ▸ hAc)).symm

end Jordan
