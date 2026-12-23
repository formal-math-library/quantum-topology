/-
Arcs through a point of an embedded circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs through a point of an embedded circle

Two arcs in an embedded circle that pass through one point meet again near the point.  So the union
of two circles that cross is no circle near the point where they do.

## Main result

* `InstantonFloer.CrossingArcs.exists_eq_of_isEmbedding`
-/

open Set Topology Filter

namespace InstantonFloer.CrossingArcs

/-- Two injective continuous functions on an interval about zero, with one value there, have another
value in common. -/
theorem exists_eq_of_injOn {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (Icc (-δ) δ))
    (hfi : InjOn f (Icc (-δ) δ)) (hg : ContinuousOn g (Icc (-δ) δ)) (hgi : InjOn g (Icc (-δ) δ))
    (h0 : f 0 = g 0) : ∃ s ∈ Icc (-δ) δ, ∃ t ∈ Icc (-δ) δ, s ≠ 0 ∧ f s = g t := by
  have hm : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have key {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-δ) δ)) (hfi : InjOn f (Icc (-δ) δ)) :
      ∃ a ∈ Icc (-δ) δ, f 0 < f a := by
    rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hfi with h | h
    exacts [⟨δ, ⟨by linarith, le_rfl⟩, h hm ⟨by linarith, le_rfl⟩ hδ⟩,
      ⟨-δ, ⟨le_rfl, by linarith⟩, h ⟨le_rfl, by linarith⟩ hm (by linarith)⟩]
  have hsub {a : ℝ} (ha : a ∈ Icc (-δ) δ) : uIcc 0 a ⊆ Icc (-δ) δ := uIcc_subset_Icc hm ha
  obtain ⟨a, ha, hfa⟩ := key hf hfi
  obtain ⟨b, hb, hgb⟩ := key hg hgi
  have h1 : f 0 < min (f a) (g b) := lt_min hfa (h0 ▸ hgb)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc (hf.mono (hsub ha))
    (mem_uIcc_of_le h1.le (min_le_left _ _))
  obtain ⟨t, ht, hgt⟩ := intermediate_value_uIcc (hg.mono (hsub hb))
    (mem_uIcc_of_le (h0 ▸ h1.le) (min_le_right _ _))
  exact ⟨s, hsub ha hs, t, hsub hb ht, fun h => h1.ne (h ▸ hfs), hfs.trans hgt.symm⟩

/-- Two arcs that pass through a point of an embedded circle without leaving the circle meet again
near the point. -/
theorem exists_eq_of_isEmbedding {X : Type*} [TopologicalSpace X] {c : Circle → X}
    (hc : IsEmbedding c) {α β : ℝ → X} (hα : Continuous α) (hβ : Continuous β) (h0 : α 0 = β 0)
    (hαc : ∀ᶠ t in 𝓝 0, α t ∈ range c) (hβc : ∀ᶠ t in 𝓝 0, β t ∈ range c) {ε : ℝ} (hε : 0 < ε)
    (hαi : InjOn α (Icc (-ε) ε)) (hβi : InjOn β (Icc (-ε) ε)) :
    ∃ s ∈ Icc (-ε) ε, ∃ t ∈ Icc (-ε) ε, s ≠ 0 ∧ α s = β t := by
  obtain ⟨q, hq⟩ := hαc.self_of_nhds
  let r : X → Circle := Function.invFun c
  have hr {x : X} (hx : x ∈ range c) : c (r x) = x := Function.invFun_eq hx
  have hr0 : r (α 0) = q := hc.injective ((hr ⟨q, hq⟩).trans hq.symm)
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  -- near `q` a point of the circle is given by its angle
  have hnear {γ : ℝ → X} (hγ : Continuous γ) (hγ0 : γ 0 = α 0) (hγc : ∀ᶠ t in 𝓝 0, γ t ∈ range c) :
      ∀ᶠ t in 𝓝 0, γ t ∈ range c ∧ ((r (γ t) / q : Circle) : ℂ) ∈ Complex.slitPlane := by
    have h1 : ContinuousAt (fun t => r (γ t)) 0 := hc.isInducing.continuousAt_iff.2
      (hγ.continuousAt.congr (hγc.mono fun t ht => (hr ht).symm))
    have h2 : ContinuousAt (fun t => ((r (γ t) / q : Circle) : ℂ)) 0 :=
      hcoe.continuousAt.comp (h1.div_const q)
    refine hγc.and (h2 (Complex.isOpen_slitPlane.mem_nhds ?_))
    have h3 : r (γ 0) / q = 1 := by rw [hγ0, hr0, div_self']
    exact (congrArg (fun z : Circle => (z : ℂ) ∈ Complex.slitPlane) h3).mpr Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hnear hα rfl hαc).and (hnear hβ h0.symm hβc))
  let η := min δ ε
  have hη : 0 < η := lt_min hδ hε
  have hηε : Icc (-η) η ⊆ Icc (-ε) ε :=
    Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hηδ {t : ℝ} (ht : t ∈ Icc (-η) η) : t ∈ Metric.closedBall (0 : ℝ) δ := by
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [ht.1, min_le_left δ ε], by linarith [ht.2, min_le_left δ ε]⟩
  have hcont {γ : ℝ → X} (hγ : Continuous γ) (h : ∀ t ∈ Icc (-η) η, γ t ∈ range c ∧
      ((r (γ t) / q : Circle) : ℂ) ∈ Complex.slitPlane) :
      ContinuousOn (fun t => Complex.arg (r (γ t) / q : Circle)) (Icc (-η) η) := fun t ht => by
    have h1 : ContinuousOn (fun t => r (γ t)) (Icc (-η) η) := hc.isInducing.continuousOn_iff.2
      (hγ.continuousOn.congr fun t ht => hr (h t ht).1)
    have h2 : ContinuousOn (fun t => ((r (γ t) / q : Circle) : ℂ)) (Icc (-η) η) :=
      hcoe.comp_continuousOn (h1.div_const q)
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun t => ((r (γ t) / q : Circle) : ℂ)) (Complex.continuousAt_arg (h t ht).2) (h2 t ht)
  have hinj {x y : X} (hx : x ∈ range c) (hy : y ∈ range c)
      (h : Complex.arg (r x / q : Circle) = Complex.arg (r y / q : Circle)) : x = y := by
    have h1 := div_left_injective (Circle.injective_arg h)
    rw [← hr hx, ← hr hy, h1]
  have hA (t) (ht : t ∈ Icc (-η) η) := (hs (hηδ ht)).1
  have hB (t) (ht : t ∈ Icc (-η) η) := (hs (hηδ ht)).2
  obtain ⟨s, hs', t, ht', hne, h⟩ := exists_eq_of_injOn hη (hcont hα hA)
    (fun s hs t ht h => hαi (hηε hs) (hηε ht) (hinj (hA s hs).1 (hA t ht).1 h)) (hcont hβ hB)
    (fun s hs t ht h => hβi (hηε hs) (hηε ht) (hinj (hB s hs).1 (hB t ht).1 h)) (by simp only [h0])
  exact ⟨s, hηε hs', t, hηε ht', hne, hinj (hA s hs').1 (hB t ht').1 h⟩

end InstantonFloer.CrossingArcs
