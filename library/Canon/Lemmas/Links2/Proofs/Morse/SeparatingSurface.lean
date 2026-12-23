/-
Middle surfaces of Heegaard flows: the notion of the proofs and the official one.
-/
import Canon.Lemmas.ComplementaryLemmas.Morse.OneWayCrossing
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Lemmas.Links2.Proofs.VectorField.FlowOut
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Published2.Morse.SeparatingSurface

/-!
# Middle surfaces and separating surfaces

The proofs cut a three-manifold with a Heegaard flow along a middle surface: a closed connected
surface with an identification of its product with the line with the complement of the two graphs,
on which the flow translates the line. The official notion is a surface transverse to the field that
separates the critical points of index at most one from the others and that the field crosses from the
first side to the second. So each orbit off the graphs meets it exactly once, and the two notions agree.

## Main definition

* `Published2.Links.Morse.middleSurfaceEquiv`: the equivalence.

## Main results

* `Published2.Links.Morse.isSeparatingSurface_collar`
* `Published2.Links.Morse.flowOut_of_isSeparatingSurface`
-/

noncomputable section

open Function Set Filter Published2.Morse
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M} {f : M.carrier → ℝ}

/-- A zero of a Heegaard flow lies on the first side of a separating surface if its index is at most
one, and on the second otherwise. -/
theorem mem_sides {U V : Set M.carrier} (hf : IsGradientLike (𝓡 3) f H.field)
    (h : ∀ p, Manifold.IsCriticalPoint (𝓡 3) f p →
      if Manifold.morseIndexB (𝓡 3) f p ≤ 1 then p ∈ U else p ∈ V) {i : ℕ} {p : M.carrier}
    (hp : p ∈ H.zeros i) : if i ≤ 1 then p ∈ U else p ∈ V := by
  obtain ⟨hc, rfl⟩ := (isLinearZero_iff_isCriticalPoint hf).1 (H.isLinearZero i p hp)
  exact h p hc

/-- The orbits of a Heegaard flow through a separating surface cross it once, and they are the orbits
off the two graphs. -/
theorem flowOut_of_isSeparatingSurface {S : Canon.ClosedOrientedManifold 2}
    {ι : S.carrier → M.carrier} (h : IsSeparatingSurface (𝓡 2) ι f H.field) :
    Injective (fun z : S.carrier × ℝ => H.flow z.2 (ι z.1)) ∧
      range (fun z : S.carrier × ℝ => H.flow z.2 (ι z.1)) = (H.lowGraph ∪ H.highGraph)ᶜ := by
  obtain ⟨U, V, hU, hV, hd, hUV, hfU, hfV, hs, hcr⟩ := h.exists_sides
  have hz := fun {i p} => mem_sides (i := i) (p := p) h.isGradientLike hs
  have hcont : ∀ x, Continuous fun t => H.flow t x := fun x =>
    H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hlim : ∀ {l : Filter ℝ} [l.NeBot] {x q : M.carrier} {A B : Set M.carrier}, Disjoint A B →
      IsOpen A → q ∈ A → Tendsto (fun t => H.flow t x) l (𝓝 q) → ¬ ∀ᶠ t in l, H.flow t x ∈ B :=
    fun hAB hA hq hx hB => by
      obtain ⟨t, ht, ht'⟩ := ((hx.eventually (hA.mem_nhds hq)).and hB).exists
      exact disjoint_left.1 hAB ht ht'
  have hξ := H.contMDiff_field.of_le (m := 1) (by norm_cast)
  have h0 : ∀ x, H.flow 0 (ι x) ∈ range ι := fun x => by
    rw [H.isFlow.map_zero]
    exact mem_range_self x
  have h1 : ∀ x t, 0 < t → H.flow t (ι x) ∈ V := fun x t =>
    ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Ici hξ hV hd hfV hcr
      ((H.isFlow.isIntegralCurve (ι x)).isMIntegralCurveOn _) (h0 x)
  have h2 : ∀ x t, t < 0 → H.flow t (ι x) ∈ U := fun x t =>
    ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Iic hξ hU hd hfU hcr
      ((H.isFlow.isIntegralCurve (ι x)).isMIntegralCurveOn _) (h0 x)
  have hι : ∀ x, ι x ∉ U ∧ ι x ∉ V := fun x => by
    rw [← not_or, ← mem_union, hUV]
    exact not_not.2 (mem_range_self x)
  have hne : ∀ x y t, 0 < t → H.flow t (ι x) ≠ ι y := fun x y t ht e => (hι y).2 (e ▸ h1 x t ht)
  refine ⟨?_, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro ⟨x, s⟩ ⟨y, t⟩ (e : H.flow s (ι x) = H.flow t (ι y))
    have e1 : H.flow (s - t) (ι x) = ι y := by
      rw [sub_eq_neg_add, H.isFlow.map_add, e, H.isFlow.neg_apply]
    have e2 : H.flow (t - s) (ι y) = ι x := by
      rw [sub_eq_neg_add, H.isFlow.map_add, ← e, H.isFlow.neg_apply]
    obtain rfl : s = t := le_antisymm
      (not_lt.1 fun hlt => hne _ _ _ (sub_pos.2 hlt) e1)
      (not_lt.1 fun hlt => hne _ _ _ (sub_pos.2 hlt) e2)
    rw [sub_self, H.isFlow.map_zero] at e1
    rw [h.isEmbedding.injective e1]
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    refine fun hx => hx.elim (fun hx => ?_) fun hx => ?_
    · rcases (H.flow_mem_lowGraph_iff t).1 hx with hx | ⟨q, hq, hxq⟩
      · exact h.ne_zero x (Canon.LinearZeroFlow.field_eq_zero hx)
      · exact hlim hd hU (hz hq) hxq ((eventually_gt_atTop 0).mono (h1 x))
    · rcases (H.flow_mem_highGraph_iff t).1 hx with hx | ⟨q, hq, hxq⟩
      · exact h.ne_zero x (Canon.LinearZeroFlow.field_eq_zero hx)
      · exact hlim hd.symm hV (hz hq) hxq ((eventually_lt_atBot 0).mono (h2 x))
  · obtain ⟨hl, hh⟩ := not_or.1 hy
    obtain ⟨p, hp, hyp⟩ := Canon.LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph hh
    obtain ⟨q, hq, hyq⟩ := Canon.LinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph hl
    have hpU : p ∈ U := hp.elim hz hz
    have hqV : q ∈ V := hq.elim hz hz
    by_contra hn
    have hsub : range (fun t => H.flow t y) ⊆ U ∪ V := by
      rw [hUV]
      rintro _ ⟨t, rfl⟩ ⟨x, hx⟩
      exact hn ⟨(x, -t), (congrArg (H.flow (-t)) hx).trans (H.isFlow.neg_apply t y)⟩
    rcases (isPreconnected_range (hcont y)).subset_or_subset hU hV hd hsub with hA | hA
    · exact hlim hd.symm hV hqV hyq (.of_forall fun t => hA (mem_range_self t))
    · exact hlim hd hU hpU hyp (.of_forall fun t => hA (mem_range_self t))

/-- A trajectory of the field that meets the level zero of a middle surface crosses it there from
the low side to the high side. -/
theorem eventually_mem_sides (m : H.MiddleSurface) {γ : ℝ → M.carrier}
    (hγ : IsMIntegralCurveAt (I := 𝓡 3) γ H.field 0)
    (hγ0 : γ 0 ∈ range fun x => m.collar (x, 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), γ (-t) ∈ m.lowSide ∧ γ t ∈ m.highSide := by
  obtain ⟨x, hx⟩ := hγ0
  have h1 : γ =ᶠ[𝓝 0] fun t => m.collar (x, t) := by
    refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      ((H.contMDiff_field _).of_le (by norm_cast)) hγ ?_ hx.symm
    have h2 := (H.isFlow.isIntegralCurve (m.collar (x, 0))).isMIntegralCurveAt 0
    simpa only [m.flow_collar, add_zero] using h2
  have h2 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually h1, h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht ht' h0
  rw [ht, ht']
  exact ⟨.inr ⟨(x, -t), ⟨mem_univ _, neg_lt_zero.2 (mem_Ioi.1 h0)⟩, rfl⟩,
    .inr ⟨(x, t), ⟨mem_univ _, h0⟩, rfl⟩⟩

/-- If the field is gradient-like for `f`, the level zero of a middle surface separates the critical
points of `f`, and the field crosses it in the positive direction. -/
theorem isSeparatingSurface_collar (m : H.MiddleSurface) (hf : IsGradientLike (𝓡 3) f H.field) :
    IsSeparatingSurface (𝓡 2) (fun x => m.collar (x, 0)) f H.field ∧
      VectorField.IsPositiveSection (.ofOther m.surface.orientation) (fun x => m.collar (x, 0))
        H.field (.ofOther M.orientation) := by
  have hflow : (fun z : m.surface.carrier × ℝ => H.flow z.2 (m.collar (z.1, 0))) = m.collar :=
    funext fun z => by rw [m.flow_collar, add_zero]
  have hpos : VectorField.IsPositiveSection (.ofOther m.surface.orientation)
      (fun x => m.collar (x, 0)) H.field (.ofOther M.orientation) := by
    refine (VectorField.isPositiveSection_iff_flowOut H.isFlow _ _).2 ?_
    rw [hflow]
    refine ⟨m.isLocalDiffeomorph, fun z => ?_⟩
    rw [m.flow_collar, add_zero]
    exact m.preservesOrientation z
  have hemb : Topology.IsEmbedding fun x => m.collar (x, 0) :=
    (hpos.contMDiff.continuous.isClosedEmbedding fun x y e =>
      congrArg Prod.fst (m.injective e)).isEmbedding
  have hrange : m.collar '' (univ ×ˢ {0}) = range fun x => m.collar (x, 0) := by
    ext y
    simp
  obtain ⟨hfr, hcl⟩ := m.closure_lowSide
  rw [hrange, m.isOpen_lowSide.frontier_eq] at hfr
  have hd : Disjoint m.lowSide m.highSide :=
    disjoint_compl_right.mono_right (m.compl_lowSide ▸ subset_union_right)
  have hV : IsOpen m.highSide := m.isTame.isOpen_upperHalf
  have hUV : m.lowSide ∪ m.highSide = (range fun x => m.collar (x, 0))ᶜ := by
    rw [← hfr, ← hcl]
    ext y
    simp only [mem_union, mem_compl_iff, Set.mem_sdiff]
    tauto
  have hι : ∀ x, m.collar (x, 0) ∉ m.lowSide ∧ m.collar (x, 0) ∉ m.highSide := fun x => by
    rw [← not_or, ← mem_union, hUV]
    exact not_not.2 (mem_range_self x)
  refine ⟨⟨hpos.toIsTransversalSection, hemb, hf, m.lowSide, m.highSide, m.isOpen_lowSide, hV, hd,
    hUV, m.isOpen_lowSide.frontier_eq.trans hfr, ?_, fun p hp => ?_,
    fun γ hγ hγ0 => eventually_mem_sides m hγ hγ0⟩, hpos⟩
  · rw [hV.frontier_eq]
    refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun x => ⟨?_, (hι x).2⟩)
    · by_contra hn
      exact (hUV.superset hn).elim
        (disjoint_left.1 (hd.closure_right m.isOpen_lowSide) · hy.1) hy.2
    · have hc : Tendsto (fun t => m.collar (x, t)) (𝓝[>] (0 : ℝ)) (𝓝 (m.collar (x, 0))) :=
        ((m.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right x)).tendsto
          0).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht =>
        .inr ⟨(x, t), ⟨mem_univ _, ht⟩, rfl⟩)
  · have hz := (mem_zeros_iff H.toLinearZeroFlow).2
      (isLinearZero_iff.1 ((isLinearZero_iff_isCriticalPoint hf).2 ⟨hp, rfl⟩))
    have hc : ∀ {l : Filter ℝ}, Tendsto (fun t => H.flow t p) l (𝓝 p) := fun {l} =>
      tendsto_const_nhds.congr fun t => (H.flow_zero_eq hz t).symm
    have h3 := H.le_three_of_mem_zeros hz
    generalize Manifold.morseIndexB (𝓡 3) f p = i at hz h3
    interval_cases i
    exacts [.inl (.inl hz), .inl (.inr ⟨p, hz, hc⟩), .inl (.inr ⟨p, hz, hc⟩), .inl (.inl hz)]

/-- **Middle surfaces.** Let the field of a Heegaard flow be gradient-like for `f`. The middle
surfaces of the flow are the closed connected oriented surfaces in the manifold that separate the
critical points of `f` for this field and are crossed by the field in the positive direction. A
middle surface goes to its level zero, and a separating surface is moved along the flow. -/
def middleSurfaceEquiv (hf : IsGradientLike (𝓡 3) f H.field) :
    H.MiddleSurface ≃ {ι : Σ S : Canon.ClosedOrientedManifold 2, S.carrier → M.carrier //
      ConnectedSpace ι.1.carrier ∧ IsSeparatingSurface (𝓡 2) ι.2 f H.field ∧
        VectorField.IsPositiveSection (.ofOther ι.1.orientation) ι.2 H.field
          (.ofOther M.orientation)} where
  toFun m := ⟨⟨m.surface, fun x => m.collar (x, 0)⟩, m.connectedSpace,
    isSeparatingSurface_collar m hf⟩
  invFun ι :=
    have hF := (VectorField.isPositiveSection_iff_flowOut H.isFlow _ _).1 ι.2.2.2
    have h := flowOut_of_isSeparatingSurface ι.2.2.1
    { surface := ι.1.1
      collar := fun z => H.flow z.2 (ι.1.2 z.1)
      connectedSpace := ι.2.1
      isLocalDiffeomorph := hF.1
      injective := h.1
      range_eq := h.2
      flow_collar := fun _ _ _ => (H.isFlow.map_add _ _ _).symm
      preservesOrientation := hF.2 }
  left_inv m := by
    have : (fun z : m.surface.carrier × ℝ => H.flow z.2 (m.collar (z.1, 0))) = m.collar :=
      funext fun z => by rw [m.flow_collar, add_zero]
    cases m
    dsimp only at this ⊢
    congr
  right_inv ι := Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun x => H.isFlow.map_zero _)))

end Published2.Links.Morse
