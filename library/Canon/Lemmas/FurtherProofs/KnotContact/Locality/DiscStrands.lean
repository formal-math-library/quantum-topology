/-
The strands that the discs with at most one negative puncture see.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.NearDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinRotation
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths

/-!
# The strands under discs with at most one negative puncture

A boundary arc does not jump from strand to strand.  So over a thin knot the boundary of a disc with
at most one negative puncture stays over the strands at the ends of its positive chord: a half turn
without negative punctures follows one strand over half of the circle and a little beyond, and a
disc between long chords stays near two points of two strands.

## Main results

* `KnotContact.ConeDisc.IsOver.of_union`: discs over two disjoint closed sets.
* `KnotContact.Thin.IsSliced.eventually_isOver_image`: the strands.
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- A part of the boundary over two disjoint closed sets lies over the one where it ends. -/
private theorem ConeDisc.IsOver.mem_of_union {U V : Set Space} (hU : IsClosed U)
    (hV : IsClosed V) (hUV : Disjoint U V) {D : ConeDisc K J} (hD : D.IsOver (U ∪ V))
    {T : Set ℝ} (hT : IsPreconnected T) (hT' : ∀ s ∈ T, ∀ i, s ≠ D.puncture i) {F : Filter ℝ}
    [F.NeBot] (hF : T ∈ F) {x : Phase} (hx : Tendsto D.boundaryPoint F (𝓝 x)) (hxU : x.1 ∈ U)
    {s : ℝ} (hs : s ∈ T) : (D.toFun s).1 ∈ U := by
  have hc : IsPreconnected ((fun s => (D.boundaryPoint s).1) '' T) :=
    hT.image _ fun t ht => (continuous_fst.continuousAt.comp
      (D.continuousAt_boundaryPoint (hT' t ht))).continuousWithinAt
  obtain h | h := isPreconnected_iff_subset_of_disjoint_closed.1 hc U V hU hV
    (image_subset_iff.2 fun t ht => hD.boundary t (hT' t ht)) (by rw [hUV.inter_eq, inter_empty])
  · exact h ⟨s, hs, rfl⟩
  · exact (hUV.le_bot ⟨hxU, hV.mem_of_tendsto hx.fst_nhds
      (mem_of_superset hF fun t ht => h ⟨t, ht, rfl⟩)⟩).elim

/-- **A disc over two disjoint closed sets** with at most one negative puncture lies over the one
with the ends of its positive chord. -/
theorem ConeDisc.IsOver.of_union {U V : Set Space} (hU : IsClosed U) (hV : IsClosed V)
    (hUV : Disjoint U V) {D : ConeDisc K J} (hD : D.IsOver (U ∪ V)) (hc : D.positive.IsOver U)
    (h1 : D.arity ≤ 1) : D.IsOver U := by
  have := Fin.subsingleton_iff_le_one.2 h1
  refine isOver_of_isClosed hU fun s hs => ?_
  by_cases h : ∃ i, s < D.puncture i
  · obtain ⟨i, hi⟩ := h
    exact hD.mem_of_union hU hV hUV isPreconnected_Iic
      (fun t ht j => Subsingleton.elim i j ▸ (lt_of_le_of_lt ht hi).ne) (Iic_mem_atBot s)
        D.tendsto_boundaryPoint_atBot hc.2 self_mem_Iic
  · push Not at h
    exact hD.mem_of_union hU hV hUV isPreconnected_Ici
      (fun t ht i => (((h i).lt_of_ne (hs i).symm).trans_le ht).ne') (Ici_mem_atTop s)
        D.tendsto_boundaryPoint_atTop hc.1 self_mem_Ici

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- Over angles closer than a full turn the points of disjoint parts of the strands form disjoint
closed sets. -/
private theorem isOver_union (h : IsConfLoop ρ r z) {ε : ℝ} (hε : 0 < ε) {D : ConeDisc K J}
    {I : Set ℝ} (hD : D.IsOver (strandsOver r z ε I)) (hI : ∀ a ∈ I, ∀ b ∈ I, a - b < 2 * Real.pi)
    {A B : Set (Fin n × ℝ)} (hA : IsCompact A) (hB : IsCompact B) (hABI : A ∪ B = univ ×ˢ I)
    (hAB : Disjoint A B) :
    let f := fun x : Fin n × ℝ => point r z ε x.1 x.2
    IsClosed (f '' A) ∧ IsClosed (f '' B) ∧ Disjoint (f '' A) (f '' B) ∧
      D.IsOver (f '' A ∪ f '' B) := by
  intro f
  have hf : Continuous f := continuous_prod_of_discrete_left.2 fun i =>
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_point h ε i θ).continuousAt
  refine ⟨(hA.image hf).isClosed, (hB.image hf).isClosed, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨i, a⟩, ha, rfl⟩ ⟨⟨j, b⟩, hb, e⟩
    have ha' : a ∈ I := (hABI.subset (.inl ha)).2
    have hb' : b ∈ I := (hABI.subset (.inr hb)).2
    obtain ⟨⟨h1, h2⟩, k, hk⟩ := eq_of_point_eq h hε e
    have h3 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hI a ha' b hb', hI b hb' a ha', Real.pi_pos]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    obtain rfl : b = a := by simpa [sub_eq_zero] using hk
    obtain rfl := h.inj _ _ _ h1 h2
    exact hAB.le_bot ⟨ha, hb⟩
  · convert hD
    rw [← image_union, hABI]
    ext q
    simp [mem_strandsOver, f]

/-- **The strands under discs with at most one negative puncture**, for structures near the
quadric: half turns without negative punctures follow one strand, and discs between long chords stay
near two points of two strands. -/
theorem IsSliced.eventually_isOver_image (hm : 24 ≤ m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) →
      ∀ᶠ l in atTop, ∀ (D : ConeDisc K (J l)) (i j : Fin n) (θ : ℝ),
        D.positive.finish.1 = point r z ε i θ → D.positive.start.1 = point r z ε j (θ + Real.pi) →
        let w := Real.pi / (2 * m)
        (D.arity = 0 → ∀ σ : ℤˣ, D.RotatesBy ((σ : ℤ) * Real.pi) → D.IsOver
          ((fun a : ℝ => point r z ε i (θ + σ * a)) '' Icc (-(6 * w)) (Real.pi + 6 * w))) ∧
        (D.arity = 1 → (∀ l, 1 ≤ (D.negative l).length) → D.IsOver
          ((fun a => point r z ε i (θ + a)) '' Icc (-(3 * w)) (3 * w) ∪
            (fun a => point r z ε j (θ + Real.pi + a)) '' Icc (-(3 * w)) (3 * w))) := by
  filter_upwards [h.eventually_isOver (by omega) hρ, self_mem_nhdsWithin]
    with ε h1 (hε : 0 < ε) K hK J hJ hJl
  filter_upwards [h1 K hK J hJ hJl] with l h1 D i j θ hi hj w
  have hpi := Real.pi_pos
  have hw : 0 < w := by positivity
  have hw' : 48 * w ≤ Real.pi := by
    have h2 : (24 : ℝ) ≤ m := by exact_mod_cast hm
    have h3 : w * (2 * m) = Real.pi := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨-, h2, h3⟩ := h1 D i θ hi.symm
  refine ⟨fun h0 σ hσ => ?_, fun h0 hneg => ?_⟩
  · have : IsEmpty (Fin D.arity) := h0 ▸ Fin.isEmpty'
    have hlen : 1 ≤ D.positive.length := by
      have h4 : D.positive.length = ‖D.positive.start.1 - D.positive.finish.1‖ := by
        obtain ⟨-, -, h4, -⟩ := D.positive.start_mem
        simp [ReebChord.finish, reebFlow, norm_smul, h4, abs_of_pos D.positive.length_pos]
      rw [h4, hi, hj, point_add_pi_sub_point]
      refine le_trans ?_ (abs_fst_le_norm_cyl _ _)
      have h5 := mul_pos hε (h.pos i θ)
      have h6 := mul_pos hε (h.pos j (θ + Real.pi))
      rw [abs_neg, abs_of_pos (by linarith)]
      linarith
    obtain ⟨σ', hσ'⟩ := h3 hlen isEmptyElim
    obtain rfl : σ' = σ := by
      have h4 : ((σ' : ℤ) : ℝ) = (σ : ℤ) := mul_right_cancel₀ Real.pi_ne_zero
        ((rotatesBy_of_isOver h.toIsConfLoop hε.le (by linarith) hσ' ⟨i, hi.symm⟩ ⟨j, hj.symm⟩
          isEmptyElim).eq hσ)
      exact Units.ext (by exact_mod_cast h4)
    have hI : IsCompact ((fun a : ℝ => θ + σ' * a) '' Icc (-(6 * w)) (Real.pi + 6 * w)) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨h4, h5, h6, h7⟩ := isOver_union h.toIsConfLoop hε hσ' (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rcases Int.units_eq_one_or σ' with rfl | rfl <;> push_cast <;>
          linarith [ha.1, ha.2, hb.1, hb.2])
      ((isCompact_singleton (x := i)).prod hI) ((toFinite {i}ᶜ).isCompact.prod hI)
      (by rw [← union_prod, union_compl_self]) (disjoint_compl_right.set_prod_left _ _)
    have h8 := ConeDisc.isOver_of_isClosed h4 fun s _ => h7.mem_of_union h4 h5 h6
      isPreconnected_univ (fun _ _ => isEmptyElim) univ_mem D.tendsto_boundaryPoint_atBot
        ⟨(i, θ), ⟨rfl, 0, ⟨by linarith, by linarith⟩, by simp⟩, hi.symm⟩ (mem_univ s)
    simpa [singleton_prod, image_image] using h8
  · have hI (a b : ℝ) : Icc (a - b) (a + b) = (a + ·) '' Icc (-b) b := by
      rw [image_const_add_Icc, sub_eq_add_neg]
    obtain ⟨h4, h5, h6, h7⟩ := isOver_union h.toIsConfLoop hε (h2 ⟨⟨0, by omega⟩, hneg _⟩) (by
        rintro a (ha | ha) b (hb | hb) <;> linarith [ha.1, ha.2, hb.1, hb.2])
      (((isCompact_singleton (x := i)).prod isCompact_Icc).union
        ((isCompact_singleton (x := j)).prod isCompact_Icc))
      (((toFinite {i}ᶜ).isCompact.prod isCompact_Icc).union
        ((toFinite {j}ᶜ).isCompact.prod isCompact_Icc))
      (by rw [union_union_union_comm, ← union_prod, ← union_prod, union_compl_self,
          union_compl_self, ← prod_union]) (by
        rw [Set.disjoint_left]
        rintro ⟨k, a⟩ (⟨hk, ha⟩ | ⟨hk, ha⟩) (⟨hk', hb⟩ | ⟨hk', hb⟩)
        exacts [hk' hk, by linarith [ha.2, hb.1], by linarith [ha.1, hb.2], hk' hk])
    have h8 := h7.of_union h4 h5 h6 ⟨⟨(j, θ + Real.pi), .inr ⟨rfl, by constructor <;> linarith⟩,
      hj.symm⟩, ⟨(i, θ), .inl ⟨rfl, by constructor <;> linarith⟩, hi.symm⟩⟩ h0.le
    simpa only [image_union, singleton_prod, hI, image_image] using h8

end Thin

end KnotContact

end
