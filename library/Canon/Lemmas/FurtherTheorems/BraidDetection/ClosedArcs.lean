/-
The arcs of a tangle as pieces of the components of its closure.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.ClosureDirection
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique
import Canon.Lemmas.FurtherTheory.TangleClosure.TubeFamily
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.TangleClosure.Existence

/-!
# Arcs on the components of a closure

A link that consists of the points of a closed tangle runs along each arc of the tangle.  So the
ends of the tangle lie over one another, and along an arc the height changes as it does along the
lift of the component.

## Main results

* `FurtherTheorems.BraidDetection.exists_arc_parameter`: an arc as a piece of a component.
* `FurtherTheorems.BraidDetection.hasMatchedEnds_of_carrier_eq`: a tangle with a closure has matched
  ends.
-/

open Set Filter Topology Knot FurtherTheory.TangleClosure FloerLinks.GrigsbyNi.Seam
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c m : ℕ} {T : BalancedTangle n c} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {e : Fin m → ℝ → ℂ × ℝ}

/-- The points of a tangle lie over the open disc. -/
theorem norm_lt_of_mem_carrier {x : ℂ × ℝ} (hx : x ∈ T.carrier) : ‖x.1‖ < 1 := by
  rcases hx with hx | hx
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact T.norm_arc_lt i ht
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_ball_zero_iff.1 (T.circle_mem_openCylinder j t).1

/-- A link on the points of a closed tangle lifts to `D × ℝ`. -/
theorem exists_isTubeLift_of_subset (h : L.carrier ⊆ closureMap '' T.carrier) :
    ∃ e, IsTubeLift L e :=
  exists_isTubeLift fun j t => by
    obtain ⟨p, hp, he⟩ := h (L.apply_mem_carrier j t)
    exact ⟨p, norm_lt_of_mem_carrier hp, he.symm⟩

/-- **An arc of a tangle is a piece of a component of its closure.** -/
theorem exists_arc_parameter (h : closureMap '' T.carrier ⊆ L.carrier) (i : Fin n) :
    ∃ (j : Fin m) (s : ℝ → ℝ), Continuous s ∧
      ∀ u ∈ Icc (0 : ℝ) 1, closureMap (T.arc i u) = L j (s u) := by
  have hγ : Continuous fun u : ℝ => closureMap (T.arc i (projIcc (0 : ℝ) 1 zero_le_one u)) :=
    contDiff_closureMap.continuous.comp
      ((T.arc_contDiff i).continuous.comp (continuous_subtype_val.comp continuous_projIcc))
  have hmem : ∀ u : ℝ, closureMap (T.arc i (projIcc (0 : ℝ) 1 zero_le_one u)) ∈ L.carrier :=
    fun u => h (mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨i, _, (projIcc _ _ _ u).2, rfl⟩)))
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier (isPreconnected_range hγ)
    (range_nonempty _) (range_subset_iff.2 hmem)
  obtain ⟨s, hs, hsL⟩ := Link.exists_continuous_lift_of_range_subset (L.contDiff j).continuous
    (L.periodic j) (fun _ _ he => (L.injective he).2) hγ hj
  refine ⟨j, s, hs, fun u hu => ?_⟩
  rw [← hsL, projIcc_of_mem zero_le_one hu]

/-- Along an arc the height changes as along the lift of its component. -/
theorem height_sub_eq (he : IsTubeLift L e) {i : Fin n} {j : Fin m} {s : ℝ → ℝ}
    (hs : Continuous s) (hsL : ∀ u ∈ Icc (0 : ℝ) 1, closureMap (T.arc i u) = L j (s u)) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (e j (s u)).2 - (e j (s v)).2 = (T.arc i u).2 - (T.arc i v).2 := by
  have hint : ∀ u ∈ Icc (0 : ℝ) 1,
      (e j (s u)).2 - (T.arc i u).2 ∈ range ((↑) : ℤ → ℝ) := fun u hu => by
    obtain ⟨-, k, hk⟩ := (closureMap_eq_iff (he.norm_lt j (s u)) (T.norm_arc_lt i hu)).1
      (by rw [← he.apply_eq, hsL u hu])
    exact ⟨k, by rw [hk]; ring⟩
  have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range
  have hc : ContinuousOn (fun u => (e j (s u)).2 - (T.arc i u).2) (Icc 0 1) :=
    ((continuous_snd.comp ((he.contDiff j).continuous.comp hs)).sub
      (continuous_snd.comp (T.arc_contDiff i).continuous)).continuousOn
  have := isPreconnected_Icc.constant_of_mapsTo hd hc hint hu hv
  linarith

/-- Near a point of the closure to which only one end of the tangle is glued, the component runs
along the arc of that end. -/
theorem eventually_exists_parameter (h : L.carrier = closureMap '' T.carrier) {i : Fin n}
    {j : Fin m} {s : ℝ → ℝ} (hs : Continuous s)
    (hsL : ∀ u ∈ Icc (0 : ℝ) 1, closureMap (T.arc i u) = L j (s u)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (huniq : ∀ y ∈ T.carrier, closureMap y = closureMap (T.arc i u₀) → y = T.arc i u₀) :
    ∀ᶠ t in 𝓝 (s u₀), ∃ u ∈ Icc (0 : ℝ) 1, s u = t := by
  set I := Ioo (s u₀ - Real.pi) (s u₀ + Real.pi) with hI
  have hI₀ : s u₀ ∈ I := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set B : Set (ℂ × ℝ) := (⋃ l ∈ {l | l ≠ Sum.inl i}, curve T l '' curveDomain n c l) ∪
    T.arc i '' (Icc 0 1 ∩ s ⁻¹' Iᶜ) with hB
  have hBc : IsCompact B := ((toFinite _).isCompact_biUnion fun l _ => isCompact_curve T l).union
    ((isCompact_Icc.inter_right (isOpen_Ioo.isClosed_compl.preimage hs)).image
      (T.arc_contDiff i).continuous)
  have hBT : B ⊆ T.carrier := by
    rw [carrier_eq_iUnion_curve]
    refine union_subset (iUnion₂_subset fun l _ => subset_iUnion_of_subset l subset_rfl) ?_
    exact subset_iUnion_of_subset (.inl i) (image_mono inter_subset_left)
  have hnot : L j (s u₀) ∉ closureMap '' B := by
    rintro ⟨y, hy, hye⟩
    obtain rfl := huniq y (hBT hy) (hye.trans (hsL u₀ hu₀).symm)
    rcases hy with hy | ⟨u, ⟨hu, hu'⟩, he⟩
    · obtain ⟨l, hl, t, ht, he⟩ := mem_iUnion₂.1 hy
      rcases l with l | l
      · exact hl (by rw [(T.arc_injective l i t ht u₀ hu₀ he).1])
      · exact T.arc_ne_circle i l u₀ hu₀ t he.symm
    · obtain ⟨-, rfl⟩ := T.arc_injective i i u hu u₀ hu₀ he
      exact hu' hI₀
  have hev := (L.contDiff j).continuous.continuousAt.eventually
    ((hBc.image contDiff_closureMap.continuous).isClosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [hev, isOpen_Ioo.mem_nhds hI₀] with t ht htI
  obtain ⟨y, hy, hye⟩ : L j t ∈ closureMap '' T.carrier := h ▸ L.apply_mem_carrier j t
  have hyB : y ∉ B := fun hy' => ht ⟨y, hy', hye⟩
  rw [carrier_eq_iUnion_curve] at hy
  obtain ⟨l, u, hu, rfl⟩ := mem_iUnion.1 hy
  by_cases hl : l = Sum.inl i
  · subst hl
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hu
    refine ⟨u, hu1, ?_⟩
    have huI : s u ∈ I := by
      by_contra hc
      exact hyB (Or.inr ⟨u, ⟨hu1, hc⟩, rfl⟩)
    obtain ⟨-, k, hk⟩ := L.injective ((hsL u hu1).symm.trans hye)
    obtain rfl : k = 0 := by
      have h1 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← hk, abs_lt]
        exact ⟨by linarith [huI.1, htI.2], by linarith [huI.2, htI.1]⟩
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa [sub_eq_zero] using hk
  · exact absurd (Or.inl (mem_iUnion₂.2 ⟨l, hl, mem_image_of_mem _ hu⟩)) hyB

/-- **A tangle whose points form a link when its end discs are glued has matched ends.** -/
theorem hasMatchedEnds_of_carrier_eq (h : L.carrier = closureMap '' T.carrier) :
    T.HasMatchedEnds := by
  have key : ∀ (z : ℂ) (a b : ℝ), (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) → (z, a) ∈ T.carrier →
      (z, b) ∈ T.carrier := by
    intro z a b hab hz
    by_contra hb
    obtain ⟨⟨i, β⟩, hp⟩ := (mem_carrier_iff_endPoint T (x := (z, a))
      (hab.imp And.left And.left)).1 hz
    obtain ⟨w, hw₀, hmem, hp'⟩ : ∃ w : ℝ, (w = 0 ∨ w = 1) ∧ w ∈ Icc (0 : ℝ) 1 ∧
        T.arc i w = (z, a) := ⟨_, by cases β <;> simp, by cases β <;> simp, hp⟩
    obtain ⟨j, s, hs, hsL⟩ := exists_arc_parameter h.ge i
    have huniq : ∀ y ∈ T.carrier, closureMap y = closureMap (T.arc i w) → y = T.arc i w := by
      intro y hy hye
      rw [hp'] at hye ⊢
      obtain ⟨hy1, k, hk⟩ := (closureMap_eq_iff (norm_lt_of_mem_carrier hy)
        (norm_lt_of_mem_carrier hz)).1 hye
      obtain ⟨y1, y2⟩ := y
      obtain rfl : y1 = z := hy1
      have hk' : y2 = a + k := hk
      have hy2 : y2 ∈ Icc (0 : ℝ) 1 := (carrier_spec T hy).2.1
      have hya : y2 = a ∨ y2 = b := by
        rcases eq_or_ne k 0 with rfl | hk0
        · exact Or.inl (by simpa using hk')
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> right <;> rcases le_abs.1 h1 with h2 | h2 <;>
          linarith [hy2.1, hy2.2]
      rcases hya with rfl | rfl
      exacts [rfl, absurd hy hb]
    have hev := eventually_exists_parameter h hs hsL hmem huniq
    obtain ⟨t, ⟨u, hu, rfl⟩, hut⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (s w)))).exists
    obtain ⟨t, ⟨v, hv, rfl⟩, hvt⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (s w)))).exists
    obtain ⟨w', hw, hws⟩ := intermediate_value_uIcc (a := u) (b := v) hs.continuousOn
      (mem_uIcc.2 (Or.inl ⟨le_of_lt hut, le_of_lt hvt⟩))
    have hw1 : w' ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hu hv hw
    obtain ⟨-, rfl⟩ := T.arc_injective i i w' hw1 w hmem
      (huniq _ (Or.inl (mem_iUnion.2 ⟨i, w', hw1, rfl⟩)) (by rw [hsL w' hw1, hws, hsL w hmem]))
    have hne : w' ≠ u ∧ w' ≠ v := ⟨fun e => by rw [e] at hut; exact lt_irrefl _ hut,
      fun e => by rw [e] at hvt; exact lt_irrefl _ hvt⟩
    rcases mem_uIcc.1 hw with hw | hw <;> rcases hw₀ with h0 | h0 <;> rw [h0] at hw hne
    · exact hne.1 (le_antisymm hu.1 hw.1)
    · exact hne.2 (le_antisymm hw.2 hv.2)
    · exact hne.2 (le_antisymm hv.1 hw.1)
    · exact hne.1 (le_antisymm hw.2 hu.2)
  exact fun z => ⟨key z 0 1 (Or.inl ⟨rfl, rfl⟩), key z 1 0 (Or.inr ⟨rfl, rfl⟩)⟩

end FurtherTheorems.BraidDetection

end
