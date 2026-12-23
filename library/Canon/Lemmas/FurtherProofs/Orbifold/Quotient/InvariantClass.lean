/-
Gauge transformations which carry a solution to its image under an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IrreducibleLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedEnds

/-!
# Invariant classes of solutions

Let a four-dimensional orbifold with cylindrical ends be the quotient of a connected manifold by an
involution, and let the involution carry a solution over the manifold to its transform by `u`.  The
product of `u` and its image keeps the solution, so it is `1` or `-1`.  It is `1` if the limits of
the solution come from the quotient: at the ends `u` is close to such a product for the limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.mul_move_eq_one`: the product is `1`.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} [∀ k, ConnectedSpace (Cover J (N k).Slice)]
  [∀ k, CompactSpace (Cover J (N k).Slice)] {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F.onCover.Ends (fun k => (N k).onCover) ε} {s : Finset (Move I M)} {m : Move I M}

/-- In a gauge `w` in which a connection tends to a limit which comes from the quotient, the
involution nearly keeps the connection.  So `u`, which carries it to its image, is close to the
quotient of `w` and its image, or to the negative of this quotient. -/
private theorem QuaternionBundle.Ends.IsBelow.exists_norm_sub_one_le (h : W.IsBelow W')
    (hs : IsInvolution s m) {A : Cover I M → FormSpace} (hA : F.onCover.IsConnection A)
    {u g : Cover I M → ℍ[ℝ]} (hu : u ∈ F.onCover.gaugeGroup) (hg : g ∈ F.onCover.gaugeGroup)
    (huA : ∀ y ∈ regular, F.onCover.gaugeTransform u A y = A (move m y))
    {B' : ∀ k, (N k).onCover.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hgA : W'.IsAsymptotic (F.onCover.gaugeTransform g A) B')
    {a : ∀ k, (N k).onCover.Slice → ℍ[ℝ]} (ha : ∀ k, a k ∈ (N k).onCover.bundle.gaugeGroup)
    {b : ∀ k, (N k).onCover.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ k, (N k).onCover.bundle.IsConnection (b k))
    (hab : ∀ k, (N k).onCover.bundle.gaugeTransform (a k) (B' k) = b k)
    (hbp : ∀ k, ∀ q q' : Cover J (N k).Slice, proj q = proj q' → b k q = b k q') {k : κ} {C : ℝ≥0}
    (hC : (N k).onCover.bundle.HasGap (b k) C) :
    ∃ y ∈ regular, ‖u y * u (move m y) - 1‖ ≤ 1 := by
  have hsrc (y : Cover I M) : y ∈ (move m).source := hs.source_eq ▸ mem_univ y
  have hmat {y : Cover I M} (hy : y ∈ regular) : IsMatched m y := ⟨hsrc y, .inl hy⟩
  have hck : ConnectedSpace (N k).onCover.Slice :=
    inferInstanceAs (ConnectedSpace (Cover J (N k).Slice))
  obtain ⟨D, hD0, hD⟩ := hC.exists_norm_sub_le_or (hb k)
  set η : ℝ := (4 * (D + 1))⁻¹ with hη
  have hη0 : 0 < η := by positivity
  -- a connection which is constant far out and which the involution keeps there
  obtain ⟨β, hβ, hβB⟩ := InstantonKnot.exists_isConnection_eq (Φ := W'.toEnd) W'.isEndSystem hb
  -- the limits of the gauge transformation which we look for
  obtain ⟨v, hv⟩ := W'.isEndSystem.exists_map_eq_apply fun k p => a k p.2
  have hvs {k : κ} {p : ℝ × (N k).onCover.Slice} (hp : p ∈ (W'.endAt k).map.source) :
      v ∘ (W'.endAt k).map =ᶠ[𝓝 p] fun q => a k q.2 := by
    filter_upwards [(W'.endAt k).map.open_source.mem_nhds hp] with q hq using hv k q hq
  obtain ⟨w₀, K, hw₀, hK, -, hw₀v⟩ := InstantonKnot.QuaternionBundle.exists_isSmooth_eq
    (F := F.onCover) (v := v) W'.isEndSystem.isExhaustion (W'.isEndSystem.isCompact_le 0)
    fun y hy => by
      obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (not_le.1 hy)
      exact (W'.toEnd k).isSmoothAt_of_eventuallyEq hp (ha k).1 (hvs hp)
  obtain ⟨c₁, hc₁⟩ := (hK.image W'.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨A₀, c₂, hA₀, hA₀'⟩ := hgA
  obtain ⟨c₃, hc₃⟩ := hA₀'.exists_norm_le hη0
  obtain ⟨c, hcc₁, hcc₂, hcc₃, hc1⟩ : ∃ c, c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧ 1 ≤ c :=
    ⟨max (max c₁ c₂) (max c₃ 1), by simp, by simp, by simp, by simp⟩
  have hmap {k : κ} {p : ℝ × (N k).onCover.Slice} (hp : p ∈ (W'.endAt k).map.source) :
      W'.time ((W'.endAt k).map p) = ε k * p.1 := W'.isEndSystem.apply_map k p hp
  have hend {y : Cover I M} (hy : c < W'.time y) : ∃ k p, p ∈ (W'.endAt k).map.source ∧
      c < ε k * p.1 ∧ (W'.endAt k).map p = y := by
    obtain ⟨k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (one_pos.trans (hc1.trans_lt hy))
    exact ⟨k, p, hp, hy.trans_eq (hmap hp), rfl⟩
  set w := g * w₀ with hww
  have hw : F.onCover.IsSmooth w := InstantonKnot.QuaternionBundle.isSmooth_mul hg.1 hw₀
  have hw₀p {k : κ} {p : ℝ × (N k).onCover.Slice} (hp : p ∈ (W'.endAt k).map.source)
      (hcp : c < ε k * p.1) : w₀ ∘ (W'.endAt k).map =ᶠ[𝓝 p] fun q => a k q.2 := by
    have h1 : (W'.endAt k).map p ∉ K := fun hpK => by
      have h2 := hc₁ (mem_image_of_mem _ hpK)
      rw [hmap hp] at h2
      exact (hcc₁.trans_lt hcp).not_ge h2
    filter_upwards [hvs hp, ((W'.endAt k).map.continuousAt hp).eventually_mem
      (hK.isClosed.isOpen_compl.mem_nhds h1)] with q hq hqK using (hw₀v _ hqK).trans hq
  have hw₀1 {y : Cover I M} (hy : c < W'.time y) : ‖w₀ y‖ = 1 := by
    obtain ⟨k, p, hp, hcp, rfl⟩ := hend hy
    exact (congrArg norm (hw₀p hp hcp).self_of_nhds).trans ((ha k).2 _)
  have hw1 {y : Cover I M} (hy : c < W'.time y) : ‖w y‖ = 1 := by
    rw [hww, Pi.mul_apply, norm_mul, hg.2, hw₀1 hy, one_mul]
  have hwA {y : Cover I M} (hy : c < W'.time y) : ‖F.onCover.gaugeTransform w A y - β y‖ ≤ η := by
    have h1 : β y = F.onCover.gaugeTransform w₀ A₀ y := by
      obtain ⟨k, p, hp, hcp, rfl⟩ := hend hy
      refine (hβB k p.1 p.2 (hc1.trans_lt hcp)).trans ?_
      rw [← hab k]
      exact ((W'.toEnd k).gaugeTransform_map_eq hp (ha k).1 (hw₀p hp hcp)
        (hA₀ k p.1 p.2 (hcc₂.trans_lt hcp))).symm
    rw [hww, InstantonKnot.QuaternionBundle.gaugeTransform_mul_apply (hg.1.isDiffAt y)
      (hw₀.isDiffAt y) (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hg y), h1,
      InstantonKnot.QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hw₀1 hy)]
    exact hc₃ y (hcc₃.trans hy.le)
  -- the image of this gauge
  have htime (y : Cover I M) : W'.time (move m y) = W'.time y := by
    rw [← h.time_proj, ← h.time_proj, hs.proj_move]
  set v' := u * F.along m w with hvv
  have hv' : F.onCover.IsSmooth v' := InstantonKnot.QuaternionBundle.isSmooth_mul hu.1 <|
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      F.isSmoothAt_along (hw.isSmoothAt _) (hsrc y)
  have hv'1 {y : Cover I M} (hy : c < W'.time y) : ‖v' y‖ = 1 := by
    have h1 : ‖F.along m w y‖ = ‖w (move m y)‖ := by
      simp only [MetricBundle.along, LinearIsometryEquiv.norm_map]
    rw [hvv, Pi.mul_apply, norm_mul, hu.2, one_mul, h1, hw1 (by rwa [htime])]
  have hO : IsOpen {y : Cover I M | c < W'.time y} :=
    isOpen_lt continuous_const W'.isEndSystem.contMDiff.continuous
  have hv'A {y : Cover I M} (hy : c < W'.time y) :
      ‖F.onCover.gaugeTransform v' A y - β y‖ ≤ η := by
    have h1 : ContinuousAt (fun y => ‖F.onCover.gaugeTransform v' A y - β y‖) y :=
      InstantonKnot.MetricBundle.continuousAt_norm_sub
        (hA.isSmoothAt_gaugeTransform (eventually_of_mem (hO.mem_nhds hy) fun z hz =>
          ⟨hv'.isSmoothAt z, hv'1 hz⟩)).1 (hβ.1.isSmoothAt y)
    have : (𝓝[(regular : Set (Cover I M))] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)
    refine le_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := regular))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hy)] with z hz hzc
    have h2 : β z = β (move m z) := by
      obtain ⟨k, p, hp, hcp, rfl⟩ := hend hzc
      obtain ⟨q, hq, hqp⟩ := h.exists_move_map (((W'.endAt k).mem_source_map p).1 hp) (hsrc _)
      rw [hqp]
      exact (hβB k p.1 p.2 (hc1.trans_lt hcp)).trans ((congrArg _ (hbp k _ _ hq.symm)).trans
        (hβB k p.1 q (hc1.trans_lt hcp)).symm)
    rw [hvv, InstantonKnot.QuaternionBundle.gaugeTransform_mul_apply (hu.1.isDiffAt z)
      (InstantonKnot.MetricBundle.IsSmoothAt.isDiffAt (F.isSmoothAt_along (hw.isSmoothAt _)
        (hsrc z))) (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hu z),
      gaugeTransform_along_eq (hmat hz) (hw.isDiffAt _) (huA z hz), h2]
    exact hwA (by rwa [htime])
  -- slices
  have hslice {f : Cover I M → ℍ[ℝ]} (hf : F.onCover.IsSmooth f)
      (hf1 : ∀ y, c < W'.time y → ‖f y‖ = 1)
      (hfA : ∀ y, c < W'.time y → ‖F.onCover.gaugeTransform f A y - β y‖ ≤ η) {t : ℝ}
      (ht : c < ε k * t) :
      (fun q => f ((W'.endAt k).map (t, q))) ∈ (N k).onCover.bundle.gaugeGroup ∧
        ∀ q, ‖(N k).onCover.bundle.gaugeTransform (fun q => f ((W'.endAt k).map (t, q)))
          ((W'.toEnd k).slice A t) q - b k q‖ ≤ η := by
    have ht0 : 0 < ε k * t := one_pos.trans (hc1.trans_lt ht)
    have hq (q : (N k).onCover.Slice) := ((W'.endAt k).mem_source_map (t, q)).2 ht0
    have hqc (q : (N k).onCover.Slice) : c < W'.time ((W'.endAt k).map (t, q)) :=
      ht.trans_eq (hmap (hq q)).symm
    refine ⟨⟨InstantonKnot.MetricBundle.isSmooth_slice_of_isSmoothAt
      (f := f ∘ (W'.endAt k).map) fun q => ((W'.endAt k).isIdentification.isSmoothAt_comp_iff
        (hq q)).2 (hf.isSmoothAt _), fun q => hf1 _ (hqc q)⟩, fun q => ?_⟩
    have h1 := hfA _ (hqc q)
    rw [show β ((W'.endAt k).map (t, q)) = _ from hβB k t q (hc1.trans_lt ht)] at h1
    have h2 := congrFun ((W'.toEnd k).slice_gaugeTransform hf A ht0) q
    refine (congrArg (fun x => ‖x - b k q‖) h2.symm).trans_le
      ((InstantonKnot.norm_tailForm_le (F.onCover.gaugeTransform f A ((W'.endAt k).map (t, q)) -
        InstantonKnot.liftForm (b k q))).trans h1)
  -- a regular point far out and its image
  have hO' : IsOpen {p : ℝ × (N k).onCover.Slice | c < ε k * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hO's : {p : ℝ × (N k).onCover.Slice | c < ε k * p.1} ⊆ (W'.endAt k).map.source :=
    fun p hp => ((W'.endAt k).mem_source_map p).2 (one_pos.trans (hc1.trans_lt hp))
  obtain ⟨q₀⟩ : Nonempty (N k).onCover.Slice := inferInstance
  obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := (dense_regular (I := I) (X := M)).inter_open_nonempty _
    ((W'.endAt k).map.isOpen_image_of_subset_source hO' hO's) <| Nonempty.image _
      ⟨(ε k * (c + 1), q₀), show c < ε k * (ε k * (c + 1)) by
        rw [← mul_assoc, W.sign_mul_self, one_mul]
        exact lt_add_one _⟩
  obtain ⟨q, -, hqp⟩ := h.exists_move_map (((W'.endAt k).mem_source_map p).1 (hO's hp)) (hsrc _)
  refine ⟨_, hy, ?_⟩
  -- both gauges agree on its slice up to the sign
  obtain ⟨h1, h2⟩ := hslice hw (fun _ => hw1) (fun _ => hwA) hp
  obtain ⟨h3, h4⟩ := hslice hv' (fun _ => hv'1) (fun _ => hv'A) hp
  have hDη : D * η ≤ 1 / 4 := by
    rw [hη, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h5 := InstantonKnot.QuaternionBundle.forall_norm_sub_le_or isPreconnected_univ
    (fun q _ => ⟨h1.1.isSmoothAt q, h1.2 q⟩) (fun q _ => h3.1.isSmoothAt q)
    (by norm_num : (1 / 4 : ℝ) < 1) fun q _ =>
      (hD _ _ h1 _ h3 η h2 h4 q).imp (·.trans hDη) (·.trans hDη)
  set y := (W'.endAt k).map p
  have hy' : move m y ∈ regular := (move_mem_regular_iff m (hsrc y)).2 hy
  have hv'y : v' y = u y * w (move m y) := by
    rw [hvv, Pi.mul_apply, F.along_eq (hmat hy)]
  have hv'y' : v' (move m y) = u (move m y) * w y := by
    rw [hvv, Pi.mul_apply, F.along_eq (hmat hy'), hs.move_move]
  have hw1' : ‖w y‖ = 1 := hw1 (hp.trans_eq (hmap (hO's hp)).symm)
  suffices h6 : ‖(u y * u (move m y) - 1) * w y‖ ≤ 1 / 4 + 1 / 4 by
    rw [norm_mul, hw1', mul_one] at h6
    linarith
  have hu1 (x : ℍ[ℝ]) : ‖u y * x‖ = ‖x‖ := by rw [norm_mul, hu.2, one_mul]
  rcases h5 with h5 | h5
  · have h6 : ‖w y - v' y‖ ≤ 1 / 4 := h5 p.2 (mem_univ _)
    have h7 : ‖w (move m y) - v' (move m y)‖ ≤ 1 / 4 := hqp ▸ h5 q (mem_univ _)
    rw [hv'y] at h6
    rw [hv'y', ← hu1] at h7
    refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans
      (add_le_add ((norm_neg _).trans_le h6) ((norm_neg _).trans_le h7)))
    noncomm_ring
  · have h6 : ‖w y + v' y‖ ≤ 1 / 4 := h5 p.2 (mem_univ _)
    have h7 : ‖w (move m y) + v' (move m y)‖ ≤ 1 / 4 := hqp ▸ h5 q (mem_univ _)
    rw [hv'y] at h6
    rw [hv'y', ← hu1] at h7
    refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans
      (add_le_add ((norm_neg _).trans_le h6) h7))
    noncomm_ring

variable [PreconnectedSpace (Cover I M)] [Finite κ]

/-- **The gauge transformation of an invariant class.**  Let the involution carry a solution over
the manifold to a transform of it by `u`, and let its limits come from the quotient.  Then `u` is
the inverse of its image. -/
theorem QuaternionBundle.Ends.IsBelow.mul_move_eq_one [Nonempty κ] (h : W.IsBelow W')
    (hs : IsInvolution s m) (hN : ∀ k, (N k).term = 0) (hN' : ∀ k, (N k).onCover.term.IsRegular)
    {A : Cover I M → FormSpace} (hA : F.onCover.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W'.withLimits fun k => SliceDatum.coverClass (hN k) (x k))
    (hAs : ∀ k, ∃ R, (W'.toEnd k).IsSolutionAfter A R) {u : Cover I M → ℍ[ℝ]}
    (hu : u ∈ F.onCover.gaugeGroup) (huA : F.onCover.gaugeTransform u A = F.forms.along m A)
    {y : Cover I M} (hy : y ∈ regular) : u y * u (move m y) = 1 := by
  have hsrc (y : Cover I M) : y ∈ (move m).source := hs.source_eq ▸ mem_univ y
  have hmat {y : Cover I M} (hy : y ∈ regular) : IsMatched m y := ⟨hsrc y, .inl hy⟩
  have hreg {y : Cover I M} (hy : y ∈ regular) : move m y ∈ regular :=
    (move_mem_regular_iff m (hsrc y)).2 hy
  have hA' {y : Cover I M} (hy : y ∈ regular) : F.onCover.gaugeTransform u A y = A (move m y) :=
    (congrFun huA y).trans (F.forms.along_eq (hmat hy))
  have halong {f : Cover I M → ℍ[ℝ]} (hf : F.onCover.IsSmooth f) :
      F.onCover.IsSmooth (F.along m f) :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      F.isSmoothAt_along (hf.isSmoothAt _) (hsrc y)
  have hnorm (f : Cover I M → ℍ[ℝ]) (y : Cover I M) : ‖F.along m f y‖ = ‖f (move m y)‖ := by
    simp only [MetricBundle.along, LinearIsometryEquiv.norm_map]
  have hv : F.along m u ∈ F.onCover.gaugeGroup :=
    ⟨halong hu.1, fun y => (hnorm u y).trans (hu.2 _)⟩
  have hck (k : κ) : ConnectedSpace (N k).onCover.Slice :=
    inferInstanceAs (ConnectedSpace (Cover J (N k).Slice))
  -- the product with the image keeps the connection
  have hz : F.onCover.gaugeTransform (u * F.along m u) A = A := by
    refine (hA.gaugeTransform (mul_mem hu hv)).1.eq_of_dense hA.1 dense_regular fun y hy => ?_
    rw [InstantonKnot.QuaternionBundle.gaugeTransform_mul hu hv,
      gaugeTransform_along_eq (hmat hy) (hu.1.isDiffAt _) (hA' hy), hA' (hreg hy), hs.move_move]
  rcases (W'.isIrreducible hN' hA hx hAs).eq_one_or_eq_neg_one hA (mul_mem hu hv) hz with h1 | h1
  · rw [← F.along_eq (s := u) (hmat hy)]
    exact congrFun h1 y
  -- the limits
  obtain ⟨g, hg, B', hB', hgA⟩ := W'.exists_isAsymptotic hN' hA hx hAs
  choose B hB using fun k => Quotient.exists_rep (x k)
  choose a ha haB using fun k => show (N k).onCover.bundle.IsGaugeEquivalent (B' k).1
    ((B k).1 ∘ proj) from Quotient.exact ((hB' k).trans (by rw [← hB k]; rfl))
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨C, hC⟩ := (hN' k).exists_hasGap ((SliceDatum.isCritical_comp_proj_iff (hN k)).2 (B k).2)
  obtain ⟨z, hz, hzu⟩ := h.exists_norm_sub_one_le hs hA hu hg (fun y hy => hA' hy) hgA ha
    (fun k => isConnection_comp_proj_iff.2 (B k).2.1) haB (fun k q q' hq => congrArg (B k).1 hq) hC
  have h2 : u z * u (move m z) = -1 := by
    rw [← F.along_eq (s := u) (hmat hz)]
    exact congrFun h1 z
  rw [h2, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_one] at hzu
  norm_num at hzu

end FurtherProofs.Orbifold
