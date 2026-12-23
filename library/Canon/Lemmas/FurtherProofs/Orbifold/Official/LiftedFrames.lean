/-
Frames of lifts of bifold bundles to determinant one.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Meridian
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas

/-!
# Frames of lifts

A lift of a bifold bundle to determinant one is a bundle of unit quaternions.  A frame of it lies
over a frame of the bifold bundle.  Over simply connected sets each frame of the bifold bundle has
two such lifts.  If a bundle is marked by a curve, no frame which extends across the curve has a
lift off the curve.

## Main definitions

* `IsFrameOver P V G`: frames of a bifold bundle over a set of regular points.
* `IsLiftedFrame L V G s`: frames of a lift.

## Main results

* `exists_isLiftedFrame`: frames over simply connected sets have lifts.
* `IsLiftedFrame.eq_or_eq_neg`: two lifts differ by a sign.
* `IsFrameOver.exists_spinLift`: a bundle with a frame has a lift with a frame.
* `IsFrameOver.not_isLiftedFrame`: frames across the curve of a marking have none.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (exists_continuousOn_lifts paritySign paritySign_add)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {R V W : Set M}

/-- The rotations `G` are a continuous frame of the bundle `P` over the regular points in `V`. -/
structure IsFrameOver (P : BifoldBundle A) (V : Set M) (G : FrameZeroForm A) : Prop where
  isRotation {i x} : A.IsRegularPoint i x → A.chart i x ∈ V → IsRotation (G i x)
  mul_eq {i j x y} : A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
    A.chart i x ∈ V → P.transition i j x y * G i x = G j y
  continuousOn (i) : ContinuousOn (G i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ V}

/-- The unit quaternions `s` lie over the frame `G` and are a frame of the lift `L` over `V`. -/
structure IsLiftedFrame (L : SpinLift P R) (V : Set M) (G : FrameZeroForm A)
    (s : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) : Prop where
  liftsRotation {p x} : p ∈ L.pieces → x ∈ p.2 → A.chart p.1 x ∈ V → LiftsRotation (s p x) (G p.1 x)
  mul_eq {p q x y} : p ∈ L.pieces → q ∈ L.pieces → x ∈ p.2 → y ∈ q.2 →
    A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ V → L.lift p q x y * s p x = s q y
  continuousOn {p} : p ∈ L.pieces → ContinuousOn (s p) {x ∈ p.2 | A.chart p.1 x ∈ V}

/-- A frame restricts to smaller sets. -/
theorem IsFrameOver.mono {G : FrameZeroForm A} (h : IsFrameOver P V G) (hW : W ⊆ V) :
    IsFrameOver P W G where
  isRotation hx hm := h.isRotation hx (hW hm)
  mul_eq hx hy e hm := h.mul_eq hx hy e (hW hm)
  continuousOn i := (h.continuousOn i).mono fun _ hx => ⟨hx.1, hW hx.2⟩

variable {L : SpinLift P R} {G : FrameZeroForm A}
  {s s' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}

/-- The points of a chart over an open set. -/
private theorem isOpen_over {i : A.Index} {D : Set (Coord n)} (hD : IsOpen D)
    (hd : D ⊆ A.domain i) (hV : IsOpen V) : IsOpen {x ∈ D | A.chart i x ∈ V} :=
  ((A.continuousOn_chart i).mono hd).isOpen_inter_preimage hD hV

private theorem isOpen_over_piece (L : SpinLift P R) {p : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) (hV : IsOpen V) : IsOpen {x ∈ p.2 | A.chart p.1 x ∈ V} :=
  isOpen_over (L.isOpen_piece p hp).1 (fun x hx => ((L.isOpen_piece p hp).2 x hx).1.1) hV

/-! ### Signs -/

/-- A lift of a frame restricts to smaller sets. -/
theorem IsLiftedFrame.mono (h : IsLiftedFrame L V G s) (hW : W ⊆ V) : IsLiftedFrame L W G s where
  liftsRotation hp hx hm := h.liftsRotation hp hx (hW hm)
  mul_eq hp hq hx hy e hm := h.mul_eq hp hq hx hy e (hW hm)
  continuousOn hp := (h.continuousOn hp).mono fun _ hx => ⟨hx.1, hW hx.2⟩

/-- The other lift of a frame. -/
theorem IsLiftedFrame.neg (h : IsLiftedFrame L V G s) : IsLiftedFrame L V G (-s) where
  liftsRotation hp hx hm := by
    simpa using lifts_mul FlatModel.liftsRotation_neg_one (h.liftsRotation hp hx hm)
  mul_eq hp hq hx hy e hm := by
    simp [h.mul_eq hp hq hx hy e hm]
  continuousOn hp := (h.continuousOn hp).neg

/-- The points over which two lifts of a frame agree. -/
private def agreeSet (L : SpinLift P R) (s s' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) :
    Set M :=
  {m | ∃ p ∈ L.pieces, ∃ x ∈ p.2, A.chart p.1 x = m ∧ s' p x = s p x}

private theorem mem_agreeSet_iff (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L V G s')
    {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2)
    (hm : A.chart p.1 x ∈ V) : A.chart p.1 x ∈ agreeSet L s s' ↔ s' p x = s p x := by
  refine ⟨fun ⟨q, hq, y, hy, e, k⟩ => ?_, fun k => ⟨p, hp, x, hx, rfl, k⟩⟩
  rw [← h.mul_eq hq hp hy hx e (e ▸ hm), ← h'.mul_eq hq hp hy hx e (e ▸ hm), k]

private theorem isOpen_agreeSet (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L V G s')
    (hV : IsOpen V) : IsOpen (V ∩ agreeSet L s s') := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨hm, p, hp, x, hx, rfl, k⟩
  have ho := isOpen_over_piece L hp hV
  have h1 : ContinuousOn (fun r => ‖s' p r - s p r‖) {x ∈ p.2 | A.chart p.1 x ∈ V} :=
    ((h'.continuousOn hp).sub (h.continuousOn hp)).norm
  have h2 := h1.isOpen_inter_preimage ho (isOpen_Iio (a := (2 : ℝ)))
  refine mem_of_superset ((A.isOpen_image p.1 _ h2 fun r hr =>
    ((L.isOpen_piece p hp).2 r hr.1.1).1.1).mem_nhds ⟨x, ⟨⟨hx, hm⟩, by simp [k]⟩, rfl⟩) ?_
  rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
  refine ⟨hr.2, (mem_agreeSet_iff h h' hp hr.1 hr.2).2 ?_⟩
  refine (CircleModel.eq_or_neg_of_lifts (h'.liftsRotation hp hr.1 hr.2)
    (h.liftsRotation hp hr.1 hr.2)).resolve_right fun e => ?_
  rw [mem_preimage, e, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul,
    (h.liftsRotation hp hr.1 hr.2).1] at hr'
  norm_num at hr'

private theorem sdiff_agreeSet (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L V G s')
    (hV : V ⊆ R) : V \ agreeSet L s s' = V ∩ agreeSet L (-s) s' := by
  ext m
  refine and_congr_right fun hm => ?_
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (hV hm)
  rw [mem_agreeSet_iff h h' hp hx hm, mem_agreeSet_iff h.neg h' hp hx hm]
  refine ⟨(CircleModel.eq_or_neg_of_lifts (h'.liftsRotation hp hx hm)
    (h.liftsRotation hp hx hm)).resolve_left, fun h1 h2 => ?_⟩
  have h3 := (h.liftsRotation hp hx hm).1
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
  rw [self_eq_neg.1 (h2.symm.trans h1), norm_zero] at h3
  exact zero_ne_one h3

/-- Two lifts of one frame differ by a sign. -/
theorem IsLiftedFrame.eq_or_eq_neg (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L V G s')
    (hV : IsOpen V) (hV' : IsPreconnected V) (hVR : V ⊆ R) :
    (∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ V → s' p x = s p x) ∨
      ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ V → s' p x = -s p x := by
  have h1 := sdiff_agreeSet h h' hVR
  refine (isPreconnected_iff_subset_of_disjoint.1 hV' _ _ (isOpen_agreeSet h h' hV)
    (h1 ▸ isOpen_agreeSet h.neg h' hV) (inter_union_sdiff V _).superset ?_).imp
      (fun h2 p hp x hx hm => (mem_agreeSet_iff h h' hp hx hm).1 (h2 hm).2)
        fun h2 p hp x hx hm => (mem_agreeSet_iff h.neg h' hp hx hm).1 (h1 ▸ h2 hm).2
  exact eq_empty_of_forall_notMem fun m hm => hm.2.2.2 hm.2.1.2

/-- Lifts over two open sets can be glued if they agree. -/
theorem IsLiftedFrame.union (h : IsLiftedFrame L V G s) (h' : IsLiftedFrame L W G s')
    (hV : IsOpen V) (hW : IsOpen W)
    (he : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ V ∩ W → s' p x = s p x) :
    ∃ s, IsLiftedFrame L (V ∪ W) G s := by
  classical
  let t : A.Index × Set (Coord n) → Coord n → ℍ[ℝ] := fun p x =>
    if A.chart p.1 x ∈ V then s p x else s' p x
  have h1 {p x} (hm : A.chart p.1 x ∈ V) : t p x = s p x := if_pos hm
  have h2 {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hm : A.chart p.1 x ∈ W) :
      t p x = s' p x := by
    by_cases hm' : A.chart p.1 x ∈ V
    · rw [h1 hm', he p hp x hx ⟨hm', hm⟩]
    · exact if_neg hm'
  refine ⟨t, fun {p x} hp hx hm => ?_, fun {p q x y} hp hq hx hy e hm => ?_,
    fun {p} hp x hx => ?_⟩
  · rcases hm with hm | hm
    · exact h1 hm ▸ h.liftsRotation hp hx hm
    · exact h2 hp hx hm ▸ h'.liftsRotation hp hx hm
  · rcases hm with hm | hm
    · rw [h1 hm, h1 (e ▸ hm), h.mul_eq hp hq hx hy e hm]
    · rw [h2 hp hx hm, h2 hq hy (e ▸ hm), h'.mul_eq hp hq hx hy e hm]
  · rcases hx.2 with hm | hm
    · have h3 := (isOpen_over_piece L hp hV).mem_nhds ⟨hx.1, hm⟩
      refine (((h.continuousOn hp).continuousAt h3).congr ?_).continuousWithinAt
      filter_upwards [h3] with r hr using (h1 hr.2).symm
    · have h3 := (isOpen_over_piece L hp hW).mem_nhds ⟨hx.1, hm⟩
      refine (((h'.continuousOn hp).continuousAt h3).congr ?_).continuousWithinAt
      filter_upwards [h3] with r hr using (h2 hp hr.1 hr.2).symm

/-- Lifts of a turned frame. -/
theorem IsLiftedFrame.mul (h : IsLiftedFrame L V G s) {q : M → ℍ[ℝ]} {t : M → End3}
    (hq : ContinuousOn q V) (ht : ∀ m ∈ V, LiftsRotation (q m) (t m)) :
    IsLiftedFrame L V (fun i x => G i x * t (A.chart i x))
      fun p x => s p x * q (A.chart p.1 x) where
  liftsRotation hp hx hm := lifts_mul (h.liftsRotation hp hx hm) (ht _ hm)
  mul_eq hp hq hx hy e hm := by rw [← mul_assoc, h.mul_eq hp hq hx hy e hm, e]
  continuousOn {p} hp := (h.continuousOn hp).mul (hq.comp ((A.continuousOn_chart p.1).mono
    fun x hx => ((L.isOpen_piece p hp).2 x hx.1).1.1) fun _ hx => hx.2)

/-! ### Frames over simply connected sets -/

/-- Near each point a frame has a lift. -/
theorem exists_isLiftedFrame_nhds (L : SpinLift P R) (hV : IsOpen V)
    (hG : IsFrameOver P V G) {m : M} (hm : m ∈ V) (hmR : m ∈ R) :
    ∃ (N : Set M) (s : _), IsOpen N ∧ m ∈ N ∧ N ⊆ V ∧ IsLiftedFrame L N G s := by
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hmR
  have hr {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) := (L.isOpen_piece p hp).2 x hx
  obtain ⟨D, κ, hD, hxD, hDV, hκ, hκ'⟩ := exists_continuousOn_lifts (isOpen_over_piece L hp hV)
    ((hG.continuousOn p.1).mono fun x hx => ⟨(hr hp hx.1).1, hx.2⟩)
      (fun x hx => hG.isRotation (hr hp hx.1).1 hx.2) ⟨hx, hm⟩
  obtain ⟨k, hk, hxk, hkD⟩ := BifoldPart.exists_piece (O := ⟨V, hV⟩) (hr hp hx).1 hm
    (hD.mem_nhds hxD)
  have hinj : InjOn (A.chart p.1) k.domain := hk ▸ k.injOn_chart
  let σ : M → Coord n := Function.invFunOn (A.chart p.1) k.domain
  have hσ {r} (hr : r ∈ k.domain) : σ (A.chart p.1 r) = r := hinj.leftInvOn_invFunOn hr
  refine ⟨A.chart p.1 '' k.domain, fun q y => star (L.lift q p y (σ (A.chart q.1 y))) *
    κ (σ (A.chart q.1 y)), A.isOpen_image _ _ k.isOpen_domain fun r h =>
      (hr hp (hDV (hkD h)).1).1.1, ⟨x, hxk, rfl⟩, ?_, fun {q y} hq hy hm => ?_,
        fun {q o y z} hq ho hy hz e hm => ?_, fun {q} hq y hy => ?_⟩
  · rintro _ ⟨r, h, rfl⟩
    exact (hDV (hkD h)).2
  · obtain ⟨r, h, e⟩ := hm
    rw [← e, hσ h]
    have h1 := lifts_star (L.liftsRotation q hq p hp y hy r (hDV (hkD h)).1 e.symm)
    have h2 := hG.mul_eq (hr hq hy).1 (hr hp (hDV (hkD h)).1).1 e.symm (e ▸ (hDV (hkD h)).2)
    have h3 := lifts_mul h1.1 (hκ' r (hkD h))
    rwa [← h2, ← mul_assoc, star_mul_self_of_lifts
      (L.liftsRotation q hq p hp y hy r (hDV (hkD h)).1 e.symm), one_mul] at h3
  · obtain ⟨r, h, e'⟩ := hm
    have hrp := (hDV (hkD h)).1
    rw [← e, ← e', hσ h, ← L.lift_comp q hq o ho p hp y hy z hz r hrp e (e.symm.trans e'.symm),
      star_mul, ← mul_assoc, ← mul_assoc,
      (unit_mul_star (L.liftsRotation q hq o ho y hy z hz e).1).1, one_mul]
  · obtain ⟨hy, r, h, e⟩ := hy
    have hrp := (hDV (hkD h)).1
    obtain ⟨U, ψ, hU, hyU, hUd, hψy, hψm, hψ, hψc⟩ :=
      A.exists_lift q.1 p.1 y (hr hq hy).1.1 r (hr hp hrp).1.1 e.symm
    have h1 : ContinuousAt ψ y := hψ.continuousOn.continuousAt (hU.mem_nhds hyU)
    have h2 : ∀ᶠ t in 𝓝 y, ψ t ∈ k.domain := h1.eventually (k.isOpen_domain.mem_nhds (hψy ▸ h))
    have h3 : ContinuousWithinAt (fun t => L.lift q p t (ψ t)) {t ∈ U ∩ q.2 | ψ t ∈ p.2} y :=
      L.continuousOn_lift q hq p hp U ψ ⟨hU, hUd, hψm, hψ, hψc⟩ y ⟨⟨hyU, hy⟩, hψy ▸ hrp⟩
    have h4 : {t ∈ U ∩ q.2 | ψ t ∈ p.2} ∈ 𝓝 y := by
      filter_upwards [hU.mem_nhds hyU, (L.isOpen_piece q hq).1.mem_nhds hy, h2] with t h5 h6 h7
      exact ⟨⟨h5, h6⟩, (hDV (hkD h7)).1⟩
    have h5 : ContinuousAt κ (ψ y) := hκ.continuousAt (hD.mem_nhds (hψy ▸ hkD h))
    refine (((h3.continuousAt h4).star.mul (h5.comp h1)).congr ?_).continuousWithinAt
    filter_upwards [hU.mem_nhds hyU, h2] with t h6 h7
    rw [← hψc t h6, hσ h7]
    rfl

private theorem paritySign_injective : Function.Injective paritySign := fun a b h => by
  have h1 : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  unfold paritySign at h
  split_ifs at h with h2 h3 h3
  · exact h1 a b (iff_of_true h2 h3)
  · norm_num at h
  · norm_num at h
  · exact h1 a b (iff_of_false h2 h3)

/-- **Frames over simply connected sets** have lifts. -/
theorem exists_isLiftedFrame [LocallyPathConnectedSpace M] [SimplyConnectedSpace V] (hV : IsOpen V)
    (hVR : V ⊆ R) (hG : IsFrameOver P V G) : ∃ s, IsLiftedFrame L V G s := by
  classical
  have hV' := hV.locallyPathConnectedSpace
  choose N f hN hmN hNV hf using fun m : V => exists_isLiftedFrame_nhds L hV hG m.2 (hVR m.2)
  let g (i j : V) (m : V) : ZMod 2 := if (m : M) ∈ agreeSet L (f i) (f j) then 0 else 1
  -- the signs of the local lifts
  have hg {i j : V} {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hi : A.chart p.1 x ∈ N i)
      (hj : A.chart p.1 x ∈ N j) :
      f j p x = paritySign (g i j ⟨_, hNV i hi⟩) • f i p x := by
    have h1 := mem_agreeSet_iff ((hf i).mono inter_subset_left) ((hf j).mono inter_subset_right)
      hp hx ⟨hi, hj⟩
    by_cases h2 : A.chart p.1 x ∈ agreeSet L (f i) (f j)
    · simp [g, if_pos h2, paritySign, h1.1 h2]
    · have h3 := (CircleModel.eq_or_neg_of_lifts ((hf j).liftsRotation hp hx hj)
        ((hf i).liftsRotation hp hx hi)).resolve_left fun e => h2 (h1.2 e)
      simp [g, if_neg h2, paritySign, h3]
  have hne {i : V} {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hi : A.chart p.1 x ∈ N i) :
      f i p x ≠ 0 := norm_ne_zero_iff.1 (((hf i).liftsRotation hp hx hi).1 ▸ one_ne_zero)
  have hloc (i j : V) : IsLocallyConstant
      ((((↑) : V → M) ⁻¹' N i ∩ ((↑) : V → M) ⁻¹' N j).domRestrict (g i j)) := by
    have h1 := (hf i).mono (inter_subset_left : N i ∩ N j ⊆ _)
    have h2 := (hf j).mono (inter_subset_right : N i ∩ N j ⊆ _)
    have h3 := (hN i).inter (hN j)
    have h4 : N i ∩ N j ⊆ R := fun m hm => hVR (hNV i hm.1)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have h5 {O : Set M} (hO : IsOpen O) (hz : (z.1 : M) ∈ O) : ∀ᶠ y in 𝓝 z, (y.1 : M) ∈ O :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually (hO.mem_nhds hz)
    by_cases hz : (z.1 : M) ∈ agreeSet L (f i) (f j)
    · filter_upwards [h5 (isOpen_agreeSet h1 h2 h3) ⟨z.2, hz⟩] with y hy
      exact (if_pos hy.2).trans (if_pos hz).symm
    · have h6 : IsOpen ((N i ∩ N j) \ agreeSet L (f i) (f j)) :=
        sdiff_agreeSet h1 h2 h4 ▸ isOpen_agreeSet h1.neg h2 h3
      filter_upwards [h5 h6 ⟨z.2, hz⟩] with y hy
      exact (if_neg hy.2).trans (if_neg hz).symm
  have hcomp (i j k z : V) (hz : (z : M) ∈ N i ∩ N j ∩ N k) : g j k z + g i j z = g i k z := by
    obtain ⟨m, hm⟩ := z
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (hVR hm)
    have h1 := hg hp hx hz.1.2 hz.2
    rw [hg hp hx hz.1.1 hz.1.2, hg hp hx hz.1.1 hz.2, smul_smul, ← paritySign_add] at h1
    exact (paritySign_injective (smul_left_injective ℝ (hne hp hx hz.1.1) h1)).symm
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := exists_pathInvariant_of_cocycle
    (fun i => (hN i).preimage continuous_subtype_val) (fun z => ⟨z, hmN z⟩) hloc hcomp
  obtain ⟨a, ha⟩ := exists_potential_of_simplyConnected hΘ (T := V) continuous_id
  let s (p : A.Index × Set (Coord n)) (x : Coord n) : ℍ[ℝ] := if h : A.chart p.1 x ∈ V then
    paritySign (χ ⟨_, h⟩ ⟨_, h⟩ - a ⟨_, h⟩) • f ⟨_, h⟩ p x else 0
  have hs {i : V} {p} (hp : p ∈ L.pieces) {x} (hx : x ∈ p.2) (hi : A.chart p.1 x ∈ N i) :
      s p x = paritySign (χ i ⟨_, hNV i hi⟩ - a ⟨_, hNV i hi⟩) • f i p x := by
    have h1 := hNV i hi
    have h2 := hmN ⟨_, h1⟩
    simp only [s, dif_pos h1]
    rw [hg hp hx h2 hi, smul_smul, ← paritySign_add, hχ i _ _ ⟨hi, h2⟩, add_sub_right_comm]
  have hc (z : V) : ∀ᶠ m in 𝓝 (z : M), ∀ h : m ∈ V, χ z ⟨m, h⟩ - a ⟨m, h⟩ = χ z z - a z := by
    obtain ⟨W, ⟨hW, hWp⟩, hWN⟩ := (path_connected_basis z).mem_iff.1
      (((hN z).preimage continuous_subtype_val).mem_nhds (hmN z))
    rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
    filter_upwards [hW] with z' hz' _
    obtain ⟨γ, hγ⟩ := hWp.joinedIn _ (mem_of_mem_nhds hW) z' hz'
    have h1 := (ha _ _ γ).symm.trans (hpot z _ _ γ fun t => hWN (hγ t))
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact h1.symm
  refine ⟨s, fun {p x} hp hx hm => ?_, fun {p q x y} hp hq hx hy e hm => ?_, fun {p} hp x hx => ?_⟩
  · have h1 := hmN ⟨_, hm⟩
    rw [hs hp hx h1]
    unfold paritySign
    split_ifs
    · rw [one_smul]
      exact (hf _).liftsRotation hp hx h1
    · rw [neg_one_smul]
      exact (hf _).neg.liftsRotation hp hx h1
  · have h1 := hmN ⟨_, hm⟩
    have h2 := h1
    simp only [e] at h2
    rw [hs hp hx h1, hs hq hy h2, mul_smul_comm, (hf _).mul_eq hp hq hx hy e h1]
    simp only [e]
  · have h1 := hmN ⟨_, hx.2⟩
    have h2 := (isOpen_over_piece L hp (hN ⟨_, hx.2⟩)).mem_nhds ⟨hx.1, h1⟩
    have h3 := ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
      ((L.isOpen_piece p hp).2 x hx.1).1.1)).eventually (hc ⟨_, hx.2⟩)
    refine (((((hf ⟨_, hx.2⟩).continuousOn hp).continuousAt h2).const_smul
      (paritySign (χ ⟨_, hx.2⟩ ⟨_, hx.2⟩ - a ⟨_, hx.2⟩))).congr ?_).continuousWithinAt
    filter_upwards [h2, h3] with r h4 h5
    rw [hs hp h4.1 h4.2, h5]
    rfl

/-! ### Frames across the curve of a marking -/

/-- A bundle with a frame has a lift with a frame. -/
theorem IsFrameOver.exists_spinLift (hG : IsFrameOver P V G) (hV : IsOpen V) (hVS : V ⊆ Sᶜ) :
    ∃ (L : SpinLift P V) (s : _), IsLiftedFrame L V G s := by
  let D (p : A.Index × Set (Coord n)) : Prop := IsOpen p.2 ∧
    (∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ V) ∧
      ∃ κ : Coord n → ℍ[ℝ], ContinuousOn κ p.2 ∧ ∀ x ∈ p.2, LiftsRotation (κ x) (G p.1 x)
  choose! κ hκ hκ' using fun p (hp : D p) => hp.2.2
  have hs {p} (hp : D p) {x} (hx : x ∈ p.2) : star (κ p x) * κ p x = 1 :=
    (unit_mul_star (hκ' p hp x hx).1).2
  let L : SpinLift P V :=
    { pieces := {p | D p}
      isOpen_piece := fun p hp => ⟨hp.1, hp.2.1⟩
      exists_piece := fun m hm => by
        obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A (hVS hm)
        obtain ⟨N, c, hN, hxN, hNO, hc, hc'⟩ := exists_continuousOn_lifts
          (isOpen_over (isOpen_isRegularPoint A i) (fun x hx => hx.1) hV)
            (hG.continuousOn i) (fun x hx => hG.isRotation hx.1 hx.2) ⟨hx, hm⟩
        exact ⟨(i, N), ⟨hN, fun x hx => hNO hx, c, hc, hc'⟩, x, hxN, rfl⟩
      lift := fun p q x y => κ q y * star (κ p x)
      liftsRotation := fun p hp q hq x hx y hy e => by
        have h1 := (lifts_star (hκ' p hp x hx))
        have h2 := hG.mul_eq (hp.2.1 x hx).1 (hq.2.1 y hy).1 e (hp.2.1 x hx).2
        have h3 := lifts_mul (hκ' q hq y hy) h1.1
        rwa [← h2, mul_assoc, h1.2, mul_one] at h3
      lift_comp := fun p hp q hq o ho x hx y hy z hz _ _ => by
        rw [mul_assoc, ← mul_assoc (star (κ q y)), hs hq hy, one_mul]
      continuousOn_lift := fun p hp q hq U ψ h =>
        ((hκ q hq).comp (h.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2).mul
          ((hκ p hp).mono fun r hr => hr.1.2).star }
  refine ⟨L, κ, fun hp hx _ => hκ' _ hp _ hx, fun hp hq hx hy _ _ => ?_,
    fun hp => (hκ _ hp).mono fun _ hx => hx.1⟩
  show κ _ _ * star (κ _ _) * κ _ _ = _
  rw [mul_assoc, hs hp hx, mul_one]

/-- Two lifts with frames over one frame of the bundle are compatible. -/
theorem IsLiftedFrame.isCompatible {R' : Set M} {L' : SpinLift P R'} (h : IsLiftedFrame L V G s)
    (h' : IsLiftedFrame L' V G s') (hG : IsFrameOver P V G) :
    L.IsCompatible L' V fun _ _ => 1 := by
  refine ⟨fun p q x y => s' q y * star (s p x), fun p hp q hq x hx y hy e hm => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
      fun p hp q hq U ψ hψ => ?_⟩
  · have h1 := lifts_star (h.liftsRotation hp hx hm)
    have h2 := hG.mul_eq ((L.isOpen_piece p hp).2 x hx).1 ((L'.isOpen_piece q hq).2 y hy).1 e hm
    have h3 := lifts_mul (h'.liftsRotation hq hy (e ▸ hm)) h1.1
    rwa [← h2, mul_assoc, h1.2] at h3
  · have h1 := h.mul_eq hp hp' hx hx' e hm
    have h2 := h'.mul_eq hq hq' hy hy' (e'.symm.trans e'') (e' ▸ hm)
    have h3 := (L.liftsRotation p hp p' hp' x hx x' hx' e).1
    dsimp only
    rw [← h1, ← h2, star_mul, mul_assoc, mul_assoc (star (s p x)), (unit_mul_star h3).2, mul_one,
      mul_assoc]
  · refine ((h'.continuousOn hq).comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1)
      fun r hr => ⟨hr.2.1, ?_⟩).mul ((h.continuousOn hp).mono fun r hr => ⟨hr.1.2, hr.2.2⟩).star
    rw [hψ.2.2.2.2 r hr.1.1]
    exact hr.2.2

/-- **A frame across the curve** of a marking has no lift off the curve. -/
theorem IsFrameOver.not_isLiftedFrame {U w N : Set M} (hL : L.IsMarking U w) {m : M}
    (hm : m ∈ (w ∩ U) \ S) (hN : IsOpen N) (hmN : m ∈ N) (hNU : N ⊆ U \ S)
    (hG : IsFrameOver P N G) : ¬ IsLiftedFrame L (N \ w) G s := by
  intro h
  obtain ⟨L', s', h'⟩ := hG.exists_spinLift hN fun x hx => (hNU hx).2
  exact (hL.2 m hm).2 N hN hmN hNU L' (h.isCompatible (h'.mono sdiff_subset)
    (hG.mono sdiff_subset))

end FurtherProofs.Orbifold.Official
