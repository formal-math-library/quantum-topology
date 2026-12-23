/-
Marked bifold bundles near singular points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.NearCurve

/-!
# Marked bundles near singular points

Two bifold bundles with markings by the same curve are isomorphic near each point whose local group
has order at most two, by an isomorphism which lifts to the markings.  The curve may end there.

The regular points near a singular point form two contractible sets, and an isomorphism lifts over
both.  If the lifts do not agree it is composed with an automorphism whose quaternions change their
signs once round the singular points.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isIsoOver_isCompatible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (exists_continuousOn_lifts paritySign)
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn isRotation_of_lifts
  liftsRotation_quaternionTurn quaternionTurn quaternionTurn_mul_apply quaternionTurn_of_lifts)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- A half turn is the conjugate of a rotation and turns its quaternion to the opposite one. -/
private theorem exists_quaternionTurn_eq_neg {R : End3} (hR : IsRotation R) (h2 : R * R = 1)
    (h1 : R ≠ 1) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ quaternionTurn R q = -q ∧ conjTurn q * R = R * conjTurn q := by
  obtain ⟨v, hv⟩ : ∃ v, v - R v ≠ 0 := by
    by_contra! h
    exact h1 (ContinuousLinearMap.ext fun v => (sub_eq_zero.1 (h v)).symm)
  obtain ⟨r, hr⟩ := exists_lifts hR
  have hq : quaternionTurn R (imQuaternionCLM (v - R v)) = -imQuaternionCLM (v - R v) := by
    have h3 : R (R v) = v := congrArg (fun T : End3 => T v) h2
    rw [← map_neg, neg_sub, quaternionTurn_of_lifts hR hr]
    exact (hr.2 _).symm.trans (congrArg imQuaternion (by rw [map_sub, h3]))
  have hn : imQuaternionCLM (v - R v) ≠ 0 := fun h =>
    hv (imQuaternion_injective (h.trans (map_zero imQuaternionCLM).symm))
  refine ⟨‖imQuaternionCLM (v - R v)‖⁻¹ • imQuaternionCLM (v - R v), norm_smul_inv_norm hn,
    by rw [map_smul, hq, smul_neg], ?_⟩
  set q := ‖imQuaternionCLM (v - R v)‖⁻¹ • imQuaternionCLM (v - R v)
  have hq' : quaternionTurn R q = -q := by rw [map_smul, hq, smul_neg]
  have h4 := liftsRotation_conjTurn (norm_smul_inv_norm (𝕜 := ℝ) hn)
  have h6 : r * q = -(q * r) := by
    rw [quaternionTurn_of_lifts hR hr] at hq'
    rw [← neg_mul, ← hq', mul_assoc _ (star r), (unit_mul_star hr.1).2, mul_one]
  have h7 := lifts_mul FlatModel.liftsRotation_neg_one (lifts_mul h4 hr)
  rw [neg_one_mul, one_mul] at h7
  exact eq_of_lifts (h6 ▸ h7) (lifts_mul hr h4)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {i : A.Index} {x : Coord n} {s : Fin n → ℤˣ}

/-- Near a singular point whose isotropy is a half turn there is an automorphism whose quaternions
change their signs under the half turn. -/
private theorem exists_turningIso (P : BifoldBundle A) (hx : x ∈ A.domain i)
    (hs : s ∈ signGroup (A.axes i)) (h1 : s ≠ 1) (hsx : signAct s x = x)
    (hst : ∀ t ∈ signGroup (A.axes i), signAct t x = x → t = 1 ∨ t = s) :
    ∃ O κ, ∃ q : Coord n → ℍ[ℝ], IsOpen O ∧ A.chart i x ∈ O ∧ IsIsoOver P P O κ ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt q y ∧ LiftsRotation (q y) (κ i y) ∧ (A.IsRegularPoint i y →
        q (signAct s y) = -quaternionTurn (P.transition i i y (signAct s y)) (q y)) := by
  choose! h hP using fun t (ht : t ∈ signGroup (A.axes i)) =>
    exists_isFrameChange P (isLift_signAct i ht)
  have hc := (hP s hs).contDiffOn.continuousOn
  obtain ⟨hR, hR2, hR1⟩ := stabiliserRotation_spec hs hx hsx hc
    fun r hr => (hP s hs).apply_eq hr.1 hr.2
  obtain ⟨q₀, hq₀, hRq, hcomm⟩ := exists_quaternionTurn_eq_neg hR hR2 (hR1 h1 hst)
  obtain ⟨O, κ, hO, hxO, hκ, hκx⟩ := exists_isIsoOver_apply_eq hP hP hx
    (isRotation_of_lifts (liftsRotation_conjTurn hq₀)) fun t ht ht1 htx => by
      obtain rfl := (hst t ht htx).resolve_left ht1
      exact hcomm
  obtain ⟨N, q, hN, hxN, hNO, hq, hqκ⟩ := exists_continuousOn_lifts
    (isOpen_inter_preimage_chart A i hO) (hκ.contDiffOn i).continuousOn
      (fun y hy => hκ.isRotation hy.1 hy.2) ⟨hx, hxO⟩
  refine ⟨O, κ, q, hO, hxO, hκ, ?_⟩
  have hqc {y} (hy : y ∈ N) := hq.continuousAt (hN.mem_nhds hy)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  have hs0 : ContinuousAt (signAct s) x := (continuous_signAct s).continuousAt
  -- the sum of the quaternions at a point and its image
  have hf : ContinuousAt (fun y => q (signAct s y) + Λ (h s y) (q y)) x :=
    (ContinuousAt.comp_of_eq (hqc hxN) hs0 hsx).add ((hΛ.continuous.continuousAt.comp
      (hc.continuousAt ((A.isOpen_domain i).mem_nhds hx))).clm_apply (hqc hxN))
  have hf0 : q (signAct s x) + Λ (h s x) (q x) = 0 := by
    rw [hsx, hΛ' _ hR]
    rcases CircleModel.eq_or_neg_of_lifts (hqκ x hxN) (hκx ▸ liftsRotation_conjTurn hq₀)
      with e | e <;> simp [e, hRq]
  have hf2 := hf.norm.eventually_lt_const (show ‖q (signAct s x) + Λ (h s x) (q x)‖ < 2 by
    rw [hf0, norm_zero]; exact two_pos)
  filter_upwards [hN.mem_nhds hxN, hs0 (hsx.symm ▸ hN.mem_nhds hxN), hf2] with y hy hys hy2
  refine ⟨hqc hy, hqκ y hy, fun hyr => ?_⟩
  have hyO := hNO hy
  have hry := (hP s hs).isRotation hyO.1
  have h2 : κ i (signAct s y) = h s y * κ i y * star (h s y) := by
    rw [hκ.mul_eq hO (hP s hs) (hP s hs) hyO.1 hyO.2, mul_assoc, mul_star_of_isRotation hry,
      mul_one]
  have h3 := liftsRotation_quaternionTurn hry (hqκ y hy)
  rw [← (hP s hs).apply_eq hyO.1 hyr.2]
  refine (CircleModel.eq_or_neg_of_lifts (hqκ _ hys) (h2 ▸ h3)).resolve_left fun e => ?_
  rw [e, hΛ' _ hry, ← two_smul ℝ, norm_smul, h3.1] at hy2
  norm_num at hy2

private theorem IsIsoOver.mono {O O' : Set M} {τ : FrameZeroForm A} (h : IsIsoOver P Q O τ)
    (hO : O' ⊆ O) : IsIsoOver P Q O' τ where
  contDiffOn i := (h.contDiffOn i).mono fun _ hy => ⟨hy.1, hO hy.2⟩
  isRotation hy hm := h.isRotation hy (hO hm)
  transition_mul hy hz e hm := h.transition_mul hy hz e (hO hm)

private theorem IsIsoOver.mul {O : Set M} {τ κ : FrameZeroForm A} (h : IsIsoOver P Q O τ)
    (hκ : IsIsoOver P P O κ) : IsIsoOver P Q O fun i x => τ i x * κ i x where
  contDiffOn i := (h.contDiffOn i).clm_comp (hκ.contDiffOn i)
  isRotation hy hm := isRotation_mul (h.isRotation hy hm) (hκ.isRotation hy hm)
  transition_mul hy hz e hm := by
    rw [← mul_assoc, h.transition_mul hy hz e hm, mul_assoc, hκ.transition_mul hy hz e hm,
      mul_assoc]

/-- The unit quaternions `k` lie over the automorphism `κ` and are a section over `V`. -/
private structure IsUnitLift (P : BifoldBundle A) (V : Set M) (κ : FrameZeroForm A)
    (k : A.Index → Coord n → ℍ[ℝ]) : Prop where
  liftsRotation {j : A.Index} {y : Coord n} : A.IsRegularPoint j y → A.chart j y ∈ V →
    LiftsRotation (k j y) (κ j y)
  turn_eq {j l : A.Index} {y z : Coord n} : A.IsRegularPoint j y → A.IsRegularPoint l z →
    A.chart j y = A.chart l z → A.chart j y ∈ V →
      quaternionTurn (P.transition j l y z) (k j y) = k l z
  continuousOn (j : A.Index) : ContinuousOn (k j) {y | A.IsRegularPoint j y ∧ A.chart j y ∈ V}

private theorem IsUnitLift.mono {V V' : Set M} {κ : FrameZeroForm A} {k : A.Index → Coord n → ℍ[ℝ]}
    (h : IsUnitLift P V κ k) (hV : V' ⊆ V) : IsUnitLift P V' κ k where
  liftsRotation hx hm := h.liftsRotation hx (hV hm)
  turn_eq hx hy e hm := h.turn_eq hx hy e (hV hm)
  continuousOn i := (h.continuousOn i).mono fun _ hx => ⟨hx.1, hV hx.2⟩

/-- Lifts of the composite of an isomorphism and an automorphism. -/
private theorem IsLiftedIso.mul {R R' V : Set M} {L : SpinLift P R} {L' : SpinLift Q R'}
    {τ κ : FrameZeroForm A}
    {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (h : IsLiftedIso L L' τ V u) {k : A.Index → Coord n → ℍ[ℝ]} (hk : IsUnitLift P V κ k) :
    IsLiftedIso L L' (fun i x => τ i x * κ i x) V fun p q x y => u p q x y * k p.1 x where
  liftsRotation {p q x y} hp hq hx hy e hm := by
    rw [← mul_assoc]
    exact lifts_mul (h.liftsRotation hp hq hx hy e hm)
      (hk.liftsRotation ((L.isOpen_piece p hp).2 x hx).1 hm)
  mul_eq {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm := by
    have h1 := ((L.isOpen_piece p hp).2 x hx).1
    have h2 := ((L.isOpen_piece p' hp').2 x' hx').1
    have h3 := L.liftsRotation p hp p' hp' x hx x' hx' e
    rw [← hk.turn_eq h1 h2 e hm, quaternionTurn_of_lifts (P.isRotation _ _ _ _ h1 h2 e) h3,
      ← mul_assoc (L'.lift _ _ _ _), ← h.mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm]
    simp only [mul_assoc, (unit_mul_star h3.1).2, mul_one]
  continuousOn {p q U ψ} hp hq hψ := (h.continuousOn hp hq hψ).mul ((hk.continuousOn p.1).mono
    fun r hr => ⟨((L.isOpen_piece p hp).2 r hr.1.2).1, hr.2.2⟩)

/-- The chart is a homeomorphism on an open set on which it is injective. -/
private theorem exists_chartHomeomorph {D : Set (Coord n)} (hD : IsOpen D) (hDi : D ⊆ A.domain i)
    (hi : InjOn (A.chart i) D) :
    ∃ e : OpenPartialHomeomorph (Coord n) M, e.source = D ∧ ⇑e = A.chart i := by
  refine ⟨.ofContinuousOpenRestrict (hi.toPartialEquiv (A.chart i) D)
    ((A.continuousOn_chart i).mono hDi) (fun O hO => ?_) hD, rfl, rfl⟩
  obtain ⟨O', hO', rfl⟩ := hO
  have h1 := A.isOpen_image i (D ∩ O') (hD.inter hO') (inter_subset_left.trans hDi)
  rw [← Subtype.image_preimage_coe, image_image] at h1
  exact h1

/-- Unit quaternions over an automorphism in a chart are a section over its image. -/
private theorem isUnitLift_of_chart {O : Set M} {κ : FrameZeroForm A} (hκ : IsIsoOver P P O κ)
    {e : OpenPartialHomeomorph (Coord n) M} (he : ⇑e = A.chart i) (hei : e.source ⊆ A.domain i)
    (heO : e.target ⊆ O) {q : Coord n → ℍ[ℝ]} (hq : ∀ y ∈ e.source, ContinuousAt q y ∧
      LiftsRotation (q y) (κ i y)) :
    IsUnitLift P e.target κ fun j z => quaternionTurn
      (P.transition i j (e.symm (A.chart j z)) z) (q (e.symm (A.chart j z))) := by
  have h1 {j z} (hz : A.IsRegularPoint j z) (hm : A.chart j z ∈ e.target) :
      A.IsRegularPoint i (e.symm (A.chart j z)) ∧
        A.chart i (e.symm (A.chart j z)) = A.chart j z := by
    have h2 : A.chart i (e.symm (A.chart j z)) = A.chart j z := he ▸ e.right_inv hm
    exact ⟨isRegularPoint_of_chart_eq hz (hei (e.map_target hm)) h2.symm, h2⟩
  refine ⟨fun {j z} hz hm => ?_, fun {j l z z'} hz hz' h hm => ?_, fun j z hz => ?_⟩
  · obtain ⟨hy, h2⟩ := h1 hz hm
    have h3 := P.isRotation i j _ z hy hz h2
    have h4 := liftsRotation_quaternionTurn h3 (hq _ (e.map_target hm)).2
    rwa [hκ.transition_mul hy hz h2 (heO (h2.symm ▸ hm)), mul_assoc, mul_star_of_isRotation h3,
      mul_one] at h4
  · obtain ⟨hy, h2⟩ := h1 hz hm
    rw [← quaternionTurn_mul_apply (P.isRotation j l z z' hz hz' h) (P.isRotation i j _ z hy hz h2),
      P.transition_comp i j l _ z z' hy hz hz' h2 h, h]
  · obtain ⟨hy, h2⟩ := h1 hz.1 hz.2
    obtain ⟨U, ψ, hU, hzU, hUj, hψz, hψi, hψ, hψc⟩ := A.exists_lift j i z hz.1.1 _ hy.1 h2.symm
    obtain ⟨h, H⟩ := exists_isFrameChange P ⟨hU, hUj, hψi, hψ, hψc⟩
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    have hψ' := hψ.continuousOn.continuousAt (hU.mem_nhds hzU)
    have hψe : ψ z ∈ e.source := hψz ▸ e.map_target hz.2
    have h3 : ContinuousAt (fun t => Λ (star (h t)) (q (ψ t))) z :=
      (hΛ.continuous.continuousAt.comp (contDiff_star.continuous.continuousAt.comp
        (H.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hzU)))).clm_apply
          (ContinuousAt.comp (g := q) (hq _ hψe).1 hψ')
    have h4 {t} (ht : t ∈ U) (hte : ψ t ∈ e.source) (htr : A.IsRegularPoint j t) :
        quaternionTurn (P.transition i j (e.symm (A.chart j t)) t) (q (e.symm (A.chart j t))) =
          Λ (star (h t)) (q (ψ t)) := by
      have h5 : e.symm (A.chart j t) = ψ t := by rw [← hψc t ht, ← he, e.left_inv hte]
      have h6 := isRegularPoint_of_chart_eq htr (hψi ht) (hψc t ht).symm
      have h7 := H.isRotation ht
      have h8 : P.transition i j (ψ t) t = star (h t) := by
        have h9 := P.transition_comp j i j t _ t htr h6 htr (hψc t ht).symm (hψc t ht)
        rw [P.transition_self j t htr, ← H.apply_eq ht htr.2] at h9
        rw [← mul_one (P.transition i j _ t), ← mul_star_of_isRotation h7, ← mul_assoc, h9, one_mul]
      rw [h5, h8, hΛ' _ (isRotation_star h7)]
    refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ (h4 hzU hψe hz.1)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hzU),
      nhdsWithin_le_nhds (hψ' (e.open_source.mem_nhds hψe))] with t ht htU hte using h4 htU hte ht.1

/-- **Two lifts** of an isomorphism over sets whose intersection has two parts are glued, perhaps
after a change of the isomorphism. -/
private theorem isCompatible_union {R R' V V' W W' : Set M} {L : SpinLift P R} {L' : SpinLift Q R'}
    {τ κ : FrameZeroForm A} (hV : IsOpen V) (hV' : IsOpen V') (hwc : IsClosed w)
    (hw : ∀ m ∈ (V ∩ V') ∩ w, IsFlatAt w m) (hR : (V ∩ V') \ w ⊆ R ∩ R') (hW : IsPreconnected W)
    (hW' : IsPreconnected W') (hVW : V ∩ V' = W ∪ W')
    {u u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (hu : IsLiftedIso L L' τ (V \ w) u) (hu' : IsLiftedIso L L' τ (V' \ w) u')
    {k k' : A.Index → Coord n → ℍ[ℝ]} (hk : IsUnitLift P V κ k) (hk' : IsUnitLift P V' κ k')
    (hkW : ∀ j z, A.IsRegularPoint j z → A.chart j z ∈ W → k' j z = k j z)
    (hkW' : ∀ j z, A.IsRegularPoint j z → A.chart j z ∈ W' → k' j z = -k j z) :
    L.IsCompatible L' ((V ∪ V') \ w) τ ∨
      L.IsCompatible L' ((V ∪ V') \ w) fun i x => τ i x * κ i x := by
  obtain ⟨g, hg, hgu⟩ := hu.exists_sign_of_isFlatAt hV hV' hwc hw hR hu'
  obtain ⟨a, ha⟩ := exists_eq_of_isPreconnected hW fun m hm => hg m (hVW ▸ .inl hm)
  obtain ⟨b, hb⟩ := exists_eq_of_isPreconnected hW' fun m hm => hg m (hVW ▸ .inr hm)
  have h1 := hu'.smul (c := fun _ => a) fun _ _ => .of_forall fun _ => rfl
  have h2 (c : ZMod 2) : paritySign c * paritySign c = 1 := by
    unfold paritySign
    split_ifs <;> norm_num
  rw [union_sdiff_distrib]
  by_cases h : b = a
  · refine .inl (hu.union h1 (hV.sdiff hwc) (hV'.sdiff hwc) fun p hp q hq x hx y hy e hm => ?_)
    have h3 : A.chart p.1 x ∈ V ∩ V' := ⟨hm.1.1, hm.2.1⟩
    have h4 : g (A.chart p.1 x) = a := (hVW ▸ h3).elim (ha _) fun h' => (hb _ h').trans h
    rw [hgu hp hq hx hy e ⟨h3, hm.1.2⟩, h4, smul_smul, h2, one_smul]
  · refine .inr ((hu.mul (hk.mono sdiff_subset)).union (h1.mul (hk'.mono sdiff_subset))
      (hV.sdiff hwc) (hV'.sdiff hwc) fun p hp q hq x hx y hy e hm => ?_)
    have h3 : A.chart p.1 x ∈ V ∩ V' := ⟨hm.1.1, hm.2.1⟩
    have hxr := ((L.isOpen_piece p hp).2 x hx).1
    rw [hgu hp hq hx hy e ⟨h3, hm.1.2⟩, smul_smul]
    rcases (hVW ▸ h3 : A.chart p.1 x ∈ W ∪ W') with h4 | h4
    · rw [ha _ h4, h2, one_smul, hkW _ _ hxr h4]
    · have h5 : paritySign a * paritySign b = -1 := by
        have h5 : ∀ a b : ZMod 2, b ≠ a → (b = 0 ↔ a ≠ 0) := by decide
        by_cases h6 : a = 0 <;> simp [paritySign, h5 a b h, h6]
      rw [hb _ h4, h5, hkW' _ _ hxr h4, neg_one_smul, neg_mul_neg]

/-- The change of two signs fixes the points at which both coordinates vanish. -/
private theorem signAct_twoSigns {a b : Fin n} {y : Coord n} (ha : y a = 0) (hb : y b = 0) :
    signAct (twoSigns a b) y = y := by
  ext k
  by_cases hk : k = a ∨ k = b
  · have h1 : y k = 0 := by rcases hk with rfl | rfl; exacts [ha, hb]
    simp [signAct, h1]
  · push Not at hk
    simp [signAct, twoSigns, Pi.mulSingle_eq_of_ne hk.1, Pi.mulSingle_eq_of_ne hk.2]

/-- A sign change which alone fixes a point changes two signs. -/
private theorem exists_eq_twoSigns {J : Finset (Fin n)} (hs : s ∈ signGroup J) (h1 : s ≠ 1)
    (hsx : signAct s x = x) (hst : ∀ t ∈ signGroup J, signAct t x = x → t = 1 ∨ t = s) :
    ∃ a b, a ≠ b ∧ s = twoSigns a b := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
  have ha' := (Int.units_eq_one_or (s a)).resolve_left ha
  obtain ⟨b, hba, hb⟩ : ∃ b, b ≠ a ∧ s b ≠ 1 := by
    by_contra! h2
    have h3 := (Fintype.prod_eq_single a h2).symm.trans hs.2
    exact ha h3
  have hb' := (Int.units_eq_one_or (s b)).resolve_left hb
  have h0 {c : Fin n} (hc : s c = -1) : c ∈ J ∧ x c = 0 := by
    refine ⟨by_contra fun h => ?_, ?_⟩
    · simp [hs.1 c h] at hc
    · have h2 := congrArg (fun y : Coord n => y c) hsx
      simp only [signAct, hc] at h2
      exact self_eq_neg.1 (by simpa using h2.symm)
  refine ⟨a, b, hba.symm, ((hst _ (twoSigns_mem (h0 ha').1 (h0 hb').1)
    (signAct_twoSigns (h0 ha').2 (h0 hb').2)).resolve_left fun h => ?_).symm⟩
  have h4 := congrFun h a
  simp [twoSigns, Pi.mulSingle_eq_of_ne hba.symm] at h4

variable {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}

/-- **Marked bundles are isomorphic near each point.** -/
theorem exists_isIsoOver_isCompatible (hL : L.IsMarking U w) (hL' : L'.IsMarking U w)
    (hU : IsOpen U) (hS : IsClosed S) (hw : IsClosed w) (hf : ∀ m ∈ (w ∩ U) \ S, IsFlatAt w m)
    {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hm : A.chart i x ∈ U) {s : Fin n → ℤˣ}
    (hs : ∀ t ∈ signGroup (A.axes i), signAct t x = x → t = 1 ∨ t = s) :
    ∃ O τ, IsOpen O ∧ A.chart i x ∈ O ∧ IsIsoOver P Q O τ ∧
      L.IsCompatible L' (O \ (S ∪ w)) τ := by
  obtain ⟨O₀, hO₀, hm₀, τ, hτ⟩ := exists_isIsoOver_near P Q (A.chart i x)
  have hloc {m : M} (hm : m ∈ O₀ ∩ U) (hmS : m ∉ S) := exists_isCompatible_of_notMem hL hL' hU hS
    hO₀ hτ hm hmS fun h => hf m ⟨⟨h, hm.2⟩, hmS⟩
  by_cases hmS : A.chart i x ∈ S
  swap
  · obtain ⟨N, hN, hmN, hNO, h⟩ := hloc ⟨hm₀, hm⟩ hmS
    exact ⟨N, τ, hN, hmN, hτ.mono hNO, h⟩
  -- the half turn
  obtain ⟨t, ht, htx, ht1⟩ : ∃ t ∈ signGroup (A.axes i), signAct t x = x ∧ t ≠ 1 := by
    have h1 := (A.chart_mem_iff i x hx).1 hmS
    unfold IsFree at h1
    push Not at h1
    exact h1
  obtain rfl := (hs t ht htx).resolve_left ht1
  obtain ⟨a, b, hab, rfl⟩ := exists_eq_twoSigns ht ht1 htx hs
  set t := twoSigns a b
  obtain ⟨O₁, κ, q, hO₁, hm₁, hκ, hq⟩ := exists_turningIso P hx ht ht1 htx hs
  obtain ⟨W, hW, hW'⟩ := exists_nhds_signAct x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hW
    ((isOpen_inter_preimage_chart A i ((hO₀.inter hO₁).inter hU)).mem_nhds
      ⟨hx, ⟨hm₀, hm₁⟩, hm⟩)) hq)
  set D := Metric.ball x r
  have hDi : D ⊆ A.domain i := fun y hy => (hball hy).1.2.1
  have hDO {y} (hy : y ∈ D) : A.chart i y ∈ O₀ ∩ O₁ ∩ U := (hball hy).1.2.2
  have hta : t a = -1 := by simp [t, twoSigns, Pi.mulSingle_eq_of_ne hab]
  have htb : t b = -1 := by simp [t, twoSigns, Pi.mulSingle_eq_of_ne hab.symm]
  have ht0 {y : Coord n} {c : Fin n} (hc : t c = -1) : signAct t y c = -y c := by
    simp [signAct, hc]
  have htD {y} (hy : y ∈ D) : signAct t y ∈ D := by
    have h1 : dist (signAct t y) (signAct t x) = dist y x := by
      rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases Int.units_eq_one_or (t k) with e | e <;> simp [signAct, e, dist_neg_neg]
    rw [htx] at h1
    exact Metric.mem_ball.2 (h1.trans_lt (Metric.mem_ball.1 hy))
  have hret {y z} (hy : y ∈ D) (hz : z ∈ D) (e : A.chart i y = A.chart i z) :
      z = y ∨ z = signAct t y := by
    obtain ⟨s, hs', rfl⟩ := (A.chart_eq_iff i y (hDi hy) z (hDi hz)).1 e
    rcases hs s hs' (hW' s y (hball hy).1.1 (hball hz).1.1) with rfl | rfl
    exacts [.inl (FlatModel.signAct_one y), .inr rfl]
  have hfree {y} (hy : y ∈ D) {c : Fin n} (hc : t c = -1) (hyc : y c ≠ 0) :
      IsFree (A.axes i) y := fun s hs' hsy => by
    refine (hs s hs' (hW' s y (hball hy).1.1 (hsy.symm ▸ (hball hy).1.1))).resolve_right ?_
    rintro rfl
    exact hyc (self_eq_neg.1 ((congrArg (fun y : Coord n => y c) hsy).symm.trans (ht0 hc)))
  have hts {y} (hy : y ∈ D) : A.chart i (signAct t y) = A.chart i y :=
    ((A.chart_eq_iff i y (hDi hy) _ (hDi (htD hy))).2 ⟨t, ht, rfl⟩).symm
  -- the two halves of the ball
  have hpos (c : Fin n) : Convex ℝ {y : Coord n | 0 < y c} :=
    convex_halfSpace_gt (EuclideanSpace.proj c).isLinear 0
  have hV {e : OpenPartialHomeomorph (Coord n) M} {c : Fin n} (he : e.source = D ∩ {y | 0 < y c})
      (heA : ⇑e = A.chart i) {y} (hy : y ∈ D) (hc : 0 < y c) :
      A.chart i y ∈ e.target ∧ e.symm (A.chart i y) = y := by
    have h1 : y ∈ e.source := he ▸ ⟨hy, hc⟩
    exact heA ▸ ⟨e.map_source h1, e.left_inv h1⟩
  have hV' {e : OpenPartialHomeomorph (Coord n) M} {c : Fin n} (he : e.source = D ∩ {y | 0 < y c})
      (heA : ⇑e = A.chart i) {m} (hm : m ∈ e.target) : ∃ y ∈ D, 0 < y c ∧ A.chart i y = m := by
    have h1 := e.map_target hm
    rw [he] at h1
    exact ⟨_, h1.1, h1.2, heA ▸ e.right_inv hm⟩
  have hVS {e : OpenPartialHomeomorph (Coord n) M} {c : Fin n} (he : e.source = D ∩ {y | 0 < y c})
      (heA : ⇑e = A.chart i) (hc : t c = -1) {m} (hm : m ∈ e.target) : m ∈ O₀ ∩ U ∧ m ∉ S := by
    obtain ⟨y, hy, hyc, rfl⟩ := hV' he heA hm
    exact ⟨⟨(hDO hy).1.1, (hDO hy).2⟩, fun h => (A.chart_mem_iff i y (hDi hy)).1 h
      (hfree hy hc hyc.ne')⟩
  have key (c : Fin n) (hc : t c = -1) : ∃ e : OpenPartialHomeomorph (Coord n) M,
      e.source = D ∩ {y | 0 < y c} ∧ ⇑e = A.chart i ∧ ∃ u, IsLiftedIso L L' τ (e.target \ w) u := by
    obtain ⟨e, he, heA⟩ := exists_chartHomeomorph (Metric.isOpen_ball.inter
      (isOpen_lt continuous_const (by fun_prop) : IsOpen {y : Coord n | 0 < y c}))
        (inter_subset_left.trans hDi) fun y hy z hz h => (hret hy.1 hz.1 h).elim Eq.symm fun h' =>
          (lt_asymm (neg_pos.1 (ht0 hc ▸ h' ▸ hz.2 : 0 < -y c)) hy.2).elim
    have : ContractibleSpace e.source := by
      rw [he]
      refine ((convex_ball x r).inter (hpos c)).contractibleSpace
        ⟨x + EuclideanSpace.single c (r / 2), ?_, ?_⟩
      · simpa [D, abs_of_pos hr] using hr
      · have h1 : x c = 0 := self_eq_neg.1 ((congrArg (fun y : Coord n => y c) htx).symm.trans
          (ht0 hc))
        simp [h1, hr]
    have : ContractibleSpace e.target := e.toHomeomorphSourceTarget.symm.contractibleSpace
    refine ⟨e, he, heA, exists_isLiftedIso_of_contractible e.open_target hw
      (fun m hm => hf m ⟨⟨hm.2, (hVS he heA hc hm.1).1.2⟩, (hVS he heA hc hm.1).2⟩)
        (fun m hm => ?_) fun m hm => ?_⟩
    · have h1 := hVS he heA hc hm.1
      exact and_self_iff.2 ⟨h1.1.2, fun h => h.elim h1.2 hm.2⟩
    · have h1 := hVS he heA hc hm
      obtain ⟨N, hN, hmN, -, h⟩ := hloc h1.1 h1.2
      exact ⟨N \ S, hN.sdiff hS, ⟨hmN, h1.2⟩, by rwa [Set.sdiff_sdiff]⟩
  obtain ⟨e, he, heA, u, hu⟩ := key a hta
  obtain ⟨e', he', heA', u', hu'⟩ := key b htb
  have hk {e : OpenPartialHomeomorph (Coord n) M} {c : Fin n} (he : e.source = D ∩ {y | 0 < y c})
      (heA : ⇑e = A.chart i) := isUnitLift_of_chart hκ heA (he ▸ inter_subset_left.trans hDi)
    (fun m hm => by
      obtain ⟨y, hy, -, rfl⟩ := hV' he heA hm
      exact (hDO hy).1.2) (q := q) fun y hy => by
        have h1 := (hball (he ▸ hy : y ∈ D ∩ {y | 0 < y c}).1).2
        exact ⟨h1.1, h1.2.1⟩
  have hc {K : Set (Coord n)} (hK : Convex ℝ K) : IsPreconnected (A.chart i '' (D ∩ K)) :=
    ((convex_ball x r).inter hK).isPreconnected.image _ ((A.continuousOn_chart i).mono
      (inter_subset_left.trans hDi))
  have h : L.IsCompatible L' ((e.target ∪ e'.target) \ w) τ ∨
      L.IsCompatible L' ((e.target ∪ e'.target) \ w) fun i x => τ i x * κ i x := by
    refine isCompatible_union (W := A.chart i '' (D ∩ ({y | 0 < y a} ∩ {y | 0 < y b})))
      (W' := A.chart i '' (D ∩ ({y | 0 < y a} ∩ {y | y b < 0}))) e.open_target e'.open_target hw
        (fun m hm => ?_) (fun m hm => ?_) (hc ((hpos a).inter (hpos b))) (hc ((hpos a).inter
          (convex_halfSpace_lt (EuclideanSpace.proj b).isLinear 0))) ?_ hu hu' (hk he heA)
            (hk he' heA') ?_ ?_
    · have h1 := hVS he heA hta hm.1.1
      exact hf m ⟨⟨hm.2, h1.1.2⟩, h1.2⟩
    · have h1 := hVS he heA hta hm.1.1
      exact and_self_iff.2 ⟨h1.1.2, fun h => h.elim h1.2 hm.2⟩
    · refine Subset.antisymm (fun m hm => ?_) (union_subset ?_ ?_)
      · obtain ⟨y, hy, hya, rfl⟩ := hV' he heA hm.1
        obtain ⟨z, hz, hzb, h1⟩ := hV' he' heA' hm.2
        rcases hret hy hz h1.symm with rfl | rfl
        · exact .inl ⟨_, ⟨hz, hya, hzb⟩, rfl⟩
        · exact .inr ⟨_, ⟨hy, hya, neg_pos.1 (ht0 htb ▸ hzb)⟩, rfl⟩
      · rintro _ ⟨y, ⟨hy, hya, hyb⟩, rfl⟩
        exact ⟨(hV he heA hy hya).1, (hV he' heA' hy hyb).1⟩
      · rintro _ ⟨y, ⟨hy, hya, hyb⟩, rfl⟩
        refine ⟨(hV he heA hy hya).1, ?_⟩
        rw [← hts hy]
        exact (hV he' heA' (htD hy) ((ht0 htb).symm ▸ neg_pos.2 hyb)).1
    · rintro j z hz ⟨y, ⟨hy, hya, hyb⟩, h1⟩
      simp only [← h1, (hV he heA hy hya).2, (hV he' heA' hy hyb).2]
    · rintro j z hz ⟨y, ⟨hy, hya, hyb⟩, h1⟩
      have h2 := (hV he' heA' (htD hy) ((ht0 htb).symm ▸ neg_pos.2 hyb)).2
      rw [hts hy] at h2
      have hyr : A.IsRegularPoint i y := ⟨hDi hy, hfree hy hta hya.ne'⟩
      have hyr' : A.IsRegularPoint i (signAct t y) := ⟨hDi (htD hy), hfree (htD hy) hta
        ((ht0 hta).symm ▸ neg_ne_zero.2 hya.ne')⟩
      simp only [← h1, (hV he heA hy hya).2, h2]
      rw [(hball hy).2.2.2 hyr, map_neg, ← quaternionTurn_mul_apply
        (P.isRotation i j _ z hyr' hz ((hts hy).trans h1))
          (P.isRotation i i y _ hyr hyr' (hts hy).symm),
        P.transition_comp i i j y _ z hyr hyr' hz (hts hy).symm ((hts hy).trans h1)]
  have hO : A.chart i '' D \ (S ∪ w) ⊆ (e.target ∪ e'.target) \ w := by
    rintro _ ⟨⟨y, hy, rfl⟩, hm⟩
    refine ⟨?_, fun h => hm (.inr h)⟩
    have h1 {e : OpenPartialHomeomorph (Coord n) M} {c : Fin n}
        (he : e.source = D ∩ {y | 0 < y c}) (heA : ⇑e = A.chart i) (hc : t c = -1) (hyc : y c ≠ 0) :
        A.chart i y ∈ e.target := by
      rcases hyc.lt_or_gt with h | h
      · exact hts hy ▸ (hV he heA (htD hy) ((ht0 hc).symm ▸ neg_pos.2 h)).1
      · exact (hV he heA hy h).1
    by_contra h2
    exact hm (.inl ((A.chart_mem_iff i y (hDi hy)).2 fun h3 => ht1 (h3 t ht (signAct_twoSigns
      (by_contra fun h => h2 (.inl (h1 he heA hta h)))
        (by_contra fun h => h2 (.inr (h1 he' heA' htb h)))))))
  have hD : A.chart i '' D ⊆ O₀ ∩ O₁ := image_subset_iff.2 fun y hy => (hDO hy).1
  have hτD := hτ.mono (hD.trans inter_subset_left)
  have hcomp {σ : FrameZeroForm A} (h : L.IsCompatible L' ((e.target ∪ e'.target) \ w) σ) :
      L.IsCompatible L' (A.chart i '' D \ (S ∪ w)) σ := by
    obtain ⟨v, hv⟩ := isCompatible_iff.1 h
    exact isCompatible_iff.2 ⟨v, hv.mono hO⟩
  refine h.elim (fun h => ⟨_, τ, A.isOpen_image i D Metric.isOpen_ball hDi,
    ⟨x, Metric.mem_ball_self hr, rfl⟩, hτD, hcomp h⟩) fun h => ⟨_, _, A.isOpen_image i D
      Metric.isOpen_ball hDi, ⟨x, Metric.mem_ball_self hr, rfl⟩,
        hτD.mul (hκ.mono (hD.trans inter_subset_right)), hcomp h⟩

end FurtherProofs.Orbifold.Official
