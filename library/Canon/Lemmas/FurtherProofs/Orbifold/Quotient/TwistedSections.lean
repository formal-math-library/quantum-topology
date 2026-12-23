/-
Twisted sections without zeros on the manifold over a quotient by one involution.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Twisted
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Twisted sections without zeros

Let the orbifold be the quotient of the manifold over it by one involution.  The quotient of two
twisted sections is a section over the orbifold.  So the twisted sections without zeros are given by
sections without zeros of a bundle over the orbifold, and these exist.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isTwisted`: closed three-orbifolds.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTwisted`: four-orbifolds with ends.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {s : Finset (Move I M)} {m : Move I M} {u : Cover I M → ℍ[ℝ]}

section General

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {U V : Set M}
  {G G' : Cover I M → ℍ[ℝ]} {y z : Cover I M}

namespace IsTwisted

/-- Restrictions of twisted sections. -/
theorem mono (h : F.IsTwisted m u U G) (hV : V ⊆ U) : F.IsTwisted m u V G :=
  ⟨fun hy => h.isSmoothAt (hV hy), fun hy => h.eq_mul (hV hy)⟩

/-- Division by the norm. -/
theorem inv_norm_smul (h : F.IsTwisted m u U G) (hu : u ∈ F.onCover.gaugeGroup)
    (h0 : ∀ y, proj y ∈ U → G y ≠ 0) : F.IsTwisted m u U fun y => ‖G y‖⁻¹ • G y where
  isSmoothAt hy := (InstantonKnot.QuaternionBundle.isSmoothAt_inv_norm_smul (h.isSmoothAt hy)
    (h0 _ hy)).2
  eq_mul {y} hy hr := by
    rw [h.eq_mul hy hr, norm_mul, hu.2, one_mul, mul_smul_comm]

variable [I.Boundaryless] (hs : IsInvolution s m) (hu : u ∈ F.onCover.gaugeGroup)
  (h : F.IsTwisted m u U G)
include hs hu h

/-- The length of a twisted section is constant on the fibres. -/
theorem norm_eq (hy : proj y ∈ U) (hU : IsOpen U) (hyz : proj y = proj z) : ‖G y‖ = ‖G z‖ := by
  obtain rfl | rfl := hs.eq_or_eq_move hyz
  · rfl
  have h1 : ContinuousAt (move m) y := (move m).continuousAt (hs.source_eq ▸ mem_univ y)
  refine eq_of_eventually_regular (g := fun y => ‖G (move m y)‖)
    (h.isSmoothAt hy).continuousAt_norm
    (ContinuousAt.comp (g := fun y => ‖G y‖) (h.isSmoothAt (hyz ▸ hy)).continuousAt_norm h1) ?_
  filter_upwards [(hU.preimage continuous_proj).mem_nhds hy] with w hw hr
  rw [h.eq_mul hw hr, norm_mul, hu.2, one_mul]

/-- The quotient of twisted sections is constant on the fibres. -/
theorem inv_mul_eq (h' : F.IsTwisted m u U G') (hU : IsOpen U) (h0 : ∀ y, G y ≠ 0)
    (hy : proj y ∈ U) (hyz : proj y = proj z) : (G y)⁻¹ * G' y = (G z)⁻¹ * G' z := by
  refine F.eq_of_proj_eq (s := fun y => (G y)⁻¹ * G' y) (hU.preimage continuous_proj)
    (fun w hw => InstantonKnot.QuaternionBundle.isSmoothAt_mul
      (InstantonKnot.QuaternionBundle.isSmoothAt_inv (h.isSmoothAt hw) (h0 w)) (h'.isSmoothAt hw))
    (fun w hw z hz hwz => ?_) hy (show proj z ∈ U from hyz ▸ hy) hyz
  obtain rfl | rfl := hs.eq_or_eq_move hwz
  · rfl
  · rw [h.eq_mul hw.1 hw.2, h'.eq_mul hw.1 hw.2, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀
      (InstantonKnot.QuaternionBundle.ne_zero_of_mem_gaugeGroup hu w)]

/-- **The quotient of twisted sections** is a section over the orbifold. -/
theorem isSmoothAt_inv_mul (h' : F.IsTwisted m u U G') (hU : IsOpen U) (h0 : ∀ y, G y ≠ 0) {x : M}
    (hx : x ∈ U) : F.IsSmoothAt (fun x => (G (lift x))⁻¹ * G' (lift x)) x := by
  have h1 : proj (lift x : Cover I M) ∈ U := by rwa [proj_lift]
  refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
    (InstantonKnot.QuaternionBundle.isSmoothAt_inv (h.isSmoothAt h1) (h0 _))
      (h'.isSmoothAt h1)).congr_of_eventuallyEq ?_
  filter_upwards [(hU.preimage continuous_proj).mem_nhds h1] with w hw
  exact h.inv_mul_eq hs hu h' hU h0 (by rwa [proj_lift]) (proj_lift _)

end IsTwisted

variable [I.Boundaryless] (hs : IsInvolution s m) (hu : u ∈ F.onCover.gaugeGroup)
include hs

omit [I.Boundaryless] in
/-- Only the values over `U` matter. -/
private theorem IsTwisted.congr (h : F.IsTwisted m u U G) (hU : IsOpen U)
    (h' : ∀ y, proj y ∈ U → G' y = G y) : F.IsTwisted m u U G' where
  isSmoothAt hy := (h.isSmoothAt hy).congr_of_eventuallyEq
    (((hU.preimage continuous_proj).eventually_mem hy).mono h')
  eq_mul {y} hy hr := by
    rw [h' y hy, h.eq_mul hy hr, h' (move m y) (by rwa [hs.proj_move])]

include hu

/-- **Twisted sections from sections over the orbifold.** -/
private theorem exists_isTwisted_of_forall {ι : Type*} {A : ι → Set M} (hA : ∀ i, IsOpen (A i))
    (hAX : ∀ x, ∃ i, x ∈ A i) {G : ι → Cover I M → ℍ[ℝ]} (hG : ∀ i, F.IsTwisted m u (A i) (G i))
    (h0 : ∀ i y, G i y ≠ 0) {f : M → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun x => (G i (lift x))⁻¹ * f x) x) :
    ∃ G', F.IsTwisted m u univ G' ∧ ∀ i y, proj y ∈ A i →
      G' y = G i y * ((G i (lift (proj y)))⁻¹ * f (proj y)) := by
  choose i hi using hAX
  have h1 (j : ι) (y : Cover I M) (hy : proj y ∈ A j) :
      G (i (proj y)) y * ((G (i (proj y)) (lift (proj y)))⁻¹ * f (proj y)) =
        G j y * ((G j (lift (proj y)))⁻¹ * f (proj y)) := by
    have h2 := ((hG j).mono inter_subset_right).inv_mul_eq hs hu
      ((hG (i (proj y))).mono inter_subset_left) ((hA _).inter (hA j)) (h0 j) ⟨hi _, hy⟩
      (proj_lift (proj y)).symm
    rw [← mul_assoc, ← mul_assoc, (inv_mul_eq_iff_eq_mul₀ (h0 j y)).1 h2, ← mul_assoc,
      mul_assoc _ _ (_)⁻¹, mul_inv_cancel₀ (h0 _ _), mul_one]
  refine ⟨fun y => G (i (proj y)) y * ((G (i (proj y)) (lift (proj y)))⁻¹ * f (proj y)),
    ⟨fun {y} _ => ?_, fun {y} _ hr => ?_⟩, fun j y hy => h1 j y hy⟩
  · refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul (Q := F.onCover)
      ((hG _).isSmoothAt (hi (proj y))) (MetricBundle.isSmoothAt_proj.1
        (hf _ _ (hi (proj y))))).congr_of_eventuallyEq ?_
    filter_upwards [((hA _).preimage continuous_proj).mem_nhds (hi (proj y))] with z hz
      using h1 _ z hz
  · rw [hs.proj_move, (hG _).eq_mul (hi _) hr, mul_assoc]

variable (hu' : ∀ y ∈ regular, u y * u (move m y) = 1)
include hu'

/-- A twisted section from any section. -/
private theorem isTwisted_add {c : Cover I M → ℍ[ℝ]} (hc : F.onCover.IsSmooth c) :
    F.IsTwisted m u univ fun y => c y + u y * F.along m c y where
  isSmoothAt {y} _ := (hc.isSmoothAt y).add (InstantonKnot.QuaternionBundle.isSmoothAt_mul
    (hu.1.isSmoothAt y) (F.isSmoothAt_along (hc.isSmoothAt _) (hs.source_eq ▸ mem_univ y)))
  eq_mul {y} _ hr := by
    have h1 : IsMatched m y := ⟨hs.source_eq ▸ mem_univ y, .inl hr⟩
    have h2 : IsMatched m (move m y) :=
      ⟨hs.source_eq ▸ mem_univ _, .inl ((move_mem_regular_iff _ h1.1).2 hr)⟩
    rw [F.along_eq h1, F.along_eq h2, hs.move_move, mul_add, ← mul_assoc, hu' y hr, one_mul,
      add_comm]

/-- Twisted sections of norm one near each point. -/
private theorem exists_isTwisted_near (hF : F.IsMoving m) (y : Cover I M) :
    ∃ U, IsOpen U ∧ proj y ∈ U ∧ ∃ G, F.IsTwisted m u U G ∧ ∀ z, ‖G z‖ = 1 := by
  classical
  obtain ⟨G, hG, hy⟩ : ∃ G, F.IsTwisted m u univ G ∧ G y ≠ 0 := by
    by_contra! h
    obtain ⟨c, hc, hcy⟩ := hF y
    have h1 : 1 + u y * F.along m (fun _ => 1) y = 0 :=
      h _ (isTwisted_add hs hu hu' InstantonKnot.QuaternionBundle.isSmooth_one)
    have h2 : F.along m (fun _ => 1) y = 1 := by
      rw [MetricBundle.along, LinearIsometryEquiv.symm_apply_eq]
      exact (F.onCover.turn_one _ _).trans (F.onCover.turn_one _ _).symm
    rw [h2, mul_one] at h1
    have h3 : c y + u y * F.along m c y = 0 := h _ (isTwisted_add hs hu hu' hc)
    rw [← neg_eq_of_add_eq_zero_right h1, neg_one_mul, add_neg_eq_zero] at h3
    exact hcy h3.symm
  have hc : Continuous fun z => ‖G z‖ := continuous_iff_continuousAt.2 fun z =>
    (hG.isSmoothAt (mem_univ (proj z))).continuousAt_norm
  have hU : IsOpen (proj '' {z | ‖G z‖ ≠ 0} : Set M) :=
    isOpenMap_proj _ (isOpen_ne_fun hc continuous_const)
  have h0 (z : Cover I M) (hz : proj z ∈ (proj '' {z | ‖G z‖ ≠ 0} : Set M)) : G z ≠ 0 := by
    obtain ⟨w, hw, hwz⟩ := hz
    exact norm_ne_zero_iff.1 (hG.norm_eq hs hu (mem_univ _) isOpen_univ hwz ▸ hw)
  refine ⟨_, hU, ⟨y, norm_ne_zero_iff.2 hy, rfl⟩, fun z =>
    if proj z ∈ (proj '' {z | ‖G z‖ ≠ 0} : Set M) then ‖G z‖⁻¹ • G z else 1,
    ((hG.mono (subset_univ _)).inv_norm_smul hu h0).congr hs hU fun z hz => if_pos hz, fun z => ?_⟩
  beta_reduce
  split_ifs with hz
  · exact norm_smul_inv_norm (h0 z hz)
  · exact norm_one

/-- The orbifold is covered by open sets with twisted sections of norm one. -/
private theorem exists_isTwisted_cover (hF : F.IsMoving m) : ∃ A : Cover I M → Set M,
    (∀ i, IsOpen (A i)) ∧ (∀ x, ∃ i, x ∈ A i) ∧ ∃ G : Cover I M → Cover I M → ℍ[ℝ],
      (∀ i, F.IsTwisted m u (A i) (G i)) ∧ (∀ i y, ‖G i y‖ = 1) ∧ ∀ i j, ∀ x ∈ A i ∩ A j,
        F.IsSmoothAt (fun y => (G i (lift y))⁻¹ * (G j (lift y))⁻¹⁻¹) x := by
  choose A hA hyA G hG h1 using exists_isTwisted_near hs hu hu' hF
  refine ⟨A, hA, fun x => ⟨lift x, by simpa only [proj_lift] using hyA (lift x)⟩, G, hG, h1,
    fun i j x hx => ?_⟩
  simp only [inv_inv]
  exact ((hG i).mono inter_subset_left).isSmoothAt_inv_mul hs hu ((hG j).mono inter_subset_right)
    ((hA i).inter (hA j)) (fun y => norm_ne_zero_iff.1 ((h1 i y).trans_ne one_ne_zero)) hx

end General

variable [I.Boundaryless] [T2Space M]

/-- **Twisted sections without zeros** over a closed three-orbifold. -/
theorem exists_isTwisted [CompactSpace M] {T : MetricFrame I M 3} {F : QuaternionBundle T}
    (hs : IsInvolution s m) (hF : F.IsMoving m) (hu : u ∈ F.onCover.gaugeGroup)
    (hu' : ∀ y ∈ regular, u y * u (move m y) = 1) :
    ∃ G, F.IsTwisted m u univ G ∧ ∀ y, ‖G y‖ = 1 := by
  obtain ⟨A, hA, hAM, G, hG, h1, hGA⟩ := exists_isTwisted_cover hs hu hu' hF
  have h0 (i y : Cover I M) : G i y ≠ 0 := norm_ne_zero_iff.1 ((h1 i y).trans_ne one_ne_zero)
  obtain ⟨f, hf, hf0⟩ := F.exists_forall_ne_zero hs.isLocallyDouble hA hAM
    (g := fun i x => (G i (lift x))⁻¹) (fun i x => inv_ne_zero (h0 i _)) hGA
  obtain ⟨G', hG', h2⟩ := exists_isTwisted_of_forall hs hu hA hAM hG h0 hf
  have h3 (y : Cover I M) : G' y ≠ 0 := by
    obtain ⟨i, hi⟩ := hAM (proj y)
    rw [h2 i y hi]
    exact mul_ne_zero (h0 i y) (mul_ne_zero (inv_ne_zero (h0 i _)) (hf0 _))
  exact ⟨_, hG'.inv_norm_smul hu fun y _ => h3 y, fun y => norm_smul_inv_norm (h3 y)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {G₀ : Cover I M → ℍ[ℝ]} {R : ℝ}

/-- The positive times, shifted by `r` and with the sign `ε`. -/
private def late {ε : ℝ} (hε : ε * ε = 1) (r : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun t := ε * (t + r)
  invFun t := ε * t - r
  source := Ioi 0
  target := {t | r < ε * t}
  map_source' t ht := by
    rw [mem_ofPred_eq, ← mul_assoc, hε, one_mul]
    exact lt_add_of_pos_left r ht
  map_target' t ht := mem_Ioi.2 (sub_pos.2 ht)
  left_inv' t _ := by rw [← mul_assoc, hε, one_mul, add_sub_cancel_right]
  right_inv' t _ := by rw [sub_add_cancel, ← mul_assoc, hε, one_mul]
  open_source := isOpen_Ioi
  open_target := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- **Twisted sections without zeros** over a four-orbifold with ends.  Far out the section is a
given one, up to gauge transformations of the slices. -/
theorem Ends.exists_isTwisted (W : F.Ends N ε) (hs : IsInvolution s m) (hF : F.IsMoving m)
    (hS : ∀ x, ∃ C : Set M, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 0 < W.time y) ∧
      ∀ y ∈ C, y ∈ singularSet I M ↔ x ∈ singularSet I M)
    (hu : u ∈ F.onCover.gaugeGroup) (hu' : ∀ y ∈ regular, u y * u (move m y) = 1)
    (h₀ : F.IsTwisted m u {x | R < W.time x} G₀) (h₁ : ∀ y, R < W.time (proj y) → ‖G₀ y‖ = 1) :
    ∃ G, F.IsTwisted m u univ G ∧ (∀ y, ‖G y‖ = 1) ∧
      ∀ k, ∃ w ∈ (N k).bundle.gaugeGroup, ∃ R', ∀ y t x, R' < ε k * t →
        proj y = (W.endAt k).map (t, x) → G y = G₀ y * w x := by
  obtain ⟨A, hA, hAM, G, hG, h1, hGA⟩ := exists_isTwisted_cover hs hu hu' hF
  have h0 (i y : Cover I M) : G i y ≠ 0 := norm_ne_zero_iff.1 ((h1 i y).trans_ne one_ne_zero)
  have hW : IsOpen {x | R < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  -- the late parts of the ends
  set r := max R 0
  have hr : 0 ≤ r := le_max_right R 0
  have hR : R ≤ r := le_max_left R 0
  have hsq (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  let e (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    ((late (W.sign_mul_self k) r).prod (.refl (N k).Slice)).trans (W.endAt k).map
  have hes (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < p.1) :
      (ε k * (p.1 + r), p.2) ∈ (W.endAt k).map.source := by
    rw [(W.endAt k).mem_source_map, hsq]
    exact add_pos_of_pos_of_nonneg hp hr
  have he (k : κ) : (e k).source = {p | 0 < p.1} :=
    Subset.antisymm (fun p hp => hp.1.1) fun p hp => ⟨⟨hp, mem_univ _⟩, hes k hp⟩
  have heR {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < p.1) : W.time (e k p) = p.1 + r :=
    (W.isEndSystem.apply_map k _ (hes k hp)).trans (hsq k _)
  have hor {x : M} (hx : r < W.time x) : ∃ k, ∃ p : ℝ × (N k).Slice, 0 < p.1 ∧ e k p = x := by
    obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq (hr.trans_lt hx)
    rw [W.isEndSystem.apply_map k q hq] at hx
    refine ⟨k, (ε k * q.1 - r, q.2), sub_pos.2 hx, ?_⟩
    show (W.endAt k).map (ε k * (ε k * q.1 - r + r), q.2) = _
    rw [sub_add_cancel, hsq]
    rfl
  have het {k : κ} {x : M} (hx : x ∈ (e k).target) : r < W.time x := by
    have h2 := (e k).map_target hx
    rw [he] at h2
    rw [← (e k).right_inv hx, heR h2]
    exact lt_add_of_pos_left r h2
  have hd : Pairwise fun k l => Disjoint (e k).target (e l).target := fun k l hkl => by
    refine (W.isEndSystem.disjoint hkl).mono ?_ ?_ <;>
      exact (OpenPartialHomeomorph.trans_target _ _).trans_subset inter_subset_left
  have hc (k : κ) : IsClosed (e k '' {p | 1 ≤ p.1}) := by
    have h2 : e k '' {p | 1 ≤ p.1} =
        {x | 1 + r ≤ W.time x} ∩ (⋃ l ∈ {l | l ≠ k}, (e l).target)ᶜ := by
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨p, hp, rfl⟩
        have hp0 : 0 < p.1 := one_pos.trans_le hp
        refine ⟨(add_le_add_left hp r).trans_eq (heR hp0).symm, fun h => ?_⟩
        obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd hl) hl' ((e k).map_source (he k ▸ hp0))
      · obtain ⟨l, p, hp, rfl⟩ := hor ((lt_one_add r).trans_le hx.1)
        obtain rfl : l = k := by_contra fun h =>
          hx.2 (mem_biUnion (show l ∈ {l | l ≠ k} from h) ((e l).map_source (he l ▸ hp)))
        exact ⟨p, le_of_add_le_add_right (hx.1.trans_eq (heR hp)), rfl⟩
    rw [h2]
    exact (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous).inter
      (isOpen_biUnion fun l _ => (e l).open_target).isClosed_compl
  have hK : IsCompact (⋃ k, e k '' {p | 1 < p.1})ᶜ := by
    convert W.isEndSystem.isCompact_le (1 + r) using 1
    ext x
    rw [mem_compl_iff, mem_iUnion, mem_ofPred_eq, ← not_lt, not_iff_not]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨k, p, hp, rfl⟩
      rw [heR (one_pos.trans hp)]
      exact add_lt_add_left hp r
    · obtain ⟨k, p, hp, rfl⟩ := hor ((lt_one_add r).trans hx)
      rw [heR hp] at hx
      exact ⟨k, p, lt_of_add_lt_add_right hx, rfl⟩
  have hS' : W.MeetStrata := fun x => by
    obtain ⟨C, hC, hx, ⟨y, hy, hy'⟩, h⟩ := hS x
    obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq hy'
    exact ⟨C, hC, hx, ⟨k, _, hy, (W.endAt k).map.map_source hq⟩, h⟩
  have h₀' (i : Cover I M) : F.IsTwisted m u (A i ∩ {x | R < W.time x}) G₀ :=
    h₀.mono inter_subset_right
  have hG' (i : Cover I M) : F.IsTwisted m u (A i ∩ {x | R < W.time x}) (G i) :=
    (hG i).mono inter_subset_left
  obtain ⟨f, hf1, hf, hfw⟩ := F.exists_forall_norm_eq_one hs.isLocallyDouble hA hAM
    (g := fun i x => (G i (lift x))⁻¹) (fun i x => by rw [norm_inv, h1, inv_one]) hGA
    (F' := fun k => (N k).bundle) he
    (fun k => ((((N k).bundle.isIdentification_refl.isCovered).prod (τ := late _ r)
      (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn).trans
        (W.endAt k).isIdentification.isCovered).congr fun _ _ => rfl) hd hc hK
    (fun x => by
      obtain ⟨C, hC, hx, ⟨y, hy, hy'⟩, h⟩ := hS'.exists_time_gt r x
      obtain ⟨k, p, hp, rfl⟩ := hor hy'
      exact ⟨C, hC, hx, ⟨k, _, hy, (e k).map_source (he k ▸ hp)⟩, h⟩)
    (f₀ := fun x => G₀ (lift x))
    (fun k p hp => h₁ _ (by
      rw [proj_lift, heR hp]
      exact hR.trans_lt (lt_add_of_pos_left r hp)))
    fun i x hx ⟨k, hk⟩ => (hG' i).isSmoothAt_inv_mul hs hu (h₀' i) ((hA i).inter hW) (h0 i)
      ⟨hx, hR.trans_lt (het hk)⟩
  obtain ⟨G', h6, h2⟩ := exists_isTwisted_of_forall hs hu hA hAM hG h0 hf
  refine ⟨G', h6, fun y => ?_, fun k => ?_⟩
  · obtain ⟨i, hi⟩ := hAM (proj y)
    rw [h2 i y hi, norm_mul, norm_mul, norm_inv, h1, h1, hf1, inv_one, one_mul, one_mul]
  · obtain ⟨w, hw, R', h⟩ := hfw k
    refine ⟨w, hw, max (R' + r) r, fun y t x ht hy => ?_⟩
    obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht
    have h3 : e k (ε k * t - r, x) = proj y := by
      show (W.endAt k).map (ε k * (ε k * t - r + r), x) = _
      rw [sub_add_cancel, hsq, hy]
    have h4 := h (ε k * t - r, x) (lt_sub_iff_add_lt.2 ht1)
    have h5 : R < W.time (proj y) := by
      rw [← h3, heR (sub_pos.2 ht2), sub_add_cancel]
      exact hR.trans_lt ht2
    obtain ⟨i, hi⟩ := hAM (proj y)
    rw [h3] at h4
    rw [h2 i y hi, h4, ← mul_assoc (_)⁻¹, ← (hG' i).inv_mul_eq hs hu (h₀' i) ((hA i).inter hW)
      (h0 i) ⟨hi, h5⟩ (proj_lift (proj y)).symm, mul_assoc, mul_inv_cancel_left₀ (h0 i y)]

end FurtherProofs.Orbifold.QuaternionBundle
