/-
Bordisms whose underlying manifold is the product of the line with a slice.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceMap

/-!
# Bordisms on the line times a slice

The product of the line with a closed three-manifold is a bordism in many ways.  Each of its two
ends may come in or go out, and its slices may be compared with other closed three-manifolds by
diffeomorphisms, which have to reverse the orientation for some of the choices.

## Main definitions

* `FurtherProofs.InstantonKnot.EndTime`: how the time of an end depends on that of the line.
* `FurtherProofs.InstantonKnot.LineData N A B`: the data of such a bordism.
* `FurtherProofs.InstantonKnot.LineData.toBordism`: the bordism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem deriv_pos_of_strictMonoOn {τ : OpenPartialHomeomorph ℝ ℝ} (hm : StrictMonoOn τ τ.source)
    (hτ : ContDiffOn ℝ ∞ τ τ.source) (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) {t : ℝ}
    (ht : t ∈ τ.source) : 0 < deriv τ t := by
  have h1 : DifferentiableAt ℝ τ t :=
    (hτ.contDiffAt (τ.open_source.mem_nhds ht)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ τ.symm (τ t) :=
    (hτ'.contDiffAt (τ.open_target.mem_nhds (τ.map_source ht))).differentiableAt (by simp)
  have h5 : τ.symm ∘ τ =ᶠ[𝓝 t] id := τ.eventually_left_inverse ht
  have h3 : deriv τ.symm (τ t) * deriv τ t = 1 := by
    rw [← deriv_comp t h2 h1, h5.deriv_eq, deriv_id]
  have h4 : 0 ≤ deriv τ t := by
    rw [← derivWithin_of_isOpen τ.open_source ht]
    exact hm.monotoneOn.derivWithin_nonneg
  exact h4.lt_of_ne' fun h => by simp [h] at h3

theorem exists_sideSign_mul_eq_abs (u : ℝ) : ∃ b, sideSign b * u = |u| := by
  obtain h | h := le_total 0 u
  · exact ⟨true, by simp [sideSign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sideSign, abs_of_nonpos h]⟩

/-- A diffeomorphism of the positive times with a half line. -/
structure EndTime where
  /-- The map. -/
  time : OpenPartialHomeomorph ℝ ℝ
  /-- The first time. -/
  start : ℝ
  start_nonneg : 0 ≤ start
  source_eq : time.source = Ioi 0
  target_eq : time.target = Ioi start
  strictMonoOn : StrictMonoOn time (Ioi 0)
  contDiffOn : ContDiffOn ℝ ∞ time (Ioi 0)
  contDiffOn_symm : ContDiffOn ℝ ∞ time.symm (Ioi start)

namespace EndTime

variable (ρ : EndTime) (b : Bool)

/-- The line, turned round for the negative side. -/
def sideMap : ℝ ≃ₜ ℝ := bif b then .refl ℝ else .neg ℝ

theorem sideMap_apply (t : ℝ) : sideMap b t = sideSign b * t := by
  cases b <;> simp [sideMap, sideSign]

theorem sideMap_symm_apply (t : ℝ) : (sideMap b).symm t = sideSign b * t := by
  cases b <;> simp [sideMap, sideSign]

/-- The times of an outgoing end on a side of the line. -/
def outgoing : OpenPartialHomeomorph ℝ ℝ := ρ.time.transHomeomorph (sideMap b)

/-- The times of an incoming end on a side of the line. -/
def incoming : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.neg ℝ).transOpenPartialHomeomorph (ρ.outgoing b)

theorem outgoing_apply (t : ℝ) : ρ.outgoing b t = sideSign b * ρ.time t := sideMap_apply b _

theorem incoming_apply (t : ℝ) : ρ.incoming b t = sideSign b * ρ.time (-t) := sideMap_apply b _

theorem outgoing_symm_apply (t : ℝ) : (ρ.outgoing b).symm t = ρ.time.symm (sideSign b * t) :=
  congrArg ρ.time.symm (sideMap_symm_apply b t)

theorem incoming_symm_apply (t : ℝ) : (ρ.incoming b).symm t = -ρ.time.symm (sideSign b * t) :=
  congrArg (fun s => -ρ.time.symm s) (sideMap_symm_apply b t)

theorem source_outgoing : (ρ.outgoing b).source = Ioi 0 := ρ.source_eq

theorem source_incoming : (ρ.incoming b).source = Iio 0 := by
  show (fun t => -t) ⁻¹' ρ.time.source = _
  rw [ρ.source_eq]
  ext t
  simp

theorem target_outgoing : (ρ.outgoing b).target = {u | ρ.start < sideSign b * u} := by
  show (sideMap b).symm ⁻¹' ρ.time.target = _
  rw [ρ.target_eq]
  ext t
  simp [sideMap_symm_apply]

theorem target_incoming : (ρ.incoming b).target = {u | ρ.start < sideSign b * u} :=
  ρ.target_outgoing b

theorem contDiffOn_outgoing : ContDiffOn ℝ ∞ (ρ.outgoing b) (ρ.outgoing b).source := by
  rw [source_outgoing]
  exact (contDiffOn_const.mul ρ.contDiffOn).congr fun t _ => ρ.outgoing_apply b t

theorem contDiffOn_incoming : ContDiffOn ℝ ∞ (ρ.incoming b) (ρ.incoming b).source := by
  rw [source_incoming]
  exact (contDiffOn_const.mul (ρ.contDiffOn.comp contDiff_neg.contDiffOn fun t (ht : t < 0) =>
    show 0 < -t from neg_pos.2 ht)).congr fun t _ => ρ.incoming_apply b t

theorem contDiffOn_symm_outgoing :
    ContDiffOn ℝ ∞ (ρ.outgoing b).symm (ρ.outgoing b).target := by
  rw [target_outgoing]
  exact (ρ.contDiffOn_symm.comp (contDiff_const.mul contDiff_id).contDiffOn fun t ht => ht).congr
    fun t _ => ρ.outgoing_symm_apply b t

theorem contDiffOn_symm_incoming :
    ContDiffOn ℝ ∞ (ρ.incoming b).symm (ρ.incoming b).target := by
  rw [target_incoming]
  exact (ρ.contDiffOn_symm.comp (contDiff_const.mul contDiff_id).contDiffOn
    fun t ht => ht).neg.congr fun t _ => ρ.incoming_symm_apply b t

theorem deriv_time_pos {t : ℝ} (ht : 0 < t) : 0 < deriv ρ.time t :=
  deriv_pos_of_strictMonoOn (ρ.source_eq ▸ ρ.strictMonoOn) (ρ.source_eq ▸ ρ.contDiffOn)
    (ρ.target_eq ▸ ρ.contDiffOn_symm) (ρ.source_eq ▸ ht)

theorem deriv_outgoing_pos {t : ℝ} (ht : 0 < t) : 0 < sideSign b * deriv (ρ.outgoing b) t := by
  have h : ⇑(ρ.outgoing b) = fun t => sideSign b * ρ.time t := funext (ρ.outgoing_apply b)
  rw [h, deriv_const_mul_field, ← mul_assoc, sideSign_mul_self, one_mul]
  exact ρ.deriv_time_pos ht

theorem deriv_incoming_neg {t : ℝ} (ht : t < 0) : sideSign b * deriv (ρ.incoming b) t < 0 := by
  have h : ⇑(ρ.incoming b) = fun t => sideSign b * ρ.time (-t) := funext (ρ.incoming_apply b)
  rw [h, deriv_const_mul_field, ← mul_assoc, sideSign_mul_self, one_mul, deriv_comp_neg]
  exact neg_lt_zero.2 (ρ.deriv_time_pos (neg_pos.2 ht))

/-- What lies beyond the times of an outgoing end. -/
theorem mem_image_outgoing {r u : ℝ} (hr : 0 < r) :
    u ∈ ρ.outgoing b '' Ici r ↔ ρ.time r ≤ sideSign b * u := by
  have h1 {t : ℝ} (ht : 0 < t) : t ∈ ρ.time.source := ρ.source_eq ▸ ht
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [outgoing_apply, ← mul_assoc, sideSign_mul_self, one_mul]
    exact ρ.strictMonoOn.monotoneOn hr (hr.trans_le ht) ht
  · intro hu
    have h2 : sideSign b * u ∈ ρ.time.target := by
      have h3 : ρ.time r ∈ ρ.time.target := ρ.time.map_source (h1 hr)
      rw [ρ.target_eq] at h3 ⊢
      exact lt_of_lt_of_le h3 hu
    have h4 : ρ.time.symm (sideSign b * u) ∈ Ioi 0 := ρ.source_eq ▸ ρ.time.map_target h2
    refine ⟨ρ.time.symm (sideSign b * u), ?_, ?_⟩
    · rw [← ρ.time.right_inv h2] at hu
      exact (ρ.strictMonoOn.le_iff_le hr h4).1 hu
    · rw [outgoing_apply, ρ.time.right_inv h2, ← mul_assoc, sideSign_mul_self, one_mul]

theorem mem_image_incoming {r u : ℝ} (hr : 0 < r) :
    u ∈ ρ.incoming b '' Iic (-r) ↔ ρ.time r ≤ sideSign b * u := by
  rw [← mem_image_outgoing ρ b hr]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, show r ≤ -t from le_neg_of_le_neg ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, show -t ≤ -r from neg_le_neg ht, by rw [incoming_apply, neg_neg, outgoing_apply]⟩

end EndTime

/-- The frame of the cylinder over a slice. -/
def FloerSlice.lineFrame (N : FloerSlice) : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.Space) 4 :=
  N.frame.cylinder.regauge (fun _ => 1) (fun _ => one_mem _) fun i k => by
    borelize (ℝ × N.Space)
    exact measurable_const

theorem FloerSlice.isPositive_lineFrame (N : FloerSlice) :
    N.frame.cylinder.IsPositive N.lineFrame (.refl _) := MetricFrame.isPositive_regauge _ _

/-- The bundle of the cylinder over a slice, with other identifications of the fibres. -/
def FloerSlice.lineBundle (N : FloerSlice) (R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q)
    (hR : ∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p) :
    QuaternionBundle N.lineFrame :=
  N.bundle.cylinder.regauge _ _ R (fun k p => by
    borelize (ℝ × N.Space) ℍ[ℝ]
    exact (N.bundle.cylinder.stronglyMeasurable_turn k (hR p).stronglyMeasurable).measurable) hmul

section

variable {K N : FloerSlice} {e : SliceIso K N} {b : Bool} {τ : OpenPartialHomeomorph ℝ ℝ}
  {R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {hmul : ∀ x p q, R x (p * q) = R x p * R x q}
  {hR : ∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p}

theorem SliceIso.HasSign.isPositive_prod (he : e.HasSign b) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (hd : ∀ t ∈ τ.source, 0 < sideSign b * deriv τ t) :
    K.frame.cylinder.IsPositive N.lineFrame
      (τ.prod e.map.toHomeomorph.toOpenPartialHomeomorph) := by
  have h : K.frame.cylinder.IsPositive N.frame.cylinder
      (τ.prod e.map.toHomeomorph.toOpenPartialHomeomorph) := by
    refine MetricFrame.isPositive_prod hτ hτ' e.map.contMDiff.contMDiffOn
      e.map.symm.contMDiff.contMDiffOn fun t ht y _ => ?_
    obtain ⟨B, hB, hB'⟩ := he y
    have h1 := hd t ht
    have h2 := sideSign_mul_self b
    exact ⟨B, by nlinarith, hB'⟩
  simpa using h.trans N.isPositive_lineFrame

/-- The cylinder over `K` in the product of the line with `N`. -/
theorem SliceIso.HasSign.agreesAlong (he : e.HasSign b) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (hd : ∀ t ∈ τ.source, 0 < sideSign b * deriv τ t)
    (h : ∀ t ∈ τ.source, ∀ y p, R (τ t, e.map y) (e.turn y p) = p) :
    K.bundle.cylinder.AgreesAlong (N.lineBundle R hmul hR).toMetricBundle
      (τ.prod e.map.toHomeomorph.toOpenPartialHomeomorph) :=
  ⟨he.isPositive_prod hτ hτ' hd, ((e.isCovered.prod τ).regauge _ _ _).congr fun x hx =>
    (LinearIsometryEquiv.ext fun p => h x.1 hx.1 x.2 p).symm⟩

end

/-- The data of a bordism on the product of the line with the slice `N`. -/
structure LineData (N : FloerSlice) {ι κ : Type} (A : ι → FloerSlice) (B : κ → FloerSlice) where
  /-- The times of the ends. -/
  time : EndTime
  /-- The sides of the ends. -/
  side : ι ⊕ κ ≃ Bool
  /-- The incoming slices. -/
  incoming (i : ι) : SliceIso (A i) N
  /-- The outgoing slices. -/
  outgoing (k : κ) : SliceIso (B k) N
  hasSign_incoming (i : ι) : (incoming i).HasSign (!side (.inl i))
  hasSign_outgoing (k : κ) : (outgoing k).HasSign (side (.inr k))
  /-- The identifications of the fibres. -/
  turn : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  turn_mul (x : ℝ × N.Space) (p q : ℍ[ℝ]) : turn x (p * q) = turn x p * turn x q
  measurable_turn (p : ℍ[ℝ]) :
    @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (turn x).symm p
  turn_incoming (i : ι) (t : ℝ) (y : (A i).Space) (p : ℍ[ℝ]) : t < 0 →
    turn (time.incoming (side (.inl i)) t, (incoming i).map y) ((incoming i).turn y p) = p
  turn_outgoing (k : κ) (t : ℝ) (y : (B k).Space) (p : ℍ[ℝ]) : 0 < t →
    turn (time.outgoing (side (.inr k)) t, (outgoing k).map y) ((outgoing k).turn y p) = p

namespace LineData

variable {N : FloerSlice} {ι κ : Type} {A : ι → FloerSlice} {B : κ → FloerSlice}
  (X : LineData N A B)

/-- The incoming ends. -/
def incomingMap (i : ι) : OpenPartialHomeomorph (ℝ × (A i).Space) (ℝ × N.Space) :=
  (X.time.incoming (X.side (.inl i))).prod
    (X.incoming i).map.toHomeomorph.toOpenPartialHomeomorph

/-- The outgoing ends. -/
def outgoingMap (k : κ) : OpenPartialHomeomorph (ℝ × (B k).Space) (ℝ × N.Space) :=
  (X.time.outgoing (X.side (.inr k))).prod
    (X.outgoing k).map.toHomeomorph.toOpenPartialHomeomorph

theorem mem_target_incomingMap {i : ι} {q : ℝ × N.Space} : q ∈ (X.incomingMap i).target ↔
    X.time.start < sideSign (X.side (.inl i)) * q.1 := by
  simp [incomingMap, X.time.target_incoming]

theorem mem_target_outgoingMap {k : κ} {q : ℝ × N.Space} : q ∈ (X.outgoingMap k).target ↔
    X.time.start < sideSign (X.side (.inr k)) * q.1 := by
  simp [outgoingMap, X.time.target_outgoing]

theorem mem_image_incomingMap {i : ι} {r : ℝ} (hr : 0 < r) {q : ℝ × N.Space} :
    q ∈ X.incomingMap i '' {p | p.1 ≤ -r} ↔
      X.time.time r ≤ sideSign (X.side (.inl i)) * q.1 := by
  rw [← X.time.mem_image_incoming _ hr]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, hp, rfl⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨(t, (X.incoming i).map.symm q.2), ht, Prod.ext h ((X.incoming i).map.apply_symm_apply _)⟩

theorem mem_image_outgoingMap {k : κ} {r : ℝ} (hr : 0 < r) {q : ℝ × N.Space} :
    q ∈ X.outgoingMap k '' {p | r ≤ p.1} ↔
      X.time.time r ≤ sideSign (X.side (.inr k)) * q.1 := by
  rw [← X.time.mem_image_outgoing _ hr]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, hp, rfl⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨(t, (X.outgoing k).map.symm q.2), ht, Prod.ext h ((X.outgoing k).map.apply_symm_apply _)⟩

/-- The bordism. -/
def toBordism : Bordism A B where
  Space := ℝ × N.Space
  frame := N.lineFrame
  bundle := N.lineBundle X.turn X.turn_mul X.measurable_turn
  incoming := X.incomingMap
  outgoing := X.outgoingMap
  source_incoming i := by
    ext p
    simp [incomingMap, X.time.source_incoming]
  source_outgoing k := by
    ext p
    simp [outgoingMap, X.time.source_outgoing]
  agreesAlong_incoming i := (X.hasSign_incoming i).agreesAlong (X.time.contDiffOn_incoming _)
    (X.time.contDiffOn_symm_incoming _) (fun t ht => by
      rw [X.time.source_incoming] at ht
      rw [sideSign_not, neg_mul]
      exact neg_pos.2 (X.time.deriv_incoming_neg _ ht)) fun t ht y p =>
        X.turn_incoming i t y p (by rwa [X.time.source_incoming] at ht)
  agreesAlong_outgoing k := (X.hasSign_outgoing k).agreesAlong (X.time.contDiffOn_outgoing _)
    (X.time.contDiffOn_symm_outgoing _) (fun t ht => by
      rw [X.time.source_outgoing] at ht
      exact X.time.deriv_outgoing_pos _ ht) fun t ht y p =>
        X.turn_outgoing k t y p (by rwa [X.time.source_outgoing] at ht)
  isClosed_incoming i := by
    have h : X.incomingMap i '' {p | p.1 ≤ -1} =
        {q | X.time.time 1 ≤ sideSign (X.side (.inl i)) * q.1} :=
      Set.ext fun q => X.mem_image_incomingMap one_pos
    rw [h]
    exact isClosed_le continuous_const (continuous_const.mul continuous_fst)
  isClosed_outgoing k := by
    have h : X.outgoingMap k '' {p | 1 ≤ p.1} =
        {q | X.time.time 1 ≤ sideSign (X.side (.inr k)) * q.1} :=
      Set.ext fun q => X.mem_image_outgoingMap one_pos
    rw [h]
    exact isClosed_le continuous_const (continuous_const.mul continuous_fst)
  disjoint := by
    have h (e : ι ⊕ κ) : Sum.elim (fun i => (X.incomingMap i).target)
        (fun k => (X.outgoingMap k).target) e =
          {q | X.time.start < sideSign (X.side e) * q.1} := by
      obtain i | k := e
      · exact Set.ext fun q => X.mem_target_incomingMap
      · exact Set.ext fun q => X.mem_target_outgoingMap
    intro e e' he
    rw [onFun, h, h]
    refine Set.disjoint_left.2 fun q hq hq' => ?_
    have h1 : X.side e' = !X.side e := by
      have := X.side.injective.ne he
      revert this
      cases X.side e <;> cases X.side e' <;> simp
    have h2 : X.time.start < sideSign (X.side e) * q.1 := hq
    have h3 : X.time.start < sideSign (X.side e') * q.1 := hq'
    rw [h1, sideSign_not] at h3
    linarith [X.time.start_nonneg]
  isCompact r hr := by
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := -X.time.time (r + 1))
      (b := X.time.time (r + 1))).prod isCompact_univ) (isClosed_compl_iff.2 (.union
        (isOpen_iUnion fun i => ?_) (isOpen_iUnion fun k => ?_))) fun q hq => ?_
    · refine (X.incomingMap i).isOpen_image_of_subset_source
        (isOpen_lt continuous_fst continuous_const) fun p (hp : p.1 < -r) => ?_
      rw [incomingMap, OpenPartialHomeomorph.prod_source, X.time.source_incoming]
      exact ⟨show p.1 < 0 by linarith, mem_univ _⟩
    · refine (X.outgoingMap k).isOpen_image_of_subset_source
        (isOpen_lt continuous_const continuous_fst) fun p (hp : r < p.1) => ?_
      rw [outgoingMap, OpenPartialHomeomorph.prod_source, X.time.source_outgoing]
      exact ⟨show 0 < p.1 by linarith, mem_univ _⟩
    · refine ⟨abs_le.1 (not_lt.1 fun h => hq ?_), mem_univ _⟩
      obtain ⟨b, hb⟩ := exists_sideSign_mul_eq_abs q.1
      have hr1 : 0 < r + 1 := by linarith
      rcases h3 : X.side.symm b with i | k
      · have h4 : X.side (.inl i) = b := by rw [← h3, X.side.apply_symm_apply]
        obtain ⟨p, hp, h5⟩ := (X.mem_image_incomingMap (i := i) hr1).2 (by rw [h4, hb]; exact h.le)
        exact .inl (mem_iUnion.2 ⟨i, p, lt_of_le_of_lt (show p.1 ≤ -(r + 1) from hp) (by linarith),
          h5⟩)
      · have h4 : X.side (.inr k) = b := by rw [← h3, X.side.apply_symm_apply]
        obtain ⟨p, hp, h5⟩ := (X.mem_image_outgoingMap (k := k) hr1).2 (by rw [h4, hb]; exact h.le)
        exact .inr (mem_iUnion.2 ⟨k, p, lt_of_lt_of_le (by linarith) (show r + 1 ≤ p.1 from hp),
          h5⟩)
  exists_mem_target x := by
    have h1 : (X.time.start + 1, x.2) ∈ connectedComponent x := by
      have h2 : IsPreconnected (range fun t : ℝ => (t, x.2)) :=
        isPreconnected_range (by fun_prop)
      exact h2.subset_connectedComponent ⟨x.1, rfl⟩ ⟨_, rfl⟩
    refine ⟨_, h1, ?_⟩
    rcases h3 : X.side.symm true with i | k
    · refine .inl ⟨i, X.mem_target_incomingMap.2 ?_⟩
      rw [← h3, X.side.apply_symm_apply]
      simp [sideSign]
    · refine .inr ⟨k, X.mem_target_outgoingMap.2 ?_⟩
      rw [← h3, X.side.apply_symm_apply]
      simp [sideSign]

end LineData

end FurtherProofs.InstantonKnot
