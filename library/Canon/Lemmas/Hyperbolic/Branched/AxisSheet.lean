/-
Sheets of a covering over a punctured cone chart.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Canon.Lemmas.Hyperbolic.Branched.Cover
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sheets over an unrolled cone chart

A covering of the complement of the singular set lifts the quotient map of an unrolled chart from
the punctured ball of the cone of infinite angle.  If the loop about the axis has infinite order
in the covering, the lift is injective and carries the distance of the cone to the lifted one.

## Main definitions

* `Hyperbolic.Branched.MeridianFree`, `Hyperbolic.Branched.IsAxisSheet`.

## Main results

* `Hyperbolic.Branched.IsAxisSheet.liftEDist_eq`.
-/

open Set Metric Filter Topology unitInterval
open scoped ENNReal

noncomputable section

/-- The variation of a path only depends on the distances of nearby values. -/
theorem eVariationOn.eq_of_locally_edist_eq {M N : Type*} [PseudoEMetricSpace M]
    [PseudoEMetricSpace N] {f : I → M} {g : I → N}
    (h : ∀ t, ∃ O, IsOpen O ∧ t ∈ O ∧ ∀ a ∈ O, ∀ b ∈ O, edist (f a) (f b) = edist (g a) (g b)) :
    eVariationOn f univ = eVariationOn g univ := by
  choose O hO htO hd using h
  obtain ⟨t, ht0, hmono, ⟨N', hN'⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hO
    fun x _ => mem_iUnion.2 ⟨x, htO x⟩
  have hu : (univ : Set I) = Icc (t 0) (t N') := by
    rw [ht0, hN' N' le_rfl]
    exact (eq_univ_of_forall fun x : I =>
      (⟨unitInterval.nonneg', unitInterval.le_one'⟩ : x ∈ Icc (0 : I) 1)).symm
  rw [hu, ← eVariationOn.sum' f hmono, ← eVariationOn.sum' g hmono]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ := hsub i
  refine iSup_congr fun ⟨n, u, _, hu⟩ => Finset.sum_congr rfl fun k _ => ?_
  exact hd j _ (hj (hu _)) _ (hj (hu _))

namespace Hyperbolic.Branched

open InfiniteCone

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {y : Y}

/-- No lift of the circle of radius `radius / 2` about the centre closes up after a nonzero number
of turns: the loop about the axis has infinite order. -/
def MeridianFree (C : AxisChart Y Sing y) (π : E → Y) : Prop :=
  ∀ c : ℝ → E, Continuous c →
    (∀ θ, π (c θ) = C.fold (ofPolar (C.radius / 2) θ 0 (half_pos C.radius_pos).le)) →
      ∀ k : ℤ, c (k * C.angle) = c 0 → k = 0

/-- A lift of the quotient map to the punctured ball. -/
structure IsAxisSheet (C : AxisChart Y Sing y) (π : E → Y) (s : InfiniteCone → E) : Prop where
  continuousOn : ContinuousOn s (punctured C.radius)
  proj_eq : ∀ p ∈ punctured C.radius, π (s p) = C.fold p

variable {C : AxisChart Y Sing y} {π : E → Y} (h : IsLiftCover π) (hrange : range π = Singᶜ)

namespace AxisChart

variable (C)

/-- A rotation keeps the punctured ball. -/
theorem shift_mem_punctured (a : ℝ) {p : InfiniteCone} (hp : p ∈ punctured C.radius) :
    shift a p ∈ punctured C.radius :=
  ⟨by rw [mem_ball, dist_shift_axisPt]; exact hp.1, hp.2.trans_eq (rad_shift a p).symm⟩

end AxisChart

/-- The circle of radius `radius / 2` lies in the punctured ball. -/
theorem circle_mem_punctured (C : AxisChart Y Sing y) (θ : ℝ) :
    ofPolar (C.radius / 2) θ 0 (half_pos C.radius_pos).le ∈ punctured C.radius := by
  refine ⟨(mem_ball_axisPt_iff C.radius_pos).2 ?_, half_pos C.radius_pos⟩
  simp [ofPolar, abs_of_pos C.radius_pos, abs_of_pos (half_pos C.radius_pos),
    half_lt_self C.radius_pos]

include h hrange in
/-- A sheet passes through every point over the punctured ball. -/
theorem exists_isAxisSheet {p : InfiniteCone} (hp : p ∈ punctured C.radius) {e : E}
    (he : π e = C.fold p) : ∃ s, IsAxisSheet C π s ∧ s p = e := by
  classical
  set V := polarBox C.radius
  have : ContractibleSpace V :=
    (convex_polarBox _).contractibleSpace (polarBox_nonempty C.radius_pos)
  have : LocallyPathConnectedSpace V := (isOpen_polarBox C.radius).locallyPathConnectedSpace
  have hmem : ∀ v : V, ofTriple v ∈ punctured C.radius := fun v =>
    (ofTriple_mem_punctured C.radius_pos v.2).1
  let f : C(V, Y) := ⟨fun v => C.fold (ofTriple v), C.continuousOn_fold.comp_continuous
    (continuous_ofTriple.comp continuous_subtype_val) hmem⟩
  have hf : ∀ v, f v ∈ range π := fun v => by
    rw [hrange]
    exact fun hS => (hmem v).2.ne' ((C.mem_sing_iff (hmem v).1).1 hS)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts f
    (a₀ := ⟨triple p, triple_mem_polarBox C.radius_pos hp⟩) (e₀ := e)
    (show π e = C.fold (ofTriple (triple p)) by rw [ofTriple_triple, he]) hf
  refine ⟨fun q => if hq : triple q ∈ V then F ⟨triple q, hq⟩ else e, ⟨?_, fun q hq => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp (Continuous.subtype_mk (continuousOn_triple.comp_continuous
      continuous_subtype_val fun q : punctured C.radius => q.2.2) fun q =>
        triple_mem_polarBox C.radius_pos q.2)).congr fun q => ?_
    show F _ = dite (triple q.1 ∈ V) _ _
    rw [dif_pos (triple_mem_polarBox C.radius_pos q.2)]
    rfl
  · rw [dif_pos (triple_mem_polarBox C.radius_pos hq)]
    exact (congrFun hF ⟨triple q, _⟩).trans (congrArg C.fold (ofTriple_triple q))
  · exact (dif_pos (c := triple p ∈ V) (triple_mem_polarBox C.radius_pos hp)).trans hF0

namespace IsAxisSheet

variable {s s' : InfiniteCone → E} (hs : IsAxisSheet C π s)
include hs

include h hrange in
/-- Two sheets with a common value are equal. -/
theorem eqOn (hs' : IsAxisSheet C π s') {p : InfiniteCone} (hp : p ∈ punctured C.radius)
    (he : s p = s' p) : EqOn s s' (punctured C.radius) := by
  have : ContractibleSpace (polarBox C.radius) :=
    (convex_polarBox _).contractibleSpace (polarBox_nonempty C.radius_pos)
  have : LocallyPathConnectedSpace (polarBox C.radius) :=
    (isOpen_polarBox C.radius).locallyPathConnectedSpace
  have hmem : ∀ v : polarBox C.radius, ofTriple v ∈ punctured C.radius := fun v =>
    (ofTriple_mem_punctured C.radius_pos v.2).1
  let f : C(polarBox C.radius, Y) := ⟨fun v => C.fold (ofTriple v),
    C.continuousOn_fold.comp_continuous (continuous_ofTriple.comp continuous_subtype_val) hmem⟩
  let L : ∀ {s'}, IsAxisSheet C π s' → C(polarBox C.radius, E) := fun {s'} hs' =>
    ⟨fun v => s' (ofTriple v), hs'.continuousOn.comp_continuous
      (continuous_ofTriple.comp continuous_subtype_val) hmem⟩
  obtain ⟨F, -, huniq⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts f
    (a₀ := ⟨triple p, triple_mem_polarBox C.radius_pos hp⟩) (e₀ := s p)
    (show π (s p) = C.fold (ofTriple (triple p)) by rw [ofTriple_triple, hs.proj_eq p hp])
    fun v => by
      rw [hrange]
      exact fun hS => (hmem v).2.ne' ((C.mem_sing_iff (hmem v).1).1 hS)
  have h1 := huniq (L hs) ⟨congrArg s (ofTriple_triple p), funext fun v => hs.proj_eq _ (hmem v)⟩
  have h2 := huniq (L hs') ⟨(congrArg s' (ofTriple_triple p)).trans he.symm,
    funext fun v => hs'.proj_eq _ (hmem v)⟩
  intro q hq
  have e := DFunLike.congr_fun (h1.trans h2.symm) ⟨triple q, triple_mem_polarBox C.radius_pos hq⟩
  simpa [L, ofTriple_triple] using e

/-- A sheet turned by a multiple of the cone angle is a sheet. -/
theorem comp_shift (k : ℤ) : IsAxisSheet C π fun p => s (shift (k * C.angle) p) where
  continuousOn := hs.continuousOn.comp (shift _).continuous.continuousOn
    fun _ hp => C.shift_mem_punctured _ hp
  proj_eq p hp := by rw [hs.proj_eq _ (C.shift_mem_punctured _ hp), C.fold_shift_int]

include h hrange in
/-- If the loop about the axis has infinite order a sheet is injective. -/
theorem injOn (hfree : MeridianFree C π) : InjOn s (punctured C.radius) := by
  intro p hp q hq hpq
  obtain ⟨k, rfl⟩ := C.exists_shift_eq hp.1 hq.1 (by
    rw [← hs.proj_eq p hp, ← hs.proj_eq q hq, hpq])
  have heq := hs.eqOn h hrange (hs.comp_shift k) hp hpq
  have hc : Continuous fun θ => s (ofPolar (C.radius / 2) θ 0 (half_pos C.radius_pos).le) :=
    hs.continuousOn.comp_continuous (continuousOn_univ.1 (continuousOn_ofPolar
      (fun _ => (half_pos C.radius_pos).le) continuousOn_const continuousOn_id continuousOn_const))
      (circle_mem_punctured C)
  have hk := hfree _ hc (fun θ => hs.proj_eq _ (circle_mem_punctured C θ)) k ?_
  · rw [hk, Int.cast_zero, zero_mul, shift_apply, add_zero, ofPolar_rad_ang_height]
  · have hne := (half_pos C.radius_pos).ne'
    have e := heq (circle_mem_punctured C 0)
    simp only [shift_apply, ofPolar, if_neg hne, zero_add] at e ⊢
    exact e.symm

include h in
/-- A sheet is an open map. -/
theorem isOpen_image {O : Set InfiniteCone} (hO : IsOpen O) (hsub : O ⊆ punctured C.radius) :
    IsOpen (s '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨ε, hε, W, hW, hpW, himg, hinj, -, -⟩ := exists_sheet h (s p)
  have hpre : s ⁻¹' W ∩ O ∈ 𝓝 p :=
    inter_mem ((hs.continuousOn.continuousAt ((isOpen_punctured _).mem_nhds (hsub hp)))
      (hW.mem_nhds hpW)) (hO.mem_nhds hp)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hfy : C.fold p ∈ ball y C.radius := C.fold_mem_ball (hsub hp).1
  obtain ⟨η', hη', hball'⟩ := Metric.isOpen_iff.1 isOpen_ball _ hfy
  filter_upwards [hW.mem_nhds hpW, h.continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds (π (s p)) (lt_min hη hη'))] with e he hd
  rw [mem_preimage, mem_ball, hs.proj_eq p (hsub hp)] at hd
  obtain ⟨q, hq, hqe, hdq⟩ := C.exists_fold_near (hsub hp).1
    (hball' (hd.trans_le (min_le_right _ _)))
  have hq' : q ∈ ball p η := by
    rw [mem_ball, dist_comm, hdq, dist_comm]
    exact hd.trans_le (min_le_left _ _)
  exact ⟨q, (hball hq').2, hinj (hball hq').1 he
    (by rw [hs.proj_eq q (hsub (hball hq').2), hqe])⟩

include h hrange in
/-- A connected set over the ball lies in a sheet that it meets. -/
theorem subset_image {T : Set E} (hT : IsPreconnected T) (hTb : ∀ e ∈ T, π e ∈ ball y C.radius)
    (hmeet : (T ∩ s '' punctured C.radius).Nonempty) : T ⊆ s '' punctured C.radius := by
  set A := s '' punctured C.radius
  set B := ⋃₀ {O : Set E | (∃ s', IsAxisSheet C π s' ∧ O = s' '' punctured C.radius) ∧ Disjoint O A}
  have hA : IsOpen A := hs.isOpen_image h (isOpen_punctured _) Subset.rfl
  have hB : IsOpen B := isOpen_sUnion fun O ⟨⟨s', hs', hO⟩, _⟩ =>
    hO ▸ hs'.isOpen_image h (isOpen_punctured _) Subset.rfl
  refine hT.subset_left_of_subset_union hA hB
    (disjoint_sUnion_right.2 fun O hO => hO.2.symm) (fun e he => ?_) hmeet
  by_contra hne
  have hx : π e ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]
    exact ⟨hTb e he, hrange ▸ mem_range_self e⟩
  obtain ⟨p, hp, hpe⟩ := hx
  obtain ⟨s', hs', rfl⟩ := exists_isAxisSheet h hrange hp hpe.symm
  refine hne (Or.inr ⟨_, ⟨⟨s', hs', rfl⟩, disjoint_left.2 ?_⟩, mem_image_of_mem s' hp⟩)
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq'⟩
  obtain ⟨k, rfl⟩ := C.exists_shift_eq hq.1 hq'.1
    (by rw [← hs'.proj_eq q hq, ← hs.proj_eq q' hq', hqq'])
  have heq := hs'.eqOn h hrange (hs.comp_shift k) hq hqq'.symm
  exact hne (Or.inl ⟨_, C.shift_mem_punctured _ hp, (heq hp).symm⟩)

include h hrange in
/-- A path shorter than `radius / 2` from over the ball of radius `radius / 4` stays in its
sheet. -/
theorem mem_image_of_path {p : InfiniteCone} (hp : p ∈ punctured (C.radius / 4)) {e : E}
    (c : Path (s p) e)
    (hc : eVariationOn (fun t => π (c t)) univ < ENNReal.ofReal (C.radius / 2)) (t : I) :
    c t ∈ s '' punctured C.radius := by
  have hR := C.radius_pos
  have hpR : p ∈ punctured C.radius := ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩
  refine hs.subset_image h hrange (isPreconnected_range c.continuous) ?_
    ⟨s p, ⟨0, c.source⟩, p, hpR, rfl⟩ (mem_range_self t)
  rintro _ ⟨u, rfl⟩
  have h1 := (eVariationOn.edist_le (fun t => π (c t)) (mem_univ u) (mem_univ 0)).trans_lt hc
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), c.source,
    hs.proj_eq p hpR] at h1
  have h2 : dist (C.fold p) y < C.radius / 4 := by rw [C.dist_fold_center hpR.1]; exact hp.1
  rw [mem_ball]
  linarith [dist_triangle (π (c u)) (C.fold p) y]

include h hrange in
/-- On the inner part of a sheet the lifted distance is the distance of the cone. -/
theorem liftEDist_eq (hfree : MeridianFree C π) {p q : InfiniteCone}
    (hp : p ∈ punctured (C.radius / 4)) (hq : q ∈ punctured (C.radius / 4)) :
    liftEDist π (s p) (s q) = edist p q := by
  have hR := C.radius_pos
  have hmono : punctured (C.radius / 4) ⊆ punctured C.radius := fun x hx =>
    ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  have hloc : ∀ (w : I → InfiniteCone), Continuous w → (∀ t, w t ∈ punctured C.radius) →
      eVariationOn (fun t => π (s (w t))) univ = eVariationOn w univ := fun w hw hmem => by
    refine eVariationOn.eq_of_locally_edist_eq fun t => ?_
    obtain ⟨η, hη, hsub, hiso⟩ := C.exists_ball_dist_fold (hmem t)
    refine ⟨w ⁻¹' ball (w t) η, isOpen_ball.preimage hw, mem_ball_self hη, fun a ha b hb => ?_⟩
    rw [edist_dist, edist_dist, hs.proj_eq _ (hmem a), hs.proj_eq _ (hmem b), hiso _ ha _ hb]
  refine le_antisymm ?_ (le_iInf fun c => ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨a, ha, hal⟩ := exists_path_punctured hR (hmono hp) (hmono hq) (δ := ε) (by exact hε)
    let b : Path (s p) (s q) := ⟨⟨fun t => s (a t),
      hs.continuousOn.comp_continuous a.continuous ha⟩, by simp, by simp⟩
    refine iInf_le_of_le b ?_
    rw [show eVariationOn (fun t => π (b t)) univ = eVariationOn a univ from
      hloc a a.continuous ha]
    exact hal.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  · rcases le_or_gt (ENNReal.ofReal (C.radius / 2)) (eVariationOn (fun t => π (c t)) univ) with
      hc | hc
    · refine le_trans ?_ hc
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := mem_ball.1 hp.1
      have e2 := mem_ball.1 hq.1
      linarith [dist_triangle p (axisPt 0) q, dist_comm q (axisPt 0)]
    have hmem := fun t => hs.mem_image_of_path h hrange hp c hc t
    choose w hw hsw using hmem
    have hinj := hs.injOn h hrange hfree
    have hwc : Continuous w := continuous_def.2 fun O hO => by
      have : w ⁻¹' O = c ⁻¹' (s '' (O ∩ punctured C.radius)) := by
        ext t
        refine ⟨fun ht => ⟨w t, ⟨ht, hw t⟩, hsw t⟩, ?_⟩
        rintro ⟨x, ⟨hxO, hx⟩, hxt⟩
        rwa [mem_preimage, ← hinj hx (hw t) (hxt.trans (hsw t).symm)]
      rw [this]
      exact (hs.isOpen_image h (hO.inter (isOpen_punctured _)) inter_subset_right).preimage
        c.continuous
    have e0 : w 0 = p := hinj (hw 0) (hmono hp) ((hsw 0).trans c.source)
    have e1 : w 1 = q := hinj (hw 1) (hmono hq) ((hsw 1).trans c.target)
    calc edist p q = edist (w 0) (w 1) := by rw [e0, e1]
      _ ≤ eVariationOn w univ := eVariationOn.edist_le w (mem_univ _) (mem_univ _)
      _ = eVariationOn (fun t => π (c t)) univ := by
        rw [← hloc w hwc hw]
        exact congrArg (eVariationOn · univ) (funext fun t => congrArg π (hsw t))

end IsAxisSheet

end Hyperbolic.Branched
