/-
Strips between neighbouring chords from the centre to a thin knot stay over one room.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedDiscs

/-!
# Strips stay in their room

A building of discs of the quadric that leads from a chord from the origin to a thin knot to one
such chord alone consists of strips, and only one of them passes to the next slice.  So it stays
over the room between two slices, and so do strips for structures near the quadric.

## Main results

* `KnotContact.IsDisc.fst_eq_of_length_eq`: strips without energy.
* `KnotContact.Thin.IsTame.eventually_strip_trace_subset`: buildings.
* `KnotContact.Thin.IsSliced.eventually_strip_mem`: strips.
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Near points of a knot have near parameters. -/
theorem exists_abs_sub_lt_of_dist_lt (K : SpaceKnot) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s s', dist (K 0 s) (K 0 s') < η → ∃ k : ℤ, |s' - s - k * (2 * Real.pi)| < δ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set f : AddCircle (2 * Real.pi) → Space := (K.periodic 0).lift
  have hf : Continuous f := (K.contDiff 0).continuous.quotient_liftOn' _
  have hinj : Function.Injective f := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H a
    induction b using QuotientAddGroup.induction_on with | H b
    intro h
    obtain ⟨-, q, hq⟩ := K.injective h
    exact QuotientAddGroup.eq.2 ⟨-q, by simp at hq ⊢; linarith⟩
  have h1 := (hf.isClosedEmbedding hinj).isEmbedding
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 (isCompact_range hf)
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h1.toHomeomorph.symm.continuous) δ hδ
  refine ⟨η, hη, fun s s' h => ?_⟩
  have h3 := @h2 (h1.toHomeomorph s) (h1.toHomeomorph s') h
  rw [h1.toHomeomorph.symm_apply_apply, h1.toHomeomorph.symm_apply_apply, dist_comm, dist_eq_norm,
    ← AddCircle.coe_sub, AddCircle.norm_eq] at h3
  exact ⟨_, h3⟩

open Compactness

variable {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- **A strip without energy** has its edges over the ends of its chord. -/
theorem IsDisc.fst_eq_of_length_eq (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R) (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hfin : Finite (Chord L)) (hnd : ∀ c : Chord L, c.IsNondegenerate) {x : Fin 1 → ℝ}
    {u : ℂ → Phase} {c : Chord L} {e : Fin 1 → Chord L}
    (hu : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false))
    (he : (e 0).length = c.length) {s : ℝ} (hs : s ≠ x 0) :
    (u s).1 = c.start.1 ∨ (u s).1 = (reebFlow c.length c.start).1 := by
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨ρ, r, hcl, hr⟩ := IsCluster.of_isDisc (𝒯 := cylindricalTargets J) (fun _ => hT)
    (fun _ => hu.strictMono) (e := fun i => (e i, false)) (e' := fun _ _ => (e 0, false))
    (fun _ i => by rw [Subsingleton.elim i 0])
    fun _ => hasCylinderEnds_of_isDisc hT hR h₀ hstd hu fun i => by rw [Subsingleton.elim i 0]
  have hV {a : ℝ} (ha : a ≠ 0) : ((chordCylinders L).map (c, false) a).1 ∈
      ({c.start.1, (reebFlow c.length c.start).1} : Set Space) := by
    rw [chordCylinders_map]
    obtain ha | ha := ha.lt_or_gt
    · rw [flowStrip_fst_left ha]
      exact .inr (by simp [chordCylinders, cylinderStart, reebFlow])
    · rw [flowStrip_fst_right ha]
      exact .inl (by simp [cylinderStart, reebFlow])
  have h1 : (u s).1 ∈ closure {c.start.1, (reebFlow c.length c.start).1} := by
    refine Metric.mem_closure_iff.2 fun η hη => ?_
    obtain ⟨n, ⟨-, t, ht, h2⟩, hn, hn'⟩ := ((hcl.eventually_isNearTranslate
      (isSetting_cylindricalTargets hJ hL hR hfin hnd) (i := 0) (fun j => Subsingleton.elim _ _)
      he (half_pos hη)).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop |s - x 0|).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
          (abs_pos.2 (sub_ne_zero.2 hs))))).exists
    have h3 : ‖(s - x 0 : ℂ)‖ = |s - x 0| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h4 := h2 s (Complex.ofReal_im s).ge (((hr n).2 0).trans (hn'.trans_eq h3.symm))
      (h3.trans_le (hn.trans (hr n).1))
    rw [← Complex.ofReal_sub] at h4
    refine ⟨_, hV (sub_ne_zero.2 hs), ?_⟩
    rw [dist_eq_norm]
    exact ((le_add_of_nonneg_right (by positivity)).trans h4).trans_lt (half_lt_self hη)
  simpa using h1

namespace Thin

variable {n m : ℕ}

/-- Points of a thin knot near a strand are on it. -/
theorem IsKnot.exists_near {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}
    (h : IsConfLoop ρ r z) (hK : IsKnot r z ε K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (i : Fin n) (t s : ℝ), dist (point r z ε i t) (K 0 s) < η →
      ∃ t', |t' - t| < δ ∧ point r z ε i t' = K 0 s := by
  obtain ⟨i₀, -⟩ := id hK
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i₀.pos
  obtain ⟨η, hη, h1⟩ := exists_abs_sub_lt_of_dist_lt K (div_pos hδ hn)
  refine ⟨η, hη, fun i t s hs => ?_⟩
  obtain ⟨s₀, h2⟩ := hK.exists_parameter h (hK.sameCycle h) i t
  obtain ⟨k, hk⟩ := h1 s₀ s (by rwa [h2.apply])
  refine ⟨t + n * (s - s₀ - k * (2 * Real.pi)), ?_, ?_⟩
  · rwa [add_sub_cancel_left, abs_mul, abs_of_pos hn, ← lt_div_iff₀' hn]
  · rw [← (K.periodic 0).sub_int_mul_eq k, h2]
    dsimp only
    congr 1
    ring

/-- A disc of the quadric over a short chord of a thin knot has letters. -/
theorem IsSteep.eventually_ne_zero (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : Chord (conormalCone K)) (k : ℕ)
        (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      c.length < 1 → k ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_turns hm C hk hk₀ h1]
    with ε (hε : 0 < ε) hturn ρ r z h K hK c k e x u hu hc
  obtain ⟨i₀, hi₀⟩ := hK
  obtain ⟨p, S, Θ, F, hΘ, hΘ', hF, hclass⟩ := exists_coordinates h.toIsConfLoop hε hi₀
  obtain ⟨A, hA⟩ := (hclass hu).exists_hasClasses hu.strictMono
  obtain ⟨-, h2, -⟩ := (hturn h K p i₀ hi₀ S Θ hΘ hΘ' F hF c k e x u A hu hA _ _ rfl rfl).1
    (.inl hc)
  rintro rfl
  have h3 : (F c).right 0 + 2 * Real.pi * A 0 0 - (F c).left 0 = 0 := by
    simpa [turns, Fin.snoc, i₀.pos.ne'] using h2
  have h4 : c.start.1 = (reebFlow c.length c.start).1 := by
    have h5 := torusPoint_ends (hF c)
    have h6 : K 0 ((F c).right 0) = K 0 ((F c).left 0) := by
      rw [← sub_eq_zero.1 h3, mul_comm (2 * Real.pi)]
      exact ((K.periodic 0).int_mul (A 0 0) _).symm
    exact (congrArg Prod.fst h5.1).symm.trans (h6.trans (congrArg Prod.fst h5.2))
  have h5 : c.length • c.start.2 = 0 := by simpa [reebFlow] using h4.symm
  exact (smul_ne_zero c.length_pos.ne' (norm_ne_zero_iff.1 (c.norm_start ▸ one_ne_zero))) h5

/-- **The boundaries of buildings between neighbouring chords from the origin** lie over the origin
or over the room between their slices. -/
theorem IsTame.eventually_strip_trace_subset (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K → HasMorseLinkChords K 0 →
      ∀ (c a : Chord (conormalCone K ∪ fibreCone 0)) (B : Set Phase),
      IsTrace modelStructure c [a] B →
      (Chord.linkEquiv.symm c).IsToKnot → ∀ (i : Fin n) (θ θ' : ℝ),
      point r z ε i θ = (reebFlow c.length c.start).1 →
      point r z ε i θ' = (reebFlow a.length a.start).1 → |θ' - θ| = Real.pi / (2 * m) →
      ∀ y ∈ B, y.1 = 0 ∨ ∃ t ∈ Icc (min θ θ') (max θ θ'), point r z ε i t = y.1 := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin,
    IsSteep.eventually_mixed_strip_mem (n := n) hm C hk hk₀ hk₁,
    IsTame.eventually_eq_mixed_top (n := n) hm C hk hk₀ hk₁,
    IsSteep.eventually_ne_zero (n := n) hm C hk hk₀ hk₁,
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε => 2 * ε * C) (𝓝[>] 0) (𝓝 0)).eventually_lt_const one_pos]
    with ε (hε : 0 < ε) hstrip htop hne hεC ρ r z h hwave hsteep hcrit K hK hnd
  obtain ⟨i₀, hi₀⟩ := id hK
  obtain ⟨S, Θ, F, -, -, hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hi₀
  have hw : 0 < Real.pi / (2 * m) := by positivity
  have hlong (x : LinkChord K 0) (hx : ¬ x.IsPure) : x.length ∈ Ico 1 2 := by
    obtain ⟨h2, h3⟩ := length_of_not_isPure (D := C) h.toIsConfLoop hε hK hx
    exact ⟨h2, by linarith [h3 h.abs_le]⟩
  have hto {x : LinkChord K 0} (hx : x.IsToKnot) : ¬ x.IsPure := fun h2 => by
    obtain ⟨t, ht, -⟩ := h2.1
    exact S.ne t (ht.trans hx.1.1)
  obtain ⟨R, hR⟩ := exists_norm_fst_le K 0
  have hR' : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ max R 3 := fun x hx =>
    (hR x hx).trans (le_max_left _ _)
  -- the discs over a chord from the origin
  have hdisc {c : Chord (conormalCone K ∪ fibreCone 0)} (hc : (Chord.linkEquiv.symm c).IsToKnot)
      {k : ℕ} {x : Fin k → ℝ} {e : Fin k → Chord (conormalCone K ∪ fibreCone 0)} {u : ℂ → Phase}
      (hu : IsDisc (conormalCone K ∪ fibreCone 0) modelStructure x u (stripCylinder (c, false))
        fun i => stripCylinder (e i, false)) : ∃ (l : ℕ) (hl : l + 1 = k),
      (Chord.linkEquiv.symm (e (Fin.cast hl (Fin.last l)))).IsToKnot ∧
        ∀ i : Fin l, (Chord.linkEquiv.symm (e (Fin.cast hl i.castSucc))).IsPure ∧
          (e (Fin.cast hl i.castSucc)).length < 1 := by
    obtain ⟨A, hA⟩ := (IsDisc.isFramedDisc hu (hF (Chord.linkEquiv.symm c)) fun i =>
      hF (Chord.linkEquiv.symm (e i))).exists_hasClasses hu.strictMono
    obtain ⟨l, rfl, hlast, -⟩ := exists_last_of_isToKnot hF
      (LinkCoordinates.isNegativeClass_iff.2 ⟨x, u, hu, hA⟩) hc
    exact ⟨l, rfl, hlast, isPure_of_sum_length_le_of_not_isPure hlong
      (IsDisc.sum_length_le_of_link hnd hk hk₀ (c := Chord.linkEquiv.symm c)
        (e := fun i => Chord.linkEquiv.symm (e i)) hu) (hto hc) (hto hlast)⟩
  -- buildings have free ends
  have hfree {c : Chord (conormalCone K ∪ fibreCone 0)} {l B} (ht : IsTrace modelStructure c l B)
      (hc : (Chord.linkEquiv.symm c).IsToKnot ∨
        (Chord.linkEquiv.symm c).IsPure ∧ c.length < 1) : l ≠ [] := by
    induction ht with
    | chord c => simp
    | @disc c k x e u l B hu hpart ih =>
      obtain hc | ⟨hc, hc'⟩ := hc
      · obtain ⟨l', rfl, hlast, -⟩ := hdisc hc hu
        exact fun h4 => ih _ (.inl hlast)
          (List.flatten_eq_nil_iff.1 h4 _ (List.mem_ofFn.2 ⟨_, rfl⟩))
      · have h2 := isPure_of_sum_length_le hlong (IsDisc.sum_length_le_of_link hnd hk hk₀
          (c := Chord.linkEquiv.symm c) (e := fun i => Chord.linkEquiv.symm (e i)) hu) hc'
        have h3 := hne h.toIsSteep K hK _ k _ x u (isDisc_of_isPure hF hu hc fun i => (h2 i).1) hc'
        exact fun h4 => ih ⟨0, Nat.pos_of_ne_zero h3⟩ (.inr (h2 _))
          (List.flatten_eq_nil_iff.1 h4 _ (List.mem_ofFn.2 ⟨_, rfl⟩))
  -- only strips lead to one free end
  have hstrip' {c : Chord (conormalCone K ∪ fibreCone 0)} (hc : (Chord.linkEquiv.symm c).IsToKnot)
      {k : ℕ} {x : Fin k → ℝ} {e : Fin k → Chord (conormalCone K ∪ fibreCone 0)} {u : ℂ → Phase}
      (hu : IsDisc (conormalCone K ∪ fibreCone 0) modelStructure x u (stripCylinder (c, false))
        fun i => stripCylinder (e i, false))
      {l : Fin k → List (Chord (conormalCone K ∪ fibreCone 0))} {B : Fin k → Set Phase}
      (hpart : ∀ i, IsTrace modelStructure (e i) (l i) (B i))
      (hl : (List.ofFn l).flatten.length = 1) : k = 1 := by
    obtain ⟨l', rfl, hlast, hpure⟩ := hdisc hc hu
    have h2 (i) : 1 ≤ (l i).length := by
      refine List.length_pos_iff.2 (hfree (hpart i) ?_)
      induction i using Fin.lastCases with
      | last => exact .inl hlast
      | cast i => exact .inr (hpure i)
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn] at hl
    have h3 := Finset.card_nsmul_le_sum Finset.univ (fun i => (l i).length) 1 fun i _ => h2 i
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h3
    exact le_antisymm (h3.trans hl.le) (by omega)
  -- the strips without energy
  have hflat {c : Chord (conormalCone K ∪ fibreCone 0)} {x : Fin 1 → ℝ} {u : ℂ → Phase}
      (hu : IsDisc (conormalCone K ∪ fibreCone 0) modelStructure x u (stripCylinder (c, false))
        fun _ => stripCylinder (c, false)) {s : ℝ} (hs : s ≠ x 0) :=
    hu.fst_eq_of_length_eq isCylindrical_modelStructure (isLagrangianCone_union hnd.notMem) hR'
      (le_max_of_le_right (by norm_num)) (fun x hx hx' v => modelStructure_apply hx
        ((le_max_right _ _).trans hx'.le) v) (finite_chord_union hnd)
      (Chord.isNondegenerate_union hnd) rfl hs
  -- below a narrow slice there is only its own chord
  have hnarrow {c : Chord (conormalCone K ∪ fibreCone 0)} {l B} (ht : IsTrace modelStructure c l B)
      (hc : (Chord.linkEquiv.symm c).IsToKnot) {i θ}
      (hθ : point r z ε i θ = (reebFlow c.length c.start).1) (hcos : Real.cos (2 * m * θ) < 0) :
      l = [c] ∧ ∀ y ∈ B, y.1 = 0 ∨ y.1 = (reebFlow c.length c.start).1 := by
    induction ht with
    | chord c =>
      refine ⟨rfl, ?_⟩
      rintro y (rfl | rfl)
      exacts [.inl hc.1.1, .inr rfl]
    | @disc c k x e u l B hu hpart ih =>
      obtain ⟨l', rfl, hlast, hpure⟩ := hdisc hc hu
      obtain ⟨A, hA⟩ := (IsDisc.isFramedDisc hu (hF (Chord.linkEquiv.symm c)) fun i =>
        hF (Chord.linkEquiv.symm (e i))).exists_hasClasses hu.strictMono
      have h2 := (slice_of_point_eq (m := m) h.toIsConfLoop hε ((hi₀ _).symm.trans
        (((hF (Chord.linkEquiv.symm c)).apply_left hc.2).trans hθ.symm))).2
      obtain ⟨rfl, he⟩ := htop h hwave hsteep K i₀ hi₀ hnd S l' x u (Chord.linkEquiv.symm c)
        (fun i => Chord.linkEquiv.symm (e i)) hu hc (fun i => (hpure i).1) hlast _ _ A (hF _)
        (fun i => hF _) hA (h2.trans_lt hcos)
      obtain rfl : e = fun _ => c := funext fun i => Chord.linkEquiv.symm.injective (he i)
      refine ⟨by simp [(ih 0 hc hθ).1], ?_⟩
      rintro y (⟨s, hs, rfl⟩ | hy)
      · exact (hflat hu (hs 0)).imp_left fun h => h.trans hc.1.1
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact (ih j hc hθ).2 y hj
  -- a building with one free end passes to the next slice at most once
  have hwide {c : Chord (conormalCone K ∪ fibreCone 0)} {l B} (ht : IsTrace modelStructure c l B)
      (hc : (Chord.linkEquiv.symm c).IsToKnot) (hl : l.length = 1) {i θ}
      (hθ : point r z ε i θ = (reebFlow c.length c.start).1) (hcos : 0 ≤ Real.cos (2 * m * θ)) :
      (l = [c] ∧ ∀ y ∈ B, y.1 = 0 ∨ y.1 = (reebFlow c.length c.start).1) ∨
      ∃ (σ : ℤˣ) (a : Chord (conormalCone K ∪ fibreCone 0)), l = [a] ∧
        point r z ε i (θ + σ * (Real.pi / (2 * m))) = (reebFlow a.length a.start).1 ∧
        ∀ y ∈ B, y.1 = 0 ∨ ∃ t ∈ Icc 0 (Real.pi / (2 * m)), point r z ε i (θ + σ * t) = y.1 := by
    induction ht with
    | chord c =>
      refine .inl ⟨rfl, ?_⟩
      rintro y (rfl | rfl)
      exacts [.inl hc.1.1, .inr rfl]
    | @disc c k x e u l B hu hpart ih =>
      obtain rfl := hstrip' hc hu hpart hl
      obtain ⟨l', h2, hlast, -⟩ := hdisc hc hu
      obtain rfl : l' = 0 := by omega
      replace hlast : (Chord.linkEquiv.symm (e 0)).IsToKnot := hlast
      obtain ⟨x, rfl⟩ : ∃ x₀ : ℝ, x = fun _ => x₀ :=
        ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      obtain ⟨e, rfl⟩ : ∃ e₀, e = fun _ => e₀ :=
        ⟨e 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
      have hu' : IsDisc (conormalCone K ∪ fibreCone 0) modelStructure (fun _ : Fin 1 => x) u
          ((Chord.linkEquiv.symm c).cylinder false)
          fun _ => (Chord.linkEquiv.symm e).cylinder false := hu
      obtain ⟨σ, hσ⟩ := hstrip h.toIsSteep hcrit K hK x u _ _ hu' hc hlast i θ hθ
      have hl' : (List.ofFn l).flatten = l 0 := by simp
      have hB {P : Phase → Prop} (h1 : ∀ s : ℝ, s ≠ x → P (unitCovector (u s)))
          (h2 : ∀ y ∈ B 0, P y) : ∀ y ∈ {y | ∃ s : ℝ, (∀ i : Fin 1, s ≠ x) ∧
            unitCovector (u s) = y} ∪ ⋃ i, B i, P y := by
        rintro y (⟨s, hs, rfl⟩ | hy)
        · exact h1 s (hs 0)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
          exact h2 y (by rwa [← Subsingleton.elim j 0])
      -- where the strip ends
      obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc 0 (Real.pi / (2 * m)),
          point r z ε i (θ + σ * t) = (reebFlow e.length e.start).1 := by
        have hcont : Continuous fun t : ℝ => point r z ε i (θ + σ * t) :=
          (continuous_iff_continuousAt.2 fun t =>
            (hasDerivAt_point h.toIsConfLoop ε i t).continuousAt).comp (by fun_prop)
        have h3 := (LinkDisc.isOver_of_isClosed S (isClosed_singleton.union
          (isCompact_Icc.image hcont).isClosed) (D := .ofIsDisc isCylindrical_modelStructure hu')
          fun s hs => hσ s (hs (0 : Fin 1))).chord (0 : Fin 1)
        exact h3.2.resolve_left fun h0 => by
          obtain ⟨t, ht, -⟩ := hlast.2
          exact S.ne t (ht.trans h0)
      -- it ends at its slice, or at the next one
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((sin_slice_eq_zero_iff hm).1
        (sin_eq_zero_of_isToKnot h.toIsConfLoop hε hK hcrit hc hθ))
      obtain ⟨k', hk'⟩ := AddSubgroup.mem_zmultiples_iff.1 ((sin_slice_eq_zero_iff hm).1
        (sin_eq_zero_of_isToKnot h.toIsConfLoop hε hK hcrit hlast ht'))
      have h3 : t = 0 ∨ t = Real.pi / (2 * m) := by
        rw [zsmul_eq_mul] at hk hk'
        have h4 : t = (σ * (k' - k) : ℤ) * (Real.pi / (2 * m)) := by
          have h5 : (σ : ℝ) * σ = 1 := by
            rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
          push_cast
          linear_combination -t * h5 + σ * hk - σ * hk'
        have h5 : (σ * (k' - k) : ℤ) = 0 ∨ (σ * (k' - k) : ℤ) = 1 := by
          have h6 : (0 : ℝ) ≤ (σ * (k' - k) : ℤ) := nonneg_of_mul_nonneg_left (h4 ▸ ht.1) hw
          have h7 : ((σ * (k' - k) : ℤ) : ℝ) ≤ 1 := le_of_mul_le_mul_right
            ((h4 ▸ ht.2).trans_eq (one_mul _).symm) hw
          have h8 : 0 ≤ (σ * (k' - k) : ℤ) := Int.cast_nonneg_iff.1 h6
          have h9 : (σ * (k' - k) : ℤ) ≤ 1 := by exact_mod_cast h7
          omega
        rw [h4]
        exact h5.imp (fun h => by simp [h]) fun h => by simp [h]
      obtain rfl | rfl := h3
      · obtain rfl : e = c := Chord.linkEquiv.symm.injective
          (eq_of_finish hlast hc (ht'.symm.trans (by rw [mul_zero, add_zero]; exact hθ)))
        obtain ⟨h4, h5⟩ | ⟨σ', a, h4, h5, h6⟩ := ih 0 hc (hl'.symm ▸ hl) hθ
        · exact .inl ⟨hl'.trans h4,
            hB (fun s hs => (hflat hu hs).imp_left fun h => h.trans hc.1.1) h5⟩
        · exact .inr ⟨σ', a, hl'.trans h4, h5, hB (fun s hs => (hflat hu hs).imp
            (fun h => h.trans hc.1.1) fun h => ⟨0, ⟨le_rfl, hw.le⟩, by
            rw [mul_zero, add_zero]
            exact hθ.trans h.symm⟩) h6⟩
      · obtain ⟨h4, h5⟩ := hnarrow (hpart 0) hlast ht' (by
          have h4 : 2 * m * (θ + σ * (Real.pi / (2 * m))) = 2 * m * θ + σ * Real.pi := by
            field_simp
          have h5 := Real.sin_sq_add_cos_sq (2 * m * θ)
          rw [sin_eq_zero_of_isToKnot h.toIsConfLoop hε hK hcrit hc hθ] at h5
          have h6 : Real.cos (2 * m * θ + σ * Real.pi) = -Real.cos (2 * m * θ) := by
            obtain rfl | rfl := Int.units_eq_one_or σ <;> simp [← sub_eq_add_neg]
          rw [h4, h6]
          nlinarith)
        exact .inr ⟨σ, e, hl'.trans h4, ht', hB hσ fun y hy => (h5 y hy).imp_right fun h =>
          ⟨_, ⟨hw.le, le_rfl⟩, ht'.trans h.symm⟩⟩
  intro c a B ht hc i θ θ' hθ hθ' hd
  have hw' : 2 * (Real.pi / (2 * m)) ≤ Real.pi := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    rw [mul_div_assoc', mul_div_mul_left _ _ (two_ne_zero' ℝ)]
    exact div_le_self Real.pi_pos.le hm'
  have hz {k : ℤ} (hk : |k * (2 * Real.pi)| ≤ Real.pi) : k = 0 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hk
    have h2 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  have h2 : ([a] : List (Chord (conormalCone K ∪ fibreCone 0))) ≠ [c] := by
    rintro h2
    obtain rfl : a = c := by simpa using h2
    obtain ⟨-, k, hk⟩ := eq_of_point_eq h.toIsConfLoop hε (hθ'.trans hθ.symm)
    rw [hk] at hd
    rw [hz (hd.trans_le (by linarith)), Int.cast_zero, zero_mul, abs_zero] at hd
    exact hw.ne hd
  obtain h3 | h3 := lt_or_ge (Real.cos (2 * m * θ)) 0
  · exact absurd (hnarrow ht hc hθ h3).1 h2
  obtain ⟨h4, -⟩ | ⟨σ, a', h4, h5, h6⟩ := hwide ht hc rfl hθ h3
  · exact absurd h4 h2
  obtain rfl : a = a' := by simpa using h4
  obtain ⟨-, k, hk⟩ := eq_of_point_eq h.toIsConfLoop hε (hθ'.trans h5.symm)
  have h7 : |θ' - (θ + σ * (Real.pi / (2 * m)))| ≤ Real.pi := by
    rw [← sub_sub]
    refine (abs_sub _ _).trans (le_of_eq_of_le ?_ hw')
    have h8 : |((σ : ℤ) : ℝ)| = 1 := by obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
    rw [hd, abs_mul, abs_of_pos hw, h8, one_mul]
    exact (two_mul _).symm
  rw [hk] at h7
  rw [hz h7, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  refine fun y hy => (h6 y hy).imp_right fun ⟨t, ht, h8⟩ => ⟨_, ?_, h8⟩
  rw [hk]
  obtain rfl | rfl := Int.units_eq_one_or σ <;>
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul]
  · exact ⟨min_le_of_left_le (by linarith [ht.1]), le_max_of_le_right (by linarith [ht.2])⟩
  · exact ⟨min_le_of_right_le (by linarith [ht.2]), le_max_of_le_left (by linarith [ht.1])⟩

variable {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The boundaries of strips between neighbouring chords from the origin** stay near the room
between the two slices, on one strand, for structures near the quadric. -/
theorem IsSliced.eventually_strip_mem (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) →
      ∀ᶠ l in atTop, ∀ (x : ℝ) (u : ℂ → Phase) (b a : Chord (conormalCone K ∪ fibreCone 0)),
        IsDisc (conormalCone K ∪ fibreCone 0) (J l) (fun _ : Fin 1 => x) u
          (stripCylinder (b, false)) (fun _ => stripCylinder (a, false)) →
        b.start.1 = 0 → a.start.1 = 0 →
        ∀ (i : Fin n) (θ θ' : ℝ), point r z ε i θ = (reebFlow b.length b.start).1 →
          point r z ε i θ' = (reebFlow a.length a.start).1 → |θ' - θ| = Real.pi / (2 * m) →
          ∀ y : ℝ, y ≠ x → (u y).1 = 0 ∨
            ∃ t ∈ Ioo (min θ θ' - δ) (max θ θ' + δ), point r z ε i t = (u y).1 := by
  obtain ⟨C, hC, hC', hlim⟩ := h.exists_eventually_isTrace hm hρ hr hz
  filter_upwards [self_mem_nhdsWithin, hlim, IsTame.eventually_strip_trace_subset (n := n) hm C]
    with ε (hε : 0 < ε) ⟨hcrit, hlim⟩ h2 K hK J hJ hJl
  obtain ⟨hnd, hlim⟩ := hlim K hK
  obtain ⟨η, hη, hnear⟩ := hK.exists_near h.toIsConfLoop hδ
  filter_upwards [hlim J hJ hJl _ (lt_min hη one_pos)]
    with l h3 x u b a hu hb _ i θ θ' hθ hθ' hd y hy
  obtain ⟨B, hB, hB'⟩ := h3 b 1 _ _ u hu
  have hb' : (Chord.linkEquiv.symm b).IsToKnot := by
    refine ⟨⟨hb, b.norm_start⟩, mem_unitConormal (b.finish_mem.resolve_right fun h4 => ?_)
      b.norm_start⟩
    have h5 : b.length • b.start.2 = 0 := by simpa [reebFlow, hb] using h4.1
    exact smul_ne_zero b.length_pos.ne' (norm_ne_zero_iff.1 (b.norm_start ▸ one_ne_zero)) h5
  obtain ⟨q, hq, hyq⟩ := hB' y fun _ => hy
  obtain ⟨-, s, hs, -⟩ | h4 := hu.boundary y fun _ => hy
  swap
  · exact .inl h4.1
  replace hyq : dist (u y).1 q.1 < min η 1 := lt_of_le_of_lt (le_max_left _ _) hyq
  obtain h5 | ⟨t, ht, h5⟩ := h2 hC hr hC' hcrit K hK hnd b a B (by simpa using hB) hb' i θ θ' hθ hθ'
    hd q hq
  · rw [h5, dist_zero_right, ← hs] at hyq
    exact absurd (hK.one_lt_norm h.toIsConfLoop hε s) (hyq.trans_le (min_le_right _ _)).not_gt
  · obtain ⟨t', ht', h6⟩ := hnear i t s (by
      rw [h5, hs, dist_comm]
      exact hyq.trans_le (min_le_left _ _))
    rw [abs_lt] at ht'
    exact .inr ⟨t', ⟨by linarith [ht.1], by linarith [ht.2]⟩, h6.trans hs⟩

end Thin

end KnotContact
