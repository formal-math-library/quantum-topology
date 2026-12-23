/-
Limits of discs with two positive ends and no others.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Sides
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SameEnds

/-!
# Limits of discs with two ends, both positive

Discs whose only ends are positive at the two shortest chords of a link do not break when the almost
complex structures converge: there is no action for a further end.

## Main results

* `KnotContact.LinkDisc.exists_tendsto_of_hasTwoTops`: such discs have limits.
-/

open Filter Set Topology UpperHalfPlane

noncomputable section

namespace KnotContact

namespace Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι} {i₀ : κ}

/-- A limit disc has no broken puncture if no cylinder has an action between those of the two ends,
and those with both edges in one part of the boundary have larger ones. -/
theorem IsTwoHeaded.isFree (hi : IsTwoHeaded V L₀ L₁ u x ρ p r e i₀)
    (D : LimitDisc 𝒯 L R V T u x ρ c p) (h : IsSetting 𝒯 L R V) (hone : ∀ j, j = i₀)
    (hD : ∀ a ∈ D.points, D.IsPart r e a)
    (hpos : ∀ a ∈ D.points, 0 < V.action (D.chord a) ∨ ∃ i, D.point i = a ∧ V.action (e i) < 0)
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
    (hV : ∀ i, V.action i < V.action c → V.action i ≤ V.action (e i₀))
    (hV' : ∀ i, 0 < V.action i → (V.map i (-1) ∈ L₀ ∧ V.map i 1 ∈ L₀ ∨
      V.map i (-1) ∈ L₁ ∧ V.map i 1 ∈ L₁) → V.action c - V.action (e i₀) < V.action i)
    (a : ℝ) (ha : a ∈ D.points) : D.IsFree e a := by
  have : Subsingleton κ := ⟨fun a b => (hone a).trans (hone b).symm⟩
  have hcl := (hD _ (D.mem_points i₀)).isCluster
  have h1 : V.action (e i₀) ≤ V.action (D.chord (D.point i₀)) := by
    let := Fintype.ofSubsingleton (⟨i₀, rfl⟩ : {i // D.point i = D.point i₀})
    have h1 := (hcl.tendsto_energy (h.isLimitSetting hcl.mem) le_rfl).2
    rwa [Fintype.sum_subsingleton _ ⟨i₀, rfl⟩] at h1
  have h2 : ∀ z ∈ D.points, z = D.point i₀ := by
    intro z hz
    by_contra hne
    -- the edges at another puncture are in one part of the boundary
    have h3 {ε : ℝ} (hε : ε ≠ 0) : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (D.point i₀ < z → D.map (z + t * ε : ℝ) ∈ L₁) ∧
          (z < D.point i₀ → D.map (z + t * ε : ℝ) ∈ L₀) := by
      have h3 : Tendsto (fun t : ℝ => z + t * ε) (𝓝[>] 0) (𝓝[≠] z) := by
        have h4 : Continuous fun t : ℝ => z + t * ε := by fun_prop
        exact tendsto_nhdsWithin_iff.2 ⟨by simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by simp [ht.ne', hε]⟩
      have h4 := h3.mono_right nhdsWithin_le_nhds
      have h5 : ∀ᶠ t : ℝ in 𝓝[>] 0, (D.point i₀ < z → D.point i₀ < z + t * ε) ∧
          (z < D.point i₀ → z + t * ε < D.point i₀) :=
        (eventually_imp_distrib_left.2 h4.eventually_const_lt).and
          (eventually_imp_distrib_left.2 h4.eventually_lt_const)
      filter_upwards [h5, h3.eventually (nhdsNE_le_cofinite _
        D.points.finite_toSet.compl_mem_cofinite)] with t h5 h6
      have h7 := D.map_mem hD hi.hasSplitEdges hL₀ hL₁ (s := z + t * ε)
        fun a ha hta => h6 (hta ▸ ha)
      exact ⟨fun h => h7.1 (h5.1 h), fun h => h7.2 (h5.2 h)⟩
    obtain ⟨i, hi'⟩ : z ∈ range (D.points.orderEmbOfFin rfl) :=
      (D.points.range_orderEmbOfFin rfl).symm ▸ hz
    have h4 {L' : Set Phase} (hL' : IsLagrangianCone L')
        (h5 : ∀ ε : ℝ, ε ≠ 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, D.map (z + t * ε : ℝ) ∈ L') :
        V.map (D.chord z) (-1) ∈ L' ∧ V.map (D.chord z) 1 ∈ L' := by
      have h4 {ε : ℝ} (hε : ε ≠ 0) := IsEndDisc.map_mem h
        D.isDiscLimit.hasCylinderEnds.isEndDisc i hL' hε (by rw [hi']; exact h5 ε hε)
      rw [hi'] at h4
      exact ⟨by simpa using h4 (neg_ne_zero.2 one_ne_zero), by simpa using h4 one_ne_zero⟩
    have h5 := hV' _ (hi.action_chord_pos D hpos hz hne) ((lt_or_gt_of_ne hne).imp
      (fun hlt => h4 hL₀ fun ε hε => (h3 hε).mono fun t ht => ht.2 hlt)
      fun hlt => h4 hL₁ fun ε hε => (h3 hε).mono fun t ht => ht.1 hlt)
    -- there is no action for it
    have h6 := D.isDiscLimit.hasCylinderEnds.sum_action_le h D.mem_target
    rw [← Finset.add_sum_erase _ _ (D.mem_points i₀)] at h6
    have h7 := Finset.single_le_sum (f := fun a => V.action (D.chord a))
      (fun a ha => (hi.action_chord_pos D hpos (Finset.mem_of_mem_erase ha)
        (Finset.ne_of_mem_erase ha)).le) (Finset.mem_erase.2 ⟨hne, hz⟩)
    linarith
  have h3 : D.points = {D.point i₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨D.mem_points i₀, h2⟩
  have h4 := D.isDiscLimit.sum_action_lt h D.mem_target (by rw [h3, Finset.card_singleton])
  rw [h3, Finset.sum_singleton] at h4
  obtain rfl := h2 a ha
  obtain ⟨n, hn⟩ := (hcl.eventually_isNearTranslate h (i := ⟨i₀, rfl⟩)
    (fun j => Subsingleton.elim _ _) (h1.antisymm (hV _ h4)) one_pos).exists
  exact ⟨⟨i₀, rfl⟩, fun j => Subsingleton.elim _ _, hn.1⟩

end Compactness

open Compactness

variable {K : SpaceKnot} {p : Space} {J₀ : Phase → Phase →L[ℝ] Phase} {a b : LinkChord K p}

/-- A chord whose ends are over the knot is pure. -/
theorem LinkChord.isPure_of_map_mem (hp : ∀ s, K 0 s ≠ p) {d : LinkChord K p}
    (h : (chordCylinders (conormalCone K ∪ fibreCone p)).map (.ofLinkChord d, false) (-1) ∈
        conormalCone K ∧
      (chordCylinders (conormalCone K ∪ fibreCone p)).map (.ofLinkChord d, false) 1 ∈
        conormalCone K) : d.IsPure := by
  have h1 : halfLog 1 = 0 := by
    simpa using halfLog_exp (w := 0) (by simp) (by simp [Real.pi_pos.le])
  have h2 : halfLog (-1) = Real.pi * Complex.I := by
    simpa using halfLog_exp (w := Real.pi * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  obtain ⟨⟨-, t, ht, -⟩, -, s, hs, -⟩ := h
  simp [chordCylinders, flowCylinder, h1, h2, Real.pi_ne_zero] at hs ht
  exact ⟨d.start_mem.resolve_right fun h => hp s (hs.trans h.1),
    d.finish_mem.resolve_right fun h => hp t (ht.trans h.1)⟩

namespace LinkDisc

/-- A disc in affine coordinates, with its covectors multiplied by a constant. -/
theorem exists_isSame (hnd : HasMorseLinkChords K p) (hJ : IsAdmissible J₀)
    (D : LinkDisc K p J₀) {s t : ℝ} (ht : 0 < t) (y : ℝ) (hs : 0 < s) : ∃ E : LinkDisc K p J₀,
      D.IsSame E ∧ ∀ z, E.toFun z = scaleFibre s (D.toFun (y + t * z)) := by
  obtain ⟨R, hR⟩ := hnd.exists_isDisc_iff hJ
  obtain ⟨hS, hR⟩ := hR R le_rfl
  have hT : (⟨J₀, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J₀ :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have h1 := ((hR _ _ _ _ _ D.puncture_strictMono).1 D.isDisc).comp_affine hS hT ht y hs
  refine ⟨.ofIsDisc hJ.1 (h1.isDisc hJ.1 hnd ((isFamily_cylindricalTargets hJ.1).scale_mem _ hT _
    (inv_pos.2 hs)) fun i j hij => ?_) (Supplements.linkDiscShape_iff.1 D.shape),
      ⟨t, ht, y, s, hs, rfl, rfl, fun i => ⟨rfl, rfl, ?_⟩, fun z hz => ?_⟩, fun z => rfl⟩
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (D.puncture_strictMono hij) _) ht
  · simp [ofIsDisc, mul_div_cancel₀ _ ht.ne']
  · simp [ofIsDisc, scaleFibre, add_comm]

/-- The boundary of a disc with two ends, both positive. -/
theorem HasTwoTops.boundary_mem {D : LinkDisc K p J₀} (hD : D.HasTwoTops a b)
    (hp : ∀ s, K 0 s ≠ p) (hb : b.IsFromKnot) (i : Fin D.arity) (t : ℝ) :
    (D.puncture i < t → D.toFun t ∈ fibreCone p) ∧
      (t < D.puncture i → D.toFun t ∈ conormalCone K) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp⟩
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have hu := D.isFramedDisc hF
  have hi (j : Fin D.arity) : j = i := Fin.ext (by have := hD.2.1; omega)
  have h0 (j : Fin D.arity) : (D.framedEnd F j).curve 0 = b.finish ∧
      (D.framedEnd F j).curve Real.pi = b.start := by
    have h1 := (hF b).2.1.endAt_fst
    rw [framedEnd, (hD.2.2 j).1, (hD.2.2 j).2]
    exact ⟨(congrArg (F b).curve (sub_zero _)).trans (h1 true),
      (congrArg (F b).curve (sub_self _)).trans (h1 false)⟩
  refine ⟨hu.mem_fibreCone (fun j => (congrArg _ (hi j)).le) (by rw [(h0 i).1]; exact hb.2.1),
    fun ht => hu.mem_conormalCone (fun j => ?_) (fun j => hi j ▸ ht.ne) ht⟩
  obtain ⟨s, hs, -⟩ := hb.1
  rw [(h0 j).2, ← hs]
  exact hp s

/-- Such a disc in the setting of compactness. -/
theorem HasTwoTops.isEndDisc {D : LinkDisc K p J₀} (hD : D.HasTwoTops a b) {R : ℝ} (h₀ : 0 ≤ R)
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) :
    IsEndDisc ⟨J₀, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      (fun _ : Fin 1 => D.puncture (Fin.cast hD.2.1.symm 0)) (.ofLinkChord a, false)
      (fun _ => (.ofLinkChord b, true)) D.toFun := by
  have h1 : (fun i => (D.chord i).cylinder (D.isPositive i)) = fun _ => b.cylinder true :=
    funext fun i => by rw [(hD.2.2 i).1, (hD.2.2 i).2]
  have hd := D.isDisc
  rw [hD.1, h1] at hd
  refine ⟨Function.injective_of_subsingleton _, Finset.univ.image D.puncture,
    fun _ => (.ofLinkChord b, true), ?_, fun _ => rfl,
    hasCylinderEnds_of_isDisc (c := (.ofLinkChord a, false)) (e := fun _ => (.ofLinkChord b, true))
      ⟨eqOn_refl _ _, eqOn_refl _ _⟩ hR h₀ hstd hd fun _ => rfl⟩
  rw [range_const, Finset.coe_image, Finset.coe_univ, image_univ]
  refine Subset.antisymm (singleton_subset_iff.2 ⟨_, rfl⟩) ?_
  rintro _ ⟨i, rfl⟩
  exact congrArg _ (Fin.ext (by have := hD.2.1; omega))

/-- **Limits of discs with two ends, both positive.**  If the two chords are the shortest ones, and
pure chords are longer than both together, discs for structures that converge have limits. -/
theorem exists_tendsto_of_hasTwoTops {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    (hnd : HasMorseLinkChords K p) (hJ : ∀ n, IsAdmissible (J n)) (hJ₀ : IsAdmissible J₀)
    (h : StructureTendsto R J J₀) (hb : b.IsFromKnot)
    (hmin : ∀ d : LinkChord K p, a.length ≤ d.length ∧ b.length ≤ d.length)
    (hpure : ∀ d : LinkChord K p, d.IsPure → a.length + b.length < d.length)
    {E : ∀ n, LinkDisc K p (J n)} (hE : ∀ n, (E n).HasTwoTops a b) :
    ∃ (D : LinkDisc K p J₀) (ψ : ℕ → ℕ), D.HasTwoTops a b ∧ StrictMono ψ ∧
      ∀ D' : LinkDisc K p J₀, D.IsSame D' → ∃ E' : ∀ n, LinkDisc K p (J (ψ n)),
        (∀ n, (E (ψ n)).IsSame (E' n)) ∧
          Tendsto (fun n => (E' n).isDisc.halfMap) atTop (𝓝 D'.isDisc.halfMap) := by
  obtain ⟨R', h₀, hR, hstd₀, hstd, -, hS⟩ := h.exists_isSetting hJ₀ hJ hnd
  have hp := hnd.notMem
  have hdisj : Disjoint (conormalCone K) (fibreCone p) :=
    disjoint_left.2 fun x ⟨_, s, hs, _⟩ hx => hp s (hs.trans hx.1)
  have hu n := (hE n).isEndDisc h₀ hR (hstd n)
  obtain ⟨φ, ρ, r, hφ, hB, hi⟩ := hS.exists_isBuilding_of_sides (isLagrangianCone_conormalCone K)
    (isLagrangianCone_fibreCone p) hdisj (fun n => Subsingleton.strictMono _)
    (fun n => ⟨.inr ⟨n, eqOn_refl _ _, eqOn_refl _ _⟩, hu n⟩) (i₀ := 0) fun n => {
      action_neg := neg_neg_of_pos b.length_pos
      action_pos := fun i hi => absurd (Subsingleton.elim _ _) hi
      right := fun s hs _ => ((hE n).boundary_mem hp hb _ s).1 hs
      left := fun s hs _ => ((hE n).boundary_mem hp hb _ s).2 hs }
  obtain ⟨i, -, hi'⟩ | ⟨D, hD, hpos⟩ := hB.hasOneEnd_or
  · exact absurd (congrArg Prod.snd hi') (by simp)
  have hfree := hi.isFree D hS (fun j => Subsingleton.elim _ _) hD hpos
    (isLagrangianCone_conormalCone K) (isLagrangianCone_fibreCone p) (by
      rintro ⟨d, _ | _⟩ hd
      · exact absurd (hmin (Chord.linkEquiv.symm d)).1 hd.not_ge
      · exact neg_le_neg (hmin (Chord.linkEquiv.symm d)).2) (by
      rintro ⟨d, _ | _⟩ hd hd'
      · refine (sub_neg_eq_add _ _).trans_lt (hpure (Chord.linkEquiv.symm d) ?_)
        exact LinkChord.isPure_of_map_mem hp (hd'.resolve_right fun hd' =>
          fst_map_neg_one_ne _ (hd'.1.1.trans hd'.2.1.symm))
      · exact absurd hd (neg_neg_of_pos d.length_pos).not_gt)
  -- the limit as a disc
  have hT n : (⟨J n, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets (J n) :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hpos n := D.isDiscLimit.scale_pos n
  have hT' : D.target ∈ cylindricalTargets J₀ := by
    have h1 := D.isDiscLimit.tendsto_target
    have h2 := (h.comp hφ.tendsto_atTop).tendstoTarget (T' := ⟨J₀, fun x => ‖x.2‖⁻¹⟩)
      (fun n => (isFamily_cylindricalTargets (hJ (φ n)).1).scale_mem _ (hT _) _
        (inv_pos.2 (hpos n).2)) ⟨eqOn_refl _ _, eqOn_refl _ _⟩
    exact ⟨fun x hx => tendsto_nhds_unique
        (h1.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
        (h2.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩), fun x hx =>
      tendsto_nhds_unique (h1.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
        (h2.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)⟩
  have ha : a.IsToKnot := by
    have h1 := (Supplements.linkDiscShape_iff.1 (E 0).shape
      ⟨0, by have := (hE 0).2.1; omega⟩ ((hE 0).2.2 _).2).2.1
    rwa [(hE 0).1] at h1
  let D₀ : LinkDisc K p J₀ := .ofIsDisc hJ₀.1
    ((LimitDisc.isEndDisc hfree).isDisc hJ₀.1 hnd hT' (Subsingleton.strictMono _))
    fun i _ => ⟨by omega, ha, hb, fun j hj => absurd (Subsingleton.elim j i) hj⟩
  refine ⟨D₀, φ, ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, hφ, fun D' ⟨t, ht, y, s, hs, _, _, _, hD'⟩ => ?_⟩
  choose E' hE' hE'' using fun n => (E (φ n)).exists_isSame hnd (hJ (φ n)) (mul_pos (hpos n).1 ht)
    (D.shift n + D.unit n * y) (mul_pos hs (hpos n).2)
  refine ⟨E', hE', ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 ?_⟩
  have h1 := D.tendstoLocallyUniformlyOn.comp (t := univ) (fun z : ℍ => (t * z + y : ℂ))
    (fun z _ => by simpa using mul_pos ht z.im_pos) (by fun_prop)
  rw [← tendstoLocallyUniformlyOn_univ]
  have h2 := (fibreScaling s).uniformContinuous.comp_tendstoLocallyUniformlyOn h1
  refine (h2.congr fun n z _ => ((hE'' n z).trans ?_).symm).congr_right fun z _ =>
    (hD' z ⟨z.im_pos.le, fun i => ne_ofReal_of_im_pos z.im_pos _⟩).symm
  rw [← scaleFibre_scaleFibre]
  refine congrArg (fun z => scaleFibre s (scaleFibre (D.factor n) ((E (φ n)).toFun z))) ?_
  push_cast
  ring

end LinkDisc

end KnotContact

end
