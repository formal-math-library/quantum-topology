import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Potential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.StandardGroup
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# A marking of the band model

The free basis of the band model given by the crossings of its bands takes the boundary circle to
the surface word, every circle of the ribbon of a handle to a conjugate of its generator `a`, and
the loops off the cores into the group of the sides.  The two halves of a ribbon go to the two
sides of the handle, up to conjugation by that group.

## Main definitions

* `FloerTheory.AbsoluteGrading.Bands.ribbonLoop g i s`: the circle of height `s` of the ribbon.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.exists_reading`: the basis with its
  values.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.isPathConnected_compl_cores`: the
  cores do not separate. -/

open Set Function Metric Topology Real MulOpposite Surface FurtherProofs.DInvariant.Surface
  Surface.BandModel FurtherProofs.DInvariant.Surface.BandModel

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands

open _root_.FloerTheory.AbsoluteGrading.Bands

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The circle of height `s` of the ribbon of a handle. -/
def ribbonLoop (g : ℕ) (i : Fin g) (s : unitInterval) : C(Circle, ↥(carrier g)) :=
  ⟨fun z => ⟨ribbon g i (z, s), ribbon_mem_carrier g i (z, s)⟩,
    (by fun_prop : Continuous fun z => ribbon g i (z, s)).subtype_mk _⟩

/-- The base point of a circle of the ribbon. -/
theorem ribbon_one (i : Fin g) (s : unitInterval) : ribbon g i (1, s) = bandV g i (s, 0) := by
  rw [ribbon_of_im_nonneg i (by simp),
    show bandTime 1 = 0 from Subtype.ext (by simp [bandTime])]

/-- The band `V` of a handle in the indexing of the generators. -/
theorem band_inl (i : Fin g) : band g (.inl i.rev) = bandV g i := by simp [band]

/-- The band `H` of a handle in the indexing of the generators. -/
theorem band_inr (i : Fin g) : band g (.inr i.rev) = bandH g i := by simp [band]

namespace IsBandValue

variable {V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g)}

/-- **A circle of the ribbon crosses its band once.** -/
theorem map_ribbonLoop (hV : IsBandValue V) (i : Fin g) (s : unitInterval) :
    V _ _ (FundamentalGroup.circleLoop (ribbonLoop g i s)) = (genA i.rev)⁻¹ := by
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  set lp := FundamentalGroup.circleLoop (ribbonLoop g i s)
  have hlp : ∀ t : unitInterval, (lp t : ℂ × ℝ) =
      ribbon g i (Circle.exp (2 * π * t), s) := fun _ => rfl
  have him : ∀ t : unitInterval,
      ((Circle.exp (2 * π * t) : Circle) : ℂ).im = sin (2 * π * t) := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hup : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ u : unitInterval, (u : ℝ) = 2 * t →
      (lp t : ℂ × ℝ) = bandV g i (s, u) := fun t ht u hu => by
    have h0 : 0 ≤ 2 * π * (t : ℝ) := mul_nonneg (by positivity) t.2.1
    have h1 : 2 * π * (t : ℝ) ≤ π := by nlinarith [pi_pos]
    rw [hlp, ribbon_of_im_nonneg i (him t ▸ sin_nonneg_of_nonneg_of_le_pi h0 h1)]
    refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
    show arccos ((Circle.exp (2 * π * t) : Circle) : ℂ).re / π = u
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, arccos_cos h0 h1, hu]
    field_simp
  have hfirst : V _ _ (lp.subpath 0 h) = (genA i.rev)⁻¹ :=
    hV.band_eq (.inl i.rev) s _ fun t => by
      rw [band_inl]
      show (lp (Icc.convexComb 0 h t) : ℂ × ℝ) = _
      refine hup _ ?_ t ?_ <;> simp only [Icc.coe_convexComb, Icc.coe_zero, h]
      · linarith [t.2.2]
      · ring
  have hsecond : V _ _ (lp.subpath h 1) = 1 := hV.disc_eq _ fun t => by
    show (lp (Icc.convexComb h 1 t) : ℂ × ℝ) ∈ range disc
    set u := Icc.convexComb h 1 t
    have hu : 1 / 2 ≤ (u : ℝ) := by
      simp only [u, Icc.coe_convexComb, Icc.coe_one, h]
      linarith [t.2.1, t.2.2]
    rcases lt_trichotomy (sin (2 * π * u)) 0 with hs | hs | hs
    · rw [hlp, ribbon_of_im_neg i (him u ▸ hs)]
      exact ⟨⟨_, mem_closedBall_zero_iff.2 (norm_segPoint_le i _
        (by rw [abs_neg]; exact abs_re_le_one _))⟩, rfl⟩
    · have hband : (lp u : ℂ × ℝ) ∈ range (bandV g i) ∩ range disc := by
        rw [range_bandV_inter_range_disc, hlp, ribbon_of_im_nonneg i (him u ▸ hs.ge)]
        rcases bandTime_of_im_eq_zero ((him u).trans hs) with ⟨ht, -⟩ | ⟨ht, -⟩
        · exact mem_image_of_mem _ (.inl ht)
        · exact mem_image_of_mem _ (.inr ht)
      exact hband.2
    · have hneg : sin (2 * π * u) ≤ 0 := by
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le
          (by nlinarith [pi_pos, u.2.2]) (by nlinarith [pi_pos])
      exact absurd hneg hs.not_ge
  rw [← VanKampen.congr_of_forall_eq V (lp.subpath 0 1) lp fun t => by
      rw [Path.subpath_zero_one]; rfl,
    hV.isCocycleOn.subpath_mul lp h.2.1 h.2.2 fun _ _ => mem_univ _, hfirst, hsecond, mul_one]

end IsBandValue

/-- The arcs of the unit circle lie in the model. -/
theorem range_arc_subset_carrier (i : Fin g) (k : ℕ) : range (arc g i k) ⊆ carrier g :=
  (range_arc_subset i k).trans subset_union_left

/-- **The band values of the model give a free basis with the surface word on the boundary.** -/
theorem exists_bandValue (hg : 0 < g) (c : C(Circle, ↥(carrier g)))
    (hc : ∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
      (c (Circle.exp (2 * π * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s) :
    ∃ (E : FundamentalGroup ↥(carrier g) (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
      (V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g)),
      IsBandValue V ∧ (c 1 : ℂ × ℝ) ∈ range disc ∧ capWord g (c 1 : ℂ × ℝ).1 = 1 ∧
      (c 1 : ℂ × ℝ) ∉ cores g ∧
      (∀ l : Path (c 1) (c 1),
        E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (V _ _ l)⁻¹) ∧
      E (FundamentalGroup.circleClass c) = surfaceRelator g := by
  classical
  have hne : chain g ≠ [] := by
    intro h
    have := (isMarked_carrier hg).isClosedChain.two_le
    rw [h] at this
    simp at this
  have h0 : 0 < (chain g).length := List.length_pos_iff.2 hne
  have hfirst : (chain g)[0] = (bandH g ⟨0, hg⟩).comp squareRight := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hg
    simp [chain, List.finRange_succ, handleChain]
  have hbase : (c 1 : ℂ × ℝ) = bandH g ⟨0, hg⟩ (1, 0) := by
    have h1 := hc 0 h0 0
    simp only [Nat.cast_zero, Icc.coe_zero, add_zero, zero_div, mul_zero, Circle.exp_zero] at h1
    rw [h1, hfirst]
    rfl
  have hdisc : (c 1 : ℂ × ℝ) ∈ range disc := by
    rw [hbase]
    exact ((range_bandH_inter_range_disc g ⟨0, hg⟩).symm ▸ mem_image_of_mem _ (.inl rfl) :
      bandH g ⟨0, hg⟩ (1, 0) ∈ range (bandH g ⟨0, hg⟩) ∩ range disc).2
  have hword : capWord g (c 1 : ℂ × ℝ).1 = 1 := by
    rw [hbase]
    exact capWord_of_neg fun i => chordSide_bandH_bottom i _ 1
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range disc.continuous)
      isSimplyConnected_range_disc (band g) (injective_band g) (disjoint_band g)
      (band_inter_disc g) hdisc
  obtain ⟨V, hVeq⟩ : ∃ V : ∀ a b : ↥(carrier g), Path a b → FreeGroup (Fin g ⊕ Fin g),
      ∀ a b p, V a b p = (invertRight g (unop (Ψ a b p)))⁻¹ := ⟨_, fun _ _ _ => rfl⟩
  have hV : IsBandValue V :=
    { isCocycleOn := by
        refine ⟨fun p q _ _ => ?_, fun p q hp hq h => ?_⟩
        · simp only [hVeq]
          rw [show Ψ _ _ (p.trans q) = _ from hmul p q, MulOpposite.unop_mul, map_mul, mul_inv_rev]
        · have h' : p.Homotopic q := Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
            (h.map ⟨Subtype.val, continuous_subtype_val⟩)
          simp only [hVeq, hhom p q h']
      disc_eq := fun p hp => by simp only [hVeq, hΨC p hp, unop_one, map_one, inv_one]
      band_eq := fun x s a b p hp => by
        have h : Ψ a b p = op (FreeGroup.of x) := hΨq x s p hp
        simp only [hVeq, h, MulOpposite.unop_op]
        rcases x with j | j <;> simp [bandGen, invertRight, genA, genB] }
  have hE : ∀ l : Path (c 1) (c 1),
      (ψ.trans (invertRight g)) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        (V _ _ l)⁻¹ := fun l => by
    show invertRight g (ψ _) = _
    rw [hVeq, inv_inv]
    exact congrArg _ (hψ l)
  refine ⟨ψ.trans (invertRight g), V, hV, hdisc, hword, hbase ▸ bandH_notMem_cores _ _, hE, ?_⟩
  refine (hE (FundamentalGroup.circleLoop c)).trans ?_
  rw [inv_eq_iff_eq_inv]
  -- the values on the chain
  let val : C(unitInterval, ℂ × ℝ) → FreeGroup (Fin g ⊕ Fin g) := fun a =>
    if h : range a ⊆ carrier g then V _ _ (arcPath a h) else 1
  have hval : ∀ a ∈ chain g, ∀ {x x' : ↥(carrier g)} (p : Path x x'),
      (∀ t, (p t : ℂ × ℝ) = a t) → V _ _ p = val a := by
    intro a ha x x' p hp
    simp only [val, dif_pos ((isMarked_carrier hg).subset a ha)]
    exact VanKampen.congr_of_forall_eq V p _ fun t => Subtype.ext (hp t)
  have hside : ∀ (x : Fin g ⊕ Fin g),
      val ((band g x).comp squareRight) = bandGen x ∧
        val ((band g x).comp squareLeft) = (bandGen x)⁻¹ := fun x => by
    have hr : ∀ a : C(unitInterval, unitInterval × unitInterval),
        range ((band g x).comp a) ⊆ carrier g := fun a => by
      rintro _ ⟨t, rfl⟩
      exact band_mem_carrier g x _
    constructor
    · simp only [val, dif_pos (hr _)]
      exact hV.band_eq x 1 _ fun t => rfl
    · simp only [val, dif_pos (hr _)]
      rw [← inv_inj, inv_inv, ← hV.map_symm]
      exact hV.band_eq x 0 _ fun t => by
        show band g x (0, unitInterval.symm (unitInterval.symm t)) = _
        rw [unitInterval.symm_symm]
  have harc : ∀ (i : Fin g) (k : ℕ), val (arc g i k) = 1 := fun i k => by
    simp only [val, dif_pos (range_arc_subset_carrier i k)]
    exact hV.disc_eq _ fun t => range_arc_subset i k ⟨t, rfl⟩
  have hK : ∀ i : Fin g, ((handleChain g i).map val).prod =
      (genA i.rev * genB i.rev * (genA i.rev)⁻¹ * (genB i.rev)⁻¹)⁻¹ := fun i => by
    obtain ⟨hVr, hVl⟩ := hside (.inl i.rev)
    obtain ⟨hHr, hHl⟩ := hside (.inr i.rev)
    rw [band_inl] at hVr hVl
    rw [band_inr] at hHr hHl
    simp only [handleChain, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, harc,
      hVr, hVl, hHr, hHl, bandGen, Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, inv_inv,
      mul_inv_rev, mul_assoc]
  rw [map_loop_eq_prod_of_chain V (fun p r => hV.map_trans p r)
    (fun p r h => hV.map_homotopic h) (chain g) hne val hval _ (fun i hi s t ht => by
      show (c (Circle.exp (2 * π * t)) : ℂ × ℝ) = _
      rw [ht]
      exact hc i hi s),
    chain, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    surfaceRelator, List.prod_inv_reverse, List.ofFn_eq_map, List.map_map, ← List.map_reverse,
    List.finRange_reverse, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => hK i)

/-- Two points of the disc on the same sides of all chords are joined off the cores. -/
theorem joinedIn_disc {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : ∀ i, 0 < chordSide g i w * chordSide g i w') :
    JoinedIn (range disc \ cores g) (w, 0) (w', 0) := by
  refine (JoinedIn.of_segment_subset (s := (closedBall (0 : ℂ) 1) ∩
    {v | ∀ i, chordSide g i v ≠ 0}) ?_).map_continuousOn (f := fun v : ℂ => (v, (0 : ℝ)))
    (by fun_prop) |>.mono ?_
  · rintro v ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 hw)
      (mem_closedBall_zero_iff.2 hw') ha hb hab, fun i => ?_⟩
    rw [chordSide_combo i hab]
    rcases mul_pos_iff.1 (h i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((convex_Ioi (0 : ℝ)) h1 h2 ha hb hab : _ ∈ Ioi (0 : ℝ)).ne'
    · exact ((convex_Iio (0 : ℝ)) h1 h2 ha hb hab : _ ∈ Iio (0 : ℝ)).ne
  · rintro _ ⟨v, ⟨hv, hne⟩, rfl⟩
    exact ⟨⟨⟨v, hv⟩, rfl⟩, fun hc =>
      ((disc_mem_cores_iff (mem_closedBall_zero_iff.1 hv)).1 hc).elim hne⟩

/-- **The cores do not separate the model.** -/
theorem isPathConnected_compl_cores (g : ℕ) : IsPathConnected (carrier g \ cores g) := by
  -- push a point into the disc
  have hpush : ∀ x ∈ carrier g \ cores g,
      ∃ w, ‖w‖ ≤ 1 ∧ (w, (0 : ℝ)) ∉ cores g ∧ JoinedIn (carrier g \ cores g) x (w, 0) := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨w, hw⟩ := push_one_mem_disc g hx
    refine ⟨w, mem_closedBall_zero_iff.1 w.2, ?_, ?_⟩
    · exact (show FundamentalGroup.DiscBands.push (band g) 1 x = ((w : ℂ), (0 : ℝ)) from hw.symm) ▸
        push_notMem_cores g 1 hxc
    · exact ⟨⟨⟨_, continuous_push_left g x⟩,
        FundamentalGroup.DiscBands.push_zero (injective_band g) (disjoint_band g) x, hw.symm⟩,
        fun s => ⟨push_mem_carrier g s hx, push_notMem_cores g s hxc⟩⟩
  have hdisc : range disc \ cores g ⊆ carrier g \ cores g :=
    sdiff_subset_sdiff_left subset_union_left
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨(0, 0), ⟨mk_mem_carrier 0 (by simp), by simp [cores]⟩, fun {x} hx => ?_⟩
    obtain ⟨w, hw, -, hj⟩ := hpush x hx
    exact (hj.trans ((joinedIn_disc hw (by simp) fun i => i.elim0).mono hdisc)).symm
  -- the outer region
  have hH : ∀ j : Fin g, ∀ t : unitInterval,
      bandH g j (0, t) ∈ carrier g \ cores g := fun j t =>
    ⟨bandH_mem_carrier g j _, bandH_notMem_cores j _⟩
  let o : ℂ := (bandH g ⟨0, hg⟩ (0, 0)).1
  have ho : ‖o‖ ≤ 1 := (norm_bandH_fst g ⟨0, hg⟩ _).le.trans (by rw [bandHeight_zero]; simp)
  have houter : ∀ {w : ℂ}, ‖w‖ ≤ 1 → (∀ i, chordSide g i w < 0) →
      JoinedIn (carrier g \ cores g) (w, 0) (o, 0) := fun hw h =>
    (joinedIn_disc hw ho fun i =>
      mul_pos_of_neg_of_neg (h i) (chordSide_bandH_bottom i _ 0)).mono hdisc
  refine ⟨(o, 0), ⟨mk_mem_carrier g ho, (show (o, (0 : ℝ)) = bandH g ⟨0, hg⟩ (0, 0) from rfl) ▸
    bandH_notMem_cores _ _⟩, fun {x} hx => ?_⟩
  obtain ⟨w, hw, hwc, hj⟩ := hpush x hx
  refine (hj.trans ?_).symm
  by_cases he : ∃ i, 0 < chordSide g i w
  · obtain ⟨i, hi⟩ := he
    have hn0 : ‖(bandH g i (0, 0)).1‖ ≤ 1 :=
      (norm_bandH_fst g i _).le.trans (by rw [bandHeight_zero]; simp)
    have hn1 : ‖(bandH g i (0, 1)).1‖ ≤ 1 :=
      (norm_bandH_fst g i _).le.trans (by rw [bandHeight_one]; simp)
    refine (((joinedIn_disc hw hn1 fun j => ?_).mono hdisc).trans ?_).trans
      (houter hn0 fun j => chordSide_bandH_bottom j i 0)
    · rcases eq_or_ne j i with rfl | hne
      · exact mul_pos hi (chordSide_bandH_top_self j 0)
      · exact mul_pos_of_neg_of_neg (chordSide_lt_zero_of_nonneg hne hw hi.le)
          (chordSide_bandH_top_of_ne (Ne.symm hne) 0)
    · exact JoinedIn.symm ⟨⟨⟨fun t => bandH g i (0, t), by fun_prop⟩, rfl, rfl⟩, hH i⟩
  · exact houter hw fun i => lt_of_le_of_ne (not_lt.1 fun h => he ⟨i, h⟩)
      fun h => hwc ((disc_mem_cores_iff hw).2 ⟨i, h⟩)

/-- Every circle of a ribbon has the value of a conjugate of its generator, and those off the
cores, on a suitable path off the cores, exactly the value of one of the two sides. -/
theorem exists_reading (hg : 0 < g) (c : C(Circle, ↥(carrier g)))
    (hc : ∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
      (c (Circle.exp (2 * π * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s) :
    (c 1 : ℂ × ℝ) ∉ cores g ∧
    ∃ E : FundamentalGroup ↥(carrier g) (c 1) ≃* FreeGroup (Fin g ⊕ Fin g),
      E (FundamentalGroup.circleClass c) = surfaceRelator g ∧
      (∀ l : Path (c 1) (c 1), (∀ t, (l t : ℂ × ℝ) ∉ cores g) →
        E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈ (sideHom g).range) ∧
      (∀ i s (q : Path (c 1) (ribbonLoop g i s 1)), ∃ w,
        E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (q.trans ((FundamentalGroup.circleLoop (ribbonLoop g i s)).trans q.symm)))) =
            w * genA i.rev * w⁻¹) ∧
      ∀ i, ∀ s : unitInterval, s ≠ middle → ∃ q : Path (c 1) (ribbonLoop g i s 1),
        (∀ t, (q t : ℂ × ℝ) ∉ cores g) ∧
          E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (q.trans ((FundamentalGroup.circleLoop (ribbonLoop g i s)).trans q.symm)))) =
              if (s : ℝ) < 1 / 2 then (sideWord (sideB i.rev))⁻¹
                else sideWord (sideA i.rev) := by
  obtain ⟨E, V, hV, hbase, hword, hoff, hE, hrel⟩ := exists_bandValue hg c hc
  have hloop : ∀ i s (q : Path (c 1) (ribbonLoop g i s 1)),
      E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (q.trans ((FundamentalGroup.circleLoop (ribbonLoop g i s)).trans q.symm)))) =
          V _ _ q * genA i.rev * (V _ _ q)⁻¹ := fun i s q => by
    rw [hE, hV.map_trans, hV.map_trans, hV.map_symm, hV.map_ribbonLoop]
    group
  refine ⟨hoff, E, hrel, fun l hl => ?_, fun i s q => ⟨_, hloop i s q⟩, fun i s hs => ?_⟩
  · have h := hV.mem_range_sideHom l hl
    rw [hV.potential_of_mem_disc hbase, hword] at h
    rw [hE]
    simpa using inv_mem h
  -- paths in the disc and up the band `H`
  have hlift : ∀ {u v : ↥(carrier g)}, JoinedIn (range disc \ cores g) (u : ℂ × ℝ) v →
      ∃ p : Path u v, (∀ t, (p t : ℂ × ℝ) ∉ cores g) ∧ V _ _ p = 1 := fun {u v} h => by
    obtain ⟨p, hp⟩ := h
    let p' : Path u v := ⟨⟨fun t => ⟨p t, .inl (hp t).1⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
    exact ⟨p', fun t => (hp t).2, hV.disc_eq _ fun t => (hp t).1⟩
  obtain ⟨w₀, hw₀⟩ := id hbase
  have hn₀ := mem_closedBall_zero_iff.1 w₀.2
  have hzero : ∀ j, chordSide g j w₀ < 0 := fun j => by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h =>
      hoff (hw₀ ▸ (disc_mem_cores_iff hn₀).2 ⟨j, h⟩)
    rw [← hw₀] at hword
    have h1 : capWord g (w₀ : ℂ) = genB j.rev := capWord_of_pos hn₀ h
    exact FreeGroup.of_ne_one _ (h1.symm.trans hword)
  have hsign := chordSide_bandV_self i s (t := 0) (.inl rfl)
  have he : (ribbonLoop g i s 1 : ℂ × ℝ) = ((bandV g i (s, 0)).1, 0) := by
    show ribbon g i (1, s) = _
    rw [ribbon_one]
    exact Prod.ext rfl (bandHeight_zero g s)
  have hne : ‖(bandV g i (s, 0)).1‖ ≤ 1 := (Circle.norm_coe _).le
  rcases lt_or_gt_of_ne (fun e => hs (Subtype.ext e) : (s : ℝ) ≠ 1 / 2) with hlt | hgt
  · -- into the cap
    rw [if_pos hlt]
    let b₀ : ↥(carrier g) := ⟨bandH g i (0, 0), bandH_mem_carrier g i _⟩
    let b₁ : ↥(carrier g) := ⟨bandH g i (0, 1), bandH_mem_carrier g i _⟩
    let up : Path b₀ b₁ :=
      ⟨⟨fun t => ⟨bandH g i (0, t), bandH_mem_carrier g i _⟩, by fun_prop⟩, rfl, rfl⟩
    have hup : V _ _ up = genB i.rev :=
      hV.band_eq (.inr i.rev) 0 up fun t => by rw [band_inr]; rfl
    obtain ⟨p₁, hp₁, hv₁⟩ := hlift (u := c 1) (v := b₀) <| by
      rw [← hw₀]
      exact joinedIn_disc hn₀ ((norm_bandH_fst g i _).le.trans (by rw [bandHeight_zero]; simp))
        fun j => mul_pos_of_neg_of_neg (hzero j) (chordSide_bandH_bottom j i 0)
    obtain ⟨p₂, hp₂, hv₂⟩ := hlift (u := b₁) (v := ribbonLoop g i s 1) <| by
      rw [he]
      refine joinedIn_disc ((norm_bandH_fst g i _).le.trans (by rw [bandHeight_one]; simp)) hne
        fun j => ?_
      rcases eq_or_ne j i with rfl | hji
      · exact mul_pos (chordSide_bandH_top_self j 0) (hsign.1 hlt)
      · exact mul_pos_of_neg_of_neg (chordSide_bandH_top_of_ne (Ne.symm hji) 0)
          (chordSide_bandV_of_ne (Ne.symm hji) s (.inl rfl))
    refine ⟨p₁.trans (up.trans p₂), fun t => ?_, ?_⟩
    · have h : range (p₁.trans (up.trans p₂)) ⊆ {x | (x : ℂ × ℝ) ∉ cores g} := by
        rw [Path.trans_range, Path.trans_range]
        rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
        exacts [hp₁ u, bandH_notMem_cores i _, hp₂ u]
      exact h ⟨t, rfl⟩
    · rw [hloop, hV.map_trans, hV.map_trans, hv₁, hv₂, hup, sideWord_sideB]
      group
  · rw [if_neg hgt.not_gt]
    obtain ⟨p, hp, hv⟩ := hlift (u := c 1) (v := ribbonLoop g i s 1) <| by
      rw [← hw₀, he]
      refine joinedIn_disc hn₀ hne fun j => mul_pos_of_neg_of_neg (hzero j) ?_
      rcases eq_or_ne i j with rfl | hji
      · exact hsign.2.1 hgt
      · exact chordSide_bandV_of_ne hji s (.inl rfl)
    refine ⟨p, hp, ?_⟩
    rw [hloop, hv, sideWord_sideA]
    group

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands
