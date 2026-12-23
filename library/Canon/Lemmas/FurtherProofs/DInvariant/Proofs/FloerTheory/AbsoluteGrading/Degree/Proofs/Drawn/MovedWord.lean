import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Reading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Circles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Proofs.StemPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.StemTurning
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.FramingChoice

/-!
# The words of moved stems

A symmetry whose planar reading fixes every side keeps each circle with its direction.  In a drawn
reading the loop round the rim of a left side along a stem is then moved to that along the moved
stem, so the reading carries the first generator to its conjugate by a word in the sides whose
exponents are, in turns, minus the angles of the loop of the moved stem, the arc back and the stem
backwards about the centres.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.perm_eq_one_of_planar`:
  the circles are kept.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.DrawnReading.exists_movedWord`:
  **the word**. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Increment FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FundamentalGroup (fromPath map)

open Path.Homotopic.Quotient renaming mk → pathClass, mk_trans → pathClass_trans, mk_symm →
  pathClass_symm

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n}

namespace Symmetry

variable {s : Symmetry M} {x : planarStabilizer n}

/-- **A planar reading that fixes every side keeps the circles** with their directions. -/
theorem perm_eq_one_of_planar (hs : M.reading s.map = x) (hx : planarPerm n x = 1) :
    s.perm = 1 ∧ ∀ k, s.turnSign k = 1 := by
  have key : ∀ k, (Pi.single (.inl k) 1 : Vec n) =
      s.turnSign k • Pi.single (.inl (s.perm k)) 1 := fun k => by
    have e := cl_apply_sideWord x (sideA k)
    rw [hx, Equiv.Perm.one_apply, sideWord_sideA, cl_apply, ← hs] at e
    rw [← s.classMatrix_mulVec_single k, ← cl_of (g := n) (.inl k)]
    exact e.symm
  have hp : ∀ k, s.perm k = k := fun k => by
    by_contra hne
    have h := congrFun (key k) (.inl k)
    simp [Ne.symm hne] at h
  refine ⟨Equiv.ext hp, fun k => ?_⟩
  have h := congrFun (key k) (.inl k)
  simpa [hp] using h.symm

/-- A symmetry maps the cut surface to itself. -/
theorem map_mem_cutDomain (s : Symmetry M) {p : M.Surface}
    (hp : p ∈ cutDomain M.base M.circle) : s.map p ∈ cutDomain M.base M.circle := by
  rintro (h | h)
  · exact hp (Or.inl (s.map.injective (h.trans s.map_base.symm)))
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨l, rfl⟩ := s.perm.surjective j
    rw [← image_range_circle] at hj
    obtain ⟨q, hq, e⟩ := hj
    exact hp (Or.inr (mem_iUnion.2 ⟨l, s.map.injective e ▸ hq⟩))

/-- A lift that keeps the direction moves a turn back by a turn back. -/
theorem lift_sub_two_pi (hperm : s.perm = 1) (k : Fin n) (hsgn : s.turnSign k = 1) (t : ℝ) :
    s.lift k (t - 2 * π) = s.lift k t - 2 * π := by
  have hex : ∀ y, ∃ m : ℤ, s.lift k (y + 2 * π) = s.lift k y + m * (2 * π) := fun y =>
    Circle.exp_eq_exp.1 (M.circle_attaching.isCurveFamily.injective k (by
      rw [← map_circle hperm, ← map_circle hperm, Circle.periodic_exp y]))
  choose m hm using hex
  have hc : Continuous m := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have hl := (s.isReparametrised.contDiff k).continuous
    refine (((hl.comp (continuous_add_const (2 * π))).sub hl).div_const (2 * π)).congr fun y => ?_
    simp only [Function.comp_apply, Pi.sub_apply, hm, add_sub_cancel_left]
    exact mul_div_cancel_right₀ _ (by positivity)
  have hconst : m (t - 2 * π) = m 0 := PreconnectedSpace.constant inferInstance hc
  have h0 := hm 0
  rw [zero_add, s.lift_two_pi, hsgn, add_right_inj, Int.cast_one, one_mul] at h0
  have hm0 : (m 0 : ℝ) = 1 := by
    nlinarith [Real.pi_pos]
  have h := hm (t - 2 * π)
  rw [sub_add_cancel, hconst, hm0, one_mul] at h
  linarith

end Symmetry

namespace DrawnReading

/-- **The word of a moved stem**: a symmetry whose reading fixes every side carries the first
generator to its conjugate by a word whose exponents are, in turns, minus the angles of the
drawn loop. -/
theorem exists_movedWord (R : M.DrawnReading) {s : Symmetry M} {x : planarStabilizer n}
    (hs : M.reading s.map = x) (hx : planarPerm n x = 1) (i : Fin n) :
    ∃ u ∈ Ioo (0 : ℝ) 1, EqOn (s.map ∘ M.stem i) (M.stem i) (Icc 0 u) ∧
      ∃ w : FreeGroup (Fin (n * 2)),
        ((x : wordStabilizer n) : Aut n) (genA i) = sideHom n w * genA i * (sideHom n w)⁻¹ ∧
        ∀ q, (letterExp w q : ℝ) * (2 * π) =
          -R.drawing.loopAngle i (s.map ∘ M.stem i) u (s.base i) (R.drawing.centre q) := by
  obtain ⟨hperm, hsgn⟩ := Symmetry.perm_eq_one_of_planar hs hx
  set C := R.drawing
  have hac := M.continuous_circle
  have hg := M.circle_attaching.isCurveFamily
  set β := M.baseAngle i
  set θ := s.base i
  have hθ : θ = s.lift i β := Symmetry.base_eq hperm i
  -- the start
  obtain ⟨u, hu, huM, hfar, -⟩ := C.exists_start hac (lt_add_one C.far) i
  have htrack := C.track_eq i
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hfix : EqOn (s.map ∘ M.stem i) (M.stem i) (Icc 0 u) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simp [M.stem_of_nonpos i 0 le_rfl, s.map_base]
    · rw [Function.comp_apply, ← htrack ⟨ht.1, ht.2.trans hu.2.le⟩]
      exact s.mem.2 (C.mem_of_far _ (C.track_mem i t ⟨h0, ht.2.trans_lt hu.2⟩)
        (hfar t ⟨h0, ht.2⟩).le)
  -- the paths of the plane
  set g := C.rimMap hac i
  let v : ↥(holedPlane C.centre C.radius) :=
    ⟨C.draw (C.track i u), C.mem_holedPlane_of_far (by rw [huM]; exact lt_add_one _)⟩
  obtain ⟨p, hp⟩ := C.exists_farPath R.origin_far (w := v) (by
    show C.far < ‖C.draw (C.track i u)‖
    rw [huM]
    exact lt_add_one _)
  obtain ⟨q, hqg, hqi⟩ := C.exists_sidePath hac (C.track_smooth i).continuous hu.2
    (fun t ht => C.track_mem i t ⟨hu.1.trans_le ht.1, ht.2⟩) (C.track_one i) (C.track_side i)
    (v := v) (w := g β) rfl rfl
  have h1 : (s.map ∘ M.stem i) 1 = M.circle i (Circle.exp θ) := by
    rw [Function.comp_apply, M.stem_of_one_le i 1 le_rfl, Symmetry.map_circle hperm, hθ]
  have hside₀ : ∀ᶠ t in 𝓝[<] (1 : ℝ), M.stem i t ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (M.stem i t) - C.centre (sideA i)‖ := by
    filter_upwards [C.track_side i,
      (Ioo_mem_nhdsLT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ))] with t ht ht'
    rwa [← htrack (Ioo_subset_Icc_self ht')]
  have hside := C.eventually_side_map hg i (s.map.contMDiff.of_le (by simp)) s.mem.1
    (Symmetry.map_circle hperm i)
    ((s.isReparametrised.contDiff i).differentiable one_ne_zero _).hasDerivAt
    (by simpa [hsgn i] using s.turnSign_mul_deriv_pos i β) (M.stem_continuous i)
    (M.stem_of_one_le i 1 le_rfl) hside₀
  obtain ⟨q', hq'g, hq'i⟩ := C.exists_sidePath (γ := s.map ∘ M.stem i) hac
    (s.map.continuous.comp (M.stem_continuous i)) hu.2
    (fun t ht => by
      rw [Function.comp_apply, ← htrack ⟨hu.1.le.trans ht.1, ht.2.le⟩]
      exact s.map_mem_cutDomain (C.track_mem i t ⟨hu.1.trans_le ht.1, ht.2⟩))
    h1 hside (v := v) (w := g θ)
    (by rw [hfix ⟨hu.1.le, le_rfl⟩, ← htrack hu']) rfl
  -- the rims
  have hper : ∀ y, g y = g (y - 2 * π) := fun y => (C.rimMap_sub_two_pi hac i y).symm
  have hlift : Continuous (s.lift i) := (s.isReparametrised.contDiff i).continuous
  let σβ : Path β (β - 2 * π) := Path.segment β (β - 2 * π)
  let σθ : Path θ (θ - 2 * π) := (σβ.map hlift).cast hθ
    (by rw [hθ, Symmetry.lift_sub_two_pi hperm i (hsgn i)])
  let ℓ : Path (g β) (g β) := (σβ.map g.continuous).cast rfl (hper β)
  let ℓ' : Path (g θ) (g θ) := (σθ.map g.continuous).cast rfl (hper θ)
  let arc : Path (g θ) (g β) := (Path.segment θ β).map g.continuous
  let back : Path (β - 2 * π) (θ - 2 * π) :=
    (Path.segment θ β).symm.map (f := fun y => y - 2 * π) (continuous_id.sub continuous_const)
  have hℓ' : ℓ'.Homotopic (arc.trans (ℓ.trans arc.symm)) :=
    homotopic_of_lift σθ ((Path.segment θ β).trans (σβ.trans back)) (fun t => rfl) fun t =>
      rel_trans (R := fun a y => a = g y) (fun _ => rfl)
        (rel_trans (R := fun a y => a = g y) (fun _ => rfl) fun t => hper _) t
  obtain ⟨θ₀, rim, hrim, hhom⟩ := C.exists_roundRim hac i β (ℓ := ℓ) σβ fun _ => rfl
  -- the loops
  let pp := p.trans q
  let pp' := p.trans q'
  let Λ := pp.trans (ℓ.trans pp.symm)
  let Λ' := pp'.trans (ℓ'.trans pp'.symm)
  let L := pp'.trans (arc.trans pp.symm)
  set cls : Path R.origin R.origin → FundamentalGroup ↥(holedPlane C.centre C.radius) R.origin :=
    fun l => fromPath (pathClass l)
  have hconj : cls Λ' = (cls L)⁻¹ * cls Λ * cls L := by
    show pathClass Λ' = (pathClass L).trans ((pathClass Λ).trans (pathClass L).symm)
    have e : pathClass ℓ' = (pathClass arc).trans ((pathClass ℓ).trans
        (pathClass arc).symm) := by
      rw [← pathClass_symm, ← pathClass_trans, ← pathClass_trans]
      exact Path.Homotopic.Quotient.eq.2 hℓ'
    simp only [Λ', Λ, L, pp, pp', pathClass_trans, pathClass_symm, e]
    generalize pathClass p = P
    generalize pathClass q = Q
    generalize pathClass q' = Q'
    generalize pathClass arc = A
    generalize pathClass ℓ = W
    induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
    induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
    induction Q' using Path.Homotopic.Quotient.ind with | mk Q' => ?_
    induction A using Path.Homotopic.Quotient.ind with | mk A => ?_
    induction W using Path.Homotopic.Quotient.ind with | mk W => ?_
    simp only [← pathClass_trans, ← pathClass_symm, Path.trans_symm, Path.symm_symm]
    simp only [pathClass_trans, pathClass_symm, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (pathClass Q).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (pathClass P).symm]
  -- the glued loops
  set G := C.glueMap hac M.base_notMem_circle
  have hpR : ∀ t, C.glue (p t) = s.map (C.glue (p t)) := fun t =>
    (s.mem.2 (C.glue_mem_of_far (hp t))).symm
  have hqR : ∀ t, C.glue (q' t) = s.map (C.glue (q t)) := fun t => by
    rw [hq'g, hqg, Function.comp_apply, htrack ⟨by nlinarith [t.2.1, hu.1, hu.2],
      by nlinarith [t.2.2, hu.2]⟩]
  have hppR : ∀ t, C.glue (pp' t) = s.map (C.glue (pp t)) :=
    rel_trans (R := fun a b : ↥(holedPlane C.centre C.radius) => C.glue a = s.map (C.glue b))
      hpR hqR
  have hℓR : ∀ t, C.glue (ℓ' t) = s.map (C.glue (ℓ t)) := fun t => by
    show C.glue (g (s.lift i (σβ t))) = s.map (C.glue (g (σβ t)))
    rw [C.glue_rimMap, C.glue_rimMap, Symmetry.map_circle hperm]
  have hΛR : ∀ t, C.glue (Λ' t) = s.map (C.glue (Λ t)) :=
    rel_trans (R := fun a b : ↥(holedPlane C.centre C.radius) => C.glue a = s.map (C.glue b))
      hppR (rel_trans
        (R := fun a b : ↥(holedPlane C.centre C.radius) => C.glue a = s.map (C.glue b))
        hℓR fun t => hppR _)
  have hmove := R.marking_map s.map s.mem (Λ.map G.continuous) (Λ'.map G.continuous) hΛR
  have hmark : ∀ l : Path R.origin R.origin,
      R.marking (fromPath (pathClass (l.map G.continuous))) = sideHom n (R.word (cls l)) :=
    fun l => R.marking_word (cls l)
  rw [hmark, hmark, hs, hconj] at hmove
  simp only [map_mul, map_inv] at hmove
  obtain ⟨c, hc⟩ := isConj_iff.1 (R.rim_word (sideA i) (g β) pp rim θ₀ hrim)
  rw [show fromPath (pathClass (pp.trans (rim.trans pp.symm))) = cls Λ from congrArg fromPath
    (Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.refl pp).hcomp
      (hhom.symm.hcomp (Path.Homotopic.refl pp.symm))))] at hc
  -- the word
  set ℓw := R.word (cls L)
  set d := Braid.artinRepresentation (n * 2) (planarBraid n x) c with hd
  refine ⟨u, hu, hfix, d * ℓw⁻¹ * c⁻¹, ?_, fun r => ?_⟩
  · have hW : R.word (cls Λ) = c⁻¹ * FreeGroup.of (sideA i) * c := by
      rw [← hc]
      group
    rw [hW] at hmove
    simp only [map_mul, map_inv, sideHom_of, sideWord_sideA, planarBraid_spec, ← hd] at hmove
    calc ((x : wordStabilizer n) : Aut n) (genA i)
        = sideHom n d * ((sideHom n d)⁻¹ * ((x : wordStabilizer n) : Aut n) (genA i) *
            sideHom n d) * (sideHom n d)⁻¹ := by group
      _ = _ := by
        rw [← hmove]
        simp only [map_mul, map_inv]
        group
  · have hexp : letterExp (d * ℓw⁻¹ * c⁻¹) r = -letterExp ℓw r := by
      simp only [d, letterExp_mul, letterExp_inv, letterExp_planarBraid hx]
      ring
    rw [hexp, Int.cast_neg, neg_mul, R.letterExp_word L r, neg_inj]
    set P := C.centre r
    have hP : ∀ y : ↥(holedPlane C.centre C.radius), (y : ℂ) ≠ P := fun y e => by
      have := y.2 r
      rw [e, sub_self, norm_zero] at this
      linarith [C.radius_pos r]
    have hf : Continuous fun y : ↥(holedPlane C.centre C.radius) => (y : ℂ) - P :=
      continuous_subtype_val.sub continuous_const
    have hf0 := fun y => sub_ne_zero.2 (hP y)
    have harc : increment (fun t => ((arc.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1
        = increment (fun y => C.sideMap (sideA i) (M.circle i (Circle.exp y)) - P) θ β := by
      have hgc : Continuous fun y => (g y : ℂ) - P := hf.comp g.continuous
      rw [increment_congr (g := fun t => (g ((β - θ) * t + θ) : ℂ) - P) fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          simp only [Path.extend_apply _ ht]
          show (g (Path.segment θ β ⟨t, ht⟩) : ℂ) - P = _
          rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
          ring_nf,
        increment_comp (f := fun y => (g y : ℂ) - P) (p := min θ β) (q := max θ β) (by fun_prop)
          (fun t ht => by
            rw [uIcc_of_le zero_le_one] at ht
            constructor <;> rcases le_total θ β with h | h <;> simp [h] <;>
              nlinarith [ht.1, ht.2]) hgc.continuousOn fun y _ => hf0 (g y)]
      simp
      rfl
    have htr : ∀ {a b c : ↥(holedPlane C.centre C.radius)} (w : Path a b) (w' : Path b c),
        increment (fun t => (((w.trans w').extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1
          = increment (fun t => ((w.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1 +
            increment (fun t => ((w'.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1 :=
      fun w w' => increment_trans hf hf0 w w'
    have hsy : ∀ {a b : ↥(holedPlane C.centre C.radius)} (w : Path a b),
        increment (fun t => ((w.symm.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1
          = -increment (fun t => ((w.extend t : ↥(holedPlane C.centre C.radius)) : ℂ) - P) 0 1 :=
      fun w => increment_symm hf hf0 w
    rw [htr, htr arc, hsy, htr p q', htr p q, harc, hqi P hP, hq'i P hP, CutDrawing.loopAngle]
    simp only [Complex.add_im, Complex.neg_im, Function.comp_apply]
    ring

end DrawnReading

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
