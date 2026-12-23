import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Reading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Data
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Criterion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.FiniteOrderSimple.CoverHomology

/-!
# Symmetries read as planar elements

In a drawn reading every side is the word of a loop off the rims and the loop round a rim reads as
a conjugate of the circle of its disc.  A symmetry fixes the far origin, carries loops off the
circles to such loops and the circles to circles, so its reading carries every side to a word in
the sides and every first generator to a conjugate of one, in either direction: it is planar.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.DrawnReading.reading_mem_planarStabilizer`:
  planarity. -/

open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

open FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA)

open FurtherProofs.DInvariant.Surface.FiniteOrderSimple (exists_comp_eq_of_range_subset
  exists_eq_zpow_of_representsLoop_comp)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- Only the first power of an element is conjugate to a first generator, in either direction. -/
theorem eq_one_or_neg_one_of_isConj_genA {n : ℕ} {u : FreeGroup (Fin n ⊕ Fin n)} {i : Fin n}
    {d : ℤ} (h : IsConj (genA i) (u ^ d)) : d = 1 ∨ d = -1 := by
  classical
  let χ : FreeGroup (Fin n ⊕ Fin n) →* Multiplicative ℤ :=
    FreeGroup.lift fun k => Multiplicative.ofAdd (if k = .inl i then (1 : ℤ) else 0)
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have e := congrArg (fun w => (χ w).toAdd) hc
  simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, add_neg_cancel_comm,
    smul_eq_mul] at e
  have h1 : (χ (genA i)).toAdd = 1 := by simp [χ, genA]
  rw [h1] at e
  exact Int.eq_one_or_neg_one_of_mul_eq_one e.symm

namespace CutDrawing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (C : CutDrawing z D a σ stem β)

/-- **The rim of a left side is joined to the far points**, along its stem. -/
theorem joinedIn_rim (ha : ∀ i, Continuous (a i)) {w : ℂ} (hw : C.far ≤ ‖w‖) (i : Fin n)
    (t : Circle) :
    JoinedIn (holedPlane C.centre C.radius) w (C.sideMap (sideA i) (a i t)) := by
  set K := holedPlane C.centre C.radius
  have hfar0 : 0 < C.far := lt_of_le_of_lt (by positivity [C.radius_pos (sideA i)])
    (C.lt_far (sideA i))
  have hpc : IsPathConnected (Complex.exp '' {ζ : ℂ | Real.log C.far ≤ ζ.re}) :=
    ((convex_halfSpace_re_ge _).isPathConnected ⟨Real.log C.far, by simp⟩).image
      Complex.continuous_exp
  have hexp : ∀ x : ℂ, C.far ≤ ‖x‖ → x ∈ Complex.exp '' {ζ : ℂ | Real.log C.far ≤ ζ.re} :=
    fun x hx => ⟨Complex.log x, by
      show Real.log C.far ≤ (Complex.log x).re
      rw [Complex.log_re]
      exact Real.log_le_log hfar0 hx,
      Complex.exp_log (norm_pos_iff.1 (hfar0.trans_le hx))⟩
  have hsub : Complex.exp '' {ζ : ℂ | Real.log C.far ≤ ζ.re} ⊆ K := by
    rintro _ ⟨ζ, hζ, rfl⟩ q
    have h1 : C.far ≤ ‖Complex.exp ζ‖ := by
      rw [Complex.norm_exp]
      exact (Real.log_le_iff_le_exp hfar0).1 hζ
    have h2 := norm_sub_norm_le (Complex.exp ζ) (C.centre q)
    exact (le_sub_iff_add_le'.2 ((C.lt_far q).le.trans h1)).trans h2
  obtain ⟨u, hu, hu01⟩ := (((C.track_far i).eventually_ge_atTop C.far).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  set y := C.draw (C.track i u) with hy
  have h1 : JoinedIn K w y := (hpc.joinedIn w (hexp w hw) y (hexp y hu)).mono hsub
  set g : ℝ → ℂ := fun s => C.sideDrawn i (C.track i s)
  have hgc : ContinuousOn g (Icc u 1) := C.continuousOn_sideDrawn_track ha i hu01.1
  have hgK : g '' Icc u 1 ⊆ K := by
    rintro _ ⟨s, hs, rfl⟩ q
    rcases hs.2.lt_or_eq with hs1 | rfl
    · have hm := C.track_mem i s ⟨hu01.1.trans_le hs.1, hs1⟩
      simp only [g, C.sideDrawn_of_mem hm]
      exact (C.radius_lt_draw hm q).le
    · simp only [g, C.track_one, C.sideDrawn_circle]
      rcases eq_or_ne q (sideA i) with rfl | hq
      exacts [(C.norm_rim i _).ge, (C.radius_lt_of_rim hq (C.norm_rim i _)).le]
  have h2 : JoinedIn K (g u) (g 1) :=
    (((convex_Icc u 1).isPathConnected ⟨u, le_rfl, hu01.2.le⟩).image' hgc |>.joinedIn _
      (mem_image_of_mem _ ⟨le_rfl, hu01.2.le⟩) _
      (mem_image_of_mem _ ⟨hu01.2.le, le_rfl⟩)).mono hgK
  have hr : Continuous fun x : ℝ => C.sideMap (sideA i) (a i (Circle.exp x)) :=
    (C.sideMap_smooth _).continuousOn.comp_continuous ((ha i).comp (by fun_prop))
      fun x => (C.range_subset i (mem_range_self _)).1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have h3 : JoinedIn K (C.sideMap (sideA i) (a i (Circle.exp (β i))))
      (C.sideMap (sideA i) (a i (Circle.exp θ))) :=
    ((isPathConnected_range hr).joinedIn _ ⟨β i, rfl⟩ _ ⟨θ, rfl⟩).mono (by
      rintro _ ⟨x, rfl⟩ q
      rcases eq_or_ne q (sideA i) with rfl | hq
      exacts [(C.norm_rim i _).ge, (C.radius_lt_of_rim hq (C.norm_rim i _)).le])
  have eu : g u = y := C.sideDrawn_of_mem (C.track_mem i u hu01)
  have e1 : g 1 = C.sideMap (sideA i) (a i (Circle.exp (β i))) := by
    simp only [g, C.track_one, C.sideDrawn_circle]
  exact h1.trans ((eu ▸ e1 ▸ h2).trans h3)

end CutDrawing

namespace GradingModel.DrawnReading

variable {n : ℕ} {M : GradingModel n} (R : M.DrawnReading)

/-- The glued holed plane. -/
@[reducible] def glued :
    C(↥(holedPlane R.drawing.centre R.drawing.radius), ↥({M.base}ᶜ : Set M.Surface)) :=
  R.drawing.glueMap M.continuous_circle M.base_notMem_circle

variable (M) in
/-- A standard circle off the basepoint. -/
def puncturedCircle (i : Fin n) : C(Circle, ↥({M.base}ᶜ : Set M.Surface)) :=
  ⟨fun t => ⟨M.circle i t, fun e => M.base_notMem_circle i ⟨t, e⟩⟩,
    (M.continuous_circle i).subtype_mk _⟩

/-- **A circle reads as a conjugate of its first generator**, in either direction. -/
theorem exists_representsLoop_circle (i : Fin n) :
    ∃ (y : FundamentalGroup ↥({M.base}ᶜ : Set M.Surface) (R.glued R.origin))
      (c : FreeGroup (Fin n ⊕ Fin n)) (e : ℤ),
      RepresentsLoop y (puncturedCircle M i) ∧ (e = 1 ∨ e = -1) ∧
        R.marking y = c * genA i ^ e * c⁻¹ := by
  set C := R.drawing
  let rimMap : C(Circle, ↥(holedPlane C.centre C.radius)) :=
    ⟨fun t => ⟨C.centre (sideA i) + C.radius (sideA i) * t,
      rim_mem_holedPlane C.radius_pos C.separated _ t⟩, by fun_prop⟩
  have hrimC : ∀ t, ∃ u, C.sideMap (sideA i) (M.circle i u) = (rimMap t : ℂ) := fun t =>
    exists_eq_of_loopTurns_ne_zero
      ((C.sideMap_smooth _).continuousOn.comp_continuous (M.continuous_circle i)
        fun u => (C.range_subset i (mem_range_self u)).1)
      (C.norm_rim i) (C.radius_pos _) ((C.turns_sideA i).symm ▸ by decide : loopTurns _ ≠ 0)
      (norm_rim_sub C.radius_pos (sideA i) t)
  obtain ⟨u, hu⟩ := hrimC 1
  have hJ := C.joinedIn_rim M.continuous_circle R.origin_far.le i u
  rw [hu] at hJ
  let p : Path R.origin (rimMap 1) :=
    { toFun := fun t => ⟨hJ.somePath t, hJ.somePath_mem t⟩
      continuous_toFun := hJ.somePath.continuous.subtype_mk _
      source' := Subtype.ext hJ.somePath.source
      target' := Subtype.ext hJ.somePath.target }
  set A : FundamentalGroup ↥(holedPlane C.centre C.radius) R.origin :=
    fromPath (Path.Homotopic.Quotient.mk (p.trans ((circleLoop rimMap).trans p.symm)))
  have hA : RepresentsLoop A rimMap := by
    have h : A = fundamentalGroupMulEquivOfPath p.symm (FundamentalGroup.circleClass rimMap) := by
      rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      rfl
    rw [h, representsLoop_mulEquivOfPath_iff]
    exact representsLoop_circleClass rimMap
  have hword := R.rim_word (sideA i) (rimMap 1) p (circleLoop rimMap) 0 fun t => by
    show ((rimMap _ : ↥(holedPlane C.centre C.radius)) : ℂ) = _
    simp [rimMap, C]
  obtain ⟨δ, hδ⟩ := exists_comp_eq_of_range_subset (c := puncturedCircle M i)
    (f := R.glued.comp rimMap)
    ((puncturedCircle M i).continuous.isClosedEmbedding fun _ _ e =>
      M.circle_attaching.isCurveFamily.injective i (congrArg Subtype.val e)).isEmbedding
    fun t => by
      obtain ⟨v, hv⟩ := hrimC t
      refine ⟨v, Subtype.ext ?_⟩
      show M.circle i v = C.glue (rimMap t : ℂ)
      rw [← hv, C.glue_sideMap (C.range_subset i (mem_range_self v)).1 (C.norm_rim i v).ge]
  obtain ⟨y, hy, hyA⟩ := exists_eq_zpow_of_representsLoop_comp (puncturedCircle M i) δ
    (hδ ▸ hA.map R.glued)
  have hmy : IsConj (genA i) (R.marking y ^ Circle.degree δ) := by
    rw [← map_zpow, ← hyA]
    erw [R.marking_word A]
    rw [ ← sideWord_sideA, ← sideHom_of]
    exact MonoidHom.map_isConj _ hword.symm
  obtain ⟨c, hc⟩ := isConj_iff.1 hmy
  have he := eq_one_or_neg_one_of_isConj_genA hmy
  refine ⟨y, c, Circle.degree δ, hy, he, ?_⟩
  rcases he with he | he <;> rw [he] at hc ⊢
  · rw [zpow_one] at hc ⊢
    exact hc.symm
  · rw [zpow_neg_one] at hc ⊢
    rw [← inv_inv (R.marking y), ← hc]
    group

/-- The origin is a drawn point of the disc. -/
theorem exists_origin_eq : ∃ x ∈ cutDomain M.base M.circle, x ∈ M.disc ∧
    R.drawing.draw x = (R.origin : ℂ) ∧ (R.glued R.origin : M.Surface) = x := by
  obtain ⟨x, hx, hxo⟩ : (R.origin : ℂ) ∈ R.drawing.draw '' cutDomain M.base M.circle :=
    R.drawing.image_eq ▸ fun q => by
      have := norm_sub_norm_le (R.origin : ℂ) (R.drawing.centre q)
      linarith [R.drawing.lt_far q, R.origin_far]
  refine ⟨x, hx, R.drawing.mem_of_far x hx (hxo ▸ R.origin_far.le), hxo, ?_⟩
  show R.drawing.glue R.origin = x
  rw [← hxo, R.drawing.glue_draw hx]

variable (s : Symmetry M)

/-- A symmetry on the surface less the basepoint. -/
def puncturedMap (s : Symmetry M) :
    C(↥({M.base}ᶜ : Set M.Surface), ↥({M.base}ᶜ : Set M.Surface)) :=
  ⟨fun p => ⟨s.map p, fun e => p.2 (s.map.injective (e.trans s.map_base.symm))⟩,
    (s.map.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- It fixes the origin. -/
theorem puncturedMap_origin : puncturedMap s (R.glued R.origin) = R.glued R.origin := by
  obtain ⟨x, -, hxD, -, e⟩ := R.exists_origin_eq
  refine Subtype.ext ?_
  show s.map (R.glued R.origin : M.Surface) = _
  rw [e]
  exact s.mem.2 hxD

/-- The marking turns its action into the reading. -/
theorem marking_mapOfEq (y : FundamentalGroup ↥({M.base}ᶜ : Set M.Surface) (R.glued R.origin)) :
    R.marking (mapOfEq (puncturedMap s) (R.puncturedMap_origin s) y) =
      (M.reading s.map : Aut n) (R.marking y) := by
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath y)
  rw [mapOfEq_apply]
  exact R.marking_map s.map s.mem l
    ((l.map (puncturedMap s).continuous).cast (R.puncturedMap_origin s).symm
      (R.puncturedMap_origin s).symm) fun _ => rfl

include R in
/-- The word of a loop off the circles, moved. -/
theorem reading_sideWord_mem (k : Fin (n * 2)) :
    (M.reading s.map : Aut n) (sideWord k) ∈ (sideHom n).range := by
  obtain ⟨x, -, -, hxo, hxe⟩ := R.exists_origin_eq
  obtain ⟨l, hl, hlk⟩ := R.exists_word k
  set C := R.drawing
  have hmem : ∀ t, s.map (R.glued (l t) : M.Surface) ∈ cutDomain M.base M.circle := fun t => by
    obtain ⟨y, hy, hyl⟩ : (l t : ℂ) ∈ C.draw '' cutDomain M.base M.circle :=
      C.image_eq ▸ fun q => hl t q
    show s.map (C.glue (l t : ℂ)) ∈ _
    rw [← hyl, C.glue_draw hy]
    rintro (e | e)
    · exact hy (Or.inl (s.map.injective (e.trans s.map_base.symm)))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 e
      rw [← s.perm.apply_symm_apply j, ← Symmetry.image_range_circle] at hj
      obtain ⟨v, hv, ev⟩ := hj
      exact notMem_cutDomain_of_mem_range (s.map.injective ev ▸ hv) hy
  have hend : ∀ t, l t = R.origin →
      C.draw (s.map (R.glued (l t) : M.Surface)) = (R.origin : ℂ) := fun t e => by
    rw [e, show s.map (R.glued R.origin : M.Surface) = R.glued R.origin from
      congrArg Subtype.val (R.puncturedMap_origin s), hxe, hxo]
  let m : Path R.origin R.origin :=
    { toFun := fun t => ⟨C.draw (s.map (R.glued (l t) : M.Surface)),
        fun q => (C.radius_lt_draw (hmem t) q).le⟩
      continuous_toFun := (C.smooth.continuousOn.comp_continuous (s.map.continuous.comp
        (continuous_subtype_val.comp (R.glued.continuous.comp l.continuous))) hmem).subtype_mk _
      source' := Subtype.ext (hend 0 l.source)
      target' := Subtype.ext (hend 1 l.target) }
  refine ⟨R.word (fromPath (Path.Homotopic.Quotient.mk m)), ?_⟩
  rw [← sideHom_of, ← hlk, ← R.marking_word, ← R.marking_word]
  refine R.marking_map s.map s.mem (l.map R.glued.continuous) (m.map R.glued.continuous)
    fun t => ?_
  show C.glue (C.draw _) = s.map (R.glued (l t) : M.Surface)
  exact C.glue_draw (hmem t)

include R in
/-- A circle goes to a conjugate of a circle, in either direction. -/
theorem reading_genA (i : Fin n) :
    ∃ (w : FreeGroup (Fin n ⊕ Fin n)) (j : Fin n) (d : ℤ), (d = 1 ∨ d = -1) ∧
      (M.reading s.map : Aut n) (genA i) = w * genA j ^ d * w⁻¹ := by
  set F : Aut n := (M.reading s.map : Aut n)
  obtain ⟨y, c, e, hy, he, hyc⟩ := R.exists_representsLoop_circle i
  obtain ⟨y', c', e', hy', -, hy'c⟩ := R.exists_representsLoop_circle (s.perm i)
  obtain ⟨δ, hδ⟩ := exists_comp_eq_of_range_subset (c := puncturedCircle M (s.perm i))
    (f := (puncturedMap s).comp (puncturedCircle M i))
    ((puncturedCircle M _).continuous.isClosedEmbedding fun _ _ h =>
      M.circle_attaching.isCurveFamily.injective _ (congrArg Subtype.val h)).isEmbedding
    fun t => by
      obtain ⟨v, hv⟩ : s.map (M.circle i t) ∈ range (M.circle (s.perm i)) :=
        Symmetry.image_range_circle s i ▸ mem_image_of_mem _ (mem_range_self t)
      exact ⟨v, Subtype.ext hv⟩
  obtain ⟨z, hz, hyz⟩ := exists_eq_zpow_of_representsLoop_comp (puncturedCircle M (s.perm i)) δ
    (hδ ▸ hy.map_of_eq _ (R.puncturedMap_origin s))
  obtain ⟨a, ha⟩ := isConj_iff.1 (hy'.isConj hz)
  have h := R.marking_mapOfEq s y
  rw [hyz, map_zpow, ← ha, map_mul, map_mul, map_inv, hyc, hy'c, map_mul, map_mul, map_inv,
    map_zpow] at h
  set d := e' * Circle.degree δ * e
  obtain ⟨w, hw⟩ : ∃ w, F (genA i) = w * genA (s.perm i) ^ d * w⁻¹ := by
    refine ⟨(F c)⁻¹ * R.marking a * c', ?_⟩
    have h' : F (genA i) ^ e = (F c)⁻¹ * ((R.marking a * c') *
        (genA (s.perm i) ^ (e' * Circle.degree δ)) * (R.marking a * c')⁻¹) * F c := by
      rw [← conj_zpow (a := R.marking a * c'), zpow_mul]
      calc F (genA i) ^ e = (F c)⁻¹ * (F c * F (genA i) ^ e * (F c)⁻¹) * F c := by group
        _ = _ := by rw [← h]; congr 2; simp only [← conj_zpow]; group
    have h2 : F (genA i) = (F (genA i) ^ e) ^ e := by
      rcases he with rfl | rfl <;> simp
    rw [h2, h', show d = e' * Circle.degree δ * e from rfl, zpow_mul (genA (s.perm i)) _ e]
    rw [show (F c)⁻¹ * (R.marking a * c' * genA (s.perm i) ^ (e' * Circle.degree δ) *
        (R.marking a * c')⁻¹) * F c = ((F c)⁻¹ * R.marking a * c') *
          genA (s.perm i) ^ (e' * Circle.degree δ) * ((F c)⁻¹ * R.marking a * c')⁻¹ by group,
      conj_zpow]
  refine ⟨w, s.perm i, d, eq_one_or_neg_one_of_isConj_genA
    (u := F.symm (genA (s.perm i))) (i := i) (isConj_iff.2 ⟨(F.symm w)⁻¹, ?_⟩), hw⟩
  apply F.injective
  simp only [map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, hw]
  group

include R in
/-- **The reading of a symmetry is planar.** -/
theorem reading_mem_planarStabilizer : M.reading s.map ∈ planarStabilizer n :=
  mem_planarStabilizer_of_classes (R.reading_sideWord_mem s) (R.reading_genA s)

end GradingModel.DrawnReading

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
