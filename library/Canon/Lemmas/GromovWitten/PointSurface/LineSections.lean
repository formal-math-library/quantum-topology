/-
Sections of the tautological line over a curve as sections over the surface of its points.
-/
import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Chart
import Canon.Lemmas.GromovWitten.FixedMaps.PolarSections
import Canon.Lemmas.GromovWitten.PointSurface.SphereMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms

/-!
# Sections of the tautological line on the surface of the complex points

Let `φ` be a morphism from a proper curve with at most nodes to the projective line.  The sections
of `φ^* O(-1)` over an open set are the sections over the surface of the complex points with poles
out of the open set.

## Main definitions

* `GromovWitten.sectionValues`: the values of a section in the two frames.

## Main results

* `GromovWitten.IsPointSurface.sectionValues_mem`: they are a section with poles.
* `GromovWitten.IsPointSurface.exists_sectionValues_eq`: every section with poles arises so.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open ClassicalLanglands (cocycleSections restrictFun)
open FurtherTheory (AnalyticPoints.map)
open GromovWitten.FixedMaps
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section PolarSections

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {S : Set Y} {v : Bool → Y → ℂ}

/-- A coefficient of a section of `φ^* O(-1)` is the other one times a coordinate. -/
theorem FixedMaps.polarSections_apply_eq (hv : v ∈ polarSections node φ (-1) S) {b : Bool} {y : Y}
    (hy : φ y ≠ framePole (!b)) : v b y = frameCoord (!b) (φ y) * v (!b) y := by
  by_cases hb : φ y = framePole b
  · have h := frameCoord_framePole (!b)
    rw [Bool.not_not] at h
    rw [(hv.1 b y).2 hb, hb, h, zero_mul]
  · obtain ⟨z, hz, hyz⟩ := exists_coe_eq_of_ne (Bool.not_ne_self b).symm hb hy
    have h := hv.2.1 y z hz hyz
    rw [hyz, frameCoord_coe hz]
    cases b
    · simpa using h
    · simp [h, mul_inv_cancel_left₀ hz]

/-- The coefficients of a section of `φ^* O(-1)` with poles are meromorphic. -/
theorem FixedMaps.meromorphicAt_of_mem_polarSections (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hv : v ∈ polarSections node φ (-1) S) (b : Bool) (y : Y) :
    RiemannSurface.MeromorphicAt (v b) y := by
  by_cases hb : φ y = framePole b
  · have hy : φ y ≠ framePole (!b) := by
      rw [hb]
      cases b
      exacts [OnePoint.infty_ne_coe 0, OnePoint.coe_ne_infty 0]
    have h1 := eventually_ne_framePole hφ.continuous hy
    have h2 : ∀ᶠ x in 𝓝[≠] y, frameCoord (!b) (φ x) * v (!b) x = v b x :=
      mem_nhdsWithin_of_mem_nhds (h1.mono fun x hx => (polarSections_apply_eq hv hx).symm)
    exact ((RiemannSurface.meromorphicAt_of_eventually (h1.mono fun x hx =>
      mdifferentiableAt_frameCoord hφ hx)).mul ((hv.1 (!b) y).1 hy).1).congr
        ((tendsto_chartAt_symm_punctured y).eventually h2)
  · exact ((hv.1 b y).1 hb).1

end PolarSections

/-- The first chart of the line are the points that are not `∞`, the second those that are not
`0`. -/
theorem lineSphere_mem_pointsIn_iff {z : OnePoint ℂ} {b : Bool} :
    lineSphere z ∈ pointsIn (X := projectiveLine ℂ) (standardChart ℂ (cond b 1 0)) ↔
      z ≠ framePole b := by
  have h0 (t : ℂ) : lineSphere t ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) :=
    ((lineHomeomorph 0).symm t).2
  have h1 : lineSphere OnePoint.infty ∈ pointsIn (X := projectiveLine ℂ) (lineChart 1) :=
    ((lineHomeomorph 1).symm 0).2
  cases b
  · refine ⟨?_, fun h => ?_⟩
    · rintro h rfl
      exact (mem_lineChart_succ_iff 1 h1).1 h (lineCoord_lineHomeomorph_symm 1 0)
    · obtain ⟨t, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact h0 t
  · induction z using OnePoint.rec with
    | infty => exact iff_of_true h1 (OnePoint.infty_ne_coe 0)
    | coe t =>
      refine (mem_lineChart_succ_iff 0 (h0 t)).trans ?_
      rw [lineSphere_coe, lineCoord_lineHomeomorph_symm]
      exact (OnePoint.coe_injective.ne_iff (x := t) (y := 0)).symm

/-- The coordinates of the charts of the line are those of the sphere. -/
theorem lineCoord_lineSphere {z : OnePoint ℂ} {b : Bool} (hz : z ≠ framePole b) :
    lineCoord (cond b 1 0) (lineSphere z) = frameCoord b z := by
  cases b
  · obtain ⟨t, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
    exact (lineCoord_lineHomeomorph_symm 0 t).trans (chartZero_coe t).symm
  · obtain ⟨t, rfl⟩ : ∃ t : ℂ, sphereInv t = z := by
      obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.1 fun h : sphereInv z = OnePoint.infty =>
        hz ((sphereInv_sphereInv z).symm.trans (congrArg sphereInv h))
      exact ⟨t, by rw [ht, sphereInv_sphereInv]⟩
    rw [lineSphere_sphereInv]
    refine (lineCoord_lineHomeomorph_symm 1 t).trans (.trans ?_ (chartInfty_apply _).symm)
    rw [sphereInv_sphereInv, chartZero_coe]

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
  {U : X.left.Opens}

/-- The coefficient of a section of `φ^* O(-1)` in one of the two frames. -/
def frameCoefficient (s : Γ(pullbackTautologicalLine φ.left, U)) (b : Bool) :
    Γ(X.left, U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) :=
  (show cocycleSections (fun i => φ.left ⁻¹ᵁ standardChart ℂ i) (tautologicalTransition φ.left) U
    from s).1 (cond b 1 0)

variable (q) in
/-- The values of a section of `φ^* O(-1)` at the points of the surface, in the two frames. -/
def sectionValues (s : Γ(pullbackTautologicalLine φ.left, U)) (b : Bool) (x : N.carrier) : ℂ :=
  evalOrZero (frameCoefficient s b) (q x)

variable (q φ U) in
/-- The values of the sections over an open set, as a linear map. -/
def sectionValuesHom :
    letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
    Γ(pullbackTautologicalLine φ.left, U) →ₗ[ℂ] (Bool → N.carrier → ℂ) :=
  letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  { toFun := fun s => sectionValues q s
    map_add' := fun s t => by
      funext b x
      by_cases hx : q x ∈ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
      · simp only [Pi.add_apply, sectionValues, evalOrZero_of_mem _ hx]
        exact map_add (evalHom (q x) hx) (frameCoefficient s b) (frameCoefficient t b)
      · have h0 (r : Γ(pullbackTautologicalLine φ.left, U)) : sectionValues q r b x = 0 :=
          dif_neg hx
        rw [Pi.add_apply, Pi.add_apply, h0, h0, h0, add_zero]
    map_smul' := fun c s => by
      funext b x
      by_cases hx : q x ∈ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
      · simp only [Pi.smul_apply, sectionValues, evalOrZero_of_mem _ hx]
        have h1 : frameCoefficient (c • s) b = constHom _ c * frameCoefficient s b :=
          congrArg (· * frameCoefficient s b)
            (Scheme.Modules.baseToSections_res X.hom inf_le_left c)
        rw [h1, map_mul]
        exact congrArg (· * _) (DFunLike.congr_fun (evalHom_comp_constHom (q x) hx) c)
      · have h0 (r : Γ(pullbackTautologicalLine φ.left, U)) : sectionValues q r b x = 0 :=
          dif_neg hx
        rw [Pi.smul_apply, Pi.smul_apply, h0, h0, smul_zero] }

variable (hf : ∀ x, AnalyticPoints.map φ (q x) = lineSphere (f x))

include hf

theorem mem_pointsIn_frame_iff {x : N.carrier} {b : Bool} :
    q x ∈ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) ↔
      q x ∈ pointsIn U ∧ f x ≠ framePole b := by
  rw [pointsIn_inf, ← lineSphere_mem_pointsIn_iff, ← hf]
  rfl

/-- A section has the value zero in a frame where the frame is not defined. -/
theorem sectionValues_eq_zero (s : Γ(pullbackTautologicalLine φ.left, U)) {b : Bool}
    {x : N.carrier} (hb : f x = framePole b) : sectionValues q s b x = 0 :=
  dif_neg fun hm => ((mem_pointsIn_frame_iff hf).1 hm).2 hb

/-- The values of a restriction. -/
theorem sectionValues_res {W : X.left.Opens} (hW : W ≤ U)
    (s : Γ(pullbackTautologicalLine φ.left, U)) {b : Bool} {x : N.carrier} (hx : q x ∈ pointsIn W) :
    sectionValues q ((pullbackTautologicalLine φ.left).res hW s) b x = sectionValues q s b x := by
  by_cases hb : f x = framePole b
  · rw [sectionValues_eq_zero hf _ hb, sectionValues_eq_zero hf _ hb]
  · have h1 := (mem_pointsIn_frame_iff hf (b := b)).2 ⟨hx, hb⟩
    rw [sectionValues, sectionValues, evalOrZero_of_mem _ h1,
      evalOrZero_of_mem _ (pointsIn_mono (inf_le_inf_right _ hW) h1)]
    exact evalHom_res (inf_le_inf_right _ hW) _ h1 (frameCoefficient s b)

/-- The value of a transition function of the tautological line. -/
theorem evalHom_tautologicalTransition {b : Bool} {x : N.carrier}
    (hx : q x ∈ pointsIn (φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0) ⊓
      φ.left ⁻¹ᵁ standardChart ℂ (cond (!b) 1 0))) :
    evalHom (q x) hx (tautologicalTransition φ.left (cond b 1 0) (cond (!b) 1 0)) =
      frameCoord b (f x) := by
  have m := pointsIn_mono inf_le_left hx
  have hb : f x ≠ framePole b := lineSphere_mem_pointsIn_iff.1 (hf x ▸ m)
  rw [← lineCoord_lineSphere hb, ← hf, lineCoord_map φ m, tautologicalTransition, evalHom_res,
    coordinateRatio_eq]
  refine Eq.trans ?_ (evalOrZero_of_mem _ m).symm
  cases b <;> rfl

/-- The coefficients of a section in the two frames. -/
theorem sectionValues_false (s : Γ(pullbackTautologicalLine φ.left, U)) {x : N.carrier} {z : ℂ}
    (hz : z ≠ 0) (hx : f x = z) :
    sectionValues q s false x = z ^ (-1 : ℤ) * sectionValues q s true x := by
  have h0 : f x ≠ framePole false := hx.trans_ne (OnePoint.coe_ne_infty z)
  have h1 : f x ≠ framePole true := hx.trans_ne (OnePoint.coe_injective.ne hz)
  by_cases hU : q x ∈ pointsIn U
  · have m0 := (mem_pointsIn_frame_iff hf (b := false)).2 ⟨hU, h0⟩
    have m1 := (mem_pointsIn_frame_iff hf (b := true)).2 ⟨hU, h1⟩
    have hT : q x ∈ pointsIn ((U ⊓ φ.left ⁻¹ᵁ standardChart ℂ 1) ⊓ φ.left ⁻¹ᵁ standardChart ℂ 0) :=
      (pointsIn_inf _ _).ge ⟨m1, pointsIn_mono inf_le_right m0⟩
    have h2 := congrArg (evalHom (q x) hT) ((show cocycleSections
      (fun i => φ.left ⁻¹ᵁ standardChart ℂ i) (tautologicalTransition φ.left) U from s).2 1 0 _
        (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    rw [map_mul, evalHom_res, evalHom_res, evalHom_res] at h2
    refine (evalOrZero_of_mem _ m0).trans (h2.trans (congrArg₂ (· * ·)
      ((evalHom_tautologicalTransition hf (b := true) _).trans ?_) (evalOrZero_of_mem _ m1).symm))
    rw [hx, frameCoord_coe hz, zpow_neg_one, if_pos rfl]
  · have h2 b : sectionValues q s b x = 0 :=
      dif_neg fun h => hU ((mem_pointsIn_frame_iff hf).1 h).1
    rw [h2, h2, mul_zero]

namespace IsPointSurface

/-- **The values of a section** over an open set are a section with poles in the other points. -/
theorem sectionValues_mem [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {S : Set N.carrier} (hS : S.Finite) (hSU : ∀ x ∉ S, q x ∈ pointsIn U)
    (s : Γ(pullbackTautologicalLine φ.left, U)) :
    sectionValues q s ∈ polarSections N.node f (-1) S := by
  refine ⟨fun b x => ⟨fun hx => ?_, sectionValues_eq_zero hf s⟩,
    fun y z hz hy => sectionValues_false hf s hz hy,
    fun b k => congrArg (evalOrZero _) (h.apply_eq_iff.2 (Or.inr ⟨k, rfl⟩))⟩
  obtain ⟨F, hF, hFs⟩ := h.exists_function (frameCoefficient s b)
  have hW : ∀ᶠ y in 𝓝 x, f y ≠ framePole b := by
    filter_upwards [(h.isOpen_preimage_and_finite hX
      (⊤ ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))).1.mem_nhds
        ((mem_pointsIn_frame_iff hf).2 ⟨pointsIn_top.ge trivial, hx⟩)] with y hy
    exact ((mem_pointsIn_frame_iff hf).1 hy).2
  have hv {y} (hy : f y ≠ framePole b) (hyU : q y ∈ pointsIn U) : F y = sectionValues q s b y :=
    (hFs y ((mem_pointsIn_frame_iff hf).2 ⟨hyU, hy⟩)).2
  refine ⟨?_, fun hxS => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[≠] x, F y = sectionValues q s b y := by
      filter_upwards [nhdsWithin_le_nhds hW,
        nhdsNE_of_nhdsNE_sdiff_finite Filter.univ_mem hS] with y hy hyS
      exact hv hy (hSU y hyS.2)
    exact _root_.MeromorphicAt.congr (hF x trivial)
      ((tendsto_chartAt_symm_punctured x).eventually h1)
  · refine (hFs x ((mem_pointsIn_frame_iff hf).2 ⟨hSU x hxS, hx⟩)).1.congr_of_eventuallyEq ?_
    filter_upwards [hW, (h.isOpen_preimage_and_finite hX U).1.mem_nhds (hSU x hxS)] with y hy hyU
    exact (hv hy hyU).symm

omit hf in
/-- The values at the points of the surface determine a regular function. -/
theorem eq_of_forall_evalHom_eq [LocallyOfFiniteType X.hom] [IsReduced X.left]
    (h : IsPointSurface N q) {a b : Γ(X.left, U)}
    (hab : ∀ x (hx : q x ∈ pointsIn U), evalHom (q x) hx a = evalHom (q x) hx b) : a = b :=
  FurtherNotions.ComplexVariety.eq_of_evalHom_eq fun p hp => by
    obtain ⟨x, rfl⟩ := h.surjective p
    exact hab x hp

omit hf in
/-- The values determine a section. -/
theorem eq_of_sectionValues_eq [LocallyOfFiniteType X.hom] [IsReduced X.left]
    (h : IsPointSurface N q) {s t : Γ(pullbackTautologicalLine φ.left, U)}
    (hst : ∀ b x, q x ∈ pointsIn U → sectionValues q s b x = sectionValues q t b x) : s = t := by
  have key (b : Bool) : frameCoefficient s b = frameCoefficient t b :=
    h.eq_of_forall_evalHom_eq fun x hx => by
      rw [← evalOrZero_of_mem _ hx, ← evalOrZero_of_mem _ hx]
      exact hst b x (pointsIn_mono inf_le_left hx)
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  exacts [key false, key true]

/-- **Every section with poles** comes from a section over the complement of the poles. -/
theorem exists_sectionValues_eq [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {S : Set N.carrier}
    (hS : ∀ x, q x ∈ pointsIn U → x ∉ S) {v : Bool → N.carrier → ℂ}
    (hv : v ∈ polarSections N.node f (-1) S) : ∃ s : Γ(pullbackTautologicalLine φ.left, U),
      ∀ b x, q x ∈ pointsIn U → sectionValues q s b x = v b x := by
  have := isReduced_of_hasAxesChart hX
  have key (b : Bool) : ∃ a : Γ(X.left, U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)),
      ∀ x, q x ∈ pointsIn (U ⊓ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0)) →
        v b x = evalOrZero a (q x) := by
    refine h.exists_section (fun x _ => meromorphicAt_of_mem_polarSections hfd hv b x)
      (fun x hx => ?_) fun x y _ hxy => ?_
    · obtain ⟨hU, hx⟩ := (mem_pointsIn_frame_iff hf).1 hx
      exact ((hv.1 b x).1 hx).2 (hS x hU)
    · obtain rfl | ⟨k, hk⟩ := h.apply_eq_iff.1 hxy
      · rfl
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
        exacts [hv.2.2 b k, (hv.2.2 b k).symm]
  choose a ha using key
  -- the coefficients fit together
  have hc (b : Bool) {T : X.left.Opens} (hU : T ≤ U)
      (hb : T ≤ φ.left ⁻¹ᵁ standardChart ℂ (cond b 1 0))
      (hb' : T ≤ φ.left ⁻¹ᵁ standardChart ℂ (cond (!b) 1 0)) :
      restrictFun (le_inf hU hb') (a !b) = restrictFun (le_inf hb hb')
        (tautologicalTransition φ.left (cond b 1 0) (cond (!b) 1 0)) *
          restrictFun (le_inf hU hb) (a b) := by
    refine h.eq_of_forall_evalHom_eq fun x hx => ?_
    have m := pointsIn_mono (le_inf hU hb) hx
    have m' := pointsIn_mono (le_inf hU hb') hx
    rw [map_mul, evalHom_res, evalHom_res, evalHom_res, evalHom_tautologicalTransition hf,
      ← evalOrZero_of_mem _ m, ← evalOrZero_of_mem _ m', ← ha _ _ m, ← ha _ _ m']
    have h1 := ((mem_pointsIn_frame_iff hf).1 m).2
    rw [← Bool.not_not b] at h1
    rw [polarSections_apply_eq hv h1, Bool.not_not]
  have hs (i : Fin 2) : tautologicalTransition φ.left i i = 1 := by
    rw [tautologicalTransition, coordinateRatio_self_eq_one, map_one, map_one]
  let s : cocycleSections (fun i => φ.left ⁻¹ᵁ standardChart ℂ i)
      (tautologicalTransition φ.left) U :=
    ⟨fun | 0 => a false | 1 => a true, fun i j T hU hi hj => by
      fin_cases i <;> fin_cases j
      · rw [hs, map_one, one_mul]
      · exact hc false hU hi hj
      · exact hc true hU hi hj
      · rw [hs, map_one, one_mul]⟩
  refine ⟨s, fun b x hx => ?_⟩
  by_cases hb : f x = framePole b
  · exact (sectionValues_eq_zero hf _ hb).trans ((hv.1 b x).2 hb).symm
  · have h1 := (ha b x ((mem_pointsIn_frame_iff hf).2 ⟨hx, hb⟩)).symm
    cases b <;> exact h1

end IsPointSurface

end GromovWitten
