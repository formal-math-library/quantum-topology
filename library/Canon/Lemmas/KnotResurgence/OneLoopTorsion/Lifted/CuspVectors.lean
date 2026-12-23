/-
The parallel vectors of the cusp tori of a decorated ideal gluing.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagLabels
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TetLifts
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Mathlib.Topology.Subpath

/-!
# The parallel vectors of the cusp tori

A point of a cusp torus lies in truncation triangles, and the nilpotent vectors of their vertices,
carried back by the charts of a class of paths to the point, agree.  So a class of paths to a
point of a torus has a vector; it is constant along paths in the tori and turns by the inverse of
a loop put before the class.

* `TuraevViro.GluedTetrahedra.Decoration.cuspVec`: the vector of a class.
* `TuraevViro.GluedTetrahedra.Decoration.cuspVec_trans_mk`: it is constant along the tori.
* `TuraevViro.GluedTetrahedra.cuspAt_eq_of_mem_cuspTorus`: the tori of different cusps are apart.
* `TuraevViro.GluedTetrahedra.isPreconnected_cuspTorus`: a torus is connected.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.Spinor
open scoped Classical unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}

/-- A point of a tetrahedron has at most one coordinate `2 / 3`. -/
theorem eq_of_eq_two_thirds {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {a b : Fin 4}
    (ha : (p : Fin 4 → ℝ) a = 2 / 3) (hb : (p : Fin 4 → ℝ) b = 2 / 3) : a = b := by
  by_contra hne
  have hle : (p : Fin 4 → ℝ) a + (p : Fin 4 → ℝ) b ≤ ∑ i, (p : Fin 4 → ℝ) i := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => p.2.1.1 i
  rw [p.2.1.2, ha, hb] at hle
  norm_num at hle

/-- The first vertex of a sorting ordering has the greatest coordinate. -/
theorem IsSorted.apply_zero_eq {t : T.Tet} {p : truncatedTetrahedron (T.ideal t)}
    {π : Equiv.Perm (Fin 4)} (hπ : IsSorted π p.1) {a : Fin 4}
    (ha : (p : Fin 4 → ℝ) a = 2 / 3) : π 0 = a := by
  by_contra hne
  have hle : (p : Fin 4 → ℝ) a ≤ (p : Fin 4 → ℝ) (π 0) := by
    have h := hπ.antitone (Fin.zero_le (π.symm a))
    simpa using h
  have hsum : (p : Fin 4 → ℝ) (π 0) + (p : Fin 4 → ℝ) a ≤ ∑ i, (p : Fin 4 → ℝ) i := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => p.2.1.1 i
  rw [p.2.1.2, ha] at hsum
  rw [ha] at hle
  linarith

/-- A point of a torus lies in a truncation triangle of each of its tetrahedra. -/
theorem exists_eq_two_thirds (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {h : T.Cusp}
    {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) (hp : T.tetMap t p ∈ T.cuspTorus h) :
    ∃ a, (p : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt t a = h := by
  obtain ⟨t', p', a, -, hh, ha, he⟩ := hp
  have key := T.eq_of_tetMap_eq γ
    (fun t p _ => ∃ a, (p : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt t a = h) ?_
    (T.chartClass γ t 1 p) p' p he rfl
  · exact key ▸ ⟨a, ha, hh⟩
  intro f u v hu hv _
  have hne : ∀ b, (u : Fin 4 → ℝ) b = 2 / 3 → b ≠ (T.side (f, false)).2 := fun b hb e => by
    rw [e, hu] at hb
    norm_num at hb
  have hstep : ∀ b, (u : Fin 4 → ℝ) b = 2 / 3 →
      T.cuspAt (T.side (f, false)).1 b = T.cuspAt (T.side (f, true)).1 (T.perm f b) := fun b hb =>
    Quot.sound ⟨f, rfl, hne b hb, rfl⟩
  refine propext ⟨?_, ?_⟩
  · rintro ⟨b, hb, hcb⟩
    rw [hv] at hb
    exact ⟨(T.perm f).symm b, hb, by rw [hstep _ hb, Equiv.apply_symm_apply, hcb]⟩
  · rintro ⟨b, hb, hcb⟩
    exact ⟨T.perm f b, by rw [hv, Function.comp_apply, Equiv.symm_apply_apply, hb],
      by rw [← hstep b hb, hcb]⟩

/-- The tori of different cusps are apart. -/
theorem cuspAt_eq_of_mem_cuspTorus (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) {h : T.Cusp}
    {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {a : Fin 4}
    (ha : (p : Fin 4 → ℝ) a = 2 / 3) (hp : T.tetMap t p ∈ T.cuspTorus h) : T.cuspAt t a = h := by
  obtain ⟨b, hb, rfl⟩ := exists_eq_two_thirds γ p hp
  rw [eq_of_eq_two_thirds p ha hb]

/-- The truncation triangle of a vertex is connected in the space. -/
theorem isPreconnected_triangle (t : T.Tet) (a : Fin 4) :
    IsPreconnected (T.tetMap t '' {p | (p : Fin 4 → ℝ) a = 2 / 3}) := by
  refine IsPreconnected.image ?_ _ (T.tetMap t).continuous.continuousOn
  have hconv : Convex ℝ (truncatedTetrahedron (T.ideal t) ∩ {x | x a = 2 / 3}) :=
    (convex_truncatedTetrahedron _).inter fun x hx y hy r s _ _ hrs => by
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy, ← add_mul, hrs, one_mul]
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert hconv.isPreconnected using 1
  ext x
  simp [and_comm]

/-- **A cusp torus is connected.** -/
theorem isPreconnected_cuspTorus (hI : ∀ t a, T.ideal t a) (h : T.Cusp) :
    IsPreconnected (T.cuspTorus h) := by
  let V : T.Tet × Fin 4 → Set M := fun x => T.tetMap x.1 '' {p | (p : Fin 4 → ℝ) x.2 = 2 / 3}
  have hU : T.cuspTorus h = ⋃ x ∈ {x | T.cuspAt x.1 x.2 = h}, V x := by
    ext y
    simp only [mem_iUnion₂, mem_ofPred_eq, V, mem_image]
    constructor
    · rintro ⟨t, p, a, -, hh, ha, he⟩
      exact ⟨(t, a), hh, p, ha, he⟩
    · rintro ⟨⟨t, a⟩, hh, p, ha, he⟩
      exact ⟨t, p, a, hI t a, hh, ha, he⟩
  rw [hU]
  refine IsPreconnected.biUnion_of_reflTransGen (fun x _ => isPreconnected_triangle x.1 x.2)
    fun x hx y hy => ?_
  -- neighbouring triangles share the middle of their common side
  have hstep : ∀ u v, T.VertexStep u v → (V u ∩ V v).Nonempty := by
    rintro ⟨t, a⟩ v ⟨f, rfl, hab, rfl⟩
    let u : Fin 4 → ℝ :=
      fun i => if i = a then 2 / 3 else if i = (T.side (f, false)).2 then 0 else 1 / 6
    have hu : ∀ (J : Fin 4 → Prop), u ∈ truncatedTetrahedron J := fun J => by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩
      · simp only [u]; split_ifs <;> norm_num
      · simp only [u]
        generalize (T.side (f, false)).2 = b at hab
        revert hab
        fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num
      · simp only [u]; split_ifs <;> norm_num
    have hv : ∀ (J : Fin 4 → Prop), u ∘ (T.perm f).symm ∈ truncatedTetrahedron J := fun J =>
      ⟨⟨fun i => (hu J).1.1 _, (Equiv.sum_comp (T.perm f).symm u).trans (hu J).1.2⟩, fun i _ =>
        (hu fun _ => True).2 _ trivial⟩
    refine ⟨T.tetMap _ ⟨u, hu _⟩, ⟨⟨u, hu _⟩, if_pos rfl, rfl⟩, ⟨_, hv _⟩, ?_,
      (T.tetMap_eq_of_glueStep (p := ⟨_, ⟨u, hu _⟩⟩) (q := ⟨_, ⟨_, hv _⟩⟩)
        ⟨f, rfl, ?_, rfl, rfl⟩).symm⟩
    · show u ((T.perm f).symm (T.perm f a)) = _
      rw [Equiv.symm_apply_apply]
      exact if_pos rfl
    · show u (T.side (f, false)).2 = 0
      simp [u, (Ne.symm hab)]
  have hgen : Relation.EqvGen T.VertexStep x y := Quot.eq.1 (hx.trans hy.symm)
  have hrev : ∀ u v, Relation.ReflTransGen
      (fun i j => (V i ∩ V j).Nonempty ∧ i ∈ {x | T.cuspAt x.1 x.2 = h}) u v →
      T.cuspAt v.1 v.2 = h → Relation.ReflTransGen
        (fun i j => (V i ∩ V j).Nonempty ∧ i ∈ {x | T.cuspAt x.1 x.2 = h}) v u := by
    intro u v hpath
    induction hpath with
    | refl => exact fun _ => .refl
    | tail _ hlast ih =>
      intro hv
      refine .head ⟨?_, hv⟩ (ih hlast.2)
      rw [inter_comm]
      exact hlast.1
  have hkey : ∀ u v, Relation.EqvGen T.VertexStep u v → (T.cuspAt u.1 u.2 = h ↔
      T.cuspAt v.1 v.2 = h) ∧ (T.cuspAt u.1 u.2 = h → Relation.ReflTransGen
        (fun i j => (V i ∩ V j).Nonempty ∧ i ∈ {x | T.cuspAt x.1 x.2 = h}) u v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      have e : T.cuspAt u.1 u.2 = T.cuspAt v.1 v.2 := Quot.sound huv
      exact ⟨by rw [e], fun hu => .single ⟨hstep u v huv, hu⟩⟩
    | refl u => exact ⟨Iff.rfl, fun _ => .refl⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hv => hrev u v (ih.2 (ih.1.2 hv)) hv⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu => (ih.2 hu).trans (ih'.2 (ih.1.1 hu))⟩
  exact (hkey x y hgen).2 hx

namespace Decoration

variable (D : T.Decoration) (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ)

/-- The nilpotent vector of the vertex of the truncation triangle at a point, if there is one. -/
def torusVec (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) : Fin 3 → ℂ :=
  ∑ a, if (p : Fin 4 → ℝ) a = 2 / 3 then sqVec (D.v t a) else 0

/-- The vector at a point of a truncation triangle. -/
theorem torusVec_eq {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {a : Fin 4}
    (ha : (p : Fin 4 → ℝ) a = 2 / 3) : D.torusVec t p = sqVec (D.v t a) := by
  rw [torusVec, Finset.sum_eq_single a
    (fun b _ hb => if_neg fun e => hb (eq_of_eq_two_thirds p e ha))
    (fun hn => absurd (Finset.mem_univ a) hn), if_pos ha]

/-- The vector of a class of paths. -/
def cuspVec {y : M} (c : Path.Homotopic.Quotient x₀ y) : Fin 3 → ℂ :=
  let hy := T.exists_tetMap y
  R (T.chartLabel γ c hy.choose hy.choose_spec.choose hy.choose_spec.choose_spec)⁻¹ *ᵥ
    D.torusVec hy.choose hy.choose_spec.choose

variable {R} (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b))
include hA

/-- **The vector of a class in any of its charts.** -/
theorem cuspVec_eq {y : M} (c : Path.Homotopic.Quotient x₀ y) (t : T.Tet)
    (p : truncatedTetrahedron (T.ideal t)) (hp : T.tetMap t p = y) :
    D.cuspVec γ R c = R (T.chartLabel γ c t p hp)⁻¹ *ᵥ D.torusVec t p := by
  refine T.eq_of_tetMap_eq γ (fun t p g => R g⁻¹ *ᵥ D.torusVec t p) (fun f u v hu hv g => ?_)
    c _ p _ hp
  have hpar : D.torusVec (T.side (f, true)).1 v =
      D.adTrans (T.side (f, false)).1 (T.side (f, false)).2 *ᵥ
        D.torusVec (T.side (f, false)).1 u := by
    rw [torusVec, torusVec, ← Equiv.sum_comp (T.perm f), mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hv, Function.comp_apply, Equiv.symm_apply_apply]
    by_cases ha : (u : Fin 4 → ℝ) a = 2 / 3
    · have hne : a ≠ (T.side (f, false)).2 := fun e => by
        rw [e, hu] at ha
        norm_num at ha
      have hD := D.parallel (T.side (f, false)).1 (T.side (f, false)).2 a hne
      rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hD
      rw [if_pos ha, if_pos ha]
      exact hD.symm
    · rw [if_neg ha, if_neg ha, mulVec_zero]
  rw [hpar, hA, T.sideLoop_side_false, mulVec_mulVec, ← map_mul, _root_.mul_inv_rev,
      inv_mul_cancel_right]

/-- A loop put before the class acts by its inverse. -/
theorem cuspVec_trans_left {y : M} (g : FundamentalGroup M x₀)
    (c : Path.Homotopic.Quotient x₀ y) :
    D.cuspVec γ R ((FundamentalGroup.toPath g).trans c) = R g⁻¹ *ᵥ D.cuspVec γ R c := by
  obtain ⟨t, p, hp⟩ := T.exists_tetMap y
  rw [D.cuspVec_eq γ hA _ t p hp, D.cuspVec_eq γ hA c t p hp, T.chartLabel_trans γ g c t p hp,
    _root_.mul_inv_rev, map_mul, ← mulVec_mulVec]

/-- The vector over a point of a truncation triangle. -/
theorem apply_chartLabel_mulVec_cuspVec {y : M} (c : Path.Homotopic.Quotient x₀ y) {t : T.Tet}
    (p : truncatedTetrahedron (T.ideal t)) (hp : T.tetMap t p = y) {a : Fin 4}
    (ha : (p : Fin 4 → ℝ) a = 2 / 3) :
    R (T.chartLabel γ c t p hp) *ᵥ D.cuspVec γ R c = sqVec (D.v t a) := by
  rw [D.cuspVec_eq γ hA c t p hp, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec,
    D.torusVec_eq p ha]

/-- The vectors over the tori are not zero. -/
theorem cuspVec_ne_zero {y : M} (c : Path.Homotopic.Quotient x₀ y) {h : T.Cusp}
    (hy : y ∈ T.cuspTorus h) : D.cuspVec γ R c ≠ 0 := by
  intro h0
  obtain ⟨t, p, a, -, -, ha, he⟩ := hy
  have hs := D.apply_chartLabel_mulVec_cuspVec γ hA c p he ha
  rw [h0, mulVec_zero] at hs
  have hv : D.v t a = 0 := by
    have h1 := congrFun hs 0
    have h2 := congrFun hs 2
    simp only [Pi.zero_apply, sqVec, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, eq_comm (a := (0 : ℂ)), neg_eq_zero, sq_eq_zero_iff] at h1 h2
    funext i
    fin_cases i <;> assumption
  refine D.omega_ne t a (a + 1) (Ne.symm (add_ne_left.2 (by decide))) ?_
  simp [omega, hv]

variable (hloc : T.HasLocalCharts γ)
include hloc

/-- **The vector is constant along paths in the tori.** -/
theorem cuspVec_trans_mk {y y' : M} (c : Path.Homotopic.Quotient x₀ y) (q : Path y y')
    (hq : ∀ s, ∃ h, q s ∈ T.cuspTorus h) :
    D.cuspVec γ R (c.trans (Path.Homotopic.Quotient.mk q)) = D.cuspVec γ R c := by
  have hlocal : ∀ y₀ : M, (∃ h, y₀ ∈ T.cuspTorus h) → ∃ W ∈ nhds y₀, ∀ {y : M} (r : Path y₀ y),
      (∀ s, r s ∈ W) → (∃ h, y ∈ T.cuspTorus h) → ∀ c : Path.Homotopic.Quotient x₀ y₀,
        D.cuspVec γ R (c.trans (Path.Homotopic.Quotient.mk r)) = D.cuspVec γ R c := by
    intro y₀ hy₀
    obtain ⟨W, hW, hWr⟩ := hloc y₀
    refine ⟨W, hW, fun {y} r hr hy c => ?_⟩
    obtain ⟨h, t, p, a, -, -, ha, hp⟩ := hy
    obtain ⟨π, hπ⟩ := exists_isSorted p.1
    obtain ⟨p₀, hp₀, hπ₀, hl⟩ := hWr y r hr t p π hπ hp
    obtain ⟨h₀, hy₀⟩ := hy₀
    obtain ⟨a₀, ha₀, -⟩ := exists_eq_two_thirds γ p₀ (show T.tetMap t p₀ ∈ T.cuspTorus h₀ from
      hp₀.symm ▸ hy₀)
    rw [D.cuspVec_eq γ hA _ t p hp, D.cuspVec_eq γ hA c t p₀ hp₀, hl c, D.torusVec_eq p ha,
      D.torusVec_eq p₀ ha₀, ← hπ.apply_zero_eq ha, hπ₀.apply_zero_eq ha₀]
  let F : I → Fin 3 → ℂ := fun s =>
    D.cuspVec γ R ((c.cast rfl q.source).trans (Path.Homotopic.Quotient.mk (q.subpath 0 s)))
  have hconst : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun s₀ => ?_
    obtain ⟨V, hV, hVr⟩ := hlocal (q s₀) (hq s₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (q.continuous.continuousAt.preimage_mem_nhds hV)
    refine ⟨Metric.ball s₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun s hs => ?_⟩
    have hsub : ∀ u, q.subpath s₀ s u ∈ V := fun u => by
      obtain ⟨v, hv, hvu⟩ : q.subpath s₀ s u ∈ q '' uIcc s₀ s :=
        q.range_subpath s₀ s ▸ mem_range_self u
      rw [← hvu]
      refine hball ?_
      rw [Metric.mem_ball] at hs ⊢
      refine lt_of_le_of_lt ?_ hs
      have hv' : (v : ℝ) ∈ uIcc (s₀ : ℝ) s :=
        (Monotone.image_uIcc_subset (f := fun x : I => (x : ℝ)) fun _ _ h => h) ⟨v, hv, rfl⟩
      rw [dist_comm (s : I), dist_comm (v : I)]
      exact Real.dist_left_le_of_mem_uIcc hv'
    show D.cuspVec γ R _ = D.cuspVec γ R _
    rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath q 0 s₀ s⟩,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]
    exact hVr _ hsub (hq s) _
  have hends := hconst.apply_eq_of_preconnectedSpace 0 1
  have hcongr : ∀ {z z' : M} (_ : z = z') (b : Path.Homotopic.Quotient x₀ z)
      (b' : Path.Homotopic.Quotient x₀ z'), HEq b b' → D.cuspVec γ R b = D.cuspVec γ R b' := by
    rintro z z' rfl b b' hb
    rw [eq_of_heq hb]
  have h0 : F 0 = D.cuspVec γ R c := by
    refine hcongr q.source _ _ ?_
    rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    have cast_heq : ∀ {z w : M} (e : z = w) (b : Path.Homotopic.Quotient x₀ w),
        HEq (b.cast rfl e) b := by
      rintro z w rfl b
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact cast_heq q.source c
  have h1 : F 1 = D.cuspVec γ R (c.trans (Path.Homotopic.Quotient.mk q)) := by
    refine hcongr q.target _ _ ?_
    rw [Path.subpath_zero_one]
    have cast_heq : ∀ {z z' w w' : M} (e : z = z') (e' : w' = w)
        (b : Path.Homotopic.Quotient x₀ z') (r : Path.Homotopic.Quotient z' w),
        HEq ((b.cast rfl e).trans (r.cast e e')) (b.trans r) := by
      rintro z z' w w' rfl rfl b r
      rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact cast_heq q.source q.target c (Path.Homotopic.Quotient.mk q)
  exact h1.symm.trans (hends.symm.trans h0)

end Decoration

end TuraevViro.GluedTetrahedra

end
