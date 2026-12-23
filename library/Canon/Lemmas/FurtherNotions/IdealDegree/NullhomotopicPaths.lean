/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.Checks.Triangulation.NormalLoops
import Canon.Lemmas.Hyperbolic.IdealLifts
import Canon.Lemmas.Links2.IdealTetrahedron
import Canon.Lemmas.Links3.NormalSurface.FaceArc
import Canon.Lemmas.Topology.SolidTorusLoops

/-!
# Null-homotopic normal paths

A degree-one ideal triangulation of a hyperbolic manifold `M = H³/Γ` maps every closed normal path
of the glued tetrahedra to a closed path in `M`. This is null-homotopic exactly when translates of
the ideal simplices that it passes fit together in cyclic order. So the admissible choices of
flattenings are those of the source, whose condition at a filled cusp is on the paths that are
null-homotopic in the added solid torus: this torus is not null-homotopic in `M`, as its core is a
closed geodesic, so that a closed path in it is null-homotopic there when it is so in `M`.

## Main results

* `Hyperbolic.DegreeOneTriangulation.liftsToLoop_iff_nullhomotopic`
* `Hyperbolic.DegreeOneTriangulation.isAdmissible_iff_nullhomotopic`
* `Hyperbolic.DegreeOneTriangulation.nullhomotopic_solidTorus_iff`
-/

open Checks.OrderedGluing Metric Set Topology
open scoped MatrixGroups

/-- A map to the base of a covering by a contractible space is null-homotopic exactly when it
lifts. -/
theorem IsCoveringMap.nullhomotopic_iff_exists_lift {E X A : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace A] [ContractibleSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (c : C(A, X)) :
    c.Nullhomotopic ↔ ∃ f : C(A, E), p ∘ f = c := by
  constructor
  · rintro ⟨x, ⟨H⟩⟩
    obtain ⟨e, rfl⟩ := hs x
    let H' : C(unitInterval × A, X) := H.symm.toContinuousMap
    have h0 : ∀ a, H' (0, a) = p (ContinuousMap.const A e a) := fun a => H.symm.apply_zero a
    refine ⟨(hp.liftHomotopy H' (.const A e) h0).comp ⟨fun a => (1, a), by fun_prop⟩,
      funext fun a => ?_⟩
    exact (congrFun (hp.liftHomotopy_lifts H' (.const A e) h0) (1, a)).trans (H.symm.apply_one a)
  · rintro ⟨f, hf⟩
    obtain rfl : (⟨p, hp.continuous⟩ : C(E, X)).comp f = c := ContinuousMap.ext (congrFun hf)
    exact ((id_nullhomotopic E).comp_left f).comp_right _

/-- A passage through a tetrahedron meets no corner. -/
theorem Checks.OrderedGluing.IsPassage.ne_vertex {i j : Fin 4}
    {c : C(unitInterval, stdSimplex ℝ (Fin 4))} (hc : IsPassage i j c) (s : unitInterval)
    (l : Fin 4) : c s ≠ stdSimplex.vertex l := by
  have key : ∀ i : Fin 4, ∃ a, a ≠ i ∧ a ≠ l := by decide +revert
  have h : ∃ i, ∀ a, a ≠ i → c s a ≠ 0 := by
    by_cases h0 : s = 0
    · exact ⟨i, fun a ha h => ha ((hc.start a).1 (h0 ▸ h))⟩
    by_cases h1 : s = 1
    · exact ⟨j, fun a ha h => ha ((hc.finish a).1 (h1 ▸ h))⟩
    exact ⟨i, fun a _ => hc.inside s h0 h1 a⟩
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, ha, hal⟩ := key i
  exact fun e => hi a ha (by rw [e]; simp [hal])

namespace Hyperbolic.DegreeOneTriangulation

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {R : DegreeOneTriangulation Γ} {m : ℕ}
  {γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4}
  {p : C(AddCircle ((m + 1 : ℕ) : ℝ), R.gluing.Space)}

/-- The image in `M = H³/Γ` of a closed normal path in the glued space exists, and it is
null-homotopic if and only if the path is covered by a closed path in hyperbolic space. -/
theorem exists_nullhomotopic_iff_liftsToLoop (hp : IsNormalLoop γ p) :
    ∃ c : C(AddCircle ((m + 1 : ℕ) : ℝ), MulAction.orbitRel.Quotient Γ UpperHalfSpace),
      (∀ θ x, c θ = ⟦x⟧ ↔ R.map (p θ) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) ∧
      (c.Nullhomotopic ↔ R.LiftsToLoop γ) := by
  have hΓ := R.idealization.regime
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, Homeomorph.refl _⟩
  have hcov := S.proj_isQuotientCoveringMap.isCoveringMap
  have hmk : ∀ x y, CuspCompactification.mk (Γ := Γ) (CuspidalHalfSpace.ofPoint x) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint y) ↔ S.proj x = S.proj y := fun x y =>
    (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff x y).trans S.proj_eq_iff_exists_mem.symm
  choose q hq hpq using fun k => (hp k).1
  have hqv : ∀ k s i, q k s ≠ stdSimplex.vertex i := fun k s => (hq k).ne_vertex s
  let L (k : Fin (m + 1)) : C(unitInterval, UpperHalfSpace) :=
    ⟨fun s => R.idealization.lift (γ k).1 (q k s),
      (R.idealization.continuousOn_lift _).comp_continuous (q k).continuous (hqv k)⟩
  have hL : ∀ k s, CuspCompactification.mk (CuspidalHalfSpace.ofPoint (L k s)) =
      R.map (p ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle ((m + 1 : ℕ) : ℝ))) := fun k s =>
    (R.idealization.lift_spec _ _ (hqv k s)).trans (congrArg R.map (hpq k s).symm)
  have hj : ∀ k, S.proj (L k 1) = S.proj (L (k + 1) 0) := fun k => (hmk _ _).1 ((hL k 1).trans
    ((congrArg (fun θ => R.map (p θ)) (coe_add_one_eq k)).trans (hL (k + 1) 0).symm))
  obtain ⟨c, hc⟩ := exists_loop (fun k => (⟨S.proj, hcov.continuous⟩ : C(_, _)).comp (L k)) hj
  refine ⟨c, fun θ x => ?_, ?_⟩
  · obtain ⟨k, s, rfl⟩ := exists_coe_eq θ
    rw [hc, ← hL]
    exact (hmk _ _).symm
  choose H hH hHL hHp using fun k => R.idealization.exists_glue ((γ k).1, (γ k).2.2)
  have hpart : ∀ k, R.gluing.partner ((γ k).1, (γ k).2.2) = ((γ (k + 1)).1, (γ (k + 1)).2.1) :=
    fun k => ((isNormalPath_iff_exists_loop γ).2 ⟨p, hp⟩ k).trans (by rw [finRotate_apply])
  have hHk : ∀ k, moebius (H k) (L k 1) = L (k + 1) 0 := fun k => by
    obtain ⟨x, hx, hxq⟩ := Published3.exists_map_succAbove (((hq k).finish _).2 rfl)
    obtain ⟨y, hy, hyq⟩ := Published3.exists_map_succAbove (((hq (k + 1)).start _).2 rfl)
    obtain rfl : y = x := DFunLike.ext _ _ fun l => (hy l).trans
      (((eq_or_eq_partner (hq k).finish (hq (k + 1)).start
        (by rw [← hpq, ← hpq, coe_add_one_eq])).2 l).trans (hx l).symm)
    have h := hHL k y fun l e => hqv k 1 ((γ k).2.2.succAbove l)
      (hxq.symm.trans ((congrArg _ e).trans (stdSimplex.map_vertex _ l)))
    rw [hpart, hxq, hyq] at h
    exact h
  have hHp' : ∀ k j, moebiusAtInfinity (H k) (R.idealization.point (γ k).1
      ((γ k).2.2.succAbove j)) = R.idealization.point (γ (k + 1)).1
        ((γ (k + 1)).2.1.succAbove j) := fun k j => by
    have := hHp k j
    rwa [hpart] at this
  rw [hcov.nullhomotopic_iff_exists_lift S.proj_isQuotientCoveringMap.surjective]
  constructor
  · rintro ⟨f, hf⟩
    have harc : ∀ k, ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧ ∀ s : unitInterval, moebius g (L k s) =
        f ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle ((m + 1 : ℕ) : ℝ)) := fun k => by
      obtain ⟨⟨g, hg⟩, h⟩ := S.exists_smul_eqOn isPreconnected_univ (L k).continuous.continuousOn
        (q := fun s : unitInterval => f ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle ((m + 1 : ℕ) : ℝ)))
        (f.continuous.comp ((AddCircle.continuous_mk' _).comp
          (continuous_const.add continuous_subtype_val))).continuousOn
        fun s _ => (hc k s).symm.trans (congrFun hf _).symm
      obtain ⟨g, rfl⟩ := hΓ.le_range hg
      exact ⟨g, hg, fun s => h s trivial⟩
    choose g hg hgf using harc
    refine ⟨g, hg, fun k j => ?_⟩
    have e : moebius (g k) = moebius (g (k + 1) * H k) := by
      have h : moebius (g (k + 1) * H k) (L k 1) = moebius (g k) (L k 1) := by
        rw [hgf, coe_add_one_eq, ← hgf, ← hHk, map_mul]
        rfl
      refine inv_mul_eq_one.1 (hΓ.free _ (Γ.mul_mem (Γ.inv_mem (hg k)) ?_) (L k 1) ?_)
      · rw [map_mul]
        exact Γ.mul_mem (hg _) (hH k)
      · exact (congrArg (moebius (g k)).symm h).trans ((moebius (g k)).symm_apply_apply _)
    rw [← hHp' k j, ← moebiusAtInfinity_mul, SiteCells.moebiusAtInfinity_eq_of_moebius_eq e]
  · rintro ⟨g, hg, hgp⟩
    have e : ∀ k, moebius (g k) = moebius (g (k + 1) * H k) := fun k =>
      Published2.IdealTetrahedron.moebius_eq_of_eq (R.idealization.distinct (γ k).1) (γ k).2.2
        fun i hi => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [hgp, moebiusAtInfinity_mul, hHp']
    obtain ⟨f, hf⟩ := exists_loop (fun k =>
      (⟨moebius (g k), (moebius (g k)).continuous⟩ : C(_, _)).comp (L k)) fun k => by
        show moebius (g k) (L k 1) = moebius (g (k + 1)) (L (k + 1) 0)
        rw [e, ← hHk, map_mul]
        rfl
    refine ⟨f, funext fun θ => ?_⟩
    obtain ⟨k, s, rfl⟩ := exists_coe_eq θ
    show S.proj (f _) = c _
    rw [hf, hc]
    exact S.proj_apply_of_mem (hg k) _

/-- **Null-homotopic normal paths.**  If the map of a degree-one ideal triangulation carries a
closed normal path with the passages `γ` to the path `c` in `M = H³/Γ`, then `γ` is covered by a
closed path in hyperbolic space if and only if `c` is null-homotopic. -/
theorem liftsToLoop_iff_nullhomotopic (hp : IsNormalLoop γ p)
    {c : C(AddCircle ((m + 1 : ℕ) : ℝ), MulAction.orbitRel.Quotient Γ UpperHalfSpace)}
    (hc : ∀ θ x, c θ = ⟦x⟧ →
      R.map (p θ) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) :
    R.LiftsToLoop γ ↔ c.Nullhomotopic := by
  obtain ⟨c', hc', h⟩ := exists_nullhomotopic_iff_liftsToLoop hp
  obtain rfl : c' = c := ContinuousMap.ext fun θ => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (c θ)
    exact ((hc' θ x).2 (hc θ x hx.symm)).trans hx
  exact h.symm

/-- **Admissible choices of flattenings.**  They are the flattenings of the gluing for the shapes of
its simplices for which the log-parameter along a closed normal path `p` near a vertex, with the
passages `γ` and the corners `a`, is zero whenever the vertex is at a cusp of `M = H³/Γ` or the
image `c` of the path is null-homotopic in `M`. -/
theorem isAdmissible_iff_nullhomotopic {F : Fin R.gluing.numTet → FlattenedBloch.Flattening} :
    R.IsAdmissible F ↔ FurtherNotions.IsFlattening R.gluing R.sign R.idealization.shape F ∧
      ∀ (m : ℕ) (γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4)
        (p : C(AddCircle ((m + 1 : ℕ) : ℝ), R.gluing.Space))
        (c : C(AddCircle ((m + 1 : ℕ) : ℝ), MulAction.orbitRel.Quotient Γ UpperHalfSpace)),
        R.gluing.IsLinkCurve γ a → IsNormalLoop γ p →
        (∀ θ x, c θ = ⟦x⟧ → R.map (p θ) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint x)) →
        IsParabolicFixedPoint Γ (R.idealization.point (γ 0).1 (a 0)) ∨ c.Nullhomotopic →
          FurtherNotions.linkLogParam R.gluing R.sign F γ a = 0 := by
  refine and_congr_right fun _ => forall₂_congr fun m γ => forall_congr' fun a =>
    ⟨fun h p c ha hp hc h' => h ha (h'.imp_right (liftsToLoop_iff_nullhomotopic hp hc).2),
      fun h ha h' => ?_⟩
  obtain ⟨p, hp⟩ := (isNormalPath_iff_exists_loop γ).1 ha.1
  obtain ⟨c, hc, hcγ⟩ := exists_nullhomotopic_iff_liftsToLoop hp
  exact h p c ha hp (fun θ x => (hc θ x).1) (h'.imp_right hcγ.2)

/-- **Closed paths in an added solid torus.**  For a solid torus `V` in `M = H³/Γ` that is not
null-homotopic in `M`, as when its core is a closed geodesic, a closed path in it is null-homotopic
in the solid torus if and only if it is null-homotopic in `M`. -/
theorem nullhomotopic_solidTorus_iff (R : DegreeOneTriangulation Γ)
    {V : C(Circle × closedBall (0 : ℂ) 1, MulAction.orbitRel.Quotient Γ UpperHalfSpace)}
    (hV : ¬ V.Nullhomotopic) {T : ℝ} (hT : T ≠ 0)
    (c : C(AddCircle T, Circle × closedBall (0 : ℂ) 1)) :
    (V.comp c).Nullhomotopic ↔ c.Nullhomotopic := by
  have hΓ := R.idealization.regime
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, Homeomorph.refl _⟩
  let e : C(AddCircle T, Circle) := AddCircle.homeomorphCircle hT
  let e' : C(Circle, AddCircle T) := (AddCircle.homeomorphCircle hT).symm
  have he : e'.comp e = .id _ :=
    ContinuousMap.ext fun θ => (AddCircle.homeomorphCircle hT).symm_apply_apply θ
  refine ⟨fun h => ?_, fun h => h.comp_right V⟩
  have htf (y) (g : FundamentalGroup (MulAction.orbitRel.Quotient Γ UpperHalfSpace) y)
      (hg : IsOfFinOrder g) : g = 1 := by
    obtain ⟨x, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    let f := S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨x, rfl⟩
    have h2 : ((f g).unop : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n = 1 := by
      rw [← Subgroup.coe_pow, ← MulOpposite.unop_pow, ← map_pow, h1, map_one]
      rfl
    refine f.injective (MulOpposite.unop_injective (Subtype.ext ?_))
    rw [map_one]
    exact eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ.le_range hΓ.free (f g).unop.2
      (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h2⟩)
  have h' := (FundamentalGroup.nullhomotopic_comp_solidTorus_iff htf hV (c.comp e')).1
    (h.comp_left e')
  have := h'.comp_left e
  rwa [ContinuousMap.comp_assoc, he, ContinuousMap.comp_id] at this

end Hyperbolic.DegreeOneTriangulation
