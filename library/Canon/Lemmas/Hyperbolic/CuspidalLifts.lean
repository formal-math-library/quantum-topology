/-
Lifts of a map into the cusp compactification to the enlarged half-space.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology

/-!
# Lifts to the enlarged half-space

Two lifts to hyperbolic space with the parabolic fixed points of one map into the cusp
compactification differ by one element of the group, when a dense preconnected set, such as the
open simplex, is sent into hyperbolic space.

## Main results

* `Hyperbolic.CompleteStructure.exists_translate_eq_of_mk_eq`
* `Hyperbolic.CompleteStructure.exists_translate_eq_of_mk_eq_simplex`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The projection identifies two points exactly when an element of the group moves the second to
the first. -/
theorem proj_eq_iff_exists_apply_eq {p q : UpperHalfSpace} :
    S.proj p = S.proj q ↔ ∃ g ∈ S.Γ, g q = p :=
  eq_comm.trans S.proj_eq_iff_exists_mem

include S in
/-- A space with a complete structure is Hausdorff. -/
theorem t2Space_quotient : T2Space X := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
    properlyDiscontinuousSMul_of_finite_closedBall fun c r =>
      ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun γ hγ => ⟨γ.2, hγ⟩
  exact S.homeomorph.symm.t2Space

/-- A point identified with a point of hyperbolic space is a point of it. -/
theorem exists_ofPoint_eq_of_mk_eq {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {x : UpperHalfSpace} {y : CuspidalHalfSpace Γ}
    (h : CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) = CuspCompactification.mk y) :
    ∃ γ ∈ Γ, CuspidalHalfSpace.ofPoint (γ x) = y := by
  rcases y with y | p
  · obtain ⟨γ, hγ, hx⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff x y).1 h
    exact ⟨γ, hγ, congrArg Sum.inl hx⟩
  · exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint x p h.symm).elim

/-- **Lifts differ by one element of the group.** -/
theorem exists_translate_eq_of_mk_eq (hS : S.IsOriented) {Y : Type*} [TopologicalSpace Y]
    (L L' : C(Y, CuspidalHalfSpace S.Γ)) {V : Set Y} (hV : IsPreconnected V) (hdense : Dense V)
    (hL : MapsTo L V (range CuspidalHalfSpace.ofPoint))
    (h : ∀ y, CuspCompactification.mk (L y) = CuspCompactification.mk (L' y)) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ S.Γ), ∀ y, CuspidalHalfSpace.translate g hg (L y) = L' y := by
  obtain hY | hY := isEmpty_or_nonempty Y
  · exact ⟨1, by rw [map_one]; exact S.Γ.one_mem, isEmptyElim⟩
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hV
  obtain ⟨y₀, hy₀⟩ := hdense.nonempty
  choose f hf using fun y : V => hL y.2
  choose γ hγ hf' using fun y : V =>
    exists_ofPoint_eq_of_mk_eq (hf y ▸ h y.1 : CuspCompactification.mk _ =
      CuspCompactification.mk (L' y.1))
  have hfc : Continuous f := by
    rw [CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.continuous_iff]
    exact (continuous_congr (fun y => hf y)).2 (L.continuous.comp continuous_subtype_val)
  have hfc' : Continuous fun y => γ y (f y) := by
    rw [CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.continuous_iff]
    exact (continuous_congr (fun y => hf' y)).2 (L'.continuous.comp continuous_subtype_val)
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (hS (hγ ⟨y₀, hy₀⟩))
  have hgΓ : moebius g ∈ S.Γ := hg ▸ hγ _
  have heq : (fun y => moebius g (f y)) = fun y => γ y (f y) :=
    S.proj_isCoveringMap.eq_of_comp_eq ((moebius g).continuous.comp hfc) hfc'
      (funext fun y => (S.proj_eq_iff_exists_apply_eq.2 ⟨_, hgΓ, rfl⟩).trans
        (S.proj_eq_iff_exists_apply_eq.2 ⟨_, hγ y, rfl⟩).symm)
      ⟨y₀, hy₀⟩ (by rw [hg])
  refine ⟨g, hgΓ, congrFun (Continuous.ext_on hdense
    ((CuspidalHalfSpace.translate g hgΓ).continuous.comp L.continuous) L'.continuous
    fun y hy => ?_)⟩
  show CuspidalHalfSpace.translate g hgΓ (L y) = L' y
  rw [← hf ⟨y, hy⟩, CuspidalHalfSpace.translate_ofPoint, ← hf' ⟨y, hy⟩]
  exact congrArg _ (congrFun heq ⟨y, hy⟩)

/-- The open simplex is preconnected and dense. -/
theorem isPreconnected_and_dense_interior_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] :
    IsPreconnected {t : stdSimplex ℝ ι | ∀ a, 0 < t a} ∧
      Dense {t : stdSimplex ℝ ι | ∀ a, 0 < t a} := by
  have hconv : Convex ℝ {f : ι → ℝ | f ∈ stdSimplex ℝ ι ∧ ∀ a, 0 < f a} := by
    intro f hf g hg a b ha hb hab
    refine ⟨convex_stdSimplex ℝ ι hf.1 hg.1 ha hb hab, fun i => ?_⟩
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; simp [hab, hg.2 i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf.2 i)) (mul_nonneg hb (hg.2 i).le)
  have himage : Subtype.val '' {t : stdSimplex ℝ ι | ∀ a, 0 < t a} =
      {f : ι → ℝ | f ∈ stdSimplex ℝ ι ∧ ∀ a, 0 < f a} := by
    ext f
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨t.2, ht⟩, fun ⟨h, h'⟩ => ⟨⟨f, h⟩, h', rfl⟩⟩
  refine ⟨IsInducing.subtypeVal.isPreconnected_image.1 (himage ▸ hconv.isPreconnected), ?_⟩
  refine dense_iff_closure_eq.2 (eq_univ_of_forall fun t => ?_)
  let b : stdSimplex ℝ ι := stdSimplex.barycenter
  have hb : ∀ a, 0 < b a := fun a => by
    show (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹
    positivity
  let u : ℕ → stdSimplex ℝ ι := fun n =>
    ⟨(1 - (1 / (n + 1) : ℝ)) • (t : ι → ℝ) + (1 / (n + 1) : ℝ) • (b : ι → ℝ),
      convex_stdSimplex ℝ ι t.2 b.2 (by
        rw [sub_nonneg, div_le_one (Nat.cast_add_one_pos n)]; simp) (by positivity) (by ring)⟩
  refine mem_closure_of_tendsto (f := u) (b := Filter.atTop) ?_ (.of_forall fun n a => ?_)
  · rw [IsInducing.subtypeVal.tendsto_nhds_iff]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h |>.smul
      (tendsto_const_nhds (x := (t : ι → ℝ)))).add (h.smul (tendsto_const_nhds (x := (b : ι → ℝ))))
    simp [u, Function.comp_def] at this ⊢
    exact this
  · show 0 < (1 - (1 / (n + 1) : ℝ)) * t a + (1 / (n + 1) : ℝ) * b a
    refine add_pos_of_nonneg_of_pos (mul_nonneg ?_ (t.2.1 a)) (mul_pos (by positivity) (hb a))
    rw [sub_nonneg, div_le_one (Nat.cast_add_one_pos n)]; simp

/-- **Lifts of a simplex differ by one element of the group** when the open simplex avoids the
parabolic fixed points. -/
theorem exists_translate_eq_of_mk_eq_simplex (hS : S.IsOriented) {ι : Type*} [Fintype ι]
    [Nonempty ι] (L L' : C(stdSimplex ℝ ι, CuspidalHalfSpace S.Γ))
    (hL : ∀ t : stdSimplex ℝ ι, (∀ a, 0 < t a) → L t ∈ range CuspidalHalfSpace.ofPoint)
    (h : ∀ y, CuspCompactification.mk (L y) = CuspCompactification.mk (L' y)) :
    ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ S.Γ), ∀ y, CuspidalHalfSpace.translate g hg (L y) = L' y :=
  S.exists_translate_eq_of_mk_eq hS L L' isPreconnected_and_dense_interior_stdSimplex.1
    isPreconnected_and_dense_interior_stdSimplex.2 hL h

end Hyperbolic.CompleteStructure

end
