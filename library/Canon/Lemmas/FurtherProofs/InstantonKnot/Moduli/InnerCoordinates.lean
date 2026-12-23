/-
The inner products with given vectors as coordinates of spaces of solutions.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Translates

/-!
# Inner products as coordinates

## Main results

* `FurtherProofs.InstantonKnot.exists_isometry_inner_eq`: coordinates in two orthonormal bases of
  one space differ by a rotation.
* `FurtherProofs.InstantonKnot.innerCoordinates`: the inner products with the vectors `u`.
* `FurtherProofs.InstantonKnot.exists_coordinates_of_isTranslateChart`: coordinates of translates
  are linear up to a rotation, if the coordinates of nearby points are the inner products of their
  difference `D` with a continuous family of vectors.
-/

open scoped ContDiff NNReal ENNReal RealInnerProductSpace Topology
open Set Function Module Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Coordinates in two orthonormal bases** of one space differ by a rotation. -/
theorem exists_isometry_inner_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} {u v : Fin k → V} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (h : Submodule.span ℝ (range u) = Submodule.span ℝ (range v)) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k), ∀ w,
      (WithLp.toLp 2 fun i => ⟪u i, w⟫ : EuclideanSpace ℝ (Fin k)) =
        R (WithLp.toLp 2 fun i => ⟪v i, w⟫) := by
  have key {u : Fin k → V} (hu : Orthonormal ℝ u) {U : Submodule ℝ V}
      (h : Submodule.span ℝ (range u) = U) :
      ∃ b : OrthonormalBasis (Fin k) ℝ U, ∀ i, (b i : V) = u i := by
    subst h
    have h1 : Orthonormal ℝ fun i =>
        (⟨u i, Submodule.subset_span (mem_range_self i)⟩ : Submodule.span ℝ (range u)) := hu
    exact ⟨.mk h1 (Submodule.span_range_subtype_eq_top_iff _ _ |>.2 rfl).ge, fun i => by simp⟩
  obtain ⟨b, hb⟩ := key hu h
  obtain ⟨c, hc⟩ := key hv rfl
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) := b.toBasis.finiteDimensional_of_finite
  have h1 {u : Fin k → V} {b : OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ (range v))}
      (hb : ∀ i, (b i : V) = u i) (w : V) :
      (WithLp.toLp 2 fun i => ⟪u i, w⟫ : EuclideanSpace ℝ (Fin k)) =
        b.repr ((Submodule.span ℝ (range v)).orthogonalProjectionOnto w) := by
    ext i
    rw [b.repr_apply_apply]
    show ⟪u i, w⟫ = _
    rw [← hb, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact ⟨c.repr.symm.trans b.repr, fun w => by rw [h1 hb, h1 hc]; simp⟩

/-- The inner products with the vectors `u`. -/
def innerCoordinates {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
    (u : Fin k → V) : V →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ∑ i, (innerSL ℝ (u i)).smulRight (EuclideanSpace.single i 1)

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

theorem innerCoordinates_apply (u : Fin k → V) (w : V) :
    innerCoordinates u w = WithLp.toLp 2 fun i => ⟪u i, w⟫ := by
  ext j
  simp [innerCoordinates, Finset.sum_apply, Pi.single_apply]

theorem continuous_innerCoordinates : Continuous (innerCoordinates : (Fin k → V) → _) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun u : Fin k → V => innerSL ℝ (u i) :=
    (innerSL ℝ).continuous.comp (continuous_apply i)
  exact ((ContinuousLinearMap.smulRightL ℝ V (EuclideanSpace ℝ (Fin k))).flip
    (EuclideanSpace.single i 1)).continuous.comp h1

theorem eq_zero_of_innerCoordinates {u : Fin k → V} {w : V} (hw : w ∈ Submodule.span ℝ (range u))
    (h : innerCoordinates u w = 0) : w = 0 := by
  rw [innerCoordinates_apply] at h
  suffices h1 : w ∈ (Submodule.span ℝ (range u))ᗮ from inner_self_eq_zero.1 (h1 _ hw)
  rw [Submodule.mem_orthogonal]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    exact congrFun (congrArg WithLp.ofLp h) j
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul a b _ hb => rw [inner_smul_left, hb, mul_zero]

/-- **Coordinates of translates** are linear up to a rotation, if the coordinates of nearby points
are the inner products of their difference `D` with a continuous family of vectors. -/
theorem exists_coordinates_of_isTranslateChart {X F S G : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoEMetricSpace S] [Group G]
    [MulAction G S] {t : X → S → Prop} {z : S} {Ψ : X → F} {U : Set X}
    (h : IsTranslateChart G t z Ψ U) (ht0 : t 0 z) (ht : ∀ x y y', t x y → t x y' → y = y')
    {J : X →L[ℝ] V} (hJ : Injective J) {D : S → S → V}
    (hD : ∀ x x' y y', t x y → t x' y' → D y y' = J (x' - x))
    {c : S → S → EuclideanSpace ℝ (Fin k)} {N : Set S} (hN : N ∈ 𝓝 z) {e : S → Fin k → V}
    (he : ContinuousOn e N) (hc : ∀ y ∈ N, ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
      ∀ y', edist y y' ≠ ⊤ → c y y' = R (innerCoordinates (e y) (D y y')))
    (hker : ∀ v, fderiv ℝ Ψ 0 v = 0 → J v ∈ Submodule.span ℝ (range (e z))) :
    ∃ N ∈ 𝓝 (0 : X), ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousOn q (N ∩ {x | Ψ x = 0}) ∧ (∀ v, fderiv ℝ Ψ 0 v = 0 → q 0 v = 0 → v = 0) ∧
        ∀ x ∈ N, Ψ x = 0 → ∀ y, t x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ x' ∈ N, ∀ y', t x' y' → c y y' = R (q x (x' - x)) := by
  classical
  let r (x : X) : S := if h : ∃ y, t x y then h.choose else z
  have hr {x y} (h : t x y) : r x = y := by
    have h0 : ∃ y, t x y := ⟨y, h⟩
    exact (dif_pos h0).trans (ht x _ _ h0.choose_spec h)
  obtain ⟨B, hB⟩ := h.edist_le
  refine ⟨{x | x ∈ U ∧ ∀ y, t x y → y ∈ N}, inter_mem (h.isOpen.mem_nhds h.zero_mem)
    (h.eventually_mem ht0 hN), fun x => innerCoordinates (e (r x)) ∘L J, ?_, ?_, ?_⟩
  · refine fun x hx => ContinuousWithinAt.clm_comp ?_ continuousWithinAt_const
    have h1 {x} (hx : x ∈ {x | x ∈ U ∧ ∀ y, t x y → y ∈ N} ∩ {x | Ψ x = 0}) :
        t x (r x) ∧ r x ∈ N := by
      obtain ⟨y, hy⟩ := h.exists_of_eq_zero x hx.1.1 hx.2
      rw [hr hy]
      exact ⟨hy, hx.1.2 y hy⟩
    have h2 : LipschitzOnWith B r ({x | x ∈ U ∧ ∀ y, t x y → y ∈ N} ∩ {x | Ψ x = 0}) :=
      fun x hx x' hx' => hB x hx.1.1 x' hx'.1.1 _ _ (h1 hx).1 (h1 hx').1
    exact continuous_innerCoordinates.continuousAt.comp_continuousWithinAt
      ((he _ (h1 hx).2).comp (h2.continuousOn x hx) fun x hx => (h1 hx).2)
  · refine fun v hv hq => hJ ((eq_zero_of_innerCoordinates (hker v hv) ?_).trans (map_zero J).symm)
    rw [← hr ht0]
    exact hq
  · intro x hx hx0 y hy
    obtain ⟨R, hR⟩ := hc y (hx.2 y hy)
    refine ⟨R, fun x' hx' y' hy' => ?_⟩
    have h2 := (hB x hx.1 x' hx'.1 y y' hy hy').trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top x x'))
    rw [hR y' h2.ne, hD x x' y y' hy hy', ContinuousLinearMap.comp_apply, hr hy]

end

end FurtherProofs.InstantonKnot
