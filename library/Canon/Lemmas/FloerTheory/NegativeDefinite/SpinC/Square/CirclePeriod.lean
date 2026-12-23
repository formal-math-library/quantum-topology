/-
Periods of one-cocycles round the origin of the plane.
-/
import Canon.Lemmas.Manifold.Orientation.AnnulusMap
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Periods round the origin

A closed singular one-cochain on a space, pulled back by a map of the punctured plane, has the
same value on the unit circle and on every polygon with vertices in order on the unit circle and
edges shorter than a half turn.  A closed one-cochain has equal values on freely homotopic loops.

## Main definitions

* `FloerTheory.NegativeDefinite.TraceSquare.circlePoint`: the point of a given fraction of a turn.

## Main results

* `FloerTheory.NegativeDefinite.TraceSquare.map_seg_eq_of_homotopy`: free homotopy.
* `FloerTheory.NegativeDefinite.TraceSquare.map_seg_chord`: a chord and its arc.
* `FloerTheory.NegativeDefinite.TraceSquare.map_seg_add_one`: a whole turn from any point.
-/

open Set Metric AlgebraicTopology SingularCochain SingularSimplex CategoryTheory Simplicial Opposite
open scoped RealInnerProductSpace

noncomputable section

namespace FloerTheory.NegativeDefinite.TraceSquare

/-- The point of the unit circle after `t` turns in the positive sense. -/
def circlePoint (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Manifold.anglePoint (EuclideanSpace.single 0 (2 * Real.pi * t))

theorem coe_circlePoint (t : ℝ) : (circlePoint t : EuclideanSpace ℝ (Fin 2)) =
    !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  simp [circlePoint, Manifold.anglePoint]

theorem continuous_circlePoint : Continuous circlePoint := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa [Function.comp_def] using
      Real.continuous_cos.comp (continuous_const.mul (g := fun t : ℝ => t) continuous_id')
  · simpa [Function.comp_def] using
      Real.continuous_sin.comp (continuous_const.mul (g := fun t : ℝ => t) continuous_id')

theorem circlePoint_add_one (t : ℝ) : circlePoint (t + 1) = circlePoint t := by
  refine Subtype.ext ?_
  rw [coe_circlePoint, coe_circlePoint, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

theorem circlePoint_zero : (circlePoint 0 : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
  simp [coe_circlePoint]

theorem inner_circlePoint (s t : ℝ) :
    ⟪(circlePoint s : EuclideanSpace ℝ (Fin 2)), (circlePoint t : EuclideanSpace ℝ (Fin 2))⟫ =
      Real.cos (2 * Real.pi * (s - t)) := by
  rw [coe_circlePoint, coe_circlePoint, mul_sub, Real.cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]
  {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A}

/-- Segments read through maps which agree on them give the same simplex. -/
theorem seg_congr {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] {g : C(E, X)} {g' : C(F, X)} {P Q : E} {P' Q' : F}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g ((1 - s) • P + s • Q) = g' ((1 - s) • P' + s • Q')) :
    seg g P Q = seg g' P' Q' := by
  refine ext_toMap fun z => ?_
  rw [seg, affineSimplex, toMap_ofMap, seg, affineSimplex, toMap_ofMap]
  change g (affine ![P, Q] z) = g' (affine ![P', Q'] z)
  rw [affine_pair, affine_pair]
  exact h _ (coord_one_mem z)

/-- The image of a segment under a map. -/
theorem map_seg_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (g : C(E, X)) (P Q : E) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋1⦌) (seg g P Q) = seg (f.comp g) P Q :=
  ext_toMap fun _ => rfl

variable (hφ : φ ∈ oneCocycles X A)
include hφ

/-- A cocycle changes sign on a segment run backwards. -/
theorem map_seg_swap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) (P Q : E) :
    φ (seg g Q P) = -φ (seg g P Q) := by
  have h := map_seg_add hφ g P Q P
  rw [map_seg_self hφ] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- A segment on which the map is constant has value zero. -/
theorem map_seg_eq_zero_of_const {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) (P Q : E)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g ((1 - s) • P + s • Q) = g P) : φ (seg g P Q) = 0 := by
  rw [seg_congr (g' := g) (P' := P) (Q' := P) fun s hs => by
    rw [h s hs, ← add_smul, sub_add_cancel, one_smul]]
  exact map_seg_self hφ g P

/-- **Free homotopy.**  The two sides of a square, read through a map which agrees on the other
two sides, have the same value. -/
theorem map_seg_eq_of_homotopy (K : C(ℝ × ℝ, X))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = K (s, 1)) :
    φ (seg K (0, 0) (0, 1)) = φ (seg K (1, 0) (1, 1)) := by
  have hside : seg K (0, 1) (1, 1) = seg K ((0, 0) : ℝ × ℝ) (1, 0) := seg_congr fun s hs => by
    simpa using (hK s hs).symm
  have h1 := map_seg_add hφ K (0, 0) (0, 1) (1, 1)
  have h2 := map_seg_add hφ K (0, 0) (1, 0) (1, 1)
  rw [hside, h2, add_comm] at h1
  exact (add_right_cancel h1).symm

/-- Two curves with the same ends in a convex set give the same value. -/
theorem map_seg_eq_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {Cv : Set V} (hC : Convex ℝ Cv) (Φ : C(↥Cv, X))
    (γ₀ γ₁ : C(unitInterval, ↥Cv)) (h0 : γ₀ 0 = γ₁ 0) (h1 : γ₀ 1 = γ₁ 1) :
    φ (seg ((Φ.comp γ₀).comp clampI) 0 1) = φ (seg ((Φ.comp γ₁).comp clampI) 0 1) := by
  let K : C(ℝ × ℝ, X) :=
    ⟨fun q => Φ ⟨(1 - (clampI q.1 : ℝ)) • (γ₀ (clampI q.2) : V) +
        (clampI q.1 : ℝ) • (γ₁ (clampI q.2) : V),
      hC (γ₀ _).2 (γ₁ _).2 (unitInterval.one_minus_nonneg _) (clampI q.1).2.1 (by ring)⟩,
      Φ.continuous.comp (Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp (clampI.continuous.comp
            continuous_fst))).smul (continuous_subtype_val.comp
            (γ₀.continuous.comp (clampI.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp (clampI.continuous.comp continuous_fst)).smul
            (continuous_subtype_val.comp (γ₁.continuous.comp
              (clampI.continuous.comp continuous_snd))))) _)⟩
  have hK : ∀ q : ℝ × ℝ, K q = Φ ⟨(1 - (clampI q.1 : ℝ)) • (γ₀ (clampI q.2) : V) +
      (clampI q.1 : ℝ) • (γ₁ (clampI q.2) : V),
      hC (γ₀ _).2 (γ₁ _).2 (unitInterval.one_minus_nonneg _) (clampI q.1).2.1 (by ring)⟩ :=
    fun q => rfl
  have e0 : seg K ((0, 0) : ℝ × ℝ) (0, 1) = seg ((Φ.comp γ₀).comp clampI) 0 1 :=
    seg_congr fun s _ => by
      rw [hK]
      exact congrArg Φ (Subtype.ext (by simp [clampI_zero]))
  have e1 : seg K ((1, 0) : ℝ × ℝ) (1, 1) = seg ((Φ.comp γ₁).comp clampI) 0 1 :=
    seg_congr fun s _ => by
      rw [hK]
      exact congrArg Φ (Subtype.ext (by simp [clampI_one]))
  -- the two other sides are constant
  have hconst : ∀ j : ℝ, γ₀ (clampI j) = γ₁ (clampI j) →
      φ (seg K ((0, j) : ℝ × ℝ) (1, j)) = 0 := fun j hj => by
    refine map_seg_eq_zero_of_const hφ K _ _ fun s _ => ?_
    rw [hK, hK]
    refine congrArg Φ (Subtype.ext ?_)
    have hsj : (1 - s) * j + s * j = j := by ring
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hsj]
    rw [hj, ← add_smul, ← add_smul, sub_add_cancel, sub_add_cancel]
  have t1 := map_seg_add hφ K (0, 0) (0, 1) (1, 1)
  have t2 := map_seg_add hφ K (0, 0) (1, 0) (1, 1)
  rw [hconst 1 (by rw [clampI_one]; exact h1), e0, add_zero] at t1
  rw [hconst 0 (by rw [clampI_zero]; exact h0), e1, zero_add] at t2
  exact t1.symm.trans t2

/-- A loop in a convex set has value zero. -/
theorem map_seg_eq_zero_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {Cv : Set V} (hC : Convex ℝ Cv) (Φ : C(↥Cv, X))
    (γ : C(unitInterval, ↥Cv)) (hγ : γ 0 = γ 1) :
    φ (seg ((Φ.comp γ).comp clampI) 0 1) = 0 := by
  rw [map_seg_eq_of_convex hφ hC Φ γ (ContinuousMap.const _ (γ 0)) rfl hγ.symm]
  exact map_seg_eq_zero_of_const hφ _ _ _ fun s _ => rfl

/-- **A chord and its arc.**  Let `Φ` be a map of the punctured plane.  A segment read through
`g` as `Φ` on the chord from the turn `t₀` to the turn `t₁`, less than half a turn later, has
the value of the arc. -/
theorem map_seg_chord (Φ : C(↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))), X))
    (L : C(ℝ, X)) (hL : ∀ t, L t = Φ ⟨circlePoint t, ne_zero_of_mem_unit_sphere (circlePoint t)⟩)
    {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hhalf : t₁ < t₀ + 1 / 2)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (g : C(E, X)) (P Q : E)
    (hg : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ∀ hs : (1 - s) • (circlePoint t₀ : EuclideanSpace ℝ (Fin 2)) +
        s • (circlePoint t₁ : EuclideanSpace ℝ (Fin 2)) ∈ ({0}ᶜ : Set _),
      g ((1 - s) • P + s • Q) = Φ ⟨_, hs⟩) :
    φ (seg g P Q) = φ (seg L t₀ t₁) := by
  -- both lie in the half plane of the middle direction
  set e : EuclideanSpace ℝ (Fin 2) :=
    ((circlePoint ((t₀ + t₁) / 2) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      EuclideanSpace ℝ (Fin 2))
  let Cv : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 < innerSL ℝ e w}
  have hC : Convex ℝ Cv := convex_halfSpace_gt (innerSL ℝ e).isLinear 0
  have hsub : Cv ⊆ {0}ᶜ := fun w hw h0 => by
    rw [mem_singleton_iff] at h0
    subst h0
    simp [Cv] at hw
  have harc : ∀ t ∈ Icc t₀ t₁, (circlePoint t : EuclideanSpace ℝ (Fin 2)) ∈ Cv := fun t ht => by
    show 0 < innerSL ℝ e (circlePoint t : EuclideanSpace ℝ (Fin 2))
    rw [innerSL_apply_apply, inner_circlePoint]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  let Φ' : C(↥Cv, X) := Φ.comp ⟨inclusion hsub, continuous_inclusion hsub⟩
  let γ₀ : C(unitInterval, ↥Cv) :=
    ⟨fun s => ⟨(1 - (s : ℝ)) • (circlePoint t₀ : EuclideanSpace ℝ (Fin 2)) +
        (s : ℝ) • (circlePoint t₁ : EuclideanSpace ℝ (Fin 2)),
      hC (harc t₀ ⟨le_rfl, h01⟩) (harc t₁ ⟨h01, le_rfl⟩) (unitInterval.one_minus_nonneg _) s.2.1
        (by ring)⟩,
      Continuous.subtype_mk (((continuous_const.sub continuous_subtype_val).smul
        continuous_const).add (continuous_subtype_val.smul continuous_const)) _⟩
  let γ₁ : C(unitInterval, ↥Cv) :=
    ⟨fun s => ⟨circlePoint ((1 - (s : ℝ)) * t₀ + (s : ℝ) * t₁),
      harc _ ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (continuous_circlePoint.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))) _⟩
  have e0 : seg g P Q = seg ((Φ'.comp γ₀).comp clampI) 0 1 := seg_congr fun s hs => by
    simp only [smul_eq_mul, mul_one, mul_zero, zero_add, ContinuousMap.comp_apply]
    rw [show clampI s = ⟨s, hs⟩ from clampI_coe ⟨s, hs⟩]
    exact hg s hs _
  have e1 : seg L t₀ t₁ = seg ((Φ'.comp γ₁).comp clampI) 0 1 := seg_congr fun s hs => by
    simp only [smul_eq_mul, mul_one, mul_zero, zero_add, ContinuousMap.comp_apply]
    rw [show clampI s = ⟨s, hs⟩ from clampI_coe ⟨s, hs⟩, hL]
    rfl
  rw [e0, e1]
  exact map_seg_eq_of_convex hφ hC Φ' γ₀ γ₁ (Subtype.ext (by simp [γ₀, γ₁]))
    (Subtype.ext (by simp [γ₀, γ₁]))

/-- A whole turn has the same value from every point. -/
theorem map_seg_add_one (L : C(ℝ, X)) (hL : ∀ t, L (t + 1) = L t) (a : ℝ) :
    φ (seg L a (a + 1)) = φ (seg L 0 1) := by
  have hshift : seg L 1 (a + 1) = seg L 0 a := seg_congr fun s _ => by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [show 1 - s + s * (a + 1) = s * a + 1 by ring]
    exact hL _
  rw [map_seg_add hφ L a 1 (a + 1), hshift, add_comm, ← map_seg_add hφ L 0 a 1]

end FloerTheory.NegativeDefinite.TraceSquare

end
