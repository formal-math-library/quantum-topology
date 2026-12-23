/-
Two-forms with the same self-dual parts in the metric of another orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuousForms

/-!
# Two-forms with the same self-dual parts

Two-forms on a four-orbifold are compared in the metric of another orbifold, of which an open part
is an open part of the first one.

## Main definition

* `FurtherProofs.Orbifold.HaveSamePartAt T' T j a b x`: the self-dual parts of the pull-backs
  along `j` are the same, up to a positive factor.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormPath.haveSamePartAt`: it is enough to compare
  two-forms of a continuous path on dense sets.
-/

open scoped Manifold Matrix Topology
open Filter Set
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A rotation of the frame keeps the factor between self-dual parts. -/
private theorem selfDual_turn_eq_smul {R A C : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hA : Aᵀ = -A) (hC : Cᵀ = -C) {c : ℝ}
    (h : selfDual C = c • selfDual A) : selfDual (R * C * Rᵀ) = c • selfDual (R * A * Rᵀ) := by
  have h1 := InstantonKnot.fieldForm_turn hR hC
  have h2 : InstantonKnot.fieldForm (WithLp.toLp 2 (c • selfDual A)) =
      c • InstantonKnot.fieldForm (WithLp.toLp 2 (selfDual A)) :=
    map_smul (InstantonKnot.headForm 3 ℝ) c (WithLp.toLp 2 (selfDual A))
  rw [h, h2, WithLp.ofLp_smul, Matrix.mulVec_smul, ← InstantonKnot.fieldForm_turn hR hA] at h1
  exact funext fun i => congrFun h1 i.succ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M']

/-- At the point `x` the pull-backs of the two-forms `a` and `b` along `j` have the same self-dual
part, up to a positive factor. -/
def HaveSamePartAt (T' : MetricFrame I' M' 4) (T : MetricFrame I M 4)
    (j : OpenPartialHomeomorph M' M) (a b : M → Matrix (Fin 4) (Fin 4) ℝ) (x : M') : Prop :=
  ∃ e, IsLift j x e ∧ ∃ c > (0 : ℝ), let B := T'.cover.derivMatrix T.cover e (lift x)
    selfDual (B * b (j x) * Bᵀ) = c • selfDual (B * a (j x) * Bᵀ)

variable [I'.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M' M} {K : Set M} {a : M → Matrix (Fin 4) (Fin 4) ℝ}
  {b : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} {s : ℝ}

/-- The regular points over a dense set are dense. -/
private theorem lift_mem_closure {U R : Set M'} (hU : IsOpen U) (hR : U ⊆ closure R) {x : M'}
    (hx : x ∈ U) : lift x ∈ closure {y : Cover I' M' | y ∈ regular ∧ proj y ∈ U ∩ R} := by
  refine mem_closure_iff.2 fun V hV hxV => ?_
  obtain ⟨y, ⟨hyV, hyU⟩, hy⟩ := dense_regular.inter_open_nonempty (V ∩ proj ⁻¹' U)
    (hV.inter (hU.preimage continuous_proj)) ⟨lift x, hxV, by rwa [mem_preimage, proj_lift]⟩
  obtain ⟨_, ⟨z, ⟨⟨hzV, hzU⟩, hz⟩, rfl⟩, hzR⟩ := mem_closure_iff.1 (hR hyU)
    (proj '' (V ∩ proj ⁻¹' U ∩ regular)) (isOpenMap_proj _ ((hV.inter
      (hU.preimage continuous_proj)).inter isOpen_regular)) ⟨y, ⟨⟨hyV, hyU⟩, hy⟩, rfl⟩
  exact ⟨z, hzV, hz, hzU, hzR⟩

/-- **Comparison on dense sets** of a smooth two-form and one of a continuous path. -/
theorem MetricFrame.IsFormPath.haveSamePartAt (hb : T.IsFormPath K b) (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : T.IsOrientingForm a) (hj : T'.IsPositive T j) {U R : Set M'} (hU : IsOpen U)
    (hUj : U ⊆ j.source) (hR : U ⊆ closure R)
    (h : ∀ x ∈ U ∩ R, HaveSamePartAt T' T j a (b s) x) {x : M'} (hx : x ∈ U) :
    HaveSamePartAt T' T j a (b s) x := by
  obtain ⟨e, he, -⟩ := hj x (hUj hx)
  have hy := he.lift_mem_source
  have hl := T'.cover.mem_source_index (lift x)
  set l := T'.cover.index (lift x)
  -- the self-dual parts of the pull-backs in the gauge
  let v (a : M → Matrix (Fin 4) (Fin 4) ℝ) (y : Cover I' M') : Fin 3 → ℝ :=
    selfDual (T'.cover.turn l y * pullMatrix T' T a e y * (T'.cover.turn l y)ᵀ)
  have hP {b : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} (hb : T.IsFormPath K b) (y : Cover I' M') :
      (pullMatrix T' T (b s) e y)ᵀ = -pullMatrix T' T (b s) e y := by
    simp [pullMatrix, Matrix.transpose_mul, hb.transpose_eq _ hs, Matrix.mul_assoc]
  have hv {b : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} (hb : T.IsFormPath K b) :
      ContinuousWithinAt (v (b s)) regular (lift x) ∧ v (b s) (lift x) ≠ 0 := by
    have h1 : Continuous fun a : Matrix (Fin 4) (Fin 4) ℝ => selfDual a := by
      unfold selfDual
      fun_prop
    exact ⟨h1.continuousAt.comp_continuousWithinAt ((hb.continuousWithinAt_pullMatrix (T' := T') he
      hs hy hl).comp (f := fun y => (s, y)) (by fun_prop) fun y hy => ⟨hs, hy⟩),
      InstantonKnot.selfDual_turn_ne_zero (T'.cover.turn_mem l _) (hP hb _) (selfDual_ne_zero
        (hb.transpose_eq _ hs) (hb.nonneg _ hs) (hb.ne_zero _ hs) (hj.det_pos he hy))⟩
  have ha' := ha.isFormPath K
  have h0 : SameRay ℝ (v a (lift x)) (v (b s) (lift x)) := by
    have := mem_closure_iff_nhdsWithin_neBot.1 (lift_mem_closure (I' := I') hU hR hx)
    have h1 : 𝓝[{y : Cover I' M' | y ∈ regular ∧ proj y ∈ U ∩ R}] lift x ≤ 𝓝[regular] lift x :=
      nhdsWithin_mono _ fun y hy => hy.1
    refine sameRay_iff_norm_smul_eq.2 (tendsto_nhds_unique_of_eventuallyEq
      (((hv ha').1.norm.smul (hv hb).1).mono_left h1)
        (((hv hb).1.norm.smul (hv ha').1).mono_left h1) ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hy)]
      with y ⟨hyr, hyU⟩ hye
    obtain ⟨e', he', c, hc, h2⟩ := h _ hyU
    have h3 (a : M → Matrix (Fin 4) (Fin 4) ℝ) : pullMatrix T' T a e y =
        T'.cover.derivMatrix T.cover e' (lift (proj y)) * a (j (proj y)) *
          (T'.cover.derivMatrix T.cover e' (lift (proj y)))ᵀ := by
      rw [pullMatrix_eq he hye hyr he', pullMatrix, he'.apply_lift, proj_lift]
    have h4 : v (b s) y = c • v a y := selfDual_turn_eq_smul (T'.cover.turn_mem l y) (hP ha' y)
      (hP hb y) (by rw [h3, h3]; exact h2)
    exact sameRay_iff_norm_smul_eq.1 (h4 ▸ SameRay.sameRay_pos_smul_right _ hc)
  obtain ⟨c, hc, h1⟩ := h0.exists_pos_left (hv ha').2 (hv hb).2
  refine ⟨e, he, c, hc, ?_⟩
  set R := T'.cover.turn l (lift x)
  have h2 (P : Matrix (Fin 4) (Fin 4) ℝ) : Rᵀ * (R * P * Rᵀ) * Rᵀᵀ = P := by
    have h3 := InstantonKnot.transpose_mul_of_mem (T'.cover.turn_mem l (lift x))
    rw [Matrix.transpose_transpose, Matrix.mul_assoc R, ← Matrix.mul_assoc, h3, one_mul,
      Matrix.mul_assoc, h3, mul_one]
  have h3 := selfDual_turn_eq_smul (InstantonKnot.transpose_mem (T'.cover.turn_mem l (lift x)))
    (A := R * pullMatrix T' T a e (lift x) * Rᵀ) (C := R * pullMatrix T' T (b s) e (lift x) * Rᵀ)
    (by simp [Matrix.transpose_mul, hP ha', Matrix.mul_assoc])
    (by simp [Matrix.transpose_mul, hP hb, Matrix.mul_assoc]) h1.symm
  rw [h2, h2, pullMatrix, pullMatrix, he.apply_lift, proj_lift] at h3
  exact h3

end FurtherProofs.Orbifold
