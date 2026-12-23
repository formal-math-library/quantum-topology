/-
Bundles of quaternion algebras which are given by a complex line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# Bundles of lines

A field of complex lines in `ℂ^m` over a manifold is one function, whose values are projections.
With the complex numbers the line makes up a bundle of quaternion algebras.  So on a manifold which
is glued from pieces a bundle is given by functions on the pieces which agree.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLineField I P`: the values of `P` project onto complex lines.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine`: the bundle is that of a line.

## Main results

* `FurtherProofs.InstantonKnot.IsLineField.exists_isOfLine`: each line has a bundle.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_isCovered`: it is unique.
* `FurtherProofs.InstantonKnot.IsLineField.exists_extension`: it is prescribed along pieces.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m m' : ℕ}
  {P : M → Matrix (Fin m) (Fin m) ℂ}

variable (I P) in
/-- A smooth field of complex lines in `ℂ^m`, given by the projections onto them. -/
structure IsLineField : Prop where
  contMDiff (a b : Fin m) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => P x a b
  exists_projectsOnto (x : M) : ∃ s, ProjectsOnto (P x) s

variable [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The bundle consists of the complex numbers and the lines onto which `P` projects: up to the
automorphisms `U x` of the fibres the sum of `z` and the multiple `w` of the unit vector `s x` is
the quaternion `z + w j`. -/
def QuaternionBundle.IsOfLine (F : QuaternionBundle T) (P : M → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : M → Fin m → ℂ), (∀ x p q, U x (p * q) = U x p * U x q) ∧
    (∀ x, ProjectsOnto (P x) (s x)) ∧ F.IsSmooth (fun x => U x (ofPair Complex.I 0)) ∧
      ∀ a, F.IsSmooth fun x => U x (ofPair 0 (conj (s x a)))

namespace IsLineField

variable (h : IsLineField I P)

/-- The gauges on the sets where a column of the projections is not zero. -/
def cover (T : MetricFrame I M n) : FrameCover I M n where
  Index := T.Index × Fin m
  countable_index := have := T.countable_index; inferInstance
  source k := T.source k.1 ∩ {x | P x k.2 k.2 ≠ 0}
  isOpen_source k := (T.isOpen_source k.1).inter
    (isOpen_ne_fun (h.contMDiff k.2 k.2).continuous continuous_const)
  exists_mem_source x := by
    obtain ⟨s, hs⟩ := h.exists_projectsOnto x
    obtain ⟨a, ha⟩ := hs.exists_ne_zero
    exact ⟨(T.index x, a), T.mem_source_index x, ha⟩
  frame k i x := ∑ j, T.turn k.1 x i j • T.frame j x
  isLocalFrameOn k := (T.isLocalFrameOn k.1).mono inter_subset_left
  exists_turn k l x _ _ := ⟨T.turn k.1 x * (T.turn l.1 x)ᵀ,
    mul_mem (T.turn_mem k.1 x) (transpose_mem (T.turn_mem l.1 x)), fun i => by
      rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem l.1 x), mul_one]⟩

omit [IsManifold I ∞ M] in
include h in
theorem contMDiffAt_unitColumn {a : Fin m} {x : M} (ha : P x a a ≠ 0) (b : Fin m) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => unitColumn (P y) a b) x := by
  obtain ⟨s, hs⟩ := h.exists_projectsOnto x
  have h0 : 0 < (P x a a).re := by
    rw [hs.apply_eq, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (hs.ne_zero ha)
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.2.re) (P x b a, P x a a) :=
    (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (√p.2.re)⁻¹ • p.1) (P x b a, P x a a) :=
    ((h1.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').smul contDiffAt_fst
  exact h2.contMDiffAt.comp x
    ((h.contMDiff b a).contMDiffAt.prodMk_space (h.contMDiff a a).contMDiffAt)

include h in
/-- **Each line has a bundle**, over frames of any metric. -/
theorem exists_isOfLine [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (T : MetricFrame I M n) : ∃ (T' : MetricFrame I M n) (F : QuaternionBundle T'),
      T'.IsIsometry T (.refl M) ∧ F.IsOfLine P := by
  obtain ⟨B, hB, hder⟩ := FrameCover.exists_bundleCover (C := h.cover T)
    (g := fun k l x => lineTurn (direction (P x k.2 l.2)))
    (fun k l p x hx => by
      obtain ⟨s, hs⟩ := h.exists_projectsOnto x
      exact (contMDiffAt_lineTurn_direction (h.contMDiff k.2 l.2).contMDiffAt
        (hs.apply_ne_zero hx.1.2 hx.2.2) p).contMDiffWithinAt)
    fun k l e x p hk hl he => by
      obtain ⟨s, hs⟩ := h.exists_projectsOnto x
      rw [lineTurn_lineTurn, hs.direction_apply hk.2 hl.2, hs.direction_apply hl.2 he.2,
        hs.direction_apply hk.2 he.2, mul_assoc, inv_mul_cancel_left]
  refine ⟨_, B.toQuaternionBundle (fun k l x p q => by rw [hB]; exact lineTurn_mul _ p q)
    fun k x v p q => hder (LinearMap.mul ℝ ℍ[ℝ]) (fun k l x p q => lineTurn_mul _ p q) k x v p q,
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ =>
      ⟨T.turn ((h.cover T).first x).1 x, T.turn_mem _ x, fun i => ?_⟩⟩,
    fun _ => .refl ℝ ℍ[ℝ], fun x => unitColumn (P x) ((h.cover T).first x).2, fun _ _ _ => rfl,
    fun x => ?_, ?_, fun a => ?_⟩
  · show mfderiv I I id x _ = _
    rw [mfderiv_id]
    rfl
  · obtain ⟨s, hs⟩ := h.exists_projectsOnto x
    exact hs.projectsOnto_unitColumn ((h.cover T).mem_source_first x).2
  · refine B.isSmooth_glue (s := fun _ _ => ofPair Complex.I 0) (fun k l x _ _ => ?_)
      fun _ => contMDiffOn_const
    rw [hB]
    exact (lineTurn_ofPair _ _ _).trans (by rw [mul_zero])
  · refine B.isSmooth_glue (s := fun k x => ofPair 0 (conj (unitColumn (P x) k.2 a)))
      (fun k l x hk hl => ?_) fun k x hx => ?_
    · obtain ⟨s, hs⟩ := h.exists_projectsOnto x
      rw [hB]
      refine (lineTurn_ofPair _ _ _).trans (congrArg (ofPair 0) ?_)
      rw [hs.direction_apply hk.2 hl.2, hs.unitColumn_eq hk.2, hs.unitColumn_eq hl.2,
        Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, map_mul, Complex.conj_conj,
        Complex.conj_conj]
      linear_combination (direction (s k.2) : ℂ) * conj (s a) * conj_mul_circle (direction (s l.2))
    · exact ((contDiff_ofPair.comp (contDiff_const.prodMk
        Complex.conjCLE.contDiff)).contMDiff.contMDiffAt.comp x
          (h.contMDiffAt_unitColumn hx.2 a)).contMDiffWithinAt

end IsLineField

/-! ### Isomorphisms -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}

/-- A map of bundles is smooth if it carries a smooth orthonormal frame to smooth sections. -/
theorem MetricBundle.contMDiffAt_readMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V} {U : N → V ≃ₗᵢ[ℝ] V}
    {κ : Type*} [Fintype κ] {e : κ → N → V} {f : κ → M → V} {x : N}
    (hj : ContMDiffAt I' I ∞ j x) (he : ∀ i, F'.IsSmoothAt (e i) x)
    (hf : ∀ i, F.IsSmoothAt (f i) (j x)) (hU : ∀ᶠ y in 𝓝 x, ∀ i, U y (e i y) = f i (j y))
    (hsum : ∀ᶠ y in 𝓝 x, ∀ p, ∑ i, ⟪e i y, p⟫ • e i y = p) {k : T.Index} {l : T'.Index}
    (hk : j x ∈ T.source k) (hl : x ∈ T'.source l) :
    ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (F'.readMap F j U k l) x := by
  have h1 (i : κ) : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (fun y =>
      (innerSL ℝ (F'.read l (e i) y)).smulRight (F.read k (f i) (j y))) x := by
    have h2 := (innerSL ℝ).contDiff.contMDiff.contMDiffAt.comp x ((isSmoothAt_iff hl).1 (he i))
    have h3 := ((isSmoothAt_iff hk).1 (hf i)).comp x hj
    exact (ContinuousLinearMap.smulRightL ℝ V
      V).isBoundedBilinearMap.contDiff.contMDiff.contMDiffAt.comp x (h2.prodMk_space h3)
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ => h1 i).congr_of_eventuallyEq ?_
  filter_upwards [hU, hsum] with y hU hsum
  refine ContinuousLinearMap.ext fun p => ?_
  show F.turn k (j y) (U y ((F'.turn l y).symm p)) = _
  conv_lhs => rw [← hsum ((F'.turn l y).symm p)]
  simp only [map_sum, map_smul, hU]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • F.turn k (j y) (f i (j y))) ?_
  rw [← (F'.turn l y).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rfl

section LineFrame

variable {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : M → Circle} {x : M}

/-- A frame of the bundle of a line, for a unit vector `u` of the line. -/
def lineFrame (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (u : M → Circle) (i : Fin 4) (x : M) : ℍ[ℝ] :=
  U x (![1, ofPair Complex.I 0, ofPair 0 (u x), ofPair Complex.I 0 * ofPair 0 (u x)] i)

omit [TopologicalSpace M] in
theorem sum_lineFrame (x : M) (p : ℍ[ℝ]) :
    ∑ i, ⟪lineFrame U u i x, p⟫ • lineFrame U u i x = p := by
  obtain ⟨q, rfl⟩ := (U x).surjective p
  have h := normSq_circle (u x)
  simp only [lineFrame, LinearIsometryEquiv.inner_map_map, ← map_smul, ← map_sum]
  refine congrArg (U x) ?_
  rw [Fin.sum_univ_four]
  ext <;> simp [Quaternion.inner_def]
  · linear_combination q.imJ * h
  · linear_combination q.imK * h

variable (hU : ∀ x p q, U x (p * q) = U x p * U x q)
  (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
include hU

omit [TopologicalSpace M] in
private theorem apply_one (x : M) : U x 1 = 1 := by
  have h := hU x 1 1
  rw [mul_one] at h
  exact (mul_eq_left₀ (by simp)).1 h.symm

include hi

theorem isSmoothAt_lineFrame (hu : F.IsSmoothAt (fun x => U x (ofPair 0 (u x))) x)
    (i : Fin 4) : F.IsSmoothAt (lineFrame U u i) x := by
  have h := hi.isSmoothAt x
  fin_cases i
  · exact (QuaternionBundle.isSmooth_one.isSmoothAt x).congr_of_eventuallyEq
      (.of_forall (apply_one hU))
  · exact h
  · exact hu
  · exact (QuaternionBundle.isSmoothAt_mul h hu).congr_of_eventuallyEq
      (.of_forall fun y => hU y _ _)

/-- Unit vectors of the line may be turned by smooth phases. -/
private theorem isSmoothAt_mul_phase (hu : F.IsSmoothAt (fun x => U x (ofPair 0 (u x))) x)
    {v : M → Circle} (hv : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (v y : ℂ)) x) :
    F.IsSmoothAt (fun x => U x (ofPair 0 ((v * u) x : Circle))) x := by
  have h1 := Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x hv
  have h2 := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x hv
  refine (QuaternionBundle.isSmoothAt_mul (.add (.smul h1 (QuaternionBundle.isSmooth_one.isSmoothAt
    x)) (.smul h2 (hi.isSmoothAt x))) hu).congr_of_eventuallyEq (.of_forall fun y => ?_)
  show U y (ofPair 0 (v y * u y : Circle)) =
    ((v y : ℂ).re • (1 : ℍ[ℝ]) + (v y : ℂ).im • U y (ofPair Complex.I 0)) * U y (ofPair 0 (u y))
  rw [← apply_one hU y, ← map_smul, ← map_smul, ← map_add, ← hU]
  refine congrArg (U y) ?_
  ext <;> simp [Circle.coe_mul]

end LineFrame

section Coordinate

variable {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : M → Fin m → ℂ} {a : Fin m}
  (hs : F.IsSmooth fun x => U x (ofPair 0 (conj (s x a)))) {x : M} (ha : s x a ≠ 0)
include hs ha

omit [TopologicalSpace M] hs ha in
private theorem norm_apply_ofPair (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : M → Fin m → ℂ) (a : Fin m)
    (y : M) : ‖U y (ofPair 0 (conj (s y a)))‖ = ‖s y a‖ := by
  rw [LinearIsometryEquiv.norm_map, norm_ofPair_zero, Complex.norm_conj]

private theorem eventually_ne_zero : ∀ᶠ y in 𝓝 x, s y a ≠ 0 := by
  filter_upwards [(hs.isSmoothAt x).continuousAt_norm.eventually_ne
    ((norm_apply_ofPair U s a x).trans_ne (norm_ne_zero_iff.2 ha))] with y hy
  rwa [norm_apply_ofPair, norm_ne_zero_iff] at hy

/-- A coordinate of the line yields a unit vector. -/
theorem isSmoothAt_coordinate :
    F.IsSmoothAt (fun x => U x (ofPair 0 ((direction (s x a))⁻¹ : Circle))) x := by
  have h2 := hs.isSmoothAt x
  have hn := norm_apply_ofPair U s a
  have h5 : F.read (T.index x) (fun y => U y (ofPair 0 (conj (s y a)))) x ≠ 0 :=
    norm_ne_zero_iff.1 (((F.turn _ x).norm_map _).trans_ne ((hn x).trans_ne
      (norm_ne_zero_iff.2 ha)))
  refine (MetricBundle.IsSmoothAt.smul (((contDiffAt_norm ℝ h5).inv
    (norm_ne_zero_iff.2 h5)).contMDiffAt.comp x h2) h2).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_zero hs ha] with y hy
  have h6 : ‖F.read (T.index x) (fun y => U y (ofPair 0 (conj (s y a)))) y‖ = ‖s y a‖ :=
    ((F.turn _ y).norm_map _).trans (hn y)
  show U y (ofPair 0 ((direction (s y a))⁻¹ : Circle)) = ‖F.read (T.index x) _ y‖⁻¹ • _
  rw [h6, eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hy), ← map_smul, Circle.coe_inv_eq_conj]
  refine congrArg (U y) ?_
  conv_rhs => rw [← norm_mul_direction (s y a)]
  ext <;> simp

end Coordinate

/-- **Isometries of lines** give isomorphisms of the bundles. -/
theorem QuaternionBundle.isCovered_lineTurn {F' : QuaternionBundle T'} {F : QuaternionBundle T}
    {P' : N → Matrix (Fin m') (Fin m') ℂ} {U' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s' : N → Fin m' → ℂ}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : M → Fin m → ℂ}
    (hU' : ∀ x p q, U' x (p * q) = U' x p * U' x q) (hs' : ∀ x, ProjectsOnto (P' x) (s' x))
    (hi' : F'.IsSmooth fun x => U' x (ofPair Complex.I 0))
    (hf' : ∀ a, F'.IsSmooth fun x => U' x (ofPair 0 (conj (s' x a))))
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hs : ∀ x, ProjectsOnto (P x) (s x))
    (hi : F.IsSmooth fun x => U x (ofPair Complex.I 0))
    (hf : ∀ a, F.IsSmooth fun x => U x (ofPair 0 (conj (s x a))))
    (hj : ContMDiffOn I' I ∞ j j.source) {R : N → Matrix (Fin m') (Fin m) ℂ}
    (hR : ∀ a b, ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ (fun x => R x a b) j.source) {c : N → Circle}
    (hc : ∀ x ∈ j.source, ∀ a b, (c x : ℂ) * R x a b = s' x a * conj (s (j x) b)) :
    F'.IsCovered F.toMetricBundle j fun x =>
      (U' x).symm.trans ((lineTurn (c x)).trans (U (j x))) := by
  intro k l x hx hk hl
  have hjx := hj.contMDiffAt (j.open_source.mem_nhds hx)
  obtain ⟨a, ha⟩ := (hs' x).exists_ne_zero
  obtain ⟨b, hb⟩ := (hs (j x)).exists_ne_zero
  replace ha := (hs' x).ne_zero ha
  replace hb := (hs (j x)).ne_zero hb
  have h0 {y : N} (hy : y ∈ j.source) (ha : s' y a ≠ 0) (hb : s (j y) b ≠ 0) : R y a b ≠ 0 :=
    right_ne_zero_of_mul ((hc y hy a b).trans_ne (mul_ne_zero ha ((map_ne_zero _).2 hb)))
  have hd {y : N} (hy : y ∈ j.source) (ha : s' y a ≠ 0) (hb : s (j y) b ≠ 0) :
      c y * (direction (R y a b) * (direction (s' y a))⁻¹) = (direction (s (j y) b))⁻¹ := by
    rw [← mul_assoc, ← direction_circle_mul _ (h0 hy ha hb), hc y hy, direction_mul_conj ha hb,
      mul_comm (direction _), mul_inv_cancel_right]
  refine MetricBundle.contMDiffAt_readMap hjx
    (isSmoothAt_lineFrame hU' hi' (isSmoothAt_mul_phase hU' hi' (isSmoothAt_coordinate (hf' a) ha)
      (v := fun y => direction (R y a b)) ?_))
    (isSmoothAt_lineFrame hU hi (isSmoothAt_coordinate (hf b) hb)) ?_
    (.of_forall fun y p => sum_lineFrame y p) hk hl
  · exact contMDiffAt_coe_direction ((hR a b).contMDiffAt (j.open_source.mem_nhds hx))
      (h0 hx ha hb)
  · filter_upwards [j.open_source.mem_nhds hx, eventually_ne_zero (hf' a) ha,
      hjx.continuousAt.eventually (eventually_ne_zero (hf b) hb)] with y hy ha hb i
    simp only [lineFrame, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    refine congrArg (U (j y)) ?_
    rw [← hd hy ha hb]
    fin_cases i
    · ext <;> simp [lineTurn_apply]
    · simp [lineTurn_ofPair]
    · exact lineTurn_ofPair _ _ _
    · exact (lineTurn_mul _ _ _).trans (by simp [lineTurn_ofPair])

namespace QuaternionBundle.IsOfLine

variable {F' : QuaternionBundle T'} {F : QuaternionBundle T}

/-- **The bundle of a line is unique**: bundles are isomorphic over a partial diffeomorphism if the
lines are so. -/
theorem exists_isCovered_of_mapsLine {P' : N → Matrix (Fin m') (Fin m') ℂ} (h' : F'.IsOfLine P')
    (h : F.IsOfLine P) (hj : ContMDiffOn I' I ∞ j j.source) {R : N → Matrix (Fin m') (Fin m) ℂ}
    (hR : ∀ a b, ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ (fun x => R x a b) j.source)
    (hR' : ∀ x ∈ j.source, MapsLine (R x) (P (j x)) (P' x)) :
    ∃ W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F'.IsCovered F.toMetricBundle j W := by
  obtain ⟨U', s', hU', hs', hi', hf'⟩ := h'
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  have hc (x : N) : ∃ c : Circle, x ∈ j.source →
      ∀ a b, (c : ℂ) * R x a b = s' x a * conj (s (j x) b) := by
    by_cases hx : x ∈ j.source
    · obtain ⟨c, hc⟩ := (hR' x hx).exists_mul_eq (hs (j x)) (hs' x)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose c hc using hc
  refine ⟨fun x => (U' x).symm.trans ((lineTurn (c x)).trans (U (j x))), fun x p q => ?_,
    isCovered_lineTurn hU' hs' hi' hf' hU hs hi hf hj hR hc⟩
  obtain ⟨p, rfl⟩ := (U' x).surjective p
  obtain ⟨q, rfl⟩ := (U' x).surjective q
  rw [← hU']
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, lineTurn_mul,
    hU]

/-- The projections onto the lines are smooth. -/
theorem isLineField (h : F.IsOfLine P) : IsLineField I P := by
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  refine ⟨fun a b => ?_, fun x => ⟨s x, hs x⟩⟩
  have h1 := (hf a).contMDiff_inner (hf b)
  have h2 := (hf a).contMDiff_inner (QuaternionBundle.isSmooth_mul hi (hf b))
  have h3 : (fun x => P x a b) = fun x =>
      ((⟪U x (ofPair 0 (conj (s x a))), U x (ofPair 0 (conj (s x b)))⟫ : ℝ) : ℂ) -
        (⟪U x (ofPair 0 (conj (s x a))),
          U x (ofPair Complex.I 0) * U x (ofPair 0 (conj (s x b)))⟫ : ℝ) * Complex.I := by
    funext x
    rw [← hU, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, (hs x).apply_eq]
    apply Complex.ext <;> simp [Quaternion.inner_def]
    ring
  rw [h3]
  exact (Complex.ofRealCLM.contDiff.comp_contMDiff h1).sub
    (((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).contDiff.comp_contMDiff
      (Complex.ofRealCLM.contDiff.comp_contMDiff h2))

/-- Bundles are isomorphic over a partial diffeomorphism which carries the lines to each other. -/
theorem exists_isCovered {P' : N → Matrix (Fin m) (Fin m) ℂ} (h' : F'.IsOfLine P')
    (h : F.IsOfLine P) (hj : ContMDiffOn I' I ∞ j j.source) (hP : ∀ x ∈ j.source, P' x = P (j x)) :
    ∃ W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, W x (p * q) = W x p * W x q) ∧
      F'.IsCovered F.toMetricBundle j W :=
  h'.exists_isCovered_of_mapsLine h hj (R := P')
    (fun a b => (h'.isLineField.contMDiff a b).contMDiffOn) fun x hx => by
      obtain ⟨s, hs⟩ := h'.isLineField.exists_projectsOnto x
      exact ⟨s, s, hP x hx ▸ hs, hs, hs.apply_eq⟩

/-- Isomorphic bundles belong to the same line. -/
theorem of_isCovered (h : F.IsOfLine P) {W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hW : ∀ x p q, W x (p * q) = W x p * W x q) (hs : j.source = univ) (hj : ContMDiff I' I ∞ j)
    (h' : F'.IsCovered F.toMetricBundle j W) : F'.IsOfLine fun x => P (j x) := by
  obtain ⟨U, s, hU, hP, hi, hf⟩ := h
  have key {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) : F'.IsSmooth fun x => (W x).symm (f (j x)) := by
    intro l x hl
    have hk := T.mem_source_index (j x)
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j W (T.index (j x)) l x) := contDiffAt_map_inverse _
    refine (((h1.comp_contMDiffAt (h' _ l x (hs ▸ mem_univ x) hk hl)).clm_apply
      ((hf.contMDiffAt hk).comp x (hj x))).congr_of_eventuallyEq
        (.of_forall fun y => ?_)).contMDiffWithinAt
    show F'.turn l y ((W y).symm (f (j y))) =
      ContinuousLinearMap.inverse _ (F.turn _ (j y) (f (j y)))
    rw [MetricBundle.readMap, ContinuousLinearMap.inverse_equiv]
    simp
  refine ⟨fun x => (U (j x)).trans (W x).symm, fun x => s (j x), fun x p q => ?_, fun x => hP _,
    key hi, fun a => key (hf a)⟩
  refine (W x).injective ?_
  simp only [LinearIsometryEquiv.trans_apply, hU, hW, LinearIsometryEquiv.apply_symm_apply]

end QuaternionBundle.IsOfLine

/-- **The bundle of a line which is prescribed along pieces**: on an oriented manifold with a line
there are a metric and a bundle which are given ones near closed parts of disjoint open pieces. -/
theorem IsLineField.exists_extension [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [SigmaCompactSpace M] (h : IsLineField I P) (T : MetricFrame I M n) {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)]
    [∀ k, IsManifold I' ∞ (N k)] {T' : ∀ k, MetricFrame I' (N k) n}
    {F' : ∀ k, QuaternionBundle (T' k)} {j : ∀ k, OpenPartialHomeomorph (N k) M}
    (hj : ∀ k, (T' k).IsPositive T (j k))
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target))
    {P' : ∀ k, N k → Matrix (Fin m') (Fin m') ℂ} (h' : ∀ k, (F' k).IsOfLine (P' k))
    {R : ∀ k, N k → Matrix (Fin m') (Fin m) ℂ}
    (hR : ∀ k a b, ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ (fun x => R k x a b) (j k).source)
    (hR' : ∀ k, ∀ x ∈ (j k).source, MapsLine (R k x) (P (j k x)) (P' k x))
    {C : κ → Set M} (hC : ∀ k, IsClosed (C k)) (hCj : ∀ k, C k ⊆ (j k).target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁), T₁.IsPositive T (.refl M) ∧
      F₁.IsOfLine P ∧ ∀ k, ∃ (s : Set (N k)) (hs : IsOpen s),
        C k ⊆ ((j k).restrOpen s hs).target ∧
          (F' k).IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁),
      T₁.IsPositive T (.refl M) ∧ F₁.IsOfLine P ∧ ∀ k ∈ A, ∃ (s : Set (N k)) (hs : IsOpen s),
        C k ⊆ ((j k).restrOpen s hs).target ∧
          (F' k).IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) by
    obtain ⟨T₁, F₁, h1, h2, h3⟩ := H Finset.univ
    exact ⟨T₁, F₁, h1, h2, fun k => h3 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty =>
    obtain ⟨T₀, F₀, hT₀, hF₀⟩ := h.exists_isOfLine T
    exact ⟨T₀, F₀, hT₀.isPositive, hF₀, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨T₀, F₀, hT₀, hF₀, hA⟩ := ih
    obtain ⟨W, hW, hcov⟩ :=
      (h' l).exists_isCovered_of_mapsLine hF₀ (hj l).contMDiffOn (hR l) (hR' l)
    have hj₀ := (hj l).trans hT₀.symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at hj₀
    obtain ⟨T₁, F₁, U₁, s, hs, D, hD, ⟨hT₁, hU₁, hm₁, -⟩, hCs, hDj, hid, hid₀⟩ :=
      QuaternionBundle.exists_extension hj₀ hW hcov (hC l) (hCj l)
    refine ⟨T₁, F₁, ?_, ?_, fun k hk => ?_⟩
    · have h1 := hT₁.trans hT₀
      rwa [OpenPartialHomeomorph.trans_refl] at h1
    · refine hF₀.of_isCovered (j := .refl M) (fun x p q => ?_) rfl contMDiff_id
        (hU₁.symm contMDiff_id.contMDiffOn)
      exact (U₁ x).injective (by simp [hm₁])
    · rcases Finset.mem_cons.1 hk with rfl | hk
      · exact ⟨s, hs, hCs, hid⟩
      · obtain ⟨s', hs', hCs', hid'⟩ := hA k hk
        have hkl : k ≠ l := fun h => hl (h ▸ hk)
        refine ⟨_, ((j k).restrOpen s' hs').isOpen_inter_preimage hD, fun y hy => ⟨hCj k hy,
          ⟨⟨(j k).map_target (hCj k hy), (hCs' hy).2⟩, ?_⟩⟩, (hid'.trans hid₀).of_eqOnSource
            ⟨?_, fun x _ => rfl⟩⟩
        · show j k ((j k).symm y) ∈ D
          rw [(j k).right_inv (hCj k hy)]
          exact hDj fun hy' => disjoint_left.1 (hd hkl) (hCj k hy) hy'
        · exact inter_eq_right.2 fun x hx => hx.1.1

end FurtherProofs.InstantonKnot
