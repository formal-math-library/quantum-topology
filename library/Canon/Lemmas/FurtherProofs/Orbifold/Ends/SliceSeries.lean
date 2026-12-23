/-
Series of smooth perturbations on the slices of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.FamilySeries

/-!
# Series of perturbations on the slices

Smooth perturbations whose bounds of each order are summable can be added up term by term, and the
sum is a smooth perturbation.

## Main definition

* `FurtherProofs.Orbifold.SliceField.series`: series of fields.

## Main results

* `FurtherProofs.Orbifold.SliceField.isBound_series`: the bounds of a series.
* `FurtherProofs.Orbifold.SliceField.isSmoothTerm_series`: series of smooth fields.
* `FurtherProofs.Orbifold.SliceTerm.exists_tsum`: series of perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

private theorem enorm_le_tsum {V : Type*} [NormedAddCommGroup V] {v : ℕ → V} {s : V}
    (h : HasSum v s) {c : ℕ → ℝ≥0∞} (hc : ∀ i, ‖v i‖ₑ ≤ c i) : ‖s‖ₑ ≤ ∑' i, c i :=
  h.tsum_eq ▸ enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hc)

private theorem tsum_mul_le (x y : ℕ → ℝ≥0∞) : ∑' i, x i * y i ≤ (∑' i, x i) * ∑' i, y i := by
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ENNReal.le_tsum i)

private theorem re_tsum_eq_zero {v : ℕ → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : Summable v) (i : Fin 3)
    (h : ∀ j, (v j i).re = 0) : ((∑' j, v j) i).re = 0 := by
  have h1 (p : ℍ[ℝ]) : innerSL ℝ (1 : ℍ[ℝ]) p = p.re := by simp [Quaternion.inner_def]
  refine (h1 _).symm.trans (((innerSL ℝ 1 ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasSum
    hv.hasSum).unique ?_)
  simp [h1, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The derivatives of a path are bounded in bounded times. -/
private theorem exists_orderSize_path_le [I.Boundaryless] [CompactSpace N]
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) (m : ℕ) {J : Set ℝ}
    (hJ : IsCompact J) : ∃ S : ℝ≥0, ∀ t ∈ J, ∀ y,
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, y) ≤ S :=
  let ⟨S, hS⟩ := hA.isSmooth.exists_orderSize_le_of_isCompact (hJ.prod isCompact_univ) m
  ⟨S, fun t ht y => hS (t, y) ⟨ht, mem_univ y⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

namespace SliceField

/-- The averages of a bounded function. -/
theorem majorant_le (P : SliceField F) {f : N → ℝ≥0∞} {S : ℝ≥0} (hf : ∀ y, f y ≤ S) (x : N) :
    P.majorant.toFun f x ≤ P.bound * S := by
  refine (P.majorant.mono (h := fun _ => S * 1) (fun y => by simpa using hf y) x).trans ?_
  rw [P.majorant.smul S measurable_const]
  exact (mul_le_mul' le_rfl (P.majorant_one_le x)).trans_eq (mul_comm _ _)

variable {Q : ℕ → SliceField F}
  (h : ∀ m, ∃ C : ℕ → ℝ≥0, Summable C ∧ ∀ i, (Q i).IsBound m (C i))
include h

private theorem summable_bound : Summable fun i => (Q i).bound :=
  let ⟨_, hC, hle⟩ := h 0
  NNReal.summable_of_le (fun i => (hle i).bound_le) hC

private theorem summable_majorant : Summable fun i => (Q i).majorant.bound :=
  let ⟨_, hC, hle⟩ := h 0
  NNReal.summable_of_le (fun i => (hle i).majorant_bound_le) hC

private theorem majorant_le_tsum {f : N → ℝ≥0∞} {S : ℝ≥0} (hf : ∀ y, f y ≤ S) (i : ℕ) (x : N) :
    (Q i).majorant.toFun f x ≤ ((∑' i, (Q i).bound) * S : ℝ≥0) :=
  ((Q i).majorant_le hf x).trans (by
    rw [ENNReal.coe_mul]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 ((summable_bound h).le_tsum i fun _ _ => zero_le))
      le_rfl)

/-- The derivatives of the terms along paths with bounded derivatives. -/
private theorem exists_orderSize_toFun_le (m : ℕ) (S : ℝ≥0) : ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
    ∀ (i : ℕ) (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ), F.IsConnectionPath A →
      (∀ y, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, y) ≤ S) → ∀ x,
        F.forms.cylinder.orderSize m (fun p => (Q i).toFun (A p.1) p.2) (t, x) ≤ c i := by
  obtain ⟨C, hC, hle⟩ := h m
  set R : ℝ≥0 := 1 + (∑' i, (Q i).bound) * S
  refine ⟨fun i => (C i * R ^ m : ℝ≥0), ENNReal.tsum_coe_ne_top_iff_summable.2
    (hC.mul_right _), fun i A t hA hS x => ?_⟩
  refine ((hle i).orderSize_le t x hA (R := R) le_self_add fun j h1 hj => ?_).trans_eq
    (by simp)
  refine (majorant_le_tsum h (fun y => (MetricBundle.orderSize_le_orderSize hj).trans (hS y))
    i x).trans ?_
  exact_mod_cast (le_add_self (a := (∑' i, (Q i).bound) * S) (b := 1)).trans
    (le_self_pow₀ (a := R) le_self_add (by omega))

private theorem exists_orderSize_deriv_le (m : ℕ) (S S' : ℝ≥0) : ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
    ∀ (i : ℕ) (A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ), F.IsConnectionPath A →
      F.IsConnectionPath a →
      (∀ y, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, y) ≤ S) →
      (∀ y, F.forms.cylinder.orderSize m (fun p => a p.1 p.2) (t, y) ≤ S') → ∀ x,
        F.forms.cylinder.orderSize m (fun p => (Q i).deriv (A p.1) (a p.1) p.2) (t, x) ≤ c i := by
  obtain ⟨C, hC, hle⟩ := h m
  set b : ℝ≥0 := ∑' i, (Q i).bound
  set R : ℝ≥0 := 1 + b * S
  refine ⟨fun i => (C i * (b * S') * R ^ m : ℝ≥0), ENNReal.tsum_coe_ne_top_iff_summable.2
    ((hC.mul_right _).mul_right _), fun i A a t hA ha hS hS' x => ?_⟩
  refine ((hle i).orderSize_deriv_le t x hA ha (R := R) (B := b * S') le_self_add
    (fun j h1 hj => ?_) fun j hj => ?_).trans_eq (by simp)
  · refine (majorant_le_tsum h (fun y => (MetricBundle.orderSize_le_orderSize hj).trans (hS y))
      i x).trans ?_
    exact_mod_cast (le_add_self (a := b * S) (b := 1)).trans
      (le_self_pow₀ (a := R) le_self_add (by omega))
  · refine (majorant_le_tsum h (fun y => (MetricBundle.orderSize_le_orderSize hj).trans (hS' y))
      i x).trans ?_
    exact_mod_cast le_mul_of_one_le_right' (a := b * S') (one_le_pow₀ (le_self_add (a := 1)
      (b := b * S)))

variable [I.Boundaryless] [CompactSpace N] {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

private theorem exists_orderSize_path_toFun_le {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (m : ℕ) (K : Set (ℝ × N)) (hK : IsCompact K) :
    ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i, ∀ p ∈ K,
      F.forms.cylinder.orderSize m (fun p => (Q i).toFun (A p.1) p.2) p ≤ c i := by
  obtain ⟨S, hS⟩ := exists_orderSize_path_le hA m (hK.image continuous_fst)
  obtain ⟨c, hc, hle⟩ := exists_orderSize_toFun_le h m S
  exact ⟨c, hc, fun i p hp => hle i A p.1 hA (hS p.1 (mem_image_of_mem _ hp)) p.2⟩

private theorem exists_orderSize_path_deriv_le {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) (m : ℕ) (K : Set (ℝ × N))
    (hK : IsCompact K) : ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧ ∀ i, ∀ p ∈ K,
      F.forms.cylinder.orderSize m (fun p => (Q i).deriv (A p.1) (a p.1) p.2) p ≤ c i := by
  obtain ⟨S, hS⟩ := exists_orderSize_path_le hA m (hK.image continuous_fst)
  obtain ⟨S', hS'⟩ := exists_orderSize_path_le ha m (hK.image continuous_fst)
  obtain ⟨c, hc, hle⟩ := exists_orderSize_deriv_le h m S S'
  exact ⟨c, hc, fun i p hp => hle i A a p.1 hA ha (hS p.1 (mem_image_of_mem _ hp))
    (hS' p.1 (mem_image_of_mem _ hp)) p.2⟩

omit [CompactSpace N] [I.Boundaryless] in
theorem summable_toFun (hA : F.IsConnection A) (x : N) : Summable fun i => (Q i).toFun A x :=
  .of_norm_bounded (NNReal.summable_coe.2 (summable_bound h)) fun i =>
    enorm_le_coe.1 ((Q i).enorm_le x hA)

theorem summable_deriv (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    Summable fun i => (Q i).deriv A a x := by
  obtain ⟨S, hS⟩ := exists_orderSize_path_le ha.path 0 (isCompact_singleton (x := 0))
  refine .of_norm_bounded (NNReal.summable_coe.2 ((summable_bound h).mul_right S)) fun i =>
    enorm_le_coe.1 (((Q i).enorm_deriv_le x hA ha).trans ?_)
  rw [ENNReal.coe_mul]
  exact (Q i).majorant_le (hS 0 rfl) x

private theorem hasDerivAt_tsum_toFun {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (t : ℝ) (x : N) :
    HasDerivAt (fun s => ∑' i, (Q i).toFun (A s) x)
      (∑' i, (Q i).deriv (A t) (fun y => _root_.deriv (fun s => A s y) t) x) t := by
  obtain ⟨S, hS⟩ := exists_orderSize_path_le hA.velocity 0 (isCompact_closedBall t 1)
  have h1 (i : ℕ) (s : ℝ) (hs : s ∈ Metric.ball t 1) :
      ‖(Q i).deriv (A s) (fun y => _root_.deriv (fun s => A s y) s) x‖₊ ≤ (Q i).bound * S := by
    rw [← enorm_le_coe, ENNReal.coe_mul]
    exact ((Q i).enorm_deriv_le x (hA.isConnection s) (hA.velocity.isConnection s)).trans
      ((Q i).majorant_le (hS s (Metric.ball_subset_closedBall hs)) x)
  exact hasDerivAt_tsum_of_isPreconnected (NNReal.summable_coe.2 ((summable_bound h).mul_right S))
    Metric.isOpen_ball (convex_ball t 1).isPreconnected (fun i s _ => (Q i).hasDerivAt s x hA) h1
      (Metric.mem_ball_self one_pos) (summable_toFun h (hA.isConnection t) x)
        (Metric.mem_ball_self one_pos)

section Bound

variable {m : ℕ} {C : ℕ → ℝ≥0} (hC : Summable C) (hle : ∀ i, (Q i).IsBound m (C i))
include hC hle

private theorem orderSize_tsum_toFun_le {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N)
    {R : ℝ≥0} (hA : F.IsConnectionPath A) (hR : 1 ≤ R)
    (h1 : ∀ j, 1 ≤ j → j ≤ m → ∑' i, (Q i).majorant.toFun
      (fun y => F.forms.cylinder.orderSize j (fun p => A p.1 p.2) (t, y)) x ≤ R ^ j) :
    F.forms.cylinder.orderSize m (fun p => ∑' i, (Q i).toFun (A p.1) p.2) (t, x) ≤
      (∑' i, C i : ℝ≥0) * R ^ m := by
  refine (MetricBundle.orderSize_tsum_le (fun i => ((Q i).isConnectionPath hA).isSmooth)
    (exists_orderSize_path_toFun_le h hA) m (t, x)).trans ?_
  rw [ENNReal.coe_tsum hC, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun i => (hle i).orderSize_le t x hA hR fun j h2 hj =>
    (ENNReal.le_tsum i).trans (h1 j h2 hj)

private theorem orderSize_tsum_deriv_le {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (t : ℝ) (x : N)
    {R B : ℝ≥0} (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) (hR : 1 ≤ R)
    (h1 : ∀ j, 1 ≤ j → j ≤ m → ∑' i, (Q i).majorant.toFun
      (fun y => F.forms.cylinder.orderSize j (fun p => A p.1 p.2) (t, y)) x ≤ R ^ j)
    (h2 : ∀ j ≤ m, ∑' i, (Q i).majorant.toFun
      (fun y => F.forms.cylinder.orderSize j (fun p => a p.1 p.2) (t, y)) x ≤ B * R ^ j) :
    F.forms.cylinder.orderSize m (fun p => ∑' i, (Q i).deriv (A p.1) (a p.1) p.2) (t, x) ≤
      (∑' i, C i : ℝ≥0) * B * R ^ m := by
  refine (MetricBundle.orderSize_tsum_le (fun i => ((Q i).isConnectionPath_deriv hA ha).isSmooth)
    (exists_orderSize_path_deriv_le h hA ha) m (t, x)).trans ?_
  rw [ENNReal.coe_tsum hC, mul_assoc, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun i => ((hle i).orderSize_deriv_le t x hA ha hR (fun j h3 hj =>
    (ENNReal.le_tsum i).trans (h1 j h3 hj)) fun j hj =>
      (ENNReal.le_tsum i).trans (h2 j hj)).trans_eq (mul_assoc _ _ _)

end Bound

/-- **Series of fields.** -/
def series : SliceField F where
  toFun A x := ∑' i, (Q i).toFun A x
  deriv A a x := ∑' i, (Q i).deriv A a x
  majorant := .series (fun i => (Q i).majorant) (summable_majorant h)
  bound := ∑' i, (Q i).bound
  isConnectionPath {A} hA := ⟨MetricBundle.isSmooth_tsum
    (fun i => ((Q i).isConnectionPath hA).isSmooth) (exists_orderSize_path_toFun_le h hA),
      fun t x i => re_tsum_eq_zero (summable_toFun h (hA.isConnection t) x) i fun j =>
        ((Q j).isConnectionPath hA).re_eq_zero t x i⟩
  isConnectionPath_deriv {A a} hA ha := ⟨MetricBundle.isSmooth_tsum
    (fun i => ((Q i).isConnectionPath_deriv hA ha).isSmooth)
      (exists_orderSize_path_deriv_le h hA ha), fun t x i => re_tsum_eq_zero
        (summable_deriv h (hA.isConnection t) (ha.isConnection t) x) i fun j =>
          ((Q j).isConnectionPath_deriv hA ha).re_eq_zero t x i⟩
  hasDerivAt t x hA := hasDerivAt_tsum_toFun h hA t x
  deriv_add hA ha hb := funext fun x => by
    refine (summable_deriv h hA (ha.add hb) x).hasSum.unique ?_
    simp only [(Q _).deriv_add hA ha hb]
    exact (summable_deriv h hA ha x).hasSum.add (summable_deriv h hA hb x).hasSum
  deriv_smul c hA ha := funext fun x => by
    refine (summable_deriv h hA (ha.const_smul c) x).hasSum.unique ?_
    simp only [(Q _).deriv_smul c hA ha]
    exact (summable_deriv h hA ha x).hasSum.const_smul c
  enorm_le x hA := by
    rw [ENNReal.coe_tsum (summable_bound h)]
    exact enorm_le_tsum (summable_toFun h hA x).hasSum fun i => (Q i).enorm_le x hA
  enorm_mul_sub_le {A B f} x hA hB hf := by
    let l : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ]
        PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
      { toFun := fun p => WithLp.toLp 2 fun i => f x * p.1 i - p.2 i * f x
        map_add' := fun p q => by
          ext i : 1
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
          noncomm_ring
        map_smul' := fun c p => by
          ext i : 1
          simp [smul_sub] }
    exact enorm_le_tsum (l.toContinuousLinearMap.hasSum ((summable_toFun h hB x).hasSum.prodMk
      (summable_toFun h hA x).hasSum)) fun i => (Q i).enorm_mul_sub_le x hA hB hf
  enorm_deriv_le x hA ha :=
    enorm_le_tsum (summable_deriv h hA ha x).hasSum fun i => (Q i).enorm_deriv_le x hA ha
  enorm_deriv_sub_le {A a b} x hA ha hb := (enorm_le_tsum ((summable_deriv h (hA.add hb) ha
    x).hasSum.sub (summable_deriv h hA ha x).hasSum) fun i =>
      (Q i).enorm_deriv_sub_le x hA ha hb).trans (tsum_mul_le _ _)
  enorm_secondDifference_le {A a b d} x hA ha hb hd := by
    refine (enorm_le_tsum ((((summable_deriv h ((hA.add hb).add hd) ha x).hasSum.sub
      (summable_deriv h (hA.add hb) ha x).hasSum).sub (summable_deriv h (hA.add hd) ha
        x).hasSum).add (summable_deriv h hA ha x).hasSum) fun i =>
          (Q i).enorm_secondDifference_le x hA ha hb hd).trans ?_
    exact (tsum_mul_le _ _).trans (mul_le_mul' (tsum_mul_le _ _) le_rfl)
  measurable_majorant hf := Measurable.tsum fun i => (Q i).measurable_majorant hf
  majorant_one_le x := by
    rw [ENNReal.coe_tsum (summable_bound h)]
    exact ENNReal.tsum_le_tsum fun i => (Q i).majorant_one_le x
  eLpNorm_six_le {a} ha := by
    have h3 : Measurable fun p => ‖a p‖ₑ := (ha.1.continuous_orderSize 0).measurable
    refine (PropertyP.eLpNorm_tsum_le (fun i => (Q i).measurable_majorant h3)
      (by norm_num)).trans ?_
    rw [ENNReal.coe_tsum (summable_bound h), ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (Q i).eLpNorm_six_le ha
  orderSize_le m :=
    let ⟨C, hC, hle⟩ := h m
    ⟨∑' i, C i, fun _ t x _ hA hR h1 => orderSize_tsum_toFun_le h hC hle t x hA hR h1⟩
  orderSize_deriv_le m :=
    let ⟨C, hC, hle⟩ := h m
    ⟨∑' i, C i, fun _ _ t x _ _ hA ha hR h1 h2 =>
      orderSize_tsum_deriv_le h hC hle t x hA ha hR h1 h2⟩

/-- The derivatives along a line. -/
private theorem exists_iteratedDeriv_le (hA : F.IsConnection A) (ha : F.IsConnection a) (m : ℕ) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ i s x,
      ‖iteratedDeriv m (fun s : ℝ => (Q i).toFun (A + s • a) x) s‖ ≤ c i := by
  rcases m with _ | m
  · refine ⟨fun i => (Q i).bound, NNReal.summable_coe.2 (summable_bound h), fun i s x => ?_⟩
    rw [iteratedDeriv_zero]
    exact enorm_le_coe.1 ((Q i).enorm_le x ((hA.line ha).isConnection s))
  · obtain ⟨C, hC, hle⟩ := h m
    obtain ⟨S, hS⟩ := exists_orderSize_path_le ha.path 0 (isCompact_singleton (x := 0))
    refine ⟨fun i => (C i * ((∑' i, (Q i).bound) * S) ^ (m + 1) : ℝ≥0),
      NNReal.summable_coe.2 (hC.mul_right _), fun i s x => ?_⟩
    have h1 := (hle i).iteratedDeriv_le x ((hA.line ha).isConnection s) ha
    have h2 := congrFun (iteratedDeriv_comp_const_add (m + 1)
      (fun s : ℝ => (Q i).toFun (A + s • a) x) s) 0
    simp only [add_smul, ← add_assoc, add_zero] at h2
    rw [h2] at h1
    refine enorm_le_coe.1 (h1.trans ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (majorant_le_tsum h (hS 0 rfl) i x) _)

section Smooth

variable (hQ : ∀ i, (Q i).IsSmoothTerm)
include hQ

private theorem isSmoothFamily_series {d : ℕ} {A : (Fin d → ℝ) → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.forms.IsSmoothFamily univ A) (hA' : ∀ c, F.IsConnection (A c)) :
    F.forms.IsSmoothFamily univ fun c x => ∑' i, (Q i).toFun (A c) x := by
  refine MetricBundle.isSmoothFamily_tsum (fun i => (hQ i).isSmoothFamily hA hA')
    fun m K r _ => ?_
  obtain ⟨S, hS⟩ := hA.exists_orderSize_line_le m r
  obtain ⟨c, hc, hle⟩ := exists_orderSize_toFun_le h m S
  exact ⟨c, hc, fun i p v hp hv x _ => hle i (fun t => A (p + t • v)) 0
    ⟨hA.isSmooth_line p v, fun t => (hA' _).2⟩ (hS p v hp hv) x⟩

private theorem hasSum_iteratedDeriv_line (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N)
    (m : ℕ) : HasSum (fun i => iteratedDeriv m (fun s : ℝ => (Q i).toFun (A + s • a) x) 0)
      (iteratedDeriv m (fun s : ℝ => ∑' i, (Q i).toFun (A + s • a) x) 0) :=
  hasSum_iteratedDeriv (fun i => (hQ i).contDiff_line hA.path ha.path 0 x) (fun m =>
    let ⟨c, hc, hle⟩ := exists_iteratedDeriv_le h hA ha m
    ⟨c, hc, fun i s => hle i s x⟩) m 0

variable {m : ℕ} {C : ℕ → ℝ≥0} (hC : Summable C) (hle : ∀ i, (Q i).IsBound m (C i))
include hC hle

private theorem hasSum_gradient_iteratedDeriv {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) (t : ℝ) (x : N) :
    HasSum (fun i => F.forms.cylinder.gradient (fun p : ℝ × N =>
        iteratedDeriv (m + 1) (fun s : ℝ => (Q i).toFun (A p.1 + s • a p.1) p.2) 0) (t, x))
      (F.forms.cylinder.gradient (fun p : ℝ × N =>
        iteratedDeriv (m + 1) (fun s : ℝ => ∑' i, (Q i).toFun (A p.1 + s • a p.1) p.2) 0)
          (t, x)) := by
  simp only [← (hasSum_iteratedDeriv_line h hQ (hA.isConnection _) (ha.isConnection _) _
    (m + 1)).tsum_eq]
  obtain ⟨S, hS⟩ := exists_orderSize_path_le hA 1 (isCompact_closedBall t 1)
  obtain ⟨S', hS'⟩ := exists_orderSize_path_le ha 1 (isCompact_closedBall t 1)
  set b : ℝ≥0 := ∑' i, (Q i).bound
  refine MetricBundle.hasSum_gradient (fun i => (hQ i).isSmooth_iteratedDeriv hA ha (m + 1))
    (c := fun i => (C i * (b * S') ^ (m + 1) +
      C i * (b * S') ^ m * (b * S' + b * S * (b * S')) : ℝ≥0))
    (ENNReal.tsum_coe_ne_top_iff_summable.2 ((hC.mul_right _).add
      ((hC.mul_right _).mul_right _))) ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Metric.closedBall_mem_nhds t one_pos)]
    with p hp i
  have h1 := majorant_le_tsum h (hS p.1 hp) i p.2
  have h2 := majorant_le_tsum h (hS' p.1 hp) i p.2
  have h3 := majorant_le_tsum h (fun y => (F.forms.cylinder.enorm_le_orderSize 1 _ _).trans
    (hS' p.1 hp y)) i p.2
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow] at h1 h2 h3 ⊢
  exact add_le_add (((hle i).iteratedDeriv_le p.2 (hA.isConnection _) (ha.isConnection _)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h3 _))) (((hle i).gradient_iteratedDeriv_le p.1 p.2 hA
      ha).trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h3 _))
        (add_le_add h2 (mul_le_mul' h1 h3))))

/-- **Bounds of series.** -/
theorem isBound_series : (series h).IsBound m (∑' i, C i) where
  majorant_bound_le := (summable_majorant h).tsum_le_tsum (fun i => (hle i).majorant_bound_le) hC
  bound_le := (summable_bound h).tsum_le_tsum (fun i => (hle i).bound_le) hC
  majorant_le p ha := by
    rw [ENNReal.coe_tsum hC, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (hle i).majorant_le p ha
  orderSize_le t x _ hA hR h1 := orderSize_tsum_toFun_le h hC hle t x hA hR h1
  orderSize_deriv_le t x _ _ hA ha hR h1 h2 := orderSize_tsum_deriv_le h hC hle t x hA ha hR h1 h2
  iteratedDeriv_le {A a} x hA ha := by
    refine (enorm_le_tsum (hasSum_iteratedDeriv_line h hQ hA ha x (m + 1)) fun i =>
      (hle i).iteratedDeriv_le x hA ha).trans ?_
    rw [ENNReal.coe_tsum hC, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.le_tsum i) _)
  gradient_iteratedDeriv_le {A a} t x hA ha := by
    refine (enorm_le_tsum (hasSum_gradient_iteratedDeriv h hQ hC hle hA ha t x) fun i =>
      (hle i).gradient_iteratedDeriv_le t x hA ha).trans ?_
    rw [ENNReal.coe_tsum hC, mul_assoc, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun i => (mul_assoc _ _ _).trans_le (mul_le_mul' le_rfl
      (mul_le_mul' (pow_le_pow_left' (ENNReal.le_tsum i) _) (add_le_add (ENNReal.le_tsum i)
        (mul_le_mul' (ENNReal.le_tsum i) (ENNReal.le_tsum i)))))

omit hC hle in
/-- **Series of smooth fields** are smooth. -/
theorem isSmoothTerm_series : (series h).IsSmoothTerm where
  isSmoothFamily hA hA' := isSmoothFamily_series h hQ hA hA'
  exists_iteratedDeriv_le m :=
    let ⟨_, hC, hle⟩ := h m
    ⟨_, fun _ _ x hA ha => (isBound_series h hQ hC hle).iteratedDeriv_le x hA ha⟩
  exists_gradient_iteratedDeriv_le m :=
    let ⟨_, hC, hle⟩ := h m
    ⟨_, fun _ _ t x hA ha => (isBound_series h hQ hC hle).gradient_iteratedDeriv_le t x hA ha⟩
  exists_majorant_le :=
    let ⟨_, hC, hle⟩ := h 0
    ⟨_, fun _ p ha => (isBound_series h hQ hC hle).majorant_le p ha⟩

end Smooth

end SliceField

namespace SliceTerm

variable [I.Boundaryless] [CompactSpace N]

/-- The functions of a series of perturbations along a path. -/
private theorem hasDerivAt_tsum_function {Q : ℕ → SliceTerm F}
    (h : ∀ m, ∃ C : ℕ → ℝ≥0, Summable C ∧ ∀ i, (Q i).IsBound m (C i))
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) (t : ℝ) :
    HasDerivAt (fun s => ∑' i, (Q i).function (A s))
      (∫ x, ⟪∑' i, (Q i).toFun (A t) x, _root_.deriv (fun s => A s x) t⟫ ∂T.volume) t := by
  have : IsFiniteMeasure T.volume := ⟨isCompact_univ.measure_lt_top⟩
  have hb := NNReal.summable_coe.2 (SliceField.summable_bound h)
  obtain ⟨S, hS⟩ := exists_orderSize_path_le hA.velocity 0 (isCompact_closedBall t 1)
  set v : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun s x => _root_.deriv (fun s => A s x) s
  have h1 (i : ℕ) (s : ℝ) (hs : s ∈ Metric.ball t 1) (x : N) :
      ‖⟪(Q i).toFun (A s) x, v s x⟫‖ ≤ (Q i).bound * S :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (enorm_le_coe.1 ((Q i).enorm_le x
      (hA.isConnection s))) (enorm_le_coe.1 (hS s (Metric.ball_subset_closedBall hs) x))
        (norm_nonneg _) (NNReal.coe_nonneg _))
  have hs : Summable fun i => (Q i).bound * S * T.volume.real univ :=
    (hb.mul_right _).mul_right _
  have h2 := hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
    (convex_ball t 1).isPreconnected (fun i s _ => (Q i).hasDerivAt_function s hA)
      (fun i s hs => norm_integral_le_of_norm_le_const (ae_of_all _ (h1 i s hs)))
        (Metric.mem_ball_self one_pos) (.of_norm_bounded hb fun i =>
          (Q i).abs_function_le (hA.isConnection t)) (Metric.mem_ball_self one_pos)
  have h3 := hasSum_integral_of_summable_integral_norm (μ := T.volume)
    (fun i => (Q i).integrable_inner (hA.isConnection t) (hA.velocity.isConnection t))
      (.of_norm_bounded hs fun i => norm_integral_le_of_norm_le_const (ae_of_all _ fun x =>
        (norm_norm _).trans_le (h1 i t (Metric.mem_ball_self one_pos) x)))
  refine h2.congr_deriv (h3.tsum_eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
  have h4 := (SliceField.summable_toFun h (hA.isConnection t) x).hasSum.mapL (innerSL ℝ (v t x))
  simp only [innerSL_apply_apply, real_inner_comm _ (v t x)] at h4
  exact h4.tsum_eq

/-- **Series** of smooth perturbations with summable constants. -/
theorem exists_tsum {Q : ℕ → SliceTerm F} (hQ : ∀ i, (Q i).IsSmoothTerm)
    (h : ∀ m, ∃ C : ℕ → ℝ≥0, Summable C ∧ ∀ i, (Q i).IsBound m (C i)) :
    ∃ W : SliceTerm F, W.IsSmoothTerm ∧
      (∀ m C, Summable C → (∀ i, (Q i).IsBound m (C i)) → W.IsBound m (∑' i, C i)) ∧
      (∀ K : Set N, (∀ i, DependsOn (Q i).majorant.toFun K) → DependsOn W.majorant.toFun K) ∧
      ∀ A, F.IsConnection A → HasSum (fun i => (Q i).function A) (W.function A) ∧
        (∀ x, HasSum (fun i => (Q i).toFun A x) (W.toFun A x)) ∧
        ∀ a, F.IsConnection a → ∀ x, HasSum (fun i => (Q i).deriv A a x) (W.deriv A a x) := by
  have hb := SliceField.summable_bound h
  have hs {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
      Summable fun i => (Q i).function A :=
    .of_norm_bounded (NNReal.summable_coe.2 hb) fun i => (Q i).abs_function_le hA
  refine ⟨{ SliceField.series h with
      function := fun A => ∑' i, (Q i).function A
      abs_function_le := fun {A} hA => ?_
      function_gaugeTransform := fun hA hu =>
        tsum_congr fun i => (Q i).function_gaugeTransform hA hu
      hasDerivAt_function := fun t hA => hasDerivAt_tsum_function h hA t },
    SliceField.isSmoothTerm_series h hQ,
    fun m C hC hle => SliceField.isBound_series h hQ hC hle,
    fun K hK f g hfg => funext fun x => tsum_congr fun i => congrFun (hK i hfg) x,
    fun A hA => ⟨(hs hA).hasSum, fun x => (SliceField.summable_toFun h hA x).hasSum,
      fun a ha x => (SliceField.summable_deriv h hA ha x).hasSum⟩⟩
  exact tsum_of_norm_bounded (f := fun i => (Q i).function A) (NNReal.hasSum_coe.2 hb.hasSum)
    fun i => (Q i).abs_function_le hA

end SliceTerm

end FurtherProofs.Orbifold
