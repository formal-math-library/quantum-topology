/-
Sums and multiples of smooth fields.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTerm

/-!
# Sums of smooth fields

Sums and multiples of smooth fields of one-forms that depend on a connection are smooth.

## Main results

* `FurtherProofs.Orbifold.SliceField.IsSmoothTerm.add`,
  `FurtherProofs.Orbifold.SliceField.IsSmoothTerm.smul`: sums and multiples.
* `FurtherProofs.Orbifold.SliceField.IsSmoothTerm.isSmooth_iteratedDeriv`: the derivatives
  along a path of lines are smooth.
* `FurtherProofs.Orbifold.SliceField.IsSmoothTerm.exists_sum`,
  `FurtherProofs.Orbifold.SliceTerm.exists_sum`: finite sums.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}

omit [I.Boundaryless] in
/-- Multiples with a smooth function of the parameter. -/
private theorem isSmoothFamily_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → M → V} {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : F.IsSmoothFamily univ f) :
    F.IsSmoothFamily univ fun p x => φ p • f p x :=
  fun k => ((hφ.contMDiff.comp contMDiff_fst).contMDiffOn.smul (hf k)).congr
    fun _ _ => map_smul _ _ _

omit [I.Boundaryless] in
/-- The derivatives of all orders in the second parameter. -/
theorem MetricBundle.IsSmoothFamily.iteratedDeriv_snd {f : ℝ × ℝ → M → V}
    (hf : F.IsSmoothFamily univ f) (m : ℕ) :
    F.IsSmoothFamily univ fun (z : ℝ × ℝ) x => iteratedDeriv m (fun s => f (z.1, s) x) z.2 := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    refine (ih.fderiv isOpen_univ ((0, 1) : ℝ × ℝ)).congr fun z _ x => ?_
    have h := ((contDiffOn_univ.1 (ih.contDiffOn x)).differentiable (by simp) z).hasFDerivAt
    rw [iteratedDeriv_succ]
    exact (h.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

end Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The majorant of a multiple is at least that of the field. -/
private theorem SliceField.le_majorant_smul (c : ℝ) (P : SliceField F) (f : N → ℝ≥0∞) (x : N) :
    P.majorant.toFun f x ≤ (c • P).majorant.toFun f x :=
  le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 le_self_add)

namespace SliceField.IsSmoothTerm

variable {P Q : SliceField F} {A a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [I.Boundaryless] in
/-- The field along the lines through a path of connections. -/
theorem isSmoothFamily_line (hP : P.IsSmoothTerm) (hA : F.IsConnectionPath A)
    (ha : F.IsConnectionPath a) :
    F.forms.IsSmoothFamily univ fun z : ℝ × ℝ => P.toFun (A z.1 + z.2 • a z.1) := by
  have h (b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hb : F.IsConnectionPath b) :
      F.forms.IsSmoothFamily univ fun c : Fin 2 → ℝ => b (c 0) :=
    MetricBundle.IsSmoothFamily.comp_param (U := univ)
      (fun k => (hb.isSmooth k).mono fun z hz => hz.2) (contDiff_apply ℝ ℝ 0).contDiffOn
        (mapsTo_univ _ _)
  have h1 := isSmoothFamily_smul (contDiff_apply ℝ ℝ 1) (h a ha)
  exact (hP.isSmoothFamily ((h A hA).add h1) fun c =>
    ((hA.isConnection _).line (ha.isConnection _)).isConnection (c 1)).comp_param
      (φ := fun z : ℝ × ℝ => ![z.1, z.2]) (contDiff_pi.2 fun i => by
        fin_cases i
        exacts [contDiff_fst, contDiff_snd]).contDiffOn (mapsTo_univ _ _)

omit [I.Boundaryless] in
/-- The derivatives along lines at a point. -/
theorem contDiff_line (hP : P.IsSmoothTerm) (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a)
    (t : ℝ) (x : N) : ContDiff ℝ ∞ fun s : ℝ => P.toFun (A t + s • a t) x :=
  (contDiffOn_univ.1 ((hP.isSmoothFamily_line hA ha).contDiffOn x)).comp (contDiff_prodMk_right t)

omit [I.Boundaryless] in
/-- **The derivatives along a path of lines** are smooth. -/
theorem isSmooth_iteratedDeriv (hP : P.IsSmoothTerm) (hA : F.IsConnectionPath A)
    (ha : F.IsConnectionPath a) (m : ℕ) : F.forms.cylinder.IsSmooth fun p : ℝ × N =>
      iteratedDeriv m (fun s : ℝ => P.toFun (A p.1 + s • a p.1) p.2) 0 :=
  fun k => ((((hP.isSmoothFamily_line hA ha).iteratedDeriv_snd m).comp_param
    (φ := fun t : ℝ => (t, (0 : ℝ))) (contDiff_prodMk_left 0).contDiffOn
      (mapsTo_univ _ _)) k).mono fun _ hz => ⟨mem_univ _, hz⟩

omit [I.Boundaryless] in
theorem zero : (0 : SliceField F).IsSmoothTerm where
  isSmoothFamily _ _ := F.forms.isSmooth_zero.isSmoothFamily
  exists_iteratedDeriv_le m := ⟨0, fun A a x _ _ => by simp⟩
  exists_gradient_iteratedDeriv_le m := ⟨0, fun A a t x _ _ => by
    rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])]
    simp⟩
  exists_majorant_le := ⟨0, fun a p _ => by
    simp [show (0 : SliceField F).majorant.toFun _ p.2 = 0 from rfl]⟩

/-- **Sums** of smooth fields. -/
theorem add (hP : P.IsSmoothTerm) (hQ : Q.IsSmoothTerm) : (P + Q).IsSmoothTerm where
  isSmoothFamily hA h := (hP.isSmoothFamily hA h).add (hQ.isSmoothFamily hA h)
  exists_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hP.exists_iteratedDeriv_le m
    obtain ⟨D, hD⟩ := hQ.exists_iteratedDeriv_le m
    refine ⟨C + D, fun A a x hA ha => ?_⟩
    simp only [add_toFun, Pi.add_apply]
    rw [iteratedDeriv_fun_add ((hP.contDiff_line hA.path ha.path 0 x).of_le
      (mod_cast le_top)).contDiffAt ((hQ.contDiff_line hA.path ha.path 0 x).of_le
        (mod_cast le_top)).contDiffAt]
    refine (enorm_add_le _ _).trans ?_
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add ((hC A a x hA ha).trans (mul_le_mul_right (pow_le_pow_left' le_self_add _) _))
      ((hD A a x hA ha).trans (mul_le_mul_right (pow_le_pow_left' le_add_self _) _))
  exists_gradient_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hP.exists_gradient_iteratedDeriv_le m
    obtain ⟨D, hD⟩ := hQ.exists_gradient_iteratedDeriv_le m
    refine ⟨C + D, fun A a t x hA ha => ?_⟩
    have h (p : ℝ × N) : iteratedDeriv (m + 1) (fun s : ℝ => (P + Q).toFun (A p.1 + s • a p.1) p.2)
        0 = iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A p.1 + s • a p.1) p.2) 0 +
          iteratedDeriv (m + 1) (fun s : ℝ => Q.toFun (A p.1 + s • a p.1) p.2) 0 :=
      iteratedDeriv_fun_add ((hP.contDiff_line hA ha p.1 p.2).of_le (mod_cast le_top)).contDiffAt
        ((hQ.contDiff_line hA ha p.1 p.2).of_le (mod_cast le_top)).contDiffAt
    simp only [h]
    rw [MetricBundle.gradient_add ((hP.isSmooth_iteratedDeriv hA ha _).isDiffAt _)
      ((hQ.isSmooth_iteratedDeriv hA ha _).isDiffAt _)]
    refine (enorm_add_le _ _).trans ?_
    rw [ENNReal.coe_add, add_mul, add_mul]
    refine add_le_add ((hC A a t x hA ha).trans (mul_le_mul' (mul_le_mul_right (pow_le_pow_left'
      le_self_add _) _) (add_le_add le_self_add (mul_le_mul' le_self_add le_self_add))))
        ((hD A a t x hA ha).trans (mul_le_mul' (mul_le_mul_right (pow_le_pow_left'
      le_add_self _) _) (add_le_add le_add_self (mul_le_mul' le_add_self le_add_self))))
  exists_majorant_le := by
    obtain ⟨C, hC⟩ := hP.exists_majorant_le
    obtain ⟨D, hD⟩ := hQ.exists_majorant_le
    refine ⟨C + D, fun a p ha => ?_⟩
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add (hC a p ha) (hD a p ha)

/-- **Multiples** of smooth fields. -/
theorem smul (c : ℝ) (hP : P.IsSmoothTerm) : (c • P).IsSmoothTerm where
  isSmoothFamily hA h := (hP.isSmoothFamily hA h).const_smul c
  exists_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hP.exists_iteratedDeriv_le m
    refine ⟨‖c‖₊ * C, fun A a x hA ha => ?_⟩
    simp only [smul_toFun, Pi.smul_apply]
    rw [iteratedDeriv_fun_const_smul_field, enorm_smul, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right ((hC A a x hA ha).trans (mul_le_mul_right
      (pow_le_pow_left' (le_majorant_smul c P _ _) _) _)) _
  exists_gradient_iteratedDeriv_le m := by
    obtain ⟨C, hC⟩ := hP.exists_gradient_iteratedDeriv_le m
    refine ⟨‖c‖₊ * C, fun A a t x hA ha => ?_⟩
    simp only [smul_toFun, Pi.smul_apply, iteratedDeriv_fun_const_smul_field]
    rw [MetricBundle.gradient_const_smul ((hP.isSmooth_iteratedDeriv hA ha _).isDiffAt _),
      enorm_smul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ((hC A a t x hA ha).trans ?_) _
    rw [mul_assoc]
    have h := le_majorant_smul c P
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (h _ _) _)
      (add_le_add (h _ _) (mul_le_mul' (h _ _) (h _ _)))) _
  exists_majorant_le := by
    obtain ⟨C, hC⟩ := hP.exists_majorant_le
    refine ⟨(1 + ‖c‖₊) * C, fun a p ha => ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC a p ha) _

/-- **Finite sums** of smooth fields whose averages are taken in the set `K`. -/
theorem exists_sum {ι : Type*} (s : Finset ι) {P : ι → SliceField F} {K : Set N}
    (hP : ∀ i ∈ s, (P i).IsSmoothTerm ∧ DependsOn (P i).majorant.toFun K) :
    ∃ Q : SliceField F, (Q.IsSmoothTerm ∧ DependsOn Q.majorant.toFun K) ∧
      ∀ A, Q.toFun A = ∑ i ∈ s, (P i).toFun A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ⟨zero, fun _ _ _ => rfl⟩, fun A => by simp⟩
  | insert i s hi ih =>
    obtain ⟨Q, hQ, h⟩ := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hi' := hP i (Finset.mem_insert_self i s)
    exact ⟨P i + Q, ⟨hi'.1.add hQ.1, fun _ _ hf => congrArg₂ (· + ·) (hi'.2 hf) (hQ.2 hf)⟩,
      fun A => by rw [Finset.sum_insert hi, add_toFun, h]⟩

end SliceField.IsSmoothTerm

namespace SliceTerm

omit [I.Boundaryless] in
/-- Gradients that are smooth fields. -/
theorem isSmoothTerm_ofField {P : SliceField F} (hP : P.IsSmoothTerm) {φ C h hgauge hderiv} :
    (ofField P φ C h hgauge hderiv).IsSmoothTerm :=
  ⟨hP.isSmoothFamily, hP.exists_iteratedDeriv_le, hP.exists_gradient_iteratedDeriv_le,
    hP.exists_majorant_le⟩

variable [CompactSpace N]

/-- **Finite sums** of smooth terms whose averages are taken in the set `K`. -/
theorem exists_sum {ι : Type*} (s : Finset ι) {P : ι → SliceTerm F} {K : Set N}
    (hP : ∀ i ∈ s, (P i).IsSmoothTerm ∧ DependsOn (P i).majorant.toFun K) :
    ∃ Q : SliceTerm F, (Q.IsSmoothTerm ∧ DependsOn Q.majorant.toFun K) ∧
      ∀ A, Q.function A = ∑ i ∈ s, (P i).function A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ⟨isSmoothTerm_ofField .zero, fun _ _ _ => rfl⟩,
      fun A => by simp [zero_function]⟩
  | insert i s hi ih =>
    obtain ⟨Q, hQ, h⟩ := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hi' := hP i (Finset.mem_insert_self i s)
    exact ⟨P i + Q, ⟨isSmoothTerm_ofField (hi'.1.add hQ.1), fun _ _ hf =>
      congrArg₂ (· + ·) (hi'.2 hf) (hQ.2 hf)⟩, fun A => by
        rw [Finset.sum_insert hi, add_function, h]⟩

end SliceTerm

end FurtherProofs.Orbifold
