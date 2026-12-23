/-
The product of the line with a Riemannian manifold, and bundles over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Cylinders

The cylinder over a Riemannian manifold `N` is `ℝ × N` with the frame of `N` behind the direction of
the line.  A bundle with connection over `N` is pulled back to it.  Its sections are functions
`f (t, y)`, their derivative along the line is the derivative in `t`, and the others are those of
the slices.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.cylinder`: the cylinder.
* `FurtherProofs.InstantonKnot.MetricBundle.cylinder`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.cylinder`: bundles pulled back.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.cylinder_deriv_zero`,
  `FurtherProofs.InstantonKnot.MetricBundle.cylinder_deriv_succ`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ}

/-- The frame of the cylinder: the direction of the line and the frame of the slice. -/
def cylinderFrame (e : Fin n → (y : N) → TangentSpace I y) :
    Fin (n + 1) → (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  Fin.cons (α := fun _ => (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod I) p)
    (fun _ => ((1 : ℝ), (0 : E))) fun i p => ((0 : ℝ), (e i p.2 : E))

/-- A rotation of the slice as a rotation of the cylinder. -/
def cylinderTurn (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (R i))

@[simp]
theorem cylinderTurn_zero_zero (R : Matrix (Fin n) (Fin n) ℝ) : cylinderTurn R 0 0 = 1 := rfl

@[simp]
theorem cylinderTurn_zero_succ (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    cylinderTurn R 0 j.succ = 0 := rfl

@[simp]
theorem cylinderTurn_succ_zero (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cylinderTurn R i.succ 0 = 0 := rfl

@[simp]
theorem cylinderTurn_succ_succ (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    cylinderTurn R i.succ j.succ = R i j := rfl

/-- It is a rotation. -/
theorem cylinderTurn_mem {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    cylinderTurn R ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · have h := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hR.1
    have h1 (i j : Fin n) : ∑ k, R i k * R j k = if i = j then 1 else 0 := by
      rw [← Matrix.one_apply, ← h]
      rfl
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, h1, Matrix.one_apply]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [cylinderTurn_zero_zero, cylinderTurn_zero_succ, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    exact hR.2

variable {e : Fin n → (y : N) → TangentSpace I y} {U : Set N}

/-- Linear combinations of the frame of the cylinder. -/
theorem sum_smul_cylinderFrame (c : Fin (n + 1) → ℝ) (p : ℝ × N) :
    ∑ i, c i • cylinderFrame e i p = ((c 0, (∑ i, c i.succ • e i p.2 : E)) : ℝ × E) := by
  rw [Fin.sum_univ_succ]
  have h (i : Fin n) : c i.succ • cylinderFrame e i.succ p =
      ((0 : ℝ), (c i.succ • e i p.2 : E)) := Prod.ext (mul_zero _) rfl
  have h0 : c 0 • cylinderFrame e 0 p = ((c 0 : ℝ), (0 : E)) :=
    Prod.ext (mul_one _) (smul_zero _)
  rw [h0, Finset.sum_congr rfl fun i _ => h i]
  refine Prod.ext ?_ ?_
  · exact (congrArg (c 0 + ·) (Prod.fst_sum (s := Finset.univ)
      (f := fun i : Fin n => (((0 : ℝ), (c i.succ • e i p.2 : E)) : ℝ × E)))).trans (by simp)
  · exact (congrArg ((0 : E) + ·) (Prod.snd_sum (s := Finset.univ)
      (f := fun i : Fin n => (((0 : ℝ), (c i.succ • e i p.2 : E)) : ℝ × E)))).trans (zero_add _)

variable [IsManifold I ∞ N]

/-- The frame of the cylinder is smooth where that of the slice is. -/
theorem isLocalFrameOn_cylinderFrame (he : IsLocalFrameOn I E ∞ e U) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod I) (ℝ × E) ∞ (cylinderFrame e) (Prod.snd ⁻¹' U) where
  linearIndependent {p} hp := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := (sum_smul_cylinderFrame c p).symm.trans hc
    exact Fin.cases (congrArg Prod.fst h)
      (Fintype.linearIndependent_iff.1 (he.linearIndependent hp) _ (congrArg Prod.snd h))
  generating {p} hp := by
    rintro ⟨s, v⟩ -
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (he.generating hp (Submodule.mem_top (x := (v : TangentSpace I p.2))))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨Fin.cons s c, (sum_smul_cylinderFrame _ p).trans (Prod.ext rfl hc)⟩
  contMDiffOn i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
          fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact (contMDiff_equivTangentBundleProd_symm.comp ((h1.comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := N))).comp
          contMDiff_snd))).contMDiffOn
    · exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).comp
          contMDiff_fst).contMDiffOn.prodMk
            ((he.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hp => hp))

/-- **The cylinder** `ℝ × N` over a Riemannian manifold. -/
def MetricFrame.cylinder (T : MetricFrame I N n) :
    MetricFrame (𝓘(ℝ, ℝ).prod I) (ℝ × N) (n + 1) where
  frame := cylinderFrame T.frame
  Index := T.Index
  countable_index := T.countable_index
  source k := Prod.snd ⁻¹' T.source k
  isOpen_source k := (T.isOpen_source k).preimage continuous_snd
  exists_mem_source p := T.exists_mem_source p.2
  turn k p := cylinderTurn (T.turn k p.2)
  turn_mem k p := cylinderTurn_mem (T.turn_mem k p.2)
  measurable_turn k i j := by
    have h : @Measurable (ℝ × N) N (borel _) (borel _) Prod.snd :=
      @Continuous.borel_measurable _ _ _ _ _ continuous_snd
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact @measurable_const _ _ _ (borel _) _
    · exact @measurable_const _ _ _ (borel _) _
    · exact @measurable_const _ _ _ (borel _) _
    · exact @Measurable.comp _ _ _ (borel _) (borel _) _ _ _ (T.measurable_turn k i j) h
  isLocalFrameOn k := by
    refine (isLocalFrameOn_cylinderFrame (T.isLocalFrameOn k)).congr fun i p _ => ?_
    rw [sum_smul_cylinderFrame]
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl rfl) i
    show (0 : E) = ∑ j, (0 : ℝ) • (T.frame j p.2 : E)
    simp only [zero_smul, Finset.sum_const_zero]
    rfl


section Deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ × N → V} {p : ℝ × N}

omit [IsManifold I ∞ N]

/-- The derivative of a function on the cylinder in the direction of the line. -/
theorem frameDeriv_cylinderFrame_zero (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) u p) :
    frameDeriv (cylinderFrame e) 0 u p = deriv (fun t => u (t, p.2)) p.1 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu]
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => u (t, p.2)) p.1 (1 : ℝ) +
    mfderiv I 𝓘(ℝ, V) (fun y => u (p.1, y)) p.2 0 = _
  rw [map_zero, add_zero, mfderiv_eq_fderiv]
  rfl

/-- The derivatives in the directions of the slices. -/
theorem frameDeriv_cylinderFrame_succ (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) u p)
    (i : Fin n) :
    frameDeriv (cylinderFrame e) i.succ u p = frameDeriv e i (fun y => u (p.1, y)) p.2 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu]
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => u (t, p.2)) p.1 (0 : ℝ) = 0 :=
    map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => u (t, p.2)) p.1)
  exact (congrArg (· + _) h).trans (zero_add _)

end Deriv

variable {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A bundle over the slice pulled back to the cylinder.** -/
def MetricBundle.cylinder (F : MetricBundle T V) : MetricBundle T.cylinder V where
  turn k p := F.turn k p.2
  measurable_turn k v := by
    have h : @Measurable (ℝ × N) N (borel _) (borel _) Prod.snd :=
      @Continuous.borel_measurable _ _ _ _ _ continuous_snd
    exact @Measurable.comp _ _ _ (borel _) (borel _) (borel _) _ _ (F.measurable_turn k v) h
  contMDiffOn_turn k l v :=
    (F.contMDiffOn_turn k l v).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  form k := Fin.cons 0 fun i p => F.form k i p.2
  contMDiffOn_form k i v := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (contMDiffOn_const : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
        (fun _ : ℝ × N => (0 : V)) _).congr fun p _ => ?_
      simp [Fin.sum_univ_succ, MetricFrame.cylinder]
    · refine ((F.contMDiffOn_form k i v).comp contMDiff_snd.contMDiffOn fun _ hp => hp).congr
        fun p _ => ?_
      simp [Fin.sum_univ_succ, MetricFrame.cylinder]
  inner_form k i p v w := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · exact F.inner_form k i p.2 v w
  turn_form k l i p v hk hl := by
    have h : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
        (fun q : ℝ × N => F.turn k q.2 ((F.turn l q.2).symm v)) p :=
      (((F.contMDiffOn_turn k l v).contMDiffAt (((T.isOpen_source k).inter
        (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).comp p
          contMDiffAt_snd).mdifferentiableAt (by simp)
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Eq.trans ?_ (congrArg (· + (0 : V)) (frameDeriv_cylinderFrame_zero h).symm)
      show F.turn k p.2 ((F.turn l p.2).symm 0) =
        _root_.deriv (fun _ => F.turn k p.2 ((F.turn l p.2).symm v)) p.1 + 0
      rw [deriv_const, map_zero, map_zero, add_zero]
    · refine (F.turn_form k l i p.2 v hk hl).trans ?_
      exact congrArg (· + F.form k i p.2 (F.turn k p.2 ((F.turn l p.2).symm v)))
        (frameDeriv_cylinderFrame_succ h i).symm


/-- A bundle of quaternion algebras over the slice pulled back to the cylinder. -/
def QuaternionBundle.cylinder (F : QuaternionBundle T) : QuaternionBundle T.cylinder where
  toMetricBundle := F.toMetricBundle.cylinder
  turn_mul k p := F.turn_mul k p.2
  form_mul k i p v w := by
    refine Fin.cases ?_ (fun i => F.form_mul k i p.2 v w) i
    show (0 : ℍ[ℝ]) = 0 * w + v * 0
    simp

namespace MetricBundle

variable {F : MetricBundle T V} {f : ℝ × N → V} {p : ℝ × N}

/-- The slices of a smooth section are smooth. -/
theorem IsSmooth.slice (hf : F.cylinder.IsSmooth f) (t : ℝ) : F.IsSmooth fun y => f (t, y) :=
  fun k => (hf k).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hy => hy

/-- **The derivative of a section in the direction of the line.** -/
theorem cylinder_deriv_zero (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
    (F.cylinder.read (T.cylinder.index p) f) p) :
    F.cylinder.deriv 0 f p = _root_.deriv (fun t => f (t, p.2)) p.1 := by
  refine (congrArg (fun v => (F.turn _ p.2).symm (v + 0))
    (frameDeriv_cylinderFrame_zero hf)).trans ?_
  set L := F.turn (T.cylinder.index p) p.2
  show L.symm (_root_.deriv (fun t => L (f (t, p.2))) p.1 + 0) = _
  rw [add_zero, LinearIsometryEquiv.symm_apply_eq]
  exact congrArg (· 1) (L.comp_fderiv (f := fun t : ℝ => f (t, p.2)) (x := p.1))

/-- A differentiable section is differentiable along the line. -/
theorem hasDerivAt_cylinder (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
    (F.cylinder.read (T.cylinder.index p) f) p) :
    HasDerivAt (fun t => f (t, p.2)) (F.cylinder.deriv 0 f p) p.1 := by
  set L := F.turn (T.cylinder.index p) p.2
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t => L (f (t, p.2))) p.1 :=
    MDifferentiableAt.comp (f := fun t : ℝ => (t, p.2)) p.1 hf
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have h2 := (L.symm.toContinuousLinearEquiv.differentiableAt.comp p.1
    h1.differentiableAt).hasDerivAt
  rw [cylinder_deriv_zero hf]
  simpa [Function.comp_def] using h2

/-- **The derivatives of a section in the directions of the slices.** -/
theorem cylinder_deriv_succ (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
    (F.cylinder.read (T.cylinder.index p) f) p) (i : Fin n) :
    F.cylinder.deriv i.succ f p = F.deriv i (fun y => f (p.1, y)) p.2 :=
  congrArg (fun v => (F.turn _ p.2).symm (v + _)) (frameDeriv_cylinderFrame_succ hf i)

end MetricBundle

end FurtherProofs.InstantonKnot
