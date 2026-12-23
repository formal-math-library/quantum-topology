/-
Linear and bilinear maps of one-forms which commute with the connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion

/-!
# Parallel maps of one-forms

A linear map of the fibres which commutes with the connections acts on the components of one-forms
and commutes with the connections there too.  In the same way a pairing of two bundles pairs the
sections of the first with the one-forms of the second.  The trace and the transposition of forms
with two indices commute with the connections because the Levi-Civita connection is metric.

## Main definitions

* `FurtherProofs.InstantonKnot.mapForm`: a linear map acting on components.
* `FurtherProofs.InstantonKnot.traceForm`, `FurtherProofs.InstantonKnot.swapForm`: the trace and
  the transposition of forms with two indices.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.extDeriv`,
  `FurtherProofs.InstantonKnot.IsParallelPairing.divergence`: the Leibniz rules for the exterior
  derivative and for the divergence.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {n : ℕ}

variable (n) in
/-- A linear map acting on the components of one-forms. -/
def mapForm : (V →ₗ[ℝ] V') →ₗ[ℝ] (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] PiLp 2 fun _ : Fin n => V' :=
  LinearMap.mk₂ ℝ (fun L a => WithLp.toLp 2 fun i => L (a i)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun L _ _ => PiLp.ext fun _ => map_add L _ _) fun _ L _ => PiLp.ext fun _ => map_smul L _ _

@[simp]
theorem mapForm_apply (L : V →ₗ[ℝ] V') (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    mapForm n L a i = L (a i) := rfl

/-- The trace of a form with two indices. -/
def traceForm : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] V where
  toFun a := ∑ i, a i i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

theorem traceForm_apply (a : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) :
    traceForm a = ∑ i, a i i := rfl

/-- The transposition of a form with two indices. -/
def swapForm : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) →ₗ[ℝ]
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V where
  toFun a := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => a j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem swapForm_apply (a : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V) (i j : Fin n) :
    swapForm a i j = a j i := rfl

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {V''' : Type*} [NormedAddCommGroup V'''] [InnerProductSpace ℝ V''']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {F''' : MetricBundle T V'''} {L : V →ₗ[ℝ] V'} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {f : M → V} {x : M}
  {i j : Fin n}

omit [CompleteSpace E] in
theorem IsParallel.comp {L' : V' →ₗ[ℝ] V''} (hL' : IsParallel F' F'' L') (hL : IsParallel F F' L) :
    IsParallel F F'' (L' ∘ₗ L) where
  turn hk p := (hL'.turn hk (L p)).trans (congrArg L' (hL.turn hk p))
  form hk i p := (hL'.form hk i (L p)).trans (congrArg L' (hL.form hk i p))

omit [CompleteSpace E] in
theorem IsParallelPairing.flip (hB : IsParallelPairing F F' F'' B) :
    IsParallelPairing F' F F'' B.flip where
  turn hk p q := hB.turn hk q p
  form hk i p q := (hB.form hk i q p).trans (add_comm _ _)

omit [CompleteSpace E] in
/-- A pairing followed by a linear map. -/
theorem IsParallel.comp_pairing {L : V'' →ₗ[ℝ] V'''} (hL : IsParallel F'' F''' L)
    (hB : IsParallelPairing F F' F'' B) : IsParallelPairing F F' F''' (B.compr₂ L) where
  turn hk p q := (hL.turn hk _).trans (congrArg L (hB.turn hk p q))
  form hk i p q := (hL.form hk i _).trans ((congrArg L (hB.form hk i p q)).trans (map_add L _ _))

omit [CompleteSpace E] in
/-- A linear map followed by a pairing. -/
theorem IsParallelPairing.comp {L : V''' →ₗ[ℝ] V} (hB : IsParallelPairing F F' F'' B)
    (hL : IsParallel F''' F L) : IsParallelPairing F''' F' F'' (B ∘ₗ L) where
  turn hk p q := (hB.turn hk (L p) q).trans (congrArg (fun v => B v _) (hL.turn hk p))
  form hk i p q := (hB.form hk i (L p) q).trans
    (congrArg (fun v => B v q + B (L p) (F'.form _ i _ q)) (hL.form hk i p))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V'']

theorem IsParallel.forms (hL : IsParallel F F' L) : IsParallel F.forms F'.forms (mapForm n L) where
  turn {k x} hk a := by
    ext i
    simp [MetricBundle.forms_turn_apply, hL.turn hk]
  form {k x} hk i a := by
    ext j
    simp [MetricBundle.forms_form_apply, hL.form hk]

omit [FiniteDimensional ℝ V] in
theorem IsParallelPairing.forms (hB : IsParallelPairing F F' F'' B) :
    IsParallelPairing F F'.forms F''.forms (mapForm n ∘ₗ B) where
  turn {k x} hk p a := by
    ext i
    simp [MetricBundle.forms_turn_apply, hB.turn hk]
  form {k x} hk i p a := by
    ext j
    simp [MetricBundle.forms_form_apply, hB.form hk, add_sub_assoc]

theorem MetricBundle.isParallel_traceForm (F : MetricBundle T V) :
    IsParallel F.forms.forms F traceForm where
  turn {k x} hk a := by
    have h (p q : Fin n) : ∑ i, T.turn k x i p * T.turn k x i q =
      (1 : Matrix (Fin n) (Fin n) ℝ) p q := congrFun (congrFun (T.transpose_mul_turn k x) p) q
    have h1 (i p : Fin n) : (T.turn k x i p • F.forms.turn k x (a p)) i =
        ∑ q, (T.turn k x i p * T.turn k x i q) • F.turn k x (a p q) := by
      rw [PiLp.smul_apply, forms_turn_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => smul_smul _ _ _
    simp only [traceForm_apply, forms_turn_apply F.forms, WithLp.ofLp_sum, Finset.sum_apply, h1]
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h, Matrix.one_apply]
  form {k x} hk i a := by
    have h : ∑ j, ∑ m, T.connection k i x j m • a m j =
        -∑ j, ∑ m, T.connection k i x j m • a j m := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [T.connection_swap, neg_smul]
    simp [traceForm_apply, forms_form_apply, Finset.sum_sub_distrib, h]

theorem MetricBundle.isParallel_swapForm (F : MetricBundle T V) :
    IsParallel F.forms.forms F.forms.forms swapForm where
  turn {k x} hk a := by
    ext i j
    simp [forms_turn_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  form {k x} hk i a := by
    ext j m
    simp [forms_form_apply]
    abel

variable {a : M → PiLp 2 fun _ : Fin n => V} {b : M → PiLp 2 fun _ : Fin n => V'}

theorem IsParallel.extDeriv (hL : IsParallel F F' L) (ha : F.forms.IsDiffAt a x) :
    F'.extDeriv (fun y => mapForm n L (a y)) i j x = L (F.extDeriv a i j x) := by
  simp only [MetricBundle.extDeriv, hL.forms.deriv ha, mapForm_apply, map_sub]

theorem IsParallel.divergence (hL : IsParallel F F' L) (ha : F.forms.IsDiffAt a x) :
    F'.divergence (fun y => mapForm n L (a y)) x = L (F.divergence a x) := by
  simp only [MetricBundle.divergence, hL.forms.deriv ha, mapForm_apply, map_sum]

/-- **The Leibniz rule for the exterior derivative.** -/
theorem IsParallelPairing.extDeriv (hB : IsParallelPairing F F' F'' B) (hf : F.IsDiffAt f x)
    (hb : F'.forms.IsDiffAt b x) : F''.extDeriv (fun y => mapForm n (B (f y)) (b y)) i j x =
      B (F.deriv i f x) (b x j) - B (F.deriv j f x) (b x i) + B (f x) (F'.extDeriv b i j x) := by
  have h (i : Fin n) := hB.forms.deriv hf hb i
  simp only [LinearMap.comp_apply] at h
  simp only [MetricBundle.extDeriv, h, PiLp.add_apply, mapForm_apply, map_sub]
  abel

/-- **The Leibniz rule for the divergence.** -/
theorem IsParallelPairing.divergence (hB : IsParallelPairing F F' F'' B) (hf : F.IsDiffAt f x)
    (hb : F'.forms.IsDiffAt b x) : F''.divergence (fun y => mapForm n (B (f y)) (b y)) x =
      ∑ i, B (F.deriv i f x) (b x i) + B (f x) (F'.divergence b x) := by
  have h (i : Fin n) := hB.forms.deriv hf hb i
  simp only [LinearMap.comp_apply] at h
  simp only [MetricBundle.divergence, h, PiLp.add_apply, mapForm_apply, map_sum,
    Finset.sum_add_distrib]

end FurtherProofs.InstantonKnot
