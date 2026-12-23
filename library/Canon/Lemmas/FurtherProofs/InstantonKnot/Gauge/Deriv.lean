/-
Covariant derivatives of sections in frames that need not be continuous.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Covariant derivatives of sections

Sections of a metric bundle are functions in a frame that need not be continuous; their smoothness
and their derivatives are read in the gauges.  Neither depends on the gauge.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.change`: the change of gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.IsDiffAt`: differentiability of a section at a point.
* `FurtherProofs.InstantonKnot.MetricBundle.trivial`: the trivial bundle.
* `FurtherProofs.InstantonKnot.IsParallel`, `FurtherProofs.InstantonKnot.IsParallelPairing`:
  linear and bilinear maps of the fibres which commute with the gauges and the connections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.turn_deriv`: the covariant derivative in any gauge.
* `FurtherProofs.InstantonKnot.IsParallelPairing.deriv`: the Leibniz rule.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']

omit [IsManifold I ∞ M] in
private theorem frameDeriv_congr {e : Fin n → (x : M) → TangentSpace I x} {i : Fin n} {f g : M → V}
    {x : M} (h : f =ᶠ[𝓝 x] g) : frameDeriv e i f x = frameDeriv e i g x :=
  congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h.mfderiv_eq

namespace MetricBundle

variable (F : MetricBundle T V) {f g : M → V} {x : M} {k l : T.Index} {i : Fin n} {φ : M → ℝ}

/-- The change from the gauge `l` to the gauge `k`. -/
def change (k l : T.Index) (x : M) : V →L[ℝ] V :=
  ((F.turn l x).symm.trans (F.turn k x)).toContinuousLinearEquiv

theorem change_apply (k l : T.Index) (x : M) (p : V) :
    F.change k l x p = F.turn k x ((F.turn l x).symm p) := rfl

theorem change_read (k l : T.Index) (f : M → V) (x : M) :
    F.change k l x (F.read l f x) = F.read k f x := by
  rw [change_apply, read, LinearIsometryEquiv.symm_apply_apply, read]

/-- The section `f` is differentiable at `x`. -/
def IsDiffAt (f : M → V) (x : M) : Prop :=
  MDifferentiableAt I 𝓘(ℝ, V) (F.read (T.index x) f) x

variable (T V) in
/-- The trivial bundle. -/
@[simps]
def trivial : MetricBundle T V where
  turn _ _ := LinearIsometryEquiv.refl ℝ V
  measurable_turn _ _ := @measurable_const _ _ (borel V) (borel M) _
  contMDiffOn_turn _ _ _ := contMDiffOn_const
  form _ _ _ := 0
  contMDiffOn_form _ _ _ := by simpa using contMDiffOn_const
  inner_form _ _ _ _ _ := by simp
  turn_form _ _ i x p _ _ := by simp [frameDeriv_fun_const]

theorem isSmooth_trivial : (trivial T V).IsSmooth f ↔ ContMDiff I 𝓘(ℝ, V) ∞ f :=
  ⟨fun h x => (h _).contMDiffAt ((T.isOpen_source _).mem_nhds (T.mem_source_index x)),
    fun h _ => h.contMDiffOn⟩

theorem isDiffAt_trivial : (trivial T V).IsDiffAt f x ↔ MDifferentiableAt I 𝓘(ℝ, V) f x := Iff.rfl

theorem deriv_trivial (i : Fin n) (f : M → V) (x : M) :
    (trivial T V).deriv i f x = frameDeriv T.frame i f x := add_zero _

variable {F}

theorem IsSmooth.contMDiffAt (hf : F.IsSmooth f) (hk : x ∈ T.source k) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) x :=
  (hf k).contMDiffAt ((T.isOpen_source k).mem_nhds hk)

theorem IsSmooth.isDiffAt (hf : F.IsSmooth f) (x : M) : F.IsDiffAt f x :=
  (hf.contMDiffAt (T.mem_source_index x)).mdifferentiableAt (by simp)

theorem isSmooth_zero : F.IsSmooth 0 := fun _ =>
  (contMDiffOn_const (c := 0)).congr fun _ _ => map_zero _

private theorem read_add (k : T.Index) (f g : M → V) :
    F.read k (fun x => f x + g x) = fun x => F.read k f x + F.read k g x :=
  funext fun _ => map_add _ _ _

theorem IsSmooth.add (hf : F.IsSmooth f) (hg : F.IsSmooth g) : F.IsSmooth fun x => f x + g x :=
  fun k => (read_add k f g).symm ▸ (hf k).add (hg k)

theorem IsDiffAt.add (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.IsDiffAt (fun x => f x + g x) x := by
  rw [IsDiffAt, read_add]
  exact MDifferentiableAt.add hf hg

theorem deriv_add (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.deriv i (fun y => f y + g y) x = F.deriv i f x + F.deriv i g x := by
  rw [deriv, read_add, frameDeriv_fun_add _ _ hf hg, deriv, deriv, ← map_add,
    map_add (F.form _ _ _)]
  congr 1
  abel

end MetricBundle

/-- A linear map of the fibres which commutes with the gauges and the connections. -/
structure IsParallel (F : MetricBundle T V) (F' : MetricBundle T V') (L : V →ₗ[ℝ] V') : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (p : V) : F'.turn k x (L p) = L (F.turn k x p)
  form {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n) (p : V) :
    F'.form k i x (L p) = L (F.form k i x p)

/-- A bilinear map of the fibres which commutes with the gauges and the connections. -/
structure IsParallelPairing (F : MetricBundle T V) (F' : MetricBundle T V')
    (F'' : MetricBundle T V'') (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (p : V) (q : V') :
    F''.turn k x (B p q) = B (F.turn k x p) (F'.turn k x q)
  form {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n) (p : V) (q : V') :
    F''.form k i x (B p q) = B (F.form k i x p) q + B p (F'.form k i x q)

variable {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f : M → V}
  {g : M → V'} {x : M} {k : T.Index}

theorem IsParallel.read_eventuallyEq {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
    (hk : x ∈ T.source k) (f : M → V) :
    F'.read k (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L (F.read k f y) := by
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
  exact hL.turn hy _

theorem IsParallelPairing.read_eventuallyEq {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) (hk : x ∈ T.source k) (f : M → V) (g : M → V') :
    F''.read k (fun y => B (f y) (g y)) =ᶠ[𝓝 x] fun y => B (F.read k f y) (F'.read k g y) := by
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
  exact hB.turn hy _ _

/-- The product of a function and a section. -/
theorem MetricBundle.isParallelPairing_smul (F : MetricBundle T V) :
    IsParallelPairing (MetricBundle.trivial T ℝ) F F (LinearMap.lsmul ℝ V) where
  turn _ _ _ := map_smul _ _ _
  form _ _ _ _ := by simp

/-- The inner product of two sections. -/
theorem MetricBundle.isParallelPairing_inner (F : MetricBundle T V) :
    IsParallelPairing F F (MetricBundle.trivial T ℝ) (innerₗ V) where
  turn _ _ _ := by simp
  form _ i p q := by simp [F.inner_form]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V'']

namespace MetricBundle

variable {g : M → V} {l : T.Index} {i : Fin n} {φ : M → ℝ}

/-- Changes of gauge are smooth. -/
theorem contMDiffAt_change (F : MetricBundle T V) (hk : x ∈ T.source k) (hl : x ∈ T.source l) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.change k l) x := by
  set b := finBasis ℝ V
  have hF : F.change k l =
      fun x => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (F.change k l x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hF]
  exact contMDiffAt_finsetSum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V V
      (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp x
        ((F.contMDiffOn_turn k l (b j)).contMDiffAt
          (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩))

/-- A section which is smooth at a point in one gauge is smooth there in every gauge. -/
theorem contMDiffAt_read (hk : x ∈ T.source k) (hl : x ∈ T.source l)
    (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read l f) x) : ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) x := by
  have h := (F.contMDiffAt_change hk hl).clm_apply hf
  simpa only [change_read] using h

/-- A section is smooth if it is so at each point in some gauge. -/
theorem isSmooth_of_forall (h : ∀ x, ∃ k, x ∈ T.source k ∧
    ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read k f) x) : F.IsSmooth f := fun k x hx => by
  obtain ⟨l, hl, hf⟩ := h x
  exact (contMDiffAt_read hx hl hf).contMDiffWithinAt

theorem mdifferentiableAt_read (hk : x ∈ T.source k) (hl : x ∈ T.source l)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) (F.read l f) x) :
    MDifferentiableAt I 𝓘(ℝ, V) (F.read k f) x := by
  have h := ((F.contMDiffAt_change hk hl).mdifferentiableAt (by simp)).clm_apply hf
  simpa only [change_read] using h

theorem isDiffAt_iff (hk : x ∈ T.source k) :
    F.IsDiffAt f x ↔ MDifferentiableAt I 𝓘(ℝ, V) (F.read k f) x :=
  ⟨mdifferentiableAt_read hk (T.mem_source_index x),
    mdifferentiableAt_read (T.mem_source_index x) hk⟩

/-- **The covariant derivative in any gauge.** -/
theorem turn_deriv (hk : x ∈ T.source k) (hf : F.IsDiffAt f x) (i : Fin n) :
    F.turn k x (F.deriv i f x) =
      frameDeriv T.frame i (F.read k f) x + F.form k i x (F.read k f x) := by
  set l := T.index x with hl
  have hx : x ∈ T.source l := T.mem_source_index x
  set p := F.read l f x with hp
  have hc := (F.contMDiffAt_change hk hx).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_bilin T.frame i (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hc hf
  simp only [ContinuousLinearMap.id_apply, ← hl, change_read] at h1
  have h2 : frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm p)) x =
      frameDeriv T.frame i (F.change k l) x p := by
    have h := frameDeriv_fun_bilin T.frame i (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) hc
      (mdifferentiableAt_const (c := p))
    rw [frameDeriv_fun_const, map_zero, add_zero] at h
    exact h
  have h3 := F.turn_form k l i x p hk hx
  rw [deriv, ← hl, map_add, map_add, h3, h2, h1, ← change_apply, ← change_apply, hp, change_read]
  abel

end MetricBundle

namespace IsParallel

variable {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
include hL

theorem isSmooth (hf : F.IsSmooth f) : F'.IsSmooth fun x => L (f x) :=
  MetricBundle.isSmooth_of_forall fun x => ⟨T.index x, T.mem_source_index x,
    (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (hf.contMDiffAt (T.mem_source_index x))).congr_of_eventuallyEq
        (hL.read_eventuallyEq (T.mem_source_index x) f)⟩

omit [FiniteDimensional ℝ V'] in
theorem isDiffAt (hf : F.IsDiffAt f x) : F'.IsDiffAt (fun x => L (f x)) x :=
  (L.toContinuousLinearMap.contMDiff.contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero |>.comp x
    hf).congr_of_eventuallyEq (hL.read_eventuallyEq (T.mem_source_index x) f)

omit [FiniteDimensional ℝ V'] in
/-- Parallel linear maps commute with covariant derivatives. -/
theorem deriv (hf : F.IsDiffAt f x) (i : Fin n) :
    F'.deriv i (fun y => L (f y)) x = L (F.deriv i f x) := by
  have hx := T.mem_source_index x
  apply (F'.turn (T.index x) x).injective
  have h := frameDeriv_clm_apply T.frame i L.toContinuousLinearMap hf
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  have h0 : F'.read (T.index x) (fun y => L (f y)) x = L (F.read (T.index x) f x) := hL.turn hx _
  rw [MetricBundle.deriv, LinearIsometryEquiv.apply_symm_apply,
    frameDeriv_congr (hL.read_eventuallyEq hx f), h, h0, hL.form hx, hL.turn hx,
    MetricBundle.turn_deriv hx hf, map_add]

end IsParallel

namespace IsParallelPairing

variable {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
include hB

theorem isSmooth (hf : F.IsSmooth f) (hg : F'.IsSmooth g) :
    F''.IsSmooth fun x => B (f x) (g x) :=
  MetricBundle.isSmooth_of_forall fun x => ⟨T.index x, T.mem_source_index x,
    (B.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contDiffAt.comp_contMDiffAt
      ((hf.contMDiffAt (T.mem_source_index x)).prodMk_space
        (hg.contMDiffAt (T.mem_source_index x)))).congr_of_eventuallyEq
          (hB.read_eventuallyEq (T.mem_source_index x) f g)⟩

omit [FiniteDimensional ℝ V''] in
theorem isDiffAt (hf : F.IsDiffAt f x) (hg : F'.IsDiffAt g x) :
    F''.IsDiffAt (fun x => B (f x) (g x)) x :=
  ((B.toContinuousBilinearMap.isBoundedBilinearMap.contDiff (n := 1)).differentiable one_ne_zero
    |>.comp_mdifferentiableAt (hf.prodMk_space hg)).congr_of_eventuallyEq
      (hB.read_eventuallyEq (T.mem_source_index x) f g)

omit [FiniteDimensional ℝ V''] in
/-- **The Leibniz rule.** -/
theorem deriv (hf : F.IsDiffAt f x) (hg : F'.IsDiffAt g x) (i : Fin n) :
    F''.deriv i (fun y => B (f y) (g y)) x = B (F.deriv i f x) (g x) + B (f x) (F'.deriv i g x) := by
  have hx := T.mem_source_index x
  apply (F''.turn (T.index x) x).injective
  have h := frameDeriv_fun_bilin T.frame i B.toContinuousBilinearMap hf hg
  simp only [LinearMap.toContinuousBilinearMap_apply] at h
  have h0 : F''.read (T.index x) (fun y => B (f y) (g y)) x =
    B (F.read (T.index x) f x) (F'.read (T.index x) g x) := hB.turn hx _ _
  rw [MetricBundle.deriv, LinearIsometryEquiv.apply_symm_apply,
    frameDeriv_congr (hB.read_eventuallyEq hx f g), h, h0, hB.form hx, map_add, hB.turn hx,
    hB.turn hx, MetricBundle.turn_deriv hx hf, MetricBundle.turn_deriv hx hg]
  simp only [MetricBundle.read, map_add, LinearMap.add_apply]
  abel

end IsParallelPairing

namespace MetricBundle

variable {g : M → V} {i : Fin n} {φ : M → ℝ}

theorem IsSmooth.smul (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hf : F.IsSmooth f) :
    F.IsSmooth fun x => φ x • f x :=
  F.isParallelPairing_smul.isSmooth (isSmooth_trivial.2 hφ) hf

theorem IsDiffAt.smul (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hf : F.IsDiffAt f x) :
    F.IsDiffAt (fun x => φ x • f x) x := F.isParallelPairing_smul.isDiffAt hφ hf

theorem deriv_smul (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hf : F.IsDiffAt f x) :
    F.deriv i (fun y => φ y • f y) x = frameDeriv T.frame i φ x • f x + φ x • F.deriv i f x := by
  have h := F.isParallelPairing_smul.deriv (isDiffAt_trivial.2 hφ) hf i
  rwa [deriv_trivial] at h

theorem IsSmooth.const_smul (hf : F.IsSmooth f) (c : ℝ) : F.IsSmooth fun x => c • f x :=
  hf.smul contMDiff_const

theorem deriv_const_smul (hf : F.IsDiffAt f x) (c : ℝ) :
    F.deriv i (fun y => c • f y) x = c • F.deriv i f x := by
  simpa [frameDeriv_fun_const] using deriv_smul (i := i) (mdifferentiableAt_const (c := c)) hf

theorem IsSmooth.neg (hf : F.IsSmooth f) : F.IsSmooth fun x => -f x := by
  simpa using hf.const_smul (-1)

theorem IsDiffAt.neg (hf : F.IsDiffAt f x) : F.IsDiffAt (fun x => -f x) x := by
  simpa using IsDiffAt.smul (mdifferentiableAt_const (c := (-1 : ℝ))) hf

theorem deriv_neg (hf : F.IsDiffAt f x) : F.deriv i (fun y => -f y) x = -F.deriv i f x := by
  simpa using deriv_const_smul (i := i) hf (-1)

theorem IsSmooth.sub (hf : F.IsSmooth f) (hg : F.IsSmooth g) : F.IsSmooth fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsDiffAt.sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.IsDiffAt (fun x => f x - g x) x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem deriv_sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.deriv i (fun y => f y - g y) x = F.deriv i f x - F.deriv i g x := by
  simpa [sub_eq_add_neg, deriv_neg hg] using deriv_add (i := i) hf hg.neg

theorem IsSmooth.contMDiff_inner (hf : F.IsSmooth f) (hg : F.IsSmooth g) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪f x, g x⟫ :=
  isSmooth_trivial.1 (F.isParallelPairing_inner.isSmooth hf hg)

/-- **The connection is metric.** -/
theorem frameDeriv_inner (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    frameDeriv T.frame i (fun y => ⟪f y, g y⟫) x = ⟪F.deriv i f x, g x⟫ + ⟪f x, F.deriv i g x⟫ := by
  have h := F.isParallelPairing_inner.deriv hf hg i
  rwa [deriv_trivial] at h

end MetricBundle

end FurtherProofs.InstantonKnot
