/-
Subbundles of metric bundles, and the imaginary part of a bundle of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Subbundles

A subspace of the fibre which is preserved by the gauges and by the connection is the fibre of a
metric bundle.  So the imaginary part of a bundle of quaternion algebras, and the forms with values
in it, are bundles of their own.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsInvariant`: the subspaces which are preserved.
* `FurtherProofs.InstantonKnot.MetricBundle.restrict`: the subbundle.
* `FurtherProofs.InstantonKnot.valuesIn n V₀`: the forms with values in a subspace, at a point.
* `FurtherProofs.InstantonKnot.imaginary`: the imaginary quaternions.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_restrict`,
  `FurtherProofs.InstantonKnot.MetricBundle.coe_deriv_restrict`: sections of the subbundle are
  sections of the bundle, with the same derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_subtype`,
  `FurtherProofs.InstantonKnot.MetricBundle.isParallel_projection`: the inclusion and the
  orthogonal projection are parallel.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isInvariant_imaginary`: the imaginary part of a
  bundle of quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Subspace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The forms with values in a subspace, at a point of a manifold of dimension `n`. -/
def valuesIn (n : ℕ) (V₀ : Submodule ℝ V) : Submodule ℝ (PiLp 2 fun _ : Fin n => V) where
  carrier := {a | ∀ i, a i ∈ V₀}
  add_mem' ha hb i := add_mem (ha i) (hb i)
  zero_mem' _ := zero_mem V₀
  smul_mem' c _ ha i := V₀.smul_mem c (ha i)

/-- The imaginary quaternions. -/
def imaginary : Submodule ℝ ℍ[ℝ] where
  carrier := {p | p.re = 0}
  add_mem' {p q} hp hq := by
    show p.re + q.re = 0
    rw [hp, hq, add_zero]
  zero_mem' := rfl
  smul_mem' c p hp := by
    show c * p.re = 0
    rw [hp, mul_zero]

end Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V₀ : Submodule ℝ V}

/-- A map to a subspace is smooth if it is so as a map to the whole space. -/
private theorem contMDiffOn_coe {f : M → V₀} {s : Set M} :
    ContMDiffOn I 𝓘(ℝ, V₀) ∞ f s ↔ ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => (f x : V)) s :=
  ⟨V₀.subtypeL.contMDiff.comp_contMDiffOn, fun hf =>
    (V₀.orthogonalProjectionOnto.contMDiff.comp_contMDiffOn hf).congr fun _ _ =>
      (V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).symm⟩

private theorem mdifferentiableAt_coe {f : M → V₀} {x : M} :
    MDifferentiableAt I 𝓘(ℝ, V₀) f x ↔ MDifferentiableAt I 𝓘(ℝ, V) (fun x => (f x : V)) x :=
  ⟨V₀.subtypeL.mdifferentiableAt.comp x, fun hf =>
    (V₀.orthogonalProjectionOnto.mdifferentiableAt.comp x hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ =>
        (V₀.orthogonalProjectionOnto_mem_subspace_eq_self _).symm)⟩

variable [IsManifold I ∞ M] {T : MetricFrame I M n}

private theorem coe_frameDeriv (f : M → V₀) (i : Fin n) (x : M) :
    ((frameDeriv T.frame i f x : V₀) : V) = frameDeriv T.frame i (fun x => (f x : V)) x := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, V₀) f x
  · exact (frameDeriv_clm_apply T.frame i V₀.subtypeL hf).symm
  · unfold frameDeriv
    rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mt mdifferentiableAt_coe.2 hf)]
    rfl

namespace MetricBundle

variable {F : MetricBundle T V}

omit [FiniteDimensional ℝ V] in
/-- The gauges and the connection preserve the subspace `V₀` of the fibre. -/
structure IsInvariant (F : MetricBundle T V) (V₀ : Submodule ℝ V) : Prop where
  turn_mem (k : T.Index) (x : M) {p : V} : p ∈ V₀ → F.turn k x p ∈ V₀
  form_mem (k : T.Index) (i : Fin n) (x : M) {p : V} : p ∈ V₀ → F.form k i x p ∈ V₀

variable (h : F.IsInvariant V₀)

include h in
theorem IsInvariant.turn_mem_iff (k : T.Index) (x : M) {p : V} : F.turn k x p ∈ V₀ ↔ p ∈ V₀ := by
  refine ⟨fun hp => ?_, h.turn_mem k x⟩
  have h1 : V₀.map (F.turn k x).toLinearEquiv.toLinearMap = V₀ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun p => h.turn_mem k x)
      (LinearEquiv.finrank_map_eq _ _)
  rw [← h1] at hp
  obtain ⟨q, hq, h2⟩ := hp
  exact (F.turn k x).injective h2 ▸ hq

/-- The turns on an invariant subspace. -/
private def IsInvariant.turn (k : T.Index) (x : M) : V₀ ≃ₗᵢ[ℝ] V₀ where
  toFun p := ⟨F.turn k x p, h.turn_mem k x p.2⟩
  invFun p := ⟨(F.turn k x).symm p, (h.turn_mem_iff k x).1 (by simp)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  norm_map' p := (F.turn k x).norm_map p

/-- The bundle with an invariant subspace as fibre. -/
def restrict : MetricBundle T V₀ where
  turn := h.turn
  measurable_turn k p := by
    borelize M V
    have h1 : Measurable fun x => h.turn k x p := (F.measurable_turn k p).subtype_mk
    rwa [BorelSpace.measurable_eq (α := V₀)] at h1
  contMDiffOn_turn k l p := contMDiffOn_coe.2 (F.contMDiffOn_turn k l p)
  form k i x := (F.form k i x).restrict fun _ hp => h.form_mem k i x hp
  contMDiffOn_form k i p := contMDiffOn_coe.2 <| by
    simpa using F.contMDiffOn_form k i p
  inner_form k i x p q := F.inner_form k i x p q
  turn_form k l i x p hk hl := Subtype.ext <| (F.turn_form k l i x p hk hl).trans <|
    congrArg (· + F.form k i x (F.turn k x ((F.turn l x).symm p)))
      (coe_frameDeriv (fun y => h.turn k y ((h.turn l y).symm p)) i x).symm

variable {w : M → V₀} {x : M}

/-- The smooth sections of a subbundle. -/
theorem isSmooth_restrict : (restrict h).IsSmooth w ↔ F.IsSmooth fun x => (w x : V) :=
  forall_congr' fun _ => contMDiffOn_coe

theorem isDiffAt_restrict : (restrict h).IsDiffAt w x ↔ F.IsDiffAt (fun x => (w x : V)) x :=
  mdifferentiableAt_coe

/-- The derivatives of the sections of a subbundle. -/
theorem coe_deriv_restrict (i : Fin n) (w : M → V₀) (x : M) :
    ((restrict h).deriv i w x : V) = F.deriv i (fun x => (w x : V)) x :=
  congrArg (fun p => (F.turn (T.index x) x).symm (p + _)) (coe_frameDeriv _ i x)

/-- The inclusion of a subbundle is parallel. -/
theorem isParallel_subtype : IsParallel (restrict h) F V₀.subtype where
  turn _ _ := rfl
  form _ _ _ := rfl

/-- The orthogonal projection to a subbundle is parallel. -/
theorem isParallel_projection : IsParallel F (restrict h) V₀.orthogonalProjectionOnto where
  turn {k x} _ p := Subtype.ext <| Eq.symm <|
    V₀.eq_starProjection_of_mem_of_inner_eq_zero (Subtype.coe_prop _) fun w hw => by
      have h1 := V₀.starProjection_inner_eq_zero p ((F.turn k x).symm w)
        ((h.turn_mem_iff k x).1 (by simpa using hw))
      rwa [← (F.turn k x).inner_map_map, map_sub, LinearIsometryEquiv.apply_symm_apply] at h1
  form {k x} _ i p := Subtype.ext <| Eq.symm <|
    V₀.eq_starProjection_of_mem_of_inner_eq_zero (Subtype.coe_prop _) fun w hw => by
      have h1 := V₀.starProjection_inner_eq_zero p _ (h.form_mem k i x hw)
      have h2 := F.inner_form k i x (p - V₀.starProjection p) w
      rwa [h1, add_zero, map_sub] at h2

include h in
/-- The forms with values in a subbundle. -/
theorem IsInvariant.forms [CompleteSpace E] : F.forms.IsInvariant (valuesIn n V₀) where
  turn_mem k x a ha i := F.forms_turn_apply k x a i ▸
    sum_mem fun j _ => V₀.smul_mem _ (h.turn_mem k x (ha j))
  form_mem k i x _ ha j := sub_mem (h.form_mem k i x (ha j))
    (sum_mem fun m _ => V₀.smul_mem _ (ha m))

end MetricBundle

/-- The imaginary part of a bundle of quaternion algebras. -/
theorem QuaternionBundle.isInvariant_imaginary (F : QuaternionBundle T) :
    F.IsInvariant imaginary where
  turn_mem k x p hp := (F.re_turn k x p).trans hp
  form_mem k i x p _ := by
    rw [F.form_apply]
    show (F.potential k i x * p - p * F.potential k i x).re = 0
    simp
    ring

end FurtherProofs.InstantonKnot
