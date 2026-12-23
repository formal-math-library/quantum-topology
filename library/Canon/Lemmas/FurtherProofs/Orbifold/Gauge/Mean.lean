/-
Means of sections over the fibres of a quotient by finitely many moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push

/-!
# Means over the fibres of a quotient

If finitely many moves act on the manifold over an orbifold, and the orbifold is the quotient, then
each smooth section on the manifold has a mean over the fibres, which is a smooth section on the
orbifold.  At each point the mean and its covariant derivatives are at most the sums of those of the
section over the fibre.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.mean`: the mean of a section.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_mean`: the mean is smooth.
* `FurtherProofs.Orbifold.MetricBundle.gradient_mean`: means commute with covariant derivatives.
* `FurtherProofs.Orbifold.IsParallelPairing.mean`: means commute with parallel pairings with
  sections on the orbifold.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The mean of a section over the fibres of the quotient by the moves `s`. -/
def MetricBundle.mean (F : MetricBundle T V) (s : Finset (Move I X)) :
    (Cover I X → V) →ₗ[ℝ] X → V where
  toFun w x := (s.card : ℝ)⁻¹ • ∑ m ∈ s, F.along m w (lift x)
  map_add' w w' := funext fun x => by
    simp only [MetricBundle.along, Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c w := funext fun x => by
    simp only [MetricBundle.along, Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_comm _ c,
      RingHom.id_apply]

variable {F : MetricBundle T V} {s : Finset (Move I X)} {w : Cover I X → V}

theorem MetricBundle.mean_apply (w : Cover I X → V) (x : X) :
    F.mean s w x = (s.card : ℝ)⁻¹ • ∑ m ∈ s, F.along m w (lift x) := rfl

/-- The mean is at most the sum over the fibre. -/
theorem MetricBundle.enorm_mean_le (w : Cover I X → V) (x : X) :
    ‖F.mean s w x‖ₑ ≤ ∑ m ∈ s, ‖w (move m (lift x))‖ₑ := by
  have h1 : ‖(s.card : ℝ)⁻¹‖ₑ ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Real.norm_natCast, ENNReal.ofReal_le_one]
    exact Nat.cast_inv_le_one _
  rw [mean_apply, enorm_smul]
  refine (mul_le_of_le_one_left zero_le h1).trans ((enorm_sum_le _ _).trans_eq ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [along, LinearIsometryEquiv.enorm_map, LinearIsometryEquiv.enorm_map]

variable (hs : IsUniformized (univ : Set (Cover I X)) s)
include hs

private theorem isMatched {m : Move I X} (hm : m ∈ s) {u : Cover I X} (hu : u ∈ regular) :
    IsMatched m u := ⟨hs.subset_source hm (mem_univ u), .inl hu⟩

variable [I.Boundaryless] [FiniteDimensional ℝ V] (hw : F.cover.IsSmooth w)
include hw

private theorem isSmooth_along (m : s) : F.cover.IsSmooth (F.along m w) :=
  InstantonKnot.MetricBundle.isSmooth_iff.2 fun u =>
    F.isSmoothAt_along (hw.isSmoothAt _) (hs.subset_source m.2 (mem_univ u))

/-- The mean on the manifold over the orbifold. -/
private theorem isSmooth_and_comp_proj : F.IsSmooth (F.mean s w) ∧
    F.mean s w ∘ proj = fun u => (s.card : ℝ)⁻¹ • ∑ m : s, F.along m w u := by
  have h1 {u : Cover I X} (hu : u ∈ regular) :
      ∑ m : s, F.along m w u = ∑ᶠ v ∈ proj ⁻¹' {proj u}, w v := by
    have h2 : proj ⁻¹' {proj u} = ((fun m => move m u) '' s : Set (Cover I X)) := by
      refine subset_antisymm (fun v hv => hs.surjOn (mem_univ u) ⟨mem_univ v, hv⟩) ?_
      rintro _ ⟨m, hm, rfl⟩
      exact proj_move m (hs.subset_source hm (mem_univ u))
    rw [h2, finsum_mem_image (hs.injOn (mem_univ u) hu), finsum_mem_coe_finset,
      Finset.sum_coe_sort s fun m => F.along m w u]
    exact Finset.sum_congr rfl fun m hm => F.along_eq (isMatched hs hm hu)
  obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_of_dense (F := F) dense_regular
    ((InstantonKnot.MetricBundle.isSmooth_sum Finset.univ (isSmooth_along hs hw)).const_smul
      (s.card : ℝ)⁻¹) fun u hu z hz => by
        have hz' : z ∈ regular := by
          rw [← lift_mem_regular_iff, ← hz, lift_mem_regular_iff]
          exact hu
        rw [h1 hu, h1 hz', hz]
  have h2 : F.mean s w = f := funext fun x => by
    have h3 := congrFun hfw (lift x)
    rw [Function.comp_apply, proj_lift] at h3
    rw [h3, MetricBundle.mean_apply, Finset.sum_coe_sort s fun m => F.along m w (lift x)]
  exact ⟨h2 ▸ hf, h2 ▸ hfw⟩

namespace MetricBundle

/-- **The mean is smooth.** -/
theorem isSmooth_mean : F.IsSmooth (F.mean s w) := (isSmooth_and_comp_proj hs hw).1

/-- The mean at regular points. -/
theorem mean_proj {u : Cover I X} (hu : u ∈ regular) :
    F.mean s w (proj u) = (s.card : ℝ)⁻¹ • ∑ m ∈ s, w (move m u) := by
  refine (congrFun (isSmooth_and_comp_proj hs hw).2 u).trans ?_
  rw [Finset.sum_coe_sort s fun m => F.along m w u]
  exact congrArg _ (Finset.sum_congr rfl fun m hm => F.along_eq (isMatched hs hm hu))

/-- The mean is given by its values at the regular points. -/
theorem eq_mean {f : X → V} (hf : F.IsSmooth f)
    (h : ∀ u ∈ regular, f (proj u) = (s.card : ℝ)⁻¹ • ∑ m ∈ s, w (move m u)) : f = F.mean s w :=
  (Function.LeftInverse.surjective proj_lift).injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense hf (isSmooth_mean hs hw) dense_regular
      fun u hu => (h u hu).trans (mean_proj hs hw hu).symm)

/-- **Means commute with covariant derivatives.** -/
theorem gradient_mean : F.gradient (F.mean s w) = F.forms.mean s (F.cover.gradient w) := by
  have h1 := isSmooth_mean hs hw
  refine eq_mean (F := F.forms) hs (InstantonKnot.MetricBundle.isSmooth_gradient hw) ?_
    fun u hu => ?_
  · rw [IsSmooth, h1.gradient_comp_proj]
    exact InstantonKnot.MetricBundle.isSmooth_gradient h1
  · have h2 := congrFun h1.gradient_comp_proj u
    rw [(isSmooth_and_comp_proj hs hw).2] at h2
    have h3 := isSmooth_along hs hw
    refine h2.trans ?_
    rw [InstantonKnot.MetricBundle.gradient_const_smul
      ((InstantonKnot.MetricBundle.isSmooth_sum Finset.univ h3).isDiffAt u),
      InstantonKnot.MetricBundle.gradient_sum Finset.univ h3,
      Finset.sum_coe_sort s fun m => F.cover.gradient (F.along m w) u]
    exact congrArg _ (Finset.sum_congr rfl fun m hm => PiLp.ext fun i =>
      F.deriv_along (isMatched hs hm hu) (hw.isDiffAt _) i)

/-- **The derivatives of the mean** are at most the sums of those over the fibre. -/
theorem orderSize_mean_le (k : ℕ) (x : X) :
    F.orderSize k (F.mean s w) x ≤ ∑ m ∈ s, F.cover.orderSize k w (move m (lift x)) := by
  induction k generalizing V with
  | zero => exact enorm_mean_le w x
  | succ k ih =>
    rw [orderSize_succ, gradient_mean hs hw]
    refine (add_le_add (enorm_mean_le w x)
      (ih (F := F.forms) (InstantonKnot.MetricBundle.isSmooth_gradient hw))).trans_eq ?_
    exact Finset.sum_add_distrib.symm

end MetricBundle

/-- **Means commute with parallel pairings** with sections on the orbifold. -/
theorem IsParallelPairing.mean {V' V'' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
    {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B) {g : X → V'}
    (hg : F'.IsSmooth g) (x : X) :
    B (F.mean s w x) (g x) = F''.mean s (fun u => B (w u) (g (proj u))) x := by
  refine congrFun (MetricBundle.eq_mean hs (InstantonKnot.IsParallelPairing.isSmooth hB hw hg)
    (hB.isSmooth (MetricBundle.isSmooth_mean hs hw) hg) fun u hu => ?_) x
  rw [MetricBundle.mean_proj hs hw hu, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [Function.comp_apply, proj_move m (hs.subset_source hm (mem_univ u))]

end FurtherProofs.Orbifold
