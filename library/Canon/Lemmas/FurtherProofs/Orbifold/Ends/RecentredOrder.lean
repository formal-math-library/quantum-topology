/-
Covariant derivatives of all orders for two connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre

/-!
# Covariant derivatives for two connections

Let two connections of a bundle over an orbifold differ by a form which is bounded with its
derivatives.  Then the covariant derivatives of all orders for one of them are bounded by those for
the other one.  So both connections give the same Sobolev spaces.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_orderSize_recentre`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal

noncomputable section

namespace FurtherProofs

universe u

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F F' : MetricBundle T V}
  {b : Fin n → M → V →ₗ[ℝ] V}

/-- The connection of the bundle `F'` differs by `b` from that of `F`. -/
private structure IsTwist (F F' : MetricBundle T V) (b : Fin n → M → V →ₗ[ℝ] V) : Prop where
  turn_eq : F'.turn = F.turn
  form_eq (k : T.Index) (i : Fin n) (x : M) (p : V) :
    F'.form k i x p = F.form k i x p + F.turn k x (b i x ((F.turn k x).symm p))

omit [CompleteSpace E] in
private theorem IsTwist.read_eq (h : IsTwist F F' b) (k : T.Index) (f : M → V) :
    F'.read k f = F.read k f :=
  funext fun x => congrArg (fun t : T.Index → M → V ≃ₗᵢ[ℝ] V => t k x (f x)) h.turn_eq

omit [CompleteSpace E] in
private theorem IsTwist.isSmooth_iff (h : IsTwist F F' b) {f : M → V} :
    F'.IsSmooth f ↔ F.IsSmooth f := by
  simp only [MetricBundle.IsSmooth, h.read_eq]

omit [CompleteSpace E] in
private theorem IsTwist.deriv_eq (h : IsTwist F F' b) (i : Fin n) (f : M → V) (x : M) :
    F'.deriv i f x = F.deriv i f x + b i x (f x) := by
  simp only [MetricBundle.deriv, h.read_eq, h.turn_eq, h.form_eq, ← add_assoc, map_add]
  simp only [MetricBundle.read, LinearIsometryEquiv.symm_apply_apply]

private theorem IsTwist.forms [FiniteDimensional ℝ V] (h : IsTwist F F' b) :
    IsTwist F.forms F'.forms fun i x => mapForm n (b i x) where
  turn_eq := by
    ext k x a j
    rw [F.forms_turn_apply, F'.forms_turn_apply, h.turn_eq]
  form_eq k i x a := by
    ext j
    have h1 : F.forms.turn k x (mapForm n (b i x) ((F.forms.turn k x).symm a)) j =
        F.turn k x (b i x ((F.turn k x).symm (a j))) := by
      obtain ⟨a, rfl⟩ := (F.forms.turn k x).surjective a
      simp only [LinearIsometryEquiv.symm_apply_apply, F.forms_turn_apply, map_sum, map_smul,
        mapForm_apply]
    rw [PiLp.add_apply, F.forms_form_apply, F'.forms_form_apply, h.form_eq, h1]
    abel

end InstantonKnot

namespace Orbifold

open InstantonKnot (IsTwist mapForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

omit [I.Boundaryless] in
private theorem gradient_eq_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F F' : MetricBundle T V} {b : Fin n → X → V →ₗ[ℝ] V}
    (h : IsTwist F.cover F'.cover fun i => b i ∘ proj) (f : X → V) :
    F'.gradient f = fun x => F.gradient f x + WithLp.toLp 2 fun i => b i x (f x) := by
  refine funext fun x => PiLp.ext fun i => (h.deriv_eq i (f ∘ proj) (lift x)).trans ?_
  rw [Function.comp_apply, Function.comp_apply, proj_lift]
  rfl

/-- The sizes of the covariant derivatives for two connections which differ by the product with a
bounded form. -/
private theorem exists_orderSize_le_twist {V' : Type u} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {G : MetricBundle T V'}
    {a : X → PiLp 2 fun _ : Fin n => V'} (ha : G.forms.IsSmooth a) (m : ℕ) {C : ℝ≥0}
    (hC : ∀ x, G.forms.orderSize m a x ≤ C) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F F' : MetricBundle T V}
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] V} (hB : IsParallelPairing G F F B)
    (h : IsTwist F.cover F'.cover fun i => (fun x => B (a x i)) ∘ proj) :
    ∃ K : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x,
      F'.orderSize m f x ≤ K * F.orderSize m f x ∧ F.orderSize m f x ≤ K * F'.orderSize m f x := by
  induction m generalizing V with
  | zero => exact ⟨1, fun f _ x => by simp [MetricBundle.orderSize_zero]⟩
  | succ m ih =>
    have hC' (x : X) := (MetricBundle.orderSize_le_orderSize m.le_succ).trans (hC x)
    obtain ⟨K₁, h1⟩ := ih hC' hB h
    obtain ⟨K₂, h2⟩ := ih hC' (F' := F'.forms) hB.forms h.forms
    have hP := hB.flip.forms.flip
    obtain ⟨K₃, h3⟩ := hP.exists_orderSize_le_mul m C
    refine ⟨1 + K₂ * (1 + K₃) + (1 + K₂ * (1 + K₂ * (K₃ * K₁))), fun f hf x => ?_⟩
    have hf' : F'.IsSmooth f := h.isSmooth_iff.2 hf
    have hg := MetricBundle.isSmooth_gradient hf
    have hg' := MetricBundle.isSmooth_gradient hf'
    have hp := hP.isSmooth ha hf
    have hp' : F'.forms.IsSmooth fun y => (mapForm n ∘ₗ B.flip).flip (a y) (f y) :=
      h.forms.isSmooth_iff.2 hp
    have e1 := gradient_eq_add h f
    have h5 : F.orderSize m f x ≤ F.orderSize (m + 1) f x :=
      MetricBundle.orderSize_le_orderSize m.le_succ
    have h6 : F'.orderSize m f x ≤ F'.orderSize (m + 1) f x :=
      MetricBundle.orderSize_le_orderSize m.le_succ
    have h7 : F.forms.orderSize m (fun y => (mapForm n ∘ₗ B.flip).flip (a y) (f y)) x ≤
        K₃ * F.orderSize m f x := h3 a f x ha hf (hC' x)
    have e2 : F.gradient f = fun y => F'.gradient f y +
        (-1 : ℝ) • (mapForm n ∘ₗ B.flip).flip (a y) (f y) := by
      rw [e1]
      refine funext fun y => PiLp.ext fun i => ?_
      simp
    have h8 : F.forms.orderSize m (F'.gradient f) x ≤ F.orderSize (m + 1) f x +
        K₃ * F.orderSize (m + 1) f x := by
      rw [e1]
      exact (MetricBundle.orderSize_add_le m hg hp x).trans
        (add_le_add le_add_self (h7.trans (mul_le_mul' le_rfl h5)))
    have h9 : F'.forms.orderSize m (F.gradient f) x ≤ F'.orderSize (m + 1) f x +
        K₂ * (K₃ * (K₁ * F'.orderSize (m + 1) f x)) := by
      rw [e2]
      refine (MetricBundle.orderSize_add_le m hg' (hp'.const_smul (-1)) x).trans
        (add_le_add le_add_self ?_)
      rw [MetricBundle.orderSize_const_smul m hp', enorm_neg, enorm_one, one_mul]
      exact (h2 _ hp x).1.trans (mul_le_mul' le_rfl (h7.trans (mul_le_mul' le_rfl
        ((h1 f hf x).2.trans (mul_le_mul' le_rfl h6)))))
    constructor
    · calc F'.orderSize (m + 1) f x = ‖f x‖ₑ + F'.forms.orderSize m (F'.gradient f) x := rfl
        _ ≤ F.orderSize (m + 1) f x + K₂ * (F.orderSize (m + 1) f x +
              K₃ * F.orderSize (m + 1) f x) :=
            add_le_add (F.enorm_le_orderSize _ f x) ((h2 _ (h.forms.isSmooth_iff.1 hg') x).1.trans
              (mul_le_mul' le_rfl h8))
        _ = (1 + K₂ * (1 + K₃)) * F.orderSize (m + 1) f x := by ring
        _ ≤ _ := by
          push_cast
          exact mul_le_mul' le_self_add le_rfl
    · calc F.orderSize (m + 1) f x = ‖f x‖ₑ + F.forms.orderSize m (F.gradient f) x := rfl
        _ ≤ F'.orderSize (m + 1) f x + K₂ * (F'.orderSize (m + 1) f x +
              K₂ * (K₃ * (K₁ * F'.orderSize (m + 1) f x))) :=
            add_le_add (F'.enorm_le_orderSize _ f x) ((h2 _ hg x).2.trans (mul_le_mul' le_rfl h9))
        _ = (1 + K₂ * (1 + K₂ * (K₃ * K₁))) * F'.orderSize (m + 1) f x := by ring
        _ ≤ _ := by
          push_cast
          exact mul_le_mul' le_add_self le_rfl

variable {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A)
  (m : ℕ) {C : ℝ≥0} (hC : ∀ x, F.forms.orderSize m A x ≤ C)
include hC

/-- **Covariant derivatives for two connections** which differ by a bounded form. -/
theorem QuaternionBundle.exists_orderSize_recentre : ∃ K : ℝ≥0, ∀ a, F.forms.IsSmooth a → ∀ x,
    (F.recentre hA).forms.orderSize m a x ≤ K * F.forms.orderSize m a x ∧
      F.forms.orderSize m a x ≤ K * (F.recentre hA).forms.orderSize m a x :=
  exists_orderSize_le_twist hA m hC
    (B := mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip))
    F.isParallelPairing_lie.forms (IsTwist.forms ⟨rfl, fun _ _ _ _ => rfl⟩)

end Orbifold

end FurtherProofs
