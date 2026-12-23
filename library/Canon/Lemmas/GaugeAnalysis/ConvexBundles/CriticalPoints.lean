/-
Critical points of the perturbed Chern-Simons functional over some charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Gradients
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeHessian
import Canon.Lemmas.Supplements.InstantonWeb.Curvature

/-!
# Critical points and the charts of an atlas

A marked connection is a critical point of the perturbed Chern-Simons functional exactly if its
restriction to some charts is, and then the one is non-degenerate exactly if the other is.

## Main results

* `InstantonWeb.mem_criticalSet_part_iff`: critical points.
* `InstantonWeb.isNondegenerate_part_iff`: non-degenerate ones.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {ι : Type}
  {κ : ι → A.Index} {hκ : A.Covers κ} {hi : κ.Injective} {Q : BifoldBundle A} {B : FrameOneForm A}
  (hB : Q.IsConnection B) {L : SpinLift Q (U \ (S ∪ w))} {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
  (g : BifoldMetric A) (ho : A.IsOriented)

include hB hL in
/-- The gradient of the perturbed Chern-Simons functional restricts. -/
theorem vectorField_part : vectorField (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ) =
    vectorField g π L B ∘ κ := by
  rw [vectorField, π.gradient_part hB hL g]
  rfl

include hB hL ho in
/-- **A connection is critical exactly if its restriction is.** -/
theorem mem_criticalSet_part_iff :
    B ∘ κ ∈ criticalForms (g.part hκ) (π.onAtlas (A.part hκ)) L' ↔
      B ∈ criticalForms g π L := by
  constructor
  · rintro ⟨-, h⟩
    rw [vectorField_part hB hL π g] at h
    refine ⟨hB, fun i x hx => ?_⟩
    have h1 := (Supplements.isOneForm_vectorField g ho π L hB).eq_zero_of_part hκ (i := i)
      (x := x) fun j y hy _ => (indicator_of_mem hy _).trans (h j y hy)
    rwa [indicator_of_mem hx] at h1
  · rintro ⟨-, h⟩
    exact ⟨hB.part hκ, fun j x hx => by
      rw [vectorField_part hB hL π g]
      exact h (κ j) x hx⟩

/-- The derivative in time of a component of a smooth path of forms. -/
theorem deriv_component {D : Set (Coord 3)} (hD : IsOpen D) {f : ℝ × Coord 3 → End3}
    (hs : ContDiffOn ℝ ∞ f (univ ×ˢ D)) (h0 : ∀ t, ∀ x ∉ D, f (t, x) = 0)
    (hf : ∀ p, star (f p) = -f p) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => deriv (fun s => f (s, x)) t) D ∧
      (∀ x ∉ D, deriv (fun s => f (s, x)) t = 0) ∧
        (∀ x, star (deriv (fun s => f (s, x)) t) = -deriv (fun s => f (s, x)) t) ∧
          ∀ x ∈ D, HasDerivAt (fun s => f (s, x)) (deriv (fun s => f (s, x)) t) t := by
  have hd : ∀ x ∈ D, HasDerivAt (fun s => f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t := fun x hx =>
    (((hs.contDiffAt ((isOpen_univ.prod hD).mem_nhds ⟨trivial, hx⟩)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h1 : ∀ x ∉ D, deriv (fun s => f (s, x)) t = 0 := fun x hx => by
    simp only [h0 _ x hx]
    exact deriv_const t 0
  refine ⟨ContDiffOn.congr ?_ fun x hx => (hd x hx).deriv, h1, fun x => ?_,
    fun x hx => (hd x hx).deriv ▸ hd x hx⟩
  · exact ((hs.fderiv_of_isOpen (isOpen_univ.prod hD) (m := ∞) le_rfl).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨trivial, hx⟩).clm_apply contDiffOn_const
  · by_cases hx : x ∈ D
    · rw [(hd x hx).deriv]
      exact ((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt t (hd x hx)).unique
        ((hd x hx).neg.congr_of_eventuallyEq (.of_forall fun s => hf (s, x)))
    · rw [h1 x hx]
      exact (map_zero (starL' ℝ : End3 ≃L[ℝ] End3)).trans neg_zero.symm

omit [IsManifold I ∞ M] [T2Space M] in
/-- The derivative of a smooth path of sections is a section. -/
theorem isZeroForm_deriv {γ : ℝ → FrameZeroForm A} (hγ : ∀ s, Q.IsZeroForm (γ s))
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => γ p.1 i p.2) (univ ×ˢ A.domain i)) (t : ℝ) :
    Q.IsZeroForm fun i x => deriv (fun s => γ s i x) t := by
  have h := fun i => deriv_component (A.isOpen_domain i) (hs i) (fun s => (hγ s).2.1 i)
    (fun p => (hγ p.1).2.2.1 i p.2) t
  refine ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i j U ψ hψ r hr hf => ?_⟩
  exact (((h j).2.2.2 _ (hψ.2.2.1 hr)).mul_const (Q.transition i j r (ψ r))).unique
    ((((h i).2.2.2 r (hψ.2.1 hr)).const_mul (Q.transition i j r (ψ r))).congr_of_eventuallyEq
      (.of_forall fun s => (hγ s).2.2.2 i j U ψ hψ r hr hf))

omit [IsManifold I ∞ M] [T2Space M] in
/-- The derivative of a smooth path of one-forms is a one-form. -/
theorem isOneForm_deriv {b : ℝ → FrameOneForm A} (hb : ∀ s, Q.IsOneForm (b s))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => b p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) : Q.IsOneForm fun i x μ => deriv (fun s => b s i x μ) t := by
  have h := fun i μ => deriv_component (A.isOpen_domain i) (hs i μ)
    (fun s x hx => congrFun ((hb s).2.1 i x hx) μ) (fun p => (hb p.1).2.2.1 i p.2 μ) t
  refine ⟨fun i μ => (h i μ).1, fun i x hx => funext fun μ => (h i μ).2.1 x hx,
    fun i x μ => (h i μ).2.2.1 x, fun i j U ψ hψ r hr hf μ => ?_⟩
  exact ((HasDerivAt.fun_sum fun ν (_ : ν ∈ Finset.univ) => ((h j ν).2.2.2 _
    (hψ.2.2.1 hr)).const_smul (jacobian ψ r ν μ)).mul_const (Q.transition i j r (ψ r))).unique
      ((((h i μ).2.2.2 r (hψ.2.1 hr)).const_mul (Q.transition i j r (ψ r))).congr_of_eventuallyEq
        (.of_forall fun s => (hb s).2.2.2 i j U ψ hψ r hr hf μ))

variable {b : FrameOneForm A} (hb : Q.IsOneForm b)

include hB hb in
/-- The derivative of the gradient is a one-form. -/
theorem isOneForm_gradientDeriv : Q.IsOneForm (π.gradientDeriv g L B b) :=
  isOneForm_deriv (fun s => isOneForm_gradient π g L (isConnection_line hB hb s))
    (fun i μ => contDiffOn_gradient (isConnection_line hB hb) (isSmoothFormFamily_line hB hb) π g L
      i μ) 0

include hB hL hb in
/-- The derivative of the gradient restricts. -/
theorem gradientDeriv_part : (π.onAtlas (A.part hκ)).gradientDeriv (g.part hκ) L'
    (B ∘ κ) (b ∘ κ) = π.gradientDeriv g L B b ∘ κ := by
  funext j x μ
  refine congrArg (fun f : ℝ → End3 => deriv f 0) (funext fun s => ?_)
  exact congrFun₃ (π.gradient_part (isConnection_line hB hb s) hL g) j x μ

include hB hL hb in
/-- The extended Hessian restricts. -/
theorem extendedHessian_part (γ : FrameZeroForm A) :
    extendedHessian (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ) (γ ∘ κ, b ∘ κ) =
      ((extendedHessian g π L B (γ, b)).1 ∘ κ, (extendedHessian g π L B (γ, b)).2 ∘ κ) := by
  rw [extendedHessian, gradientDeriv_part hB hL π g hb]
  rfl

include hB hb ho in
/-- The extended Hessian of a pair of forms is a pair of forms on the charts. -/
theorem exists_extendedHessian_eq {γ : FrameZeroForm A} (hγ : Q.IsZeroForm γ) :
    ∃ v : FramePair A, Q.IsZeroForm v.1 ∧ Q.IsOneForm v.2 ∧ ∀ i, ∀ x ∈ A.domain i,
      v.1 i x = (extendedHessian g π L B (γ, b)).1 i x ∧
        v.2 i x = (extendedHessian g π L B (γ, b)).2 i x := by
  have h1 : ((0 : FrameZeroForm A), π.gradientDeriv g L B b) ∈ pairForms Q :=
    ⟨(pairForms Q).zero_mem.1, isOneForm_gradientDeriv hB π g hb⟩
  obtain ⟨h2, h3⟩ := (pairForms Q).add_mem (freePart_mem g ho hB (u := (γ, b)) ⟨hγ, hb⟩) h1
  refine ⟨_, h2, h3, fun i x hx => ⟨?_, ?_⟩⟩
  · simp [freePart, extendedHessian, hx]
  · funext μ
    simp only [freePart, extendedHessian, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
      indicator_of_mem hx]
    abel

include hB hL ho in
/-- **A connection is non-degenerate exactly if its restriction is.** -/
theorem isNondegenerate_part_iff :
    IsNondegenerate (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ) ↔
      IsNondegenerate g π L B := by
  constructor
  · rintro h ⟨γ, b⟩ (hγ : Q.IsZeroForm γ) (hb : Q.IsOneForm b) h0
    have h1 := h (γ ∘ κ, b ∘ κ) (hγ.part hκ) (hb.part hκ) fun j x hx => by
      rw [extendedHessian_part hB hL π g hb]
      exact h0 (κ j) x hx
    rw [Prod.mk_eq_zero] at h1 ⊢
    exact ⟨funext fun i => funext fun x => hγ.eq_zero_of_part hκ fun j y _ _ =>
      congrFun (congrFun h1.1 j) y, funext fun i => funext fun x => hb.eq_zero_of_part hκ
        fun j y _ _ => congrFun (congrFun h1.2 j) y⟩
  · rintro h ⟨γ, b⟩ hγ hb h0
    obtain ⟨γ, hγ', rfl⟩ := exists_isZeroForm_part hi hγ
    obtain ⟨b, hb', rfl⟩ := exists_isOneForm_part hB hb
    rw [extendedHessian_part hB hL π g hb'] at h0
    have h1 := h (γ, b) hγ' hb' fun i x hx => ?_
    · rw [Prod.mk_eq_zero] at h1 ⊢
      rw [h1.1, h1.2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨v, hv, hv', e⟩ := exists_extendedHessian_eq (L := L) hB π g ho hb' hγ'
      rw [← (e i x hx).1, ← (e i x hx).2]
      exact ⟨hv.eq_zero_of_part hκ fun j y hy _ => (e _ y hy).1.trans (h0 j y hy).1,
        hv'.eq_zero_of_part hκ fun j y hy _ => (e _ y hy).2.trans (h0 j y hy).2⟩

end InstantonWeb
