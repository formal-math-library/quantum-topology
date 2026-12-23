/-
First order operators with coefficients close to a given one, up to finitely many perturbations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.ImplicitKernel
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Gauge invariant coordinates of first order operators

In a Hilbert space with multiplication operators let a closed space of jets `(x, ∂x, ∂̄x)` have a
Hodge decomposition: every form is a derivative `∂x` plus a holomorphic form, from a space of finite
dimension.  An operator `∂ - a ∂̄ + b` close to `∂` then has a kernel vector up to multiplication by
a holomorphic form, which is a holomorphic function of `a` and `b`, constant along gauge
transformations.

## Main definitions

* `FurtherTheory.Faithful.jetOperator`: the operator `∂ - a ∂̄ + b`.
* `FurtherTheory.Faithful.IsJetSystem`: jets with a Hodge decomposition.

## Main results

* `FurtherTheory.Faithful.IsJetSystem.exists_coordinates`: the holomorphic form of an operator.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup B]
  [NormedSpace ℂ B] {m : B →L[ℂ] H →L[ℂ] H}

/-- The operator `∂ - a ∂̄ + b` on jets. -/
def jetOperator (m : B →L[ℂ] H →L[ℂ] H) (p : B × B) : H × H × H →L[ℂ] H :=
  .fst ℂ H H ∘L .snd ℂ H (H × H) - m p.1 ∘L .snd ℂ H H ∘L .snd ℂ H (H × H) +
    m p.2 ∘L .fst ℂ H (H × H)

/-- The values of the operator. -/
theorem jetOperator_apply (m : B →L[ℂ] H →L[ℂ] H) (p : B × B) (x : H × H × H) :
    jetOperator m p x = x.2.1 - m p.1 x.2.2 + m p.2 x.1 :=
  rfl

/-- The product of a jet with a multiplier `A` with derivatives `A₁` and `A₂`. -/
def jetProduct (m : B →L[ℂ] H →L[ℂ] H) (A A₁ A₂ : B) (x : H × H × H) : H × H × H :=
  (m A x.1, m A₁ x.1 + m A x.2.1, m A₂ x.1 + m A x.2.2)

/-- **The operator on products**: its commutator with the multiplier is the derivative of the
coefficients along the gauge transformation. -/
theorem jetOperator_jetProduct [Mul B] (hm : ∀ a b x, m (a * b) x = m a (m b x)) {p : B × B}
    {r A : B} (A₁ A₂ : B) (h1 : p.1 * A = A * p.1) (h2 : r * A = A * r) (x : H × H × H) :
    jetOperator m p (jetProduct m A A₁ A₂ x) - m r (m A x.1) =
      m (A₁ - p.1 * A₂ + p.2 * A - A * p.2) x.1 + m A (jetOperator m p x - m r x.1) := by
  simp only [jetOperator_apply, jetProduct, map_add, map_sub, ← hm, h1, h2, _root_.sub_apply,
    _root_.add_apply]
  abel

/-- A closed space `W` of jets and a closed space `Y` of forms with a **Hodge decomposition**: every
form is the derivative of a jet orthogonal to the unit `e` plus an element of the finite dimensional
space `S` of holomorphic forms, in one way. -/
structure IsJetSystem (W : Submodule ℂ (H × H × H)) (Y S : Submodule ℂ H) (e : H × H × H) :
    Prop where
  isClosed_jets : IsClosed (W : Set (H × H × H))
  isClosed_forms : IsClosed (Y : Set H)
  finiteDimensional : FiniteDimensional ℂ S
  derivative_mem : ∀ x ∈ W, x.2.1 ∈ Y
  holomorphic_le : S ≤ Y
  inner_eq_zero : ∀ s ∈ S, ∀ x ∈ W, inner ℂ s x.2.1 = 0
  unit_mem : e ∈ W
  unit_ne_zero : e.1 ≠ 0
  derivative_unit : e.2.1 = 0
  eq_zero : ∀ x ∈ W, inner ℂ e.1 x.1 = 0 → x.2.1 = 0 → x = 0
  exists_eq_add : ∀ y ∈ Y, ∃ x ∈ W, inner ℂ e.1 x.1 = 0 ∧ ∃ s ∈ S, y = x.2.1 + s

variable {W : Submodule ℂ (H × H × H)} {Y S : Submodule ℂ H} {e : H × H × H}

/-- **The holomorphic form of an operator**: near zero a holomorphic function of the coefficients,
constant along gauge transformations and with injective derivative on the holomorphic forms. -/
theorem IsJetSystem.exists_coordinates [Mul B] [CompleteSpace H] [CompleteSpace B]
    (h : IsJetSystem W Y S e)
    (hm : ∀ a b x, m (a * b) x = m a (m b x)) (r : S →ₗ[ℂ] B) (hr : ∀ s, m (r s) e.1 = s)
    (hrY : ∀ s, ∀ x ∈ W, m (r s) x.1 ∈ Y) :
    ∃ (N : ℕ) (ζ : B × B → Fin N → ℂ), (∀ᶠ p in 𝓝 0, ContDiffAt ℂ ∞ ζ p ∧
      ((∀ x ∈ W, jetOperator m p x ∈ Y) → ∀ A A₁ A₂, (∀ x ∈ W, jetProduct m A A₁ A₂ x ∈ W) →
        p.1 * A = A * p.1 → (∀ s, r s * A = A * r s) →
          fderiv ℂ ζ p (0, A₁ - p.1 * A₂ + p.2 * A - A * p.2) = 0)) ∧
      ∀ β, m β e.1 ∈ S → fderiv ℂ ζ 0 (0, β) = 0 → m β e.1 = 0 := by
  have := h.finiteDimensional
  have := h.isClosed_jets.completeSpace_coe
  have := h.isClosed_forms.completeSpace_coe
  have := FiniteDimensional.complete ℂ S
  let P := Y.orthogonalProjectionOnto
  have hP : ∀ y (hy : y ∈ Y), P y = ⟨y, hy⟩ := fun y hy =>
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
  let D : B × B → W →L[ℂ] Y := fun p => P ∘L jetOperator m p ∘L W.subtypeL
  let A : S →L[ℂ] W →L[ℂ] Y := LinearMap.toContinuousLinearMap
    { toFun := fun s => P ∘L m (r s) ∘L .fst ℂ H (H × H) ∘L W.subtypeL
      map_add' := fun s t => by ext; simp
      map_smul' := fun c s => by ext; simp }
  let E : W := ⟨e, h.unit_mem⟩
  let l : W →L[ℂ] ℂ := (inner ℂ e.1 e.1)⁻¹ • (innerSL ℂ e.1 ∘L .fst ℂ H (H × H) ∘L W.subtypeL)
  have hl : ∀ x : W, l x = 0 ↔ inner ℂ e.1 x.1.1 = 0 := fun x => by
    simp [l, h.unit_ne_zero]
  have hAE : ∀ s : S, A s E = ⟨s, h.holomorphic_le s.2⟩ := fun s => by
    rw [← hP]
    exact congrArg P (hr s)
  have hD0 : ∀ x : W, D 0 x = ⟨x.1.2.1, h.derivative_mem _ x.2⟩ := fun x => by
    rw [← hP]
    refine congrArg P ?_
    simp [jetOperator_apply]
  have hbij : Function.Bijective fun x : LinearMap.ker l.toLinearMap × S => D 0 x.1 - A x.2 E := by
    constructor
    · rintro ⟨⟨x, hx⟩, s⟩ ⟨⟨x', hx'⟩, s'⟩ hxs
      have h1 : (x - x').1.2.1 = ((s - s' : S) : H) := by
        have h2 := congrArg Subtype.val hxs
        simp only [hD0, hAE, AddSubgroupClass.coe_sub] at h2
        exact sub_eq_sub_iff_sub_eq_sub.1 h2
      have h3 : s - s' = 0 := by
        have h4 := h.inner_eq_zero _ (s - s').2 _ (x - x').2
        rw [h1] at h4
        exact Subtype.ext (inner_self_eq_zero.1 h4)
      have h5 : l (x - x') = 0 := by
        rw [map_sub, show l x = 0 from hx, show l x' = 0 from hx', sub_zero]
      have h6 : x - x' = 0 := Subtype.ext (h.eq_zero _ (x - x').2 ((hl _).1 h5)
        (by rw [h1, h3, ZeroMemClass.coe_zero]))
      simp only [sub_eq_zero.1 h3, sub_eq_zero.1 h6]
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, hx0, s, hs, rfl⟩ := h.exists_eq_add y hy
      refine ⟨(⟨⟨x, hx⟩, (hl ⟨x, hx⟩).2 hx0⟩, -⟨s, hs⟩), Subtype.ext ?_⟩
      simp [hD0, hAE]
  have hDs : ContDiff ℂ ∞ D := contDiff_const.clm_comp (((contDiff_const.sub
    ((m.contDiff.comp contDiff_fst).clm_comp contDiff_const)).add
    ((m.contDiff.comp contDiff_snd).clm_comp contDiff_const)).clm_comp contDiff_const)
  obtain ⟨X, ζ, hX0, hζ0, hp⟩ := exists_kernelFamily (p₀ := 0) (Eventually.of_forall fun p =>
    hDs.contDiffAt) (by rw [hD0]; exact Subtype.ext h.derivative_unit)
    (inv_mul_cancel₀ (inner_self_ne_zero.2 h.unit_ne_zero)) hbij
  have hQ : ∀ p β (t : ℂ) (x : W), D (p + t • (0, β)) x =
      D p x + t • (P ∘L m β ∘L .fst ℂ H (H × H) ∘L W.subtypeL) x := fun p β t x => by
    refine Eq.trans (congrArg P ?_) ((map_add P _ _).trans (congrArg _ (map_smul P t _)))
    simp [jetOperator_apply, add_assoc]
  let T : S ≃L[ℂ] (Fin (Module.finrank ℂ S) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hT : ∀ p v, fderiv ℂ (T ∘ ζ) p v = 0 ↔ fderiv ℂ ζ p v = 0 := fun p v => by
    rw [T.comp_fderiv]
    exact T.map_eq_zero_iff
  refine ⟨_, T ∘ ζ, ?_, fun β hβ h0 => ?_⟩
  · filter_upwards [hp.eventually_nhds] with p hp
    obtain ⟨hXp, hζp, heq, hrig⟩ := hp.self_of_nhds
    refine ⟨T.contDiff.contDiffAt.comp p hζp, fun hpY Z Z₁ Z₂ hZW h1 h2 => (hT _ _).2 ?_⟩
    have h3 : jetOperator m p (X p) - m (r (ζ p)) (X p).1.1 = 0 := by
      have e1 := hP _ (hpY _ (X p).2)
      have e2 := hP _ (hrY (ζ p) _ (X p).2)
      exact sub_eq_zero.2 (congrArg Subtype.val (e1.symm.trans (heq.trans e2)))
    have h4 := jetOperator_jetProduct hm Z₁ Z₂ h1 (h2 (ζ p)) (X p)
    rw [h3, map_zero, add_zero] at h4
    have h5 := fderiv_kernelFamily (hXp.differentiableAt (by simp)) (hζp.differentiableAt (by simp))
      (hp.mono fun q hq => hq.2.2.1) (hQ p (Z₁ - p.1 * Z₂ + p.2 * Z - Z * p.2))
    refine hrig (⟨_, hZW _ (X p).2⟩ + fderiv ℂ X p (0, Z₁ - p.1 * Z₂ + p.2 * Z - Z * p.2)) _ ?_
    have h6 : D p ⟨_, hZW _ (X p).2⟩ - A (ζ p) ⟨_, hZW _ (X p).2⟩ =
        P (m (Z₁ - p.1 * Z₂ + p.2 * Z - Z * p.2) (X p).1.1) :=
      (map_sub P _ _).symm.trans (congrArg P h4)
    rw [map_add, map_add, add_sub_add_comm, h6, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm]
    exact h5
  · obtain ⟨hXp, hζp, -, -⟩ := hp.self_of_nhds
    have h5 := fderiv_kernelFamily (hXp.differentiableAt (by simp)) (hζp.differentiableAt (by simp))
      (hp.mono fun q hq => hq.2.2.1) (hQ 0 β)
    rw [(hT _ _).1 h0, hζ0, map_zero, zero_apply, zero_apply, add_zero, hD0, hX0] at h5
    have h6 := congrArg (fun y : Y => inner ℂ (m β e.1) (y : H))
      ((congrArg (_ + ·) (hP _ (h.holomorphic_le hβ)).symm).trans h5)
    simpa [inner_add_right, h.inner_eq_zero _ hβ _ (fderiv ℂ X 0 (0, β)).2] using h6

end FurtherTheory.Faithful
