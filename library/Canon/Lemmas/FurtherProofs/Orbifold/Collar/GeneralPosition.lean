/-
Paths in a collar without relations of gradients are in general position.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Obstructions
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SliceRelations

/-!
# General position in a collar

A path of connections in a collar is in general position, if the two relations between the gradients
of the perturbations and of the Chern-Simons function hold on no interval on which the path moves
out of its gauge orbit: by the theorem of Baire dependent gradients give one of the relations on a
smaller interval, and the velocity is orthogonal to the gauge orbits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isGeneralInCollar_of_forall`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (pathVelocity)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The gradient is tangent to the gauge orbit only where it is zero. -/
private theorem SliceTerm.gradient_eq_zero {S : SliceTerm F} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) {ξ : N → ℍ[ℝ]} (hξ : F.IsTest ξ) (h : F.covForm A ξ = -S.gradient A) :
    S.gradient A = 0 := by
  have hS := (S.isConnection_gradient hA).1
  have hS' : (F.recentre hA.1).forms.IsSmooth (S.gradient A) := hS
  have hξ' : (F.recentre hA.1).IsSmooth ξ := hξ.isSmooth
  have h1 := (F.recentre hA.1).integral_inner_divergence hξ' hS' (.inl hξ.hasCompactSupport)
  simp only [QuaternionBundle.divergence_recentre, S.divergence_gradient hA, inner_zero_right,
    integral_zero, QuaternionBundle.gradient_recentre, h, Pi.neg_apply, inner_neg_left,
    integral_neg, neg_neg] at h1
  have h2 : SmoothSection.mk F.forms _ hS = 0 :=
    inner_self_eq_zero (𝕜 := ℝ).1 ((SmoothSection.inner_def _ _).trans h1.symm)
  exact congrArg DFunLike.coe h2

namespace QuaternionBundle

variable {P Q : SliceTerm F} {φ b : ℝ → ℝ} {ε α β γ δ : ℝ}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **A path in a collar is in general position** if there is no relation of gradients on an
interval on which it moves out of its gauge orbit. -/
theorem isGeneralInCollar_of_forall (hb : IsCollarWeight φ b α β γ δ) (hε : ε * ε = 1)
    (ha : F.IsConnectionPath a)
    (hv : ∀ t x, ε * t ∈ Icc α δ →
      pathVelocity a t x = -(φ (ε * t) • P + b (ε * t) • Q).gradient (a t) x)
    (hflat : ∀ A, F.IsConnection A → F.starCurvature A = 0 →
      ∃ x i, F.covExtDeriv A (Q.toFun A) (i + 1) (i + 2) x ≠ 0)
    (h : ∀ r₁ r₂ D : ℝ, (∀ t ∈ Ioo r₁ r₂, ε * t ∈ Ioo α β ∧
        (P.IsSpanned D (a t) (Q.toFun (a t)) ∨
          P.IsTied D (ha.isConnection t) (Q.isConnection (ha.isConnection t)))) →
      ∀ᵐ t, t ∈ Ioo r₁ r₂ → ∃ ξ, F.IsTest ξ ∧ F.covForm (a t) ξ = pathVelocity a t) :
    F.IsGeneralInCollar P Q ε α β a := by
  have hεt : Continuous fun t => ε * t := continuous_const.mul continuous_id
  -- the velocity at the beginning of the collar
  have h1 {t : ℝ} (ht : ε * t ∈ Ioo α β) (x : N) :
      pathVelocity a t x = -(F.starCurvature (a t) x + b (ε * t) • Q.toFun (a t) x) := by
    rw [hv t x ⟨ht.1.le, ht.2.le.trans hb.le⟩, hb.early_eq_zero _ ht.2]
    show -(F.starCurvature (a t) x + ((0 : ℝ) • P.toFun (a t) x + b (ε * t) • Q.toFun (a t) x)) = _
    rw [zero_smul, zero_add]
  -- the path does not rest
  have h2 {r₁ r₂ D : ℝ} (hr : r₁ < r₂) (h3 : ∀ t ∈ Ioo r₁ r₂, ε * t ∈ Ioo α β ∧
      (P.IsSpanned D (a t) (Q.toFun (a t)) ∨
        P.IsTied D (ha.isConnection t) (Q.isConnection (ha.isConnection t)))) : False := by
    have h4 : ∀ᵐ t, t ∈ Ioo r₁ r₂ → pathVelocity a t = 0 := (h r₁ r₂ D h3).mono fun t h4 ht => by
      obtain ⟨ξ, hξ, h5⟩ := h4 ht
      have h6 : pathVelocity a t = -(φ (ε * t) • P + b (ε * t) • Q).gradient (a t) :=
        funext fun x => hv t x ⟨(h3 t ht).1.1.le, (h3 t ht).1.2.le.trans hb.le⟩
      rw [h6, SliceTerm.gradient_eq_zero (ha.isConnection t) hξ (h5.trans h6), neg_zero]
    have h5 (x : N) : EqOn (fun t => pathVelocity a t x) 0 (Ioo r₁ r₂) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' measurableSet_Ioo).2
        (h4.mono fun t h5 ht => congrFun (h5 ht) x)) isOpen_Ioo ?_ continuousOn_const
      exact fun t _ => (MetricBundle.hasDerivAt_cylinder
        (ha.velocity.isSmooth.isDiffAt (t, x))).continuousAt.continuousWithinAt
    have h6 {t s : ℝ} (ht : t ∈ Ioo r₁ r₂) (hs : s ∈ Ioo r₁ r₂) : a t = a s := by
      refine funext fun x => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun t _ => ?_)
        (h5 x) ht hs
      exact (MetricBundle.hasDerivAt_cylinder
        (ha.isSmooth.isDiffAt (t, x))).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hr
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 ht.2
    have hs' : s ∈ Ioo r₁ r₂ := ⟨ht.1.trans hs.1, hs.2⟩
    have h7 (x : N) := neg_eq_zero.1 ((h1 (h3 t ht).1 x).symm.trans (h5 x ht))
    have h8 (x : N) := neg_eq_zero.1 ((h1 (h3 s hs').1 x).symm.trans (h5 x hs'))
    have h9 : b (ε * s) - b (ε * t) ≠ 0 := fun h9 => hs.1.ne' (by
      have h10 := hb.strictMonoOn.injOn (Ioo_subset_Icc_self (h3 s hs').1)
        (Ioo_subset_Icc_self (h3 t ht).1) (sub_eq_zero.1 h9)
      linear_combination ε * h10 - (s - t) * hε)
    have h10 (x : N) : Q.toFun (a t) x = 0 := by
      refine (smul_eq_zero.1 ?_).resolve_left h9
      rw [sub_smul, ← add_sub_add_left_eq_sub _ _ (F.starCurvature (a t) x), h7, sub_zero,
        h6 ht hs', h8]
    obtain ⟨x, i, h11⟩ := hflat _ (ha.isConnection t) (funext fun x => by simpa [h10] using h7 x)
    have h12 := covExtDeriv_smul (A := a t) ((Q.isConnection (ha.isConnection t)).1.isDiffAt x) 0
      (i + 1) (i + 2)
    rw [zero_smul, zero_smul] at h12
    exact h11 (by rwa [show Q.toFun (a t) = 0 from funext h10])
  -- intervals at the beginning of the collar
  have h3 {p : ℝ → Prop} {t : ℝ} (ht : ε * t ∈ Ioo α β) (hp : ∀ᶠ s in 𝓝 t, p s) :
      ∃ r₁ r₂, r₁ < r₂ ∧ ∀ s ∈ Ioo r₁ r₂, ε * s ∈ Ioo α β ∧ p s := by
    obtain ⟨r₁, r₂, h4, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((hεt.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)).and hp)
    exact ⟨r₁, r₂, h4.1.trans h4.2, h5⟩
  refine ⟨fun t ht h4 => ?_, fun t ht h4 => ?_, hflat _ (ha.isConnection _)⟩
  · obtain ⟨r₁, r₂, hr, h5⟩ := h3 ht h4
    obtain ⟨r₃, r₄, D, h6, h7, h8, h9⟩ := SliceTerm.exists_Ioo_isTied (S := Q) (R := P) ha hr
      (b := fun t => b (ε * t)) (hb.contDiff.continuous.comp hεt).continuousOn
      (fun t ht => (hb.pos (h5 t ht).1).ne') (fun t ht => h1 (h5 t ht).1)
      fun t ht => not_not.1 (h5 t ht).2
    exact h2 h7 fun t ht => ⟨(h5 t (Ioo_subset_Ioo h6 h8 ht)).1, .inr (h9 t ht)⟩
  · obtain ⟨r₁, r₂, hr, h5⟩ := h3 ht h4
    obtain ⟨r₃, r₄, D, h6, h7, h8, h9⟩ := SliceTerm.exists_Ioo_isSpanned (S := Q) (R := P) ha hr
      fun t ht => not_not.1 (h5 t ht).2
    exact h2 h7 fun t ht => ⟨(h5 t (Ioo_subset_Ioo h6 h8 ht)).1, .inl (h9 t ht)⟩

end QuaternionBundle

end FurtherProofs.Orbifold
