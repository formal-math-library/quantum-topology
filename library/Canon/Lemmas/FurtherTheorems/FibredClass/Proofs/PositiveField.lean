/-
Real classes with a closed one-form that is positive along a given field.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.FibredForm
import Canon.Lemmas.CircleFibration.ForwardCone
import Canon.Lemmas.Manifold.PointsInto
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Manifold3.ThurstonNorm.Proofs.SeminormAssembly
import Canon.FurtherTheorems.FibredClass

/-!
# Classes positive along a field

On a compact 3-manifold the real classes with a closed one-form positive along a fixed field make
an open convex cone, and the integral ones among them are the classes of maps to the circle that
turn forward along the field.  A class is fibred when it lies in such a cone, for a field tangent
to the boundary.

## Main results

* `FurtherTheorems.FibredClass.exists_represents`: every real class has a closed one-form.
* `FurtherTheorems.FibredClass.isFibred_iff_exists_field`: fibred classes are those positive along a
  field tangent to the boundary.
* `FurtherTheorems.FibredClass.IsPositiveAlong.exists_forall_ge`: openness of the cone.
* `FurtherTheorems.FibredClass.IsPositiveAlong.exists_forward`: integral classes in the cone.
-/

open Set Filter Topology Manifold3 Checks.FibredForm
open scoped Manifold ContDiff Real

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {η η' : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {v w : RealFirstCohomology N x₀}

/-- The class of a sum of closed forms is the sum of their classes. -/
theorem Represents.add (h : Represents η v) (h' : Represents η' w) :
    Represents (η + η') (v + w) := by
  refine ⟨h.1.add h'.1, by rw [Manifold.extDeriv_add h.1 h'.1, h.2.1, h'.2.1, add_zero],
    fun c γ hc hγ => ?_⟩
  have hi := fun {η} {u : RealFirstCohomology N x₀} (hη : Represents η u) =>
    (continuous_speed (exists_isPrimitiveAt hη.1 hη.2.1) hc).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1
  refine (intervalIntegral.integral_add (hi h) (hi h')).trans ?_
  exact congrArg₂ (· + ·) (h.2.2 c γ hc hγ) (h'.2.2 c γ hc hγ)

/-- The class of a multiple of a closed form is the multiple of its class. -/
theorem Represents.smul (h : Represents η v) (t : ℝ) : Represents (t • η) (t • v) := by
  refine ⟨h.1.const_smul t, by rw [Manifold.extDeriv_smul, h.2.1, smul_zero],
    fun c γ hc hγ => ?_⟩
  refine (intervalIntegral.integral_const_mul t _).trans ?_
  exact congrArg (t * ·) (h.2.2 c γ hc hγ)

/-- A linear combination of closed forms has the linear combination of their classes. -/
theorem represents_sum_smul {ι : Type*} (S : Finset ι) (s : ι → ℝ)
    {β : ι → (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {b : ι → RealFirstCohomology N x₀} (h : ∀ i, Represents (β i) (b i)) :
    Represents (∑ i ∈ S, s i • β i) (∑ i ∈ S, s i • b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Manifold.isSmoothForm_zero, funext Manifold.LocalCohomology.extDeriv_zero_apply,
      fun c γ hc hγ => intervalIntegral.integral_zero⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((h i).smul _).add ih

/-- The value of a closed form on a smooth field is continuous. -/
theorem Represents.continuousOn_apply (h : Represents η v) {U : Set N} (hU : IsOpen U)
    {σ : (y : N) → TangentSpace (𝓡∂ 3) y}
    (hσ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => (⟨y, σ y⟩ : TangentBundle (𝓡∂ 3) N)) U) :
    ContinuousOn (fun y => η y ![σ y]) U := fun y hy => by
  obtain ⟨f, hf⟩ := exists_isPrimitiveAt h.1 h.2.1 y
  refine (ContinuousAt.congr ?_ (hf.mono fun z hz => (hz.2 (σ z)).symm)).continuousWithinAt
  exact (Manifold.contMDiffAt_mfderiv_apply hf.self_of_nhds.1
    ((hσ y hy).contMDiffAt (hU.mem_nhds hy))).continuousAt

/-- The class `v` is **positive along** the field `X`: it is represented by a closed one-form that
is positive on `X`. -/
def IsPositiveAlong (X : (x : N) → TangentSpace (𝓡∂ 3) x) (v : RealFirstCohomology N x₀) : Prop :=
  ∃ η, Represents η v ∧ ∀ x, 0 < η x ![X x]

variable {X : (x : N) → TangentSpace (𝓡∂ 3) x}

/-- A positive multiple of a class that is positive along a field is so too. -/
theorem IsPositiveAlong.smul (h : IsPositiveAlong X v) {t : ℝ} (ht : 0 < t) :
    IsPositiveAlong X (t • v) := by
  obtain ⟨η, hη, hpos⟩ := h
  exact ⟨_, hη.smul t, fun x => mul_pos ht (hpos x)⟩

/-- The fibred classes are those that are positive along a smooth field tangent to the boundary. -/
theorem isFibred_iff_exists_field [T2Space N] [SigmaCompactSpace N] :
    IsFibred v ↔ ∃ X : (x : N) → TangentSpace (𝓡∂ 3) x,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0) ∧
      IsPositiveAlong X v := by
  constructor
  · rintro ⟨η, hη, h0, hb⟩
    have hlin : ∀ x, IsLinearMap ℝ fun u : EuclideanSpace ℝ (Fin 3) => η x ![u] := fun x => by
      have e : ∀ u : TangentSpace (𝓡∂ 3) x, η x (Function.update ![0] 0 u) = η x ![u] := fun u =>
        congrArg (η x) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
      exact ⟨fun u u' => (e _).symm.trans (((η x).map_update_add _ 0 u u').trans
          (congrArg₂ (· + ·) (e u) (e u'))),
        fun c u => (e _).symm.trans (((η x).map_update_smul _ 0 c u).trans (congrArg _ (e u)))⟩
    obtain ⟨X, hX, htan, hpos⟩ := Circle.exists_field_pos_on (A := univ) hlin
      (fun U σ hU hσ => hη.continuousOn_apply hU hσ) isClosed_univ fun x _ => by
        obtain ⟨u, hu, hu0⟩ : ∃ u : EuclideanSpace ℝ (Fin 3),
            ((𝓡∂ 3).IsBoundaryPoint x → u 0 = 0) ∧ η x ![u] ≠ 0 := by
          by_cases hx : (𝓡∂ 3).IsBoundaryPoint x
          · obtain ⟨u, hu, hu0⟩ := hb x hx
            exact ⟨u, fun _ => (Manifold.mem_boundaryTangentSpace_iff hx u).1 hu, hu0⟩
          · by_contra! hc
            refine h0 x (ContinuousAlternatingMap.ext fun u => ?_)
            have h1 := hc (u 0) fun h => absurd h hx
            rwa [show ![u 0] = u from funext fun i => by rw [Subsingleton.elim i 0]; rfl] at h1
        rcases hu0.lt_or_gt with h | h
        · refine ⟨(-1 : ℝ) • u, fun hx => by simp [hu hx], ?_⟩
          rw [(hlin x).map_smul, smul_eq_mul]
          linarith
        · exact ⟨u, hu, h⟩
    exact ⟨X, hX, htan, η, hη, fun x => hpos x (mem_univ x)⟩
  · rintro ⟨X, -, htan, η, hη, hpos⟩
    refine ⟨η, hη, fun x hx => ?_, fun x hx => ⟨X x,
      (Manifold.mem_boundaryTangentSpace_iff hx _).2 (htan x hx), (hpos x).ne'⟩⟩
    have := hpos x
    rw [hx] at this
    exact lt_irrefl _ this

section Compact

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Every real class is represented by a closed form. -/
theorem exists_represents (w : RealFirstCohomology N x₀) : ∃ η, Represents η w := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have hint : ∀ i, ∃ η, Represents η (b i) := fun i => by
    obtain ⟨φ, hφ⟩ := hb.symm.subset (Submodule.subset_span (mem_range_self i))
    obtain ⟨g, -, hg, -, hgφ⟩ := exists_smooth_regular_inducing φ
    obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hg fun y => Circle.norm_coe _
    exact ⟨_, h1, h2, fun c γ hc hγ => hφ ▸
      ((isIntegral_angularForm hg).windingNumber_eq_iff hc hγ _).1 (hgφ _)⟩
  choose β hβ using hint
  exact ⟨_, b.sum_repr w ▸ represents_sum_smul Finset.univ _ hβ⟩

/-- **Openness.**  If a class is positive along a smooth field, so are its large multiples moved by
bounded combinations of finitely many classes. -/
theorem IsPositiveAlong.exists_forall_ge (h : IsPositiveAlong X v)
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    {ι : Type*} [Fintype ι] (b : ι → RealFirstCohomology N x₀) (c : ℝ) :
    ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → ∀ s : ι → ℝ, (∀ i, |s i| ≤ c) →
      IsPositiveAlong X (t • v + ∑ i, s i • b i) := by
  obtain ⟨η, hη, hpos⟩ := h
  choose β hβ using fun i => exists_represents (b i)
  have hcont : ∀ {θ} {u : RealFirstCohomology N x₀}, Represents θ u →
      Continuous fun x => θ x ![X x] := fun hθ =>
    continuousOn_univ.1 (hθ.continuousOn_apply isOpen_univ hX.contMDiffOn)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hcont hη).continuousOn
  choose C hC using fun i => isCompact_univ.exists_bound_of_continuousOn (hcont (hβ i)).continuousOn
  refine ⟨(∑ i, c * C i + 1) / η x₁ ![X x₁], fun t ht s hs => ⟨_,
    (hη.smul t).add (represents_sum_smul Finset.univ s hβ), fun x => ?_⟩⟩
  have h1 : (t • η + ∑ i, s i • β i) x ![X x] = t * η x ![X x] + ∑ i, s i * β i x ![X x] := by
    simp [Finset.sum_apply]
  have h2 : |∑ i, s i * β i x ![X x]| ≤ ∑ i, c * C i :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hs i) (hC i x (mem_univ x)) (abs_nonneg _) ((abs_nonneg _).trans (hs i))
  rw [div_le_iff₀ (hpos x₁)] at ht
  have h3 : η x₁ ![X x₁] ≤ η x ![X x] := hx₁ (mem_univ x)
  have h4 : 0 ≤ ∑ i, c * C i := (abs_nonneg _).trans h2
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith) (hpos x₁).le
  have h5 := mul_le_mul_of_nonneg_left h3 ht0.le
  rw [h1]
  linarith [(abs_le.1 h2).1]

omit [T2Space N] [CompactSpace N] in
/-- An integral class that is positive along a field is the class of a map to the circle that turns
forward along the field. -/
theorem IsPositiveAlong.exists_forward {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : IsPositiveAlong X (realClass φ)) :
    ∃ g : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g y : ℂ)) ∧
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) g x (X x)) ∧
      ∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = φ γ := by
  obtain ⟨η, hη, hpos⟩ := h
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, hg⟩ := exists_isIntegral (exists_isPrimitiveAt hη.1 hη.2.1) x₀
    fun c γ hc hγ => ⟨_, hη.2.2 c γ hc hγ⟩
  have hgc : Continuous g := continuous_induced_rng.2 hg.contMDiff.continuous
  refine ⟨⟨g, hgc⟩, hg.contMDiff, fun x => ?_, fun a => ?_⟩
  · exact (hg.angularSpeed_eq x (X x)).symm ▸ mul_pos Real.two_pi_pos (hpos x)
  · obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨c, δ, hc, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := 𝓡∂ 3) γ
    rw [← Path.Homotopic.Quotient.eq.2 hh]
    exact (hg.windingNumber_eq_iff (g := ⟨g, hgc⟩) hc hδ _).2 (hη.2.2 c δ hc hδ)

end Compact

end FurtherTheorems.FibredClass
