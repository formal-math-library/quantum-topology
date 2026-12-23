import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.SpinorBundle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Transport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Value

/-!
# The defects at an end

Two structures which along an end carry `T` to vectors of one reading make the same sections of
pairs from the spinors of that reading.  The differences of their primitives by pairs and of
primitives of the end are cocycles of the bundle of spinors that agree on the fibres, so when the
closed cochains of the end vanish on loops the two defects of every field along a loop agree.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsPairPrimitive.defect_eq_of_acyclic`.
-/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  {R : SpinC.OrbitReading X Y T} {M : Type} [TopologicalSpace M]

/-- **Equal defects at an acyclic end.** -/
theorem IsPairPrimitive.defect_eq_of_acyclic {S₀ S₁ : AlmostComplexPair oX}
    {ψ₀ ψ₁ : singularCochain X ℚ 2} {η₀ : singularCochain S₀.Pairs ℚ 1}
    {η₁ : singularCochain S₁.Pairs ℚ 1} (h₀ : IsPairPrimitive S₀ ψ₀ η₀)
    (h₁ : IsPairPrimitive S₁ ψ₁ η₁) (hR : R.IsPositive oX) {j : C(M, X)}
    (hdom : ∀ y, j y ∈ R.domain) (hp₀ : ∀ y, j y ∉ S₀.punctures) (hp₁ : ∀ y, j y ∉ S₁.punctures)
    (hT : Continuous fun y => (⟨j y, T (j y)⟩ : TangentBundle (𝓡∂ 4) X))
    (hT0 : ∀ y, T (j y) ≠ 0)
    (hn : ∀ y, R.read (j y) (S₁.J (j y) (T (j y))) = R.read (j y) (S₀.J (j y) (T (j y))))
    {ζ₀ ζ₁ : singularCochain M ℚ 1}
    (hζ₀ : singularCoboundary ℚ M ℚ 1 ζ₀ = singularCochainMap ℚ ℚ 2 j ψ₀)
    (hζ₁ : singularCoboundary ℚ M ℚ 1 ζ₁ = singularCochainMap ℚ ℚ 2 j ψ₁)
    (hM : ∀ g : singularCochain M ℚ 1, singularCoboundary ℚ M ℚ 1 g = 0 →
      ∀ f : C(Circle, M), loopValue g f = 0)
    (l : C(Circle, M)) {u : Circle → ℝ × ℂ}
    (hu : Continuous fun z => (⟨j (l z), R.push (j (l z)) (u z)⟩ : TangentBundle (𝓡∂ 4) X))
    (hu0 : ∀ z (r : ℝ), u z ≠ r • R.read (j (l z)) (S₀.J (j (l z)) (T (j (l z))))) :
    loopValue η₀ (pairSection S₀ (p := fun z => j (l z)) (u := fun z => T (j (l z)))
        (w := fun z => R.push (j (l z)) (u z)) (hT.comp l.continuous) hu fun _ => hp₀ _) -
        loopValue ζ₀ l =
      loopValue η₁ (pairSection S₁ (p := fun z => j (l z)) (u := fun z => T (j (l z)))
        (w := fun z => R.push (j (l z)) (u z)) (hT.comp l.continuous) hu fun _ => hp₁ _) -
        loopValue ζ₁ l := by
  set n : M → ℝ × ℂ := fun y => R.read (j y) (S₀.J (j y) (T (j y))) with hndef
  have hnc : Continuous n := R.continuousOn_read.comp_continuous
    (f := fun y => (⟨j y, S₀.J (j y) (T (j y))⟩ : TangentBundle (𝓡∂ 4) X))
    (continuous_J hT hp₀) hdom
  have hn0 : ∀ y, n y ≠ 0 := fun y => read_J_ne_zero (hdom y) (hp₀ y) (hT0 y)
  have hrot : Continuous fun s : ℂ × ℂ => spinorRotation s (0, 1) := by
    simp only [spinorRotation_apply]
    fun_prop
  have hpc : Continuous fun q : SpinorSpace n => j q.1.1 :=
    j.continuous.comp (spinorBase n).continuous
  have hwc : Continuous fun q : SpinorSpace n =>
      (⟨j q.1.1, R.push (j q.1.1) (spinorRotation q.1.2 (0, 1))⟩ : TangentBundle (𝓡∂ 4) X) :=
    R.continuousOn_push.comp_continuous
      (f := fun q : SpinorSpace n => (j q.1.1, spinorRotation q.1.2 (0, 1)))
      (hpc.prodMk (hrot.comp (continuous_snd.comp continuous_subtype_val)))
      fun q => ⟨hdom _, mem_univ _⟩
  have hTc : Continuous fun q : SpinorSpace n =>
      (⟨j q.1.1, T (j q.1.1)⟩ : TangentBundle (𝓡∂ 4) X) :=
    hT.comp (spinorBase n).continuous
  have hnw : ∀ q : SpinorSpace n, normal q.1.2 (R.read (j q.1.1)
      (R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))) ≠ 0 := fun q => by
    rw [R.read_push _ (hdom _), normal, spinorRotation_conj]
    simp only [Prod.smul_snd, ne_eq, smul_eq_zero, one_ne_zero, or_false]
    exact pow_ne_zero _ (normSq_add_pos q.2.2).ne'
  have hli : ∀ {S : AlmostComplexPair oX}, (∀ y, j y ∉ S.punctures) →
      (∀ y, R.read (j y) (S.J (j y) (T (j y))) = n y) → ∀ q : SpinorSpace n,
      LinearIndependent ℝ ![T (j q.1.1), S.J (j q.1.1) (T (j q.1.1)),
        R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)),
        S.J (j q.1.1) (R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))] := fun hp hS q =>
    linearIndependent_of_normal_ne_zero (hdom _) (hp _) (hT0 _) (by rw [hS]; exact q.2.1) (hnw q)
  set Θ₀ : C(SpinorSpace n, S₀.Pairs) := pairSection S₀ (p := fun q : SpinorSpace n => j q.1.1)
    (u := fun q => T (j q.1.1)) (w := fun q => R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))
    hTc hwc fun q => hp₀ _ with hΘ₀
  set Θ₁ : C(SpinorSpace n, S₁.Pairs) := pairSection S₁ (p := fun q : SpinorSpace n => j q.1.1)
    (u := fun q => T (j q.1.1)) (w := fun q => R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))
    hTc hwc fun q => hp₁ _ with hΘ₁
  set φ₀ := singularCochainMap ℚ ℚ 1 Θ₀ η₀ - singularCochainMap ℚ ℚ 1 (spinorBase n) ζ₀ with hφ₀
  set φ₁ := singularCochainMap ℚ ℚ 1 Θ₁ η₁ - singularCochainMap ℚ ℚ 1 (spinorBase n) ζ₁ with hφ₁
  have hclosed₀ : singularCoboundary ℚ _ ℚ 1 φ₀ = 0 := by
    rw [hφ₀, map_sub, h₀.coboundary Θ₀ (hli hp₀ fun y => rfl),
      ← singularCochainMap_singularCoboundary, hζ₀,
      show (pairPoint S₀).comp Θ₀ = j.comp (spinorBase n) from ContinuousMap.ext fun q => rfl,
      singularCochainMap_comp, LinearMap.comp_apply, sub_self]
  have hclosed₁ : singularCoboundary ℚ _ ℚ 1 φ₁ = 0 := by
    rw [hφ₁, map_sub, h₁.coboundary Θ₁ (hli hp₁ hn), ← singularCochainMap_singularCoboundary,
      hζ₁, show (pairPoint S₁).comp Θ₁ = j.comp (spinorBase n) from ContinuousMap.ext fun q => rfl,
      singularCochainMap_comp, LinearMap.comp_apply, sub_self]
  have hv₀ : ∀ f : C(Circle, SpinorSpace n),
      loopValue φ₀ f = loopValue η₀ (Θ₀.comp f) - loopValue ζ₀ ((spinorBase n).comp f) :=
    fun f => by
    rw [← loopValue_map (R := ℚ), ← loopValue_map (R := ℚ) ζ₀]
    rfl
  have hv₁ : ∀ f : C(Circle, SpinorSpace n),
      loopValue φ₁ f = loopValue η₁ (Θ₁.comp f) - loopValue ζ₁ ((spinorBase n).comp f) :=
    fun f => by
    rw [← loopValue_map (R := ℚ), ← loopValue_map (R := ℚ) ζ₁]
    rfl
  -- constant loops
  have hconst : ∀ {φ : singularCochain (SpinorSpace n) ℚ 1},
      singularCoboundary ℚ _ ℚ 1 φ = 0 → ∀ q, loopValue φ (ContinuousMap.const Circle q) = 0 :=
    fun {φ} hφ q => (IsPathInvariant.congr (fun ⦃x y⦄ (p : Path x y) =>
        φ (SingularSimplex.ofPath p)) (loopPath (ContinuousMap.const Circle q)) (Path.refl q)
        fun _ => rfl).trans ((isPathInvariant_ofPath hφ).refl q)
  have hsub : singularCoboundary ℚ _ ℚ 1 (φ₀ - φ₁) = 0 := by
    rw [map_sub, hclosed₀, hclosed₁, sub_self]
  have hfib : ∀ q, loopValue (φ₀ - φ₁) (fibreLoop q) = 0 := fun q => by
    set c : ℝ → Circle := fun θ => Circle.exp θ with hcdef
    have hm : Winds (fun θ => normal q.1.2 (R.read (j q.1.1)
        (R.push (j q.1.1) (spinorRotation q.1.2 (0, 1))))) 0 :=
      ⟨fun _ => Complex.log _, continuous_const, fun θ => Complex.exp_log (hnw q), by simp⟩
    have hfc : Continuous fun z : Circle => (⟨j q.1.1, R.push (j q.1.1)
        (spinorRotation ((z : ℂ) * q.1.2.1, (z : ℂ) * q.1.2.2) (0, 1))⟩ :
          TangentBundle (𝓡∂ 4) X) := hwc.comp (fibreLoop q).continuous
    have hcc : Continuous fun _ : Circle => (⟨j q.1.1, R.push (j q.1.1)
        (spinorRotation q.1.2 (0, 1))⟩ : TangentBundle (𝓡∂ 4) X) := continuous_const
    have hTq : Continuous fun _ : Circle => (⟨j q.1.1, T (j q.1.1)⟩ : TangentBundle (𝓡∂ 4) X) :=
      continuous_const
    have hνc : Continuous fun θ : ℝ => normal q.1.2 (R.read (j q.1.1)
        (R.push (j q.1.1) (spinorRotation ((c θ : ℂ) * q.1.2.1, (c θ : ℂ) * q.1.2.2) (0, 1)))) := by
      have h1 : Continuous fun θ : ℝ => spinorRotation ((c θ : ℂ) * q.1.2.1, (c θ : ℂ) * q.1.2.2)
          (0, 1) := hrot.comp (by fun_prop)
      exact Continuous.comp' (f := fun θ : ℝ => (q.1.2, R.read (j q.1.1)
          (R.push (j q.1.1) (spinorRotation ((c θ : ℂ) * q.1.2.1, (c θ : ℂ) * q.1.2.2) (0, 1)))))
        (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2) continuous_normal
        (continuous_const.prodMk ((R.read (j q.1.1)).continuous.comp
          ((R.push (j q.1.1)).continuous.comp h1)))
    obtain ⟨m', hm'⟩ := exists_winds hνc (fun θ => by
      rw [R.read_push _ (hdom _)]
      refine normal_ne_zero (hn0 _) q.2.1 q.2.2 fun r e => ?_
      have hz := congrArg (normal ((c θ : ℂ) * q.1.2.1, (c θ : ℂ) * q.1.2.2)) e
      have hrn : normal ((c θ : ℂ) * q.1.2.1, (c θ : ℂ) * q.1.2.2) (n q.1.1) = 0 := by
        obtain ⟨e1, e2⟩ := q.2.1.mul (c θ : ℂ)
        rw [normal_eq]
        push_cast at e1 e2
        linear_combination (c θ : ℂ) * q.1.2.1 * e2 - (c θ : ℂ) * q.1.2.2 * e1
      rw [normal_smul, hrn, mul_zero, normal, spinorRotation_conj] at hz
      have hz2 := normSq_add_pos (fibreLoop q (c θ)).2.2
      simp only [Prod.smul_snd, smul_eq_zero, one_ne_zero, or_false] at hz
      exact pow_ne_zero _ hz2.ne' hz)
      (fun θ => by simp [hcdef, Circle.exp_add])
    have t₀ := h₀.loopValue_sub_eq_turns hR (p := fun _ : Circle => j q.1.1) (fun _ => hdom _)
      (fun _ => hp₀ _) hTq (u := fun _ => R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))
      (w := fun z : Circle => R.push (j q.1.1)
        (spinorRotation ((z : ℂ) * q.1.2.1, (z : ℂ) * q.1.2.2) (0, 1))) hcc hfc
      (fun _ => hli hp₀ (fun y => rfl) q) (s := fun _ => q.1.2) continuous_const (fun _ => rfl)
      (fun _ => q.2) hm hm'
    have t₁ := h₁.loopValue_sub_eq_turns hR (p := fun _ : Circle => j q.1.1) (fun _ => hdom _)
      (fun _ => hp₁ _) hTq (u := fun _ => R.push (j q.1.1) (spinorRotation q.1.2 (0, 1)))
      (w := fun z : Circle => R.push (j q.1.1)
        (spinorRotation ((z : ℂ) * q.1.2.1, (z : ℂ) * q.1.2.2) (0, 1))) hcc hfc
      (fun _ => hli hp₁ hn q) (s := fun _ => q.1.2) continuous_const (fun _ => rfl)
      (fun _ => ⟨(hn q.1.1).symm ▸ q.2.1, q.2.2⟩) hm hm'
    change loopValue η₀ (Θ₀.comp (fibreLoop q)) -
      loopValue η₀ (Θ₀.comp (ContinuousMap.const Circle q)) = _ at t₀
    change loopValue η₁ (Θ₁.comp (fibreLoop q)) -
      loopValue η₁ (Θ₁.comp (ContinuousMap.const Circle q)) = _ at t₁
    have c₀ := hconst hclosed₀ q
    have c₁ := hconst hclosed₁ q
    rw [hv₀] at c₀
    rw [hv₁] at c₁
    show loopValue φ₀ _ - loopValue φ₁ _ = 0
    rw [hv₀, hv₁, show (spinorBase n).comp (fibreLoop q) =
      (spinorBase n).comp (ContinuousMap.const Circle q) from rfl]
    linarith
  -- the loop
  obtain ⟨t, ht, htn⟩ := exists_lift_circle (hnc.comp l.continuous) fun z => hn0 _
  let γ : C(Circle, SpinorSpace n) := ⟨fun z => ⟨(l z, t z), htn z⟩,
    (l.continuous.prodMk ht).subtype_mk _⟩
  have hγ : loopValue φ₀ γ - loopValue φ₁ γ = 0 :=
    loopValue_eq_zero_of_fibre hnc hn0 hM hsub hfib γ
  rw [hv₀, hv₁] at hγ
  have hb : (spinorBase n).comp γ = l := rfl
  rw [hb] at hγ
  have htc : Continuous fun θ : ℝ => t (Circle.exp θ) := ht.comp Circle.exp.continuous
  have hper : Periodic (fun θ : ℝ => t (Circle.exp θ)) (2 * π) := fun θ => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hnc' : ∀ {v : ∀ z, TangentSpace (𝓡∂ 4) (j (l z))},
      Continuous (fun z => (⟨j (l z), v z⟩ : TangentBundle (𝓡∂ 4) X)) →
      (∀ θ : ℝ, normal (t (Circle.exp θ)) (R.read (j (l (Circle.exp θ))) (v (Circle.exp θ))) ≠ 0) →
      ∃ m, Winds (fun θ => normal (t (Circle.exp θ))
        (R.read (j (l (Circle.exp θ))) (v (Circle.exp θ)))) m := fun {v} hv hv0 => by
    have h1 : Continuous fun θ : ℝ =>
        (⟨j (l (Circle.exp θ)), v (Circle.exp θ)⟩ : TangentBundle (𝓡∂ 4) X) :=
      hv.comp Circle.exp.continuous
    have h2 : Continuous fun θ : ℝ => R.read (j (l (Circle.exp θ))) (v (Circle.exp θ)) :=
      R.continuousOn_read.comp_continuous h1 fun θ => hdom _
    exact exists_winds (Continuous.comp'
        (f := fun θ : ℝ => (t (Circle.exp θ), R.read (j (l (Circle.exp θ))) (v (Circle.exp θ))))
        (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2) continuous_normal (htc.prodMk h2))
      hv0 fun θ => congrArg (fun z => normal (t z) (R.read (j (l z)) (v z))) (Circle.periodic_exp θ)
  have hwl : Continuous fun z => (⟨j (l z), R.push (j (l z)) (spinorRotation (t z) (0, 1))⟩ :
      TangentBundle (𝓡∂ 4) X) := hwc.comp γ.continuous
  obtain ⟨m, hm⟩ := hnc' hwl fun θ => hnw (γ (Circle.exp θ))
  obtain ⟨m', hm'⟩ := hnc' hu fun θ => by
    rw [R.read_push _ (hdom _)]
    exact normal_ne_zero (hn0 _) (htn _).1 (htn _).2 (hu0 _)
  have t₀ := h₀.loopValue_sub_eq_turns hR (p := fun z => j (l z)) (fun z => hdom _)
    (fun z => hp₀ _) (hT.comp l.continuous)
    (u := fun z => R.push (j (l z)) (spinorRotation (t z) (0, 1)))
    (w := fun z => R.push (j (l z)) (u z)) hwl hu (fun z => hli hp₀ (fun y => rfl) (γ z)) htc hper
    (fun θ => htn _) hm hm'
  have t₁ := h₁.loopValue_sub_eq_turns hR (p := fun z => j (l z)) (fun z => hdom _)
    (fun z => hp₁ _) (hT.comp l.continuous)
    (u := fun z => R.push (j (l z)) (spinorRotation (t z) (0, 1)))
    (w := fun z => R.push (j (l z)) (u z)) hwl hu (fun z => hli hp₁ hn (γ z)) htc hper
    (fun θ => ⟨(hn _).symm ▸ (htn _).1, (htn _).2⟩) hm hm'
  change _ - loopValue η₀ (Θ₀.comp γ) = _ at t₀
  change _ - loopValue η₁ (Θ₁.comp γ) = _ at t₁
  linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
