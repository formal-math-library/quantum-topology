/-
The Levi-Civita connection of a Kähler manifold, from holomorphic charts.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.ChartConnection

/-!
# The Levi-Civita connection of a Kähler manifold

A Kähler manifold has a torsion-free connection for which the metric and the complex structure are
parallel: at every point it is the connection `d + Γ` of the Kähler form in a holomorphic chart.

## Main results

* `FurtherNotions.HitchinOperator.exists_covariantDerivative`: connections from symbols in charts.
* `FurtherNotions.HitchinOperator.nonempty_kahlerConnection`: the connection.
-/

open Filter FurtherTheory.Faithful Disproofs VectorField
open scoped Manifold Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]

section Chart

variable {c : OpenPartialHomeomorph M (Fin r → ℂ)}
  (hc : ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ c c.source)
  (hci : ContMDiffOn 𝓘(ℝ, Fin r → ℂ) (𝓡 m) ∞ c.symm c.target)

include hc hci in
/-- A vector field that is differentiable at a point has differentiable coordinates there. -/
theorem differentiableAt_coordField {Y : Π x : M, TangentSpace (𝓡 m) x} {x : M}
    (hx : x ∈ c.source) (hY : MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) x) :
    DifferentiableAt ℝ (coordField c Y) (c x) := by
  obtain ⟨ζ, hζ, hζc⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓡 m) (f := c) (x := x)
    (by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact hc.contMDiffAt (c.open_source.mem_nhds hy))
  have h1 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin r → ℂ)
      (fun y => rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ y (Y y)) x :=
    ((contMDiff_snd_tangentBundle_modelSpace (Fin r → ℂ) 𝓘(ℝ, Fin r → ℂ)).mdifferentiableAt
      (n := 1) one_ne_zero).comp x
        (((hζ.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt (by simp)).comp x hY)
  have h2 := hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have h3 : MDifferentiableAt 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, Fin r → ℂ)
      (fun z => rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ζ (c.symm z) (Y (c.symm z))) (c x) :=
    MDifferentiableAt.comp (c x) (by rwa [c.left_inv hx]) (h2.mdifferentiableAt (by simp))
  refine h3.differentiableAt.congr_of_eventuallyEq ?_
  have h4 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := h2.continuousAt.tendsto
    rwa [c.left_inv hx] at this
  filter_upwards [h4.eventually hζc.eventuallyEq_nhds] with z hz
  exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ => L (Y (c.symm z)))
    hz.mfderiv_eq.symm

end Chart

/-- **Connections from symbols in charts.** -/
theorem exists_covariantDerivative {c : M → OpenPartialHomeomorph M (Fin r → ℂ)}
    (hx : ∀ x, x ∈ (c x).source)
    (hc : ∀ x, ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ (c x) (c x).source)
    (hci : ∀ x, ContMDiffOn 𝓘(ℝ, Fin r → ℂ) (𝓡 m) ∞ (c x).symm (c x).target)
    (Γ : M → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] Fin r → ℂ) :
    ∃ cov : CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m) : M → Type _),
      ∀ (Y : Π x : M, TangentSpace (𝓡 m) x) (x : M) (v : EuclideanSpace ℝ (Fin m)),
        rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x (cov Y x v) =
          fderiv ℝ (coordField (c x) Y) (c x x) (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x v) +
            Γ x (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x v)
              (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x (Y x)) := by
  let D : M → EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ := fun x =>
    rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x
  let D' : M → (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun x =>
    rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) (c x).symm (c x x)
  have hD : ∀ x v, D' x (D x v) = v := fun x v => rawDeriv_symm_chart (hc x) (hci x) (hx x) v
  have hD' : ∀ x v, D x (D' x v) = v := fun x v => by
    have h1 := rawDeriv_chart_symm (hc x) (hci x) ((c x).map_source (hx x)) v
    rwa [(c x).left_inv (hx x)] at h1
  let T : (M → EuclideanSpace ℝ (Fin m)) → M → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) := fun Y x =>
    D' x ∘L (fderiv ℝ (coordField (c x) Y) (c x x) + (Γ x).flip (D x (Y x))) ∘L D x
  have hT : ∀ Y x v, T Y x v = D' x (fderiv ℝ (coordField (c x) Y) (c x x) (D x v) +
      Γ x (D x v) (D x (Y x))) := fun _ _ _ => rfl
  refine ⟨⟨T, ?_, ?_⟩, fun Y x v => hD' x _⟩
  · intro Y Y' x hY hY' _
    have h1 := differentiableAt_coordField (hc x) (hci x) (hx x) hY
    have h2 := differentiableAt_coordField (hc x) (hci x) (hx x) hY'
    have h3 : coordField (c x) (Y + Y') = fun z => coordField (c x) Y z + coordField (c x) Y' z :=
      funext fun z => map_add _ _ _
    refine ContinuousLinearMap.ext fun v => (hT _ x v).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hT Y x v) (hT Y' x v)).symm
    have h4 : D x ((Y + Y') x) = D x (Y x) + D x (Y' x) := map_add _ _ _
    rw [h3, fderiv_fun_add h1 h2, h4, add_apply, map_add (Γ x (D x v)), add_add_add_comm, map_add]
  · intro Y g x hY hg _
    have h1 := differentiableAt_coordField (hc x) (hci x) (hx x) hY
    have h2 : DifferentiableAt ℝ (fun z => g ((c x).symm z)) (c x x) := by
      refine MDifferentiableAt.differentiableAt (MDifferentiableAt.comp (c x x) ?_
        (((hci x).contMDiffAt ((c x).open_target.mem_nhds
          ((c x).map_source (hx x)))).mdifferentiableAt (by simp)))
      rwa [(c x).left_inv (hx x)]
    have h3 : coordField (c x) (g • Y) = fun z => g ((c x).symm z) • coordField (c x) Y z :=
      funext fun z => map_smul (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) ((c x).symm z)) _ _
    refine ContinuousLinearMap.ext fun v => (hT _ x v).trans ?_
    have h4 : D x ((g • Y) x) = g x • D x (Y x) := (D x).map_smul (g x) (Y x)
    have h5 := rawDeriv_eq_fderiv_chart (hc x) (hx x) h2 v
    have h6 : coordField (c x) Y (c x x) = D x (Y x) := coordField_apply (hx x) Y
    refine Eq.trans ?_
      (congrArg (fun w => g x • w + rawDeriv (𝓡 m) 𝓘(ℝ) g x v • Y x) (hT Y x v)).symm
    rw [h3, fderiv_fun_smul h2 h1, h4, h5, h6, (c x).left_inv (hx x), add_apply,
      map_smul (Γ x (D x v)), smul_apply, ContinuousLinearMap.smulRight_apply, add_right_comm,
      ← smul_add, map_add, map_smul, map_smul]
    exact congrArg (_ + _ • ·) (hD x (Y x))

variable {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}

/-- The curvature in a chart, as a continuous trilinear map. -/
def curvatureCLM (B : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ) (z : Fin r → ℂ) :
    (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] Fin r → ℂ :=
  fderiv ℝ (christoffel B) z - (fderiv ℝ (christoffel B) z).flip +
    ((ContinuousLinearMap.compL ℝ (Fin r → ℂ) (Fin r → ℂ) (Fin r → ℂ)).bilinearComp
        (christoffel B z) (christoffel B z) -
      ((ContinuousLinearMap.compL ℝ (Fin r → ℂ) (Fin r → ℂ) (Fin r → ℂ)).bilinearComp
        (christoffel B z) (christoffel B z)).flip)

/-- **The Levi-Civita connection of a Kähler manifold** with holomorphic charts. -/
theorem nonempty_kahlerConnection (K : Manifold.KahlerStructure (𝓡 m) Ω)
    (hK : ∀ x, ∃ c : OpenPartialHomeomorph M (Fin r → ℂ), x ∈ c.source ∧
      IsHolomorphicChart (𝓡 m) (fun x => K.J x) c ∧ IsKahlerFormOn (chartForm Ω c) c.target) :
    Nonempty (Manifold.KahlerConnection K) := by
  choose c hx hc hB using hK
  have hz : ∀ x, c x x ∈ (c x).target := fun x => (c x).map_source (hx x)
  have hcs : ∀ x, ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin r → ℂ) ∞ (c x) (c x).source := fun x =>
    contMDiffOn_chart (hc x)
  have hci : ∀ x, ContMDiffOn 𝓘(ℝ, Fin r → ℂ) (𝓡 m) ∞ (c x).symm (c x).target := fun x =>
    (hc x).contMDiffOn_symm
  obtain ⟨cov, hcov⟩ := exists_covariantDerivative hx hcs hci fun x =>
    christoffel (chartForm Ω (c x)) (c x x)
  let D : M → EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ := fun x =>
    rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (c x) x
  let D' : M → (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun x =>
    rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) (c x).symm (c x x)
  have hD : ∀ x v, D' x (D x v) = v := fun x v => rawDeriv_symm_chart (hcs x) (hci x) (hx x) v
  have hinj : ∀ x, Function.Injective (D x) := fun x => Function.LeftInverse.injective (hD x)
  have htor : cov.torsion = 0 := by
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    obtain ⟨X, hX, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x v
    obtain ⟨Y, hY, rfl⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 m) x w
    refine (cov.torsion_apply (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp))).trans (sub_eq_zero.2 (hinj x ?_))
    have h1 := coordField_mlieBracket (hcs x) (hci x) hX hY (hz x)
    rw [coordField_apply (hx x) (mlieBracket (𝓡 m) X Y), coordField_apply (hx x) X,
      coordField_apply (hx x) Y] at h1
    refine Eq.trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) (hcov Y x (X x)) (hcov X x (Y x))))
      (Eq.trans ?_ h1.symm)
    rw [(hB x).christoffel_symm (hz x), add_sub_add_right_eq_sub]
  have hcov' : ∀ (Y : Π x : M, TangentSpace (𝓡 m) x) (x : M) (v : EuclideanSpace ℝ (Fin m)),
      chartCov (chartForm Ω (c x)) (fun _ => D x v) (coordField (c x) Y) (c x x) =
        D x (cov Y x v) := fun Y x v => by
    rw [chartCov, coordField_apply (hx x) Y]
    exact (hcov Y x v).symm
  have hmet : ∀ Y Z : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) → ∀ x v,
        (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (Z y))) x :
          TangentSpace (𝓡 m) x →L[ℝ] ℝ) v =
            Ω x (cov Y x v) (K.J x (Z x)) + Ω x (Y x) (K.J x (cov Z x v)) :=
      fun Y Z hY hZ x v => by
    have h1 := rawDeriv_metric (hc x) (hB x) (hz x) hY hZ v
    have h2 := form_J_eq (Ω := Ω) (hc x) (hz x)
    rw [(c x).left_inv (hx x)] at h1 h2
    rw [coordField_apply (hx x) Y, coordField_apply (hx x) Z] at h1
    exact h1.trans (congrArg₂ (· + ·)
      ((congrArg (fun w => chartForm Ω (c x) (c x x) w _) (hcov' Y x v)).trans (h2 _ _).symm)
      ((congrArg (fun w => chartForm Ω (c x) (c x x) _ (Complex.I • w)) (hcov' Z x v)).trans
        (h2 _ _).symm))
  have hJ : ∀ Y : Π x : M, TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M)) → ∀ x v,
        cov (fun y => K.J y (Y y)) x v = K.J x (cov Y x v) := fun Y hY x v => hinj x <| by
    have h1 : coordField (c x) (fun y => K.J y (Y y)) =ᶠ[𝓝 (c x x)] fun z =>
        Complex.I • coordField (c x) Y z :=
      eventually_of_mem ((c x).open_target.mem_nhds (hz x)) fun z h =>
        (hc x).rawDeriv_J ((c x).map_target h) _
    have h2 : DifferentiableAt ℝ (coordField (c x) Y) (c x x) :=
      (contDiffAt_chart_field (hcs x) (hci x) hY (hz x)).differentiableAt (by simp)
    refine (hcov' (fun y => K.J y (Y y)) x v).symm.trans (Eq.trans ?_
      ((congrArg (Complex.I • ·) (hcov' Y x v)).trans ((hc x).rawDeriv_J (hx x) _).symm))
    rw [chartCov, h1.fderiv_eq, h1.self_of_nhds, fderiv_fun_const_smul h2,
      (hB x).christoffel_smul_I (hz x)]
    exact (smul_add Complex.I (_ : Fin r → ℂ) _).symm
  let R : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ]
      TangentSpace (𝓡 m) x := fun x =>
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) ((Fin r → ℂ) →L[ℝ] Fin r → ℂ)
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (Fin r → ℂ)
        (EuclideanSpace ℝ (Fin m)) (D' x) ∘L
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (Fin r → ℂ)
            (Fin r → ℂ)).flip (D x)) ∘L
      (curvatureCLM (chartForm Ω (c x)) (c x x)).bilinearComp (D x) (D x)
  refine ⟨⟨cov, fun X Y hX hY => K.contMDiff_cov_of_torsion_eq_zero cov hmet htor hX hY, htor, hmet,
    hJ, R, fun X Y Z hX hY hZ x => ?_⟩⟩
  have h1 := (coordField_apply (hx x) _).symm.trans
    (coordField_curvature htor hmet (hc x) (hB x) (hz x) hX hY hZ)
  rw [coordField_apply (hx x) X, coordField_apply (hx x) Y, coordField_apply (hx x) Z] at h1
  exact (congrArg (D' x) h1).symm.trans (hD x _)

end FurtherNotions.HitchinOperator

end
