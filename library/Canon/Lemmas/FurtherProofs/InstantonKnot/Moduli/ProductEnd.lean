/-
Where a path of equations stands still, the solutions are a product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductFamily

/-!
# Solutions where a path stands still

Let a path of metrics and perturbations on a closed four-manifold stand still for the times in an
open set.  There the solutions along the path are the pairs of a time and of a solution of one
equation.  The volume of the solutions of this equation and the values of a basic form belong to the
product.

## Main result

* `FurtherProofs.InstantonKnot.Family.isProductEnd`
-/

open scoped Manifold ContDiff
open Set Filter Topology Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Variations of a family which does not depend on the time. -/
private theorem variation_eq_of_eventually {U M V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : U → M → V} {B' : ℝ × U → M → V} {t : ℝ} {u : U}
    (h : ∀ᶠ p in 𝓝 (t, u), B' p = B p.2) (hB : ∀ x, DifferentiableAt ℝ (fun u => B u x) u) (v : U) :
    variation B' (t, u) (0, v) = variation B u v := by
  funext x
  have h1 : (fun p => B' p x) =ᶠ[𝓝 (t, u)] fun p => B p.2 x := h.mono fun p hp => congrFun hp x
  rw [variation_apply, h1.fderiv_eq]
  exact DFunLike.congr_fun (HasFDerivAt.comp (g := fun u => B u x) (f := Prod.snd) (t, u)
    (hB x).hasFDerivAt (hasFDerivAt_snd (𝕜 := ℝ))).fderiv (0, v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {S 𝒟 : Set (M → FormSpace)} {o : P.Signs S}

/-- **The solutions where a path stands still** are a product of the times and of the solutions of
one equation. -/
theorem Family.isProductEnd (ho : o.IsInvariant) (hS : ∀ A, F.theory.IsField A → A ∈ S) {c : ℝ → Λ}
    (hc : ContDiff ℝ ∞ c) {l₀ : Λ} {J : Set ℝ} (hJ : IsOpen J) (hJ₀ : J.Nonempty)
    (hcJ : ∀ t ∈ J, c t = l₀) {k n : ℕ}
    (hgap : ∀ z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ, ∃ C, F.HasGap z.field C)
    {U : Fin n → Set (EuclideanSpace ℝ (Fin k))} {γ : Fin n → EuclideanSpace ℝ (Fin k) →
      ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ}
    (hγ : ∀ a, (o.comp (contDiff_const (c := l₀))).IsPositiveFamily
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis (U a) (γ a))
    (hcov : ∀ z, ∃ a, ∃ u ∈ U a,
      (OrbitSpace.mk (γ a u) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk z)
    {ι : Type*} {V : ι → Set (ℝ × EuclideanSpace ℝ (Fin k))}
    {γ' : ι → ℝ × EuclideanSpace ℝ (Fin k) →
      ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ} {i : Fin n → ι}
    (hi : ∀ a, ∀ t ∈ J, ∀ u ∈ U a, (t, u) ∈ V (i a) ∧ (γ' (i a) (t, u)).parameter = t ∧
      (γ' (i a) (t, u)).field = (γ a u).field)
    {p : OrbitSpace F.boundedGaugeGroup
      (((P.comp hc).problem fun _ _ => ()).SolutionSpace univ) → ℝ}
    (hp : ∀ z, p (OrbitSpace.mk z) = z.parameter) {Ω : SectionForm M FormSpace k}
    (h𝒟 : ∀ z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ, z.field ∈ 𝒟)
    (hΩ : F.IsBasic 𝒟 Ω) :
    IsProductEnd (((P.still l₀).problem fun _ _ => ()).volume univ k)
      (fun q => ((P.still l₀).problem fun _ _ => ()).value (o.comp (contDiff_const (c := l₀))).sgn
        (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
      volume (EuclideanSpace.basisFun (Fin k) ℝ).toBasis p J V
      (fun i s => (OrbitSpace.mk (γ' i s) : OrbitSpace F.boundedGaugeGroup _))
      fun i => Ω.pullback fun s => (γ' i s).field := by
  classical
  obtain ⟨t₀, ht₀⟩ := hJ₀
  have hS' (z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ) : z.field ∈ S :=
    hS _ z.isSolution.isField
  have ho' := ho.comp (contDiff_const (c := l₀) : ContDiff ℝ ∞ fun _ : Unit => l₀)
  have hcov' (z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ) : ∃ V γ,
      (o.comp (contDiff_const (c := l₀))).IsPositiveFamily
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z := by
    obtain ⟨a, u, hu, h1⟩ := hcov z
    obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 h1
    exact ⟨U a, _, (hγ a).smul ho' hS' g, u, hu, rfl⟩
  -- the solution at the time `t`
  let τ (t : ℝ) : ℝ := if t ∈ J then t else t₀
  have hτ (t : ℝ) : τ t ∈ J := by
    by_cases h : t ∈ J <;> simp [τ, h, ht₀]
  have hτJ {t : ℝ} (ht : t ∈ J) : τ t = t := if_pos ht
  let σ (t : ℝ) (z : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ) :
      ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ :=
    ⟨(τ t, z.field), (isSolution_comp_iff hJ hcJ (hτ t)).2 z.isSolution, trivial⟩
  have hσ (t : ℝ) (z w : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ) :
      (OrbitSpace.mk (σ t z) : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk (σ t w) ↔
        (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w := by
    rw [OrbitSpace.mk_eq_iff, OrbitSpace.mk_eq_iff, Problem.SolutionSpace.exists_smul_eq_iff,
      Problem.SolutionSpace.exists_smul_eq_iff]
    exact and_congr_left fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun t q => OrbitSpace.mk (σ t q.exists_mk_eq.choose), fun x hx => ?_, fun t ht =>
    ⟨fun q q' h => ?_, fun q => (hp _).trans (hτJ ht)⟩, n, U, fun a u => OrbitSpace.mk (γ a u), _,
      i, fun q => ?_, fun a => ⟨(hγ a).isOpen,
        (isVolume_volume hcov' hgap).2 _ _ (hγ a).isOrbitChart, fun t ht u hu =>
          ⟨(hi a t ht u hu).1, ?_, ?_⟩⟩⟩
  · obtain ⟨z, rfl⟩ := x.exists_mk_eq
    rw [hp] at hx ⊢
    let z₀ : ((P.still l₀).problem fun _ _ => ()).SolutionSpace univ :=
      ⟨((), z.field), (isSolution_comp_iff hJ hcJ hx).1 z.isSolution, trivial⟩
    exact ⟨.mk z₀, ((hσ _ _ z₀).2 (OrbitSpace.exists_mk_eq _).choose_spec).trans
      (congrArg OrbitSpace.mk (Problem.SolutionSpace.ext (hτJ hx) rfl))⟩
  · exact q.exists_mk_eq.choose_spec.symm.trans
      (((hσ t _ _).1 h).trans q'.exists_mk_eq.choose_spec)
  · obtain ⟨z, rfl⟩ := q.exists_mk_eq
    exact hcov z
  · obtain ⟨-, h1, h2⟩ := hi a t ht u hu
    exact Eq.symm (((hσ _ _ (γ a u)).2 (OrbitSpace.exists_mk_eq _).choose_spec).trans
      (congrArg OrbitSpace.mk (Problem.SolutionSpace.ext ((hτJ ht).trans h1.symm) h2.symm)))
  · rw [value_eq hcov' hgap hS' ho' hΩ (h𝒟 _) (h𝒟 _) (OrbitSpace.exists_mk_eq _).choose_spec,
      (hγ a).density_mul_value hgap hS' hΩ hu (h𝒟 _), SectionForm.pullback_apply,
      SectionForm.pullback_apply, (hi a t ht u hu).2.2]
    refine congrArg (Ω (γ a u).field) (funext fun m =>
      variation_eq_of_eventually ?_ (fun x => ?_) _)
    · filter_upwards [(hJ.prod (hγ a).isOpen).mem_nhds ⟨ht, hu⟩] with p hp
      exact (hi a p.1 hp.1 p.2 hp.2).2.2
    · exact (((hγ a).isSmoothFamily.contDiffOn x).contDiffAt
        ((hγ a).isOpen.mem_nhds hu)).differentiableAt (by simp)

end FurtherProofs.InstantonKnot
