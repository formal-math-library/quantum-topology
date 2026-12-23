/-
Families of connections whose classes fill an open set of a quotient.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.VariationFamilies
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Families of connections and the manifold of their classes

Let the members of a set `T` of connections be projected to a manifold `M`, with smooth local
choices of representatives. Around every point there is a smooth family of members of `T` whose
projections are a parametrisation of an open set, so smooth families determine the smooth maps and
the tangent vectors.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_parametrisation`: the parametrisations.
* `FurtherTheorems.ChernSimonsMomentMap.contMDiff_of_families`: the smooth maps.
* `FurtherTheorems.ChernSimonsMomentMap.exists_tangent_family`: the tangent vectors.
* `FurtherTheorems.ChernSimonsMomentMap.mk_eq_iff`: the classes are the orbits.
-/

open Bundle Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {T : Set P.Connection}

/-- The classes are the orbits of the gauge group. -/
theorem mk_eq_iff (A A' : T) :
    SurfaceBundle.GaugeClasses.mk P A = SurfaceBundle.GaugeClasses.mk P A' ↔
      ∃ φ, P.IsPullback φ A'.1 A.1 :=
  Equivalence.quot_mk_eq_iff (r := fun A A' : T => ∃ φ, P.IsPullback φ A'.1 A.1)
    ⟨fun A => ⟨_, SurfaceBundle.IsPullback.refl A.1⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩,
      fun ⟨φ, h⟩ ⟨ψ, h'⟩ =>
        ⟨SurfaceBundle.gaugeTrans ψ φ, h.trans (φ := φ) (ψ := ψ) (fun _ => rfl) h'⟩⟩ A A'

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {pr : T → M}
  (hsec : ∀ m, ∃ (U : Set M) (s : M → T), IsOpen U ∧ m ∈ U ∧ (∀ x ∈ U, pr (s x) = x) ∧
    ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
      (fun z : M × TangentBundle P.IQ P.bundle.E => @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))

include hsec

/-- Around every class there is a smooth family whose classes parametrise an open set. -/
theorem exists_parametrisation (m : M) :
    ∃ (γ : EuclideanSpace ℝ (Fin n) → T) (y : M → EuclideanSpace ℝ (Fin n)) (O : Set M),
      P.IsSmoothFamily (fun v => (γ v).1) ∧ IsOpen O ∧ m ∈ O ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ (fun v => pr (γ v)) ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ y O ∧
      (∀ v, pr (γ v) ∈ O ∧ y (pr (γ v)) = v) ∧ ∀ x ∈ O, pr (γ (y x)) = x := by
  obtain ⟨U, s, hUo, hmU, hmk, hs⟩ := hsec m
  set c := chartAt (EuclideanSpace ℝ (Fin n)) m with hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (c.isOpen_image_of_subset_source (c.open_source.inter hUo) inter_subset_left) (c m)
    ⟨m, ⟨mem_chart_source _ m, hmU⟩, rfl⟩
  set u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (c m) r with hu
  have hmem : ∀ v, u v ∈ Metric.ball (c m) r := fun v => by
    have := u.map_source (show v ∈ u.source by simp [hu])
    simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using this
  have hin : ∀ v, u v ∈ c.target ∧ c.symm (u v) ∈ c.source ∩ U := fun v => by
    obtain ⟨x, hx, hxe⟩ := hball (hmem v)
    exact ⟨hxe ▸ c.map_source hx.1, by rw [← hxe, c.left_inv hx.1]; exact hx⟩
  have hus : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => c.symm (u v) :=
    (contMDiffOn_chart_symm (x := m)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff fun v => (hin v).1
  refine ⟨fun v => s (c.symm (u v)), fun x => u.symm (c x), c.source ∩ c ⁻¹' Metric.ball (c m) r,
    ?_, c.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨mem_chart_source _ m, Metric.mem_ball_self hr⟩, hus.congr fun v => hmk _ (hin v).2.2,
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      ((contMDiffOn_chart (x := m)).mono inter_subset_left) fun x hx => hx.2,
    fun v => ?_, fun x hx => ?_⟩
  · exact hs.comp_contMDiff (f := fun z : EuclideanSpace ℝ (Fin n) ×
      TangentBundle P.IQ P.bundle.E => (c.symm (u z.1), z.2))
      ((hus.comp contMDiff_fst).prodMk contMDiff_snd) fun z => ⟨(hin z.1).2.2, mem_univ _⟩
  · rw [hmk _ (hin v).2.2]
    refine ⟨⟨(hin v).2.1, ?_⟩, ?_⟩
    · rw [mem_preimage, c.right_inv (hin v).1]
      exact hmem v
    · show u.symm (c (c.symm (u v))) = v
      rw [c.right_inv (hin v).1, u.left_inv (by simp [hu])]
  · rw [hmk _ (hin _).2.2, u.right_inv (by
      simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using hx.2), c.left_inv hx.1]

/-- A map that is smooth along smooth families is smooth. -/
theorem contMDiff_of_families {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]
    {f : M → N}
    (hf : ∀ γ : EuclideanSpace ℝ (Fin n) → T, P.IsSmoothFamily (fun v => (γ v).1) →
      ContMDiff (𝓡 n) J ∞ fun v => f (pr (γ v))) :
    ContMDiff (𝓡 n) J ∞ f := fun m => by
  obtain ⟨γ, y, O, hγ, hO, hm, -, hy, -, hx⟩ := exists_parametrisation hsec m
  exact (((hf γ hγ).comp_contMDiffOn hy).congr fun x h => (congrArg f (hx x h)).symm).contMDiffAt
    (hO.mem_nhds hm)

/-- Every tangent vector at a class is the derivative of the classes of a smooth family. -/
theorem exists_tangent_family (m : M) :
    ∃ (γ : EuclideanSpace ℝ (Fin n) → T) (v : EuclideanSpace ℝ (Fin n)),
      P.IsSmoothFamily (fun v => (γ v).1) ∧ pr (γ v) = m ∧
      Function.Surjective fun x : EuclideanSpace ℝ (Fin n) => @id (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) (fun v => pr (γ v)) v x) := by
  obtain ⟨γ, y, O, hγ, hO, hm, hsm, hy, hv, hx⟩ := exists_parametrisation hsec m
  refine ⟨γ, y m, hγ, hx m hm, ?_⟩
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) (fun v => pr (γ v)) (y m) :=
    hsm.mdifferentiableAt (by simp)
  have hyd : MDifferentiableAt (𝓡 n) (𝓡 n) y (pr (γ (y m))) := by
    rw [hx m hm]
    exact (hy.contMDiffAt (hO.mem_nhds hm)).mdifferentiableAt (by simp)
  have hinj : Function.Injective fun x : EuclideanSpace ℝ (Fin n) =>
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) (fun v => pr (γ v)) (y m) x) :=
    fun a b hab => by
    have e : ∀ x : EuclideanSpace ℝ (Fin n), @id (EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) y (pr (γ (y m)))
          (mfderiv (𝓡 n) (𝓡 n) (fun v => pr (γ v)) (y m) x)) = x := fun x => by
      have h := mfderiv_comp_apply (I'' := 𝓡 n) (y m) hyd hd x
      rw [show y ∘ (fun v => pr (γ v)) = id from funext fun v => (hv v).2, mfderiv_id] at h
      exact h.symm
    exact (e a).symm.trans ((congrArg (fun x : EuclideanSpace ℝ (Fin n) =>
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) y (pr (γ (y m))) x)) hab).trans (e b))
  exact LinearMap.surjective_of_injective (f := (show EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n) from
      (mfderiv (𝓡 n) (𝓡 n) (fun v => pr (γ v)) (y m)).toLinearMap)) hinj

end FurtherTheorems.ChernSimonsMomentMap
