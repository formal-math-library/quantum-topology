/-
The smooth structure of the gauge classes of a set of connections.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliHolonomy
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.QuotientFamilies
import Mathlib.Geometry.Diffeology.Basic

/-!
# The smooth structure of the gauge classes of a set of connections

The gauge classes of a set of connections have the diffeology of a quotient, whose plots are the
maps that are locally the classes of smooth families.  A manifold of these classes has the plots as
smooth maps exactly if classes of smooth families are smooth and there are smooth local choices of
representatives, and then its topology is the one of the diffeology.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.classDiffeology`: the diffeology.
* `FurtherTheorems.ChernSimonsMomentMap.isPlot_iff`: its plots.
* `FurtherTheorems.ChernSimonsMomentMap.exists_representatives`: from plots to representatives.
* `FurtherTheorems.ChernSimonsMomentMap.contMDiff_iff_isPlot`, `topology_eq`: from representatives to
  plots.
* `FurtherTheorems.ChernSimonsMomentMap.exists_symplecticForm_of_representatives`
-/

open Bundle Set ChernSimons Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {T : Set P.Connection}

/-- The smallest diffeology on the gauge classes of the set `T` of connections with the classes of
smooth families as plots. -/
@[instance_reducible]
def classDiffeology (T : Set P.Connection) : DiffeologicalSpace (P.GaugeClasses T) :=
  .generateFrom {p | ∃ γ : EuclideanSpace ℝ (Fin p.1) → T, P.IsSmoothFamily (fun v => (γ v).1) ∧
    p.2 = fun v => SurfaceBundle.GaugeClasses.mk P (γ v)}

/-- The diffeology of the maps that are locally the classes of smooth families. -/
@[instance_reducible]
def liftDiffeology (T : Set P.Connection) : DiffeologicalSpace (P.GaugeClasses T) where
  plots k := {p | ∀ v, ∃ γ : EuclideanSpace ℝ (Fin k) → T, P.IsSmoothFamily (fun v => (γ v).1) ∧
    ∀ᶠ v' in 𝓝 v, p v' = SurfaceBundle.GaugeClasses.mk P (γ v')}
  constant_plots := by
    rintro k ⟨A⟩ v
    exact ⟨fun _ => A, A.1.2.contMDiff.comp contMDiff_snd, .of_forall fun _ => rfl⟩
  plot_reparam := fun hp hf v => by
    obtain ⟨γ, hγ, h⟩ := hp (_ : _)
    exact ⟨γ ∘ _, hγ.comp hf, hf.continuous.continuousAt.eventually h⟩
  locality := fun {k p} hp v => by
    obtain ⟨u, hu, hv, h⟩ := hp v
    obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu v hv
    obtain ⟨R, hR, hRr, hid⟩ := exists_contDiff_retraction_ball v hr
    obtain ⟨γ, hγ, hpγ⟩ := h (fun x => hru (hRr x)) hR v
    refine ⟨γ, hγ, ?_⟩
    filter_upwards [hpγ, hid] with x hx hRx
    exact (congrArg p hRx).symm.trans hx

attribute [local instance] classDiffeology

/-- The plots are the maps that are locally the classes of smooth families. -/
theorem isPlot_iff {k : ℕ} {p : EuclideanSpace ℝ (Fin k) → P.GaugeClasses T} :
    Diffeology.IsPlot p ↔ ∀ v, ∃ γ : EuclideanSpace ℝ (Fin k) → T,
      P.IsSmoothFamily (fun v => (γ v).1) ∧
        ∀ᶠ v' in 𝓝 v, p v' = SurfaceBundle.GaugeClasses.mk P (γ v') := by
  refine ⟨fun hp => DiffeologicalSpace.le_iff'.1 (DiffeologicalSpace.generateFrom_le_iff
    (d := liftDiffeology T) |>.2 ?_) k p hp, fun hp => DiffeologicalSpace.locality fun v => ?_⟩
  · rintro k q ⟨γ, hγ, hq⟩ v
    exact ⟨γ, hγ, .of_forall fun v => congrFun hq v⟩
  · obtain ⟨γ, hγ, h⟩ := hp v
    obtain ⟨u, hu, huo, hv⟩ := mem_nhds_iff.1 h
    refine ⟨u, huo, hv, fun {m f} hf hfs => ?_⟩
    rw [show p ∘ f = fun x => SurfaceBundle.GaugeClasses.mk P (γ (f x)) from
      funext fun x => hu (hf x)]
    exact DiffeologicalSpace.isPlot_generatedFrom_of_mem ⟨fun x => γ (f x), hγ.comp hfs, rfl⟩

/-- The classes of a smooth family are a plot. -/
theorem isPlot_mk {k : ℕ} {γ : EuclideanSpace ℝ (Fin k) → T}
    (hγ : P.IsSmoothFamily fun v => (γ v).1) :
    Diffeology.IsPlot fun v => SurfaceBundle.GaugeClasses.mk P (γ v) :=
  DiffeologicalSpace.isPlot_generatedFrom_of_mem ⟨γ, hγ, rfl⟩

variable {n : ℕ} [top : TopologicalSpace (P.GaugeClasses T)]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses T)]
  [smooth : IsManifold (𝓡 n) ∞ (P.GaugeClasses T)]

/-- If the smooth maps to the manifold of classes are the plots, every class has a neighbourhood
with smooth representatives. -/
theorem exists_representatives (hplot : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → P.GaugeClasses T),
      ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p) (m : P.GaugeClasses T) :
    ∃ (U : Set (P.GaugeClasses T)) (s : P.GaugeClasses T → T), IsOpen U ∧ m ∈ U ∧
      (∀ x ∈ U, SurfaceBundle.GaugeClasses.mk P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : P.GaugeClasses T × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) m with hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target (c m) (mem_chart_target _ m)
  set u := OpenPartialHomeomorph.univBall (c m) r with hu
  have hmem : ∀ v, u v ∈ Metric.ball (c m) r := fun v => by
    have := u.map_source (show v ∈ u.source by simp [hu])
    simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using this
  have hus : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => c.symm (u v) :=
    (contMDiffOn_chart_symm (x := m)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff fun v => hball (hmem v)
  obtain ⟨γ, hγ, h⟩ := isPlot_iff.1 ((hplot n _).1 hus) (u.symm (c m))
  obtain ⟨N, hN, hNo, hmN⟩ := mem_nhds_iff.1 h
  have hy : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun x => u.symm (c x))
      (c.source ∩ c ⁻¹' Metric.ball (c m) r) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      ((contMDiffOn_chart (x := m)).mono inter_subset_left) fun x hx => hx.2
  refine ⟨(c.source ∩ c ⁻¹' Metric.ball (c m) r) ∩ (fun x => u.symm (c x)) ⁻¹' N,
    fun x => γ (u.symm (c x)), hy.continuousOn.isOpen_inter_preimage
      (c.isOpen_inter_preimage Metric.isOpen_ball) hNo,
    ⟨⟨mem_chart_source _ m, Metric.mem_ball_self hr⟩, hmN⟩, fun x hx => ?_, ?_⟩
  · refine (hN hx.2).symm.trans ?_
    show c.symm (u (u.symm (c x))) = x
    rw [u.right_inv (by simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using hx.1.2),
      c.left_inv hx.1.1]
  · exact ContMDiff.comp_contMDiffOn hγ (((hy.mono inter_subset_left).comp contMDiffOn_fst
      fun z hz => hz.1).prodMk contMDiffOn_snd)

variable (hsec : ∀ m, ∃ (U : Set (P.GaugeClasses T)) (s : P.GaugeClasses T → T), IsOpen U ∧ m ∈ U ∧
    (∀ x ∈ U, SurfaceBundle.GaugeClasses.mk P (s x) = x) ∧
    ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
      (fun z : P.GaugeClasses T × TangentBundle P.IQ P.bundle.E => @id E ((s z.1).1.1 z.2.1 z.2.2))
      (U ×ˢ univ))
  (hmk : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T), P.IsSmoothFamily (fun v => (γ v).1) →
    ContMDiff (𝓡 k) (𝓡 n) ∞ fun v => SurfaceBundle.GaugeClasses.mk P (γ v))

include hsec hmk

omit smooth in
/-- The smooth maps to a manifold of classes with smooth representatives are the plots. -/
theorem contMDiff_iff_isPlot {k : ℕ} (p : EuclideanSpace ℝ (Fin k) → P.GaugeClasses T) :
    ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p := by
  refine ⟨fun hp => DiffeologicalSpace.locality fun x => ?_, fun hp v => ?_⟩
  · obtain ⟨U, s, hU, hx, hs, hsm⟩ := hsec (p x)
    refine ⟨p ⁻¹' U, hU.preimage hp.continuous, hx, fun {m f} hf hfs => ?_⟩
    rw [show p ∘ f = fun v => SurfaceBundle.GaugeClasses.mk P (s (p (f v))) from
      funext fun v => (hs _ (hf v)).symm]
    exact isPlot_mk (hsm.comp_contMDiff (f := fun z : EuclideanSpace ℝ (Fin m) ×
      TangentBundle P.IQ P.bundle.E => (p (f z.1), z.2))
      (((hp.comp hfs.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd)
        fun z => ⟨hf z.1, mem_univ _⟩)
  · obtain ⟨γ, hγ, h⟩ := isPlot_iff.1 hp v
    exact (hmk k γ hγ v).congr_of_eventuallyEq h

/-- The topology of a manifold of classes with smooth representatives is that of the diffeology. -/
theorem topology_eq : top = Diffeology.dTopology := by
  refine TopologicalSpace.ext (funext fun U => propext ?_)
  refine Iff.trans ?_ Diffeology.isOpen_iff_preimages_plots.symm
  refine ⟨fun hU k p hp =>
    hU.preimage ((contMDiff_iff_isPlot hsec hmk p).2 hp).continuous, fun h => ?_⟩
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  obtain ⟨γ, y, O, hγ, hO, hmO, hsm, hy, hv, hx⟩ := exists_parametrisation hsec m
  have h1 : IsOpen {v | SurfaceBundle.GaugeClasses.mk P (γ v) ∈ U} := h n _ (isPlot_mk hγ)
  refine Filter.mem_of_superset ((hy.continuousOn.isOpen_inter_preimage hO h1).mem_nhds
    ⟨hmO, (congrArg (· ∈ U) (hx m hmO)).mpr hm⟩) fun x hx' => hx x hx'.1 ▸ hx'.2

/-- If the classes are a manifold with smooth representatives and with a symplectic form that a
two-form on the variations induces, then they are one in their own topology, with the plots as
smooth maps. -/
theorem exists_symplecticForm_of_representatives [separated : T2Space (P.GaugeClasses T)]
    [countable : SecondCountableTopology (P.GaugeClasses T)]
    {β : (m : P.GaugeClasses T) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 n) β ∧ Manifold.extDeriv (𝓡 n) β = 0 ∧
      ∀ m v, (∀ u, β m ![v, u] = 0) → v = 0) {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T), P.IsSmoothFamily (fun v => (γ v).1) →
      ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : P.Variation),
        P.HasVariation (fun v => (γ v).1) v x a → P.HasVariation (fun v => (γ v).1) v y b →
          β (SurfaceBundle.GaugeClasses.mk P (γ v))
            ![mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v x,
              mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v y] = w a b) :
    letI : TopologicalSpace (P.GaugeClasses T) := Diffeology.dTopology
    T2Space (P.GaugeClasses T) ∧ SecondCountableTopology (P.GaugeClasses T) ∧
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses T))
      (_ : IsManifold (𝓡 n) ∞ (P.GaugeClasses T)) (σ : SymplecticForm (𝓡 n) (P.GaugeClasses T)),
      (∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → P.GaugeClasses T),
        ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p) ∧
      ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T), P.IsSmoothFamily (fun v => (γ v).1) →
        ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : P.Variation),
          P.HasVariation (fun v => (γ v).1) v x a → P.HasVariation (fun v => (γ v).1) v y b →
            σ.toFun (SurfaceBundle.GaugeClasses.mk P (γ v))
              ![mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v x,
                mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v y] =
              w a b := by
  have hp := fun k => contMDiff_iff_isPlot hsec hmk (k := k)
  obtain ⟨σ, rfl⟩ := Manifold.exists_symplecticForm hβ.1 hβ.2.1 hβ.2.2
  obtain rfl := topology_eq hsec hmk
  exact ⟨separated, countable, n, charts, smooth, σ, hp, hw⟩

end FurtherTheorems.ChernSimonsMomentMap
