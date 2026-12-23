/-
Closed transversals of continuously differentiable foliations, read in charts.
-/
import Canon.Lemmas.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.TransversalC1

/-!
# Transversals in continuously differentiable charts

* `FurtherNotions.IsC1Chart I F φ`: the chart `φ` of the foliation `F` is a diffeomorphism of class
  `C¹` onto an open subset of the model.
* `FurtherNotions.CrossesAt I F γ t`: in such a chart the transverse coordinate along the curve `γ`
  has a derivative other than zero at the parameter `t`.
* `FurtherNotions.isC1ClosedTransversal_iff`: for a foliation with such charts around every point,
  the `C¹` closed transversals are the periodic curves that do so at every parameter.
-/

namespace FurtherNotions

open Set Filter Topology.Pseudogroup
open scoped _root_.Manifold _root_.Topology ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  {F : CodimensionFoliation n 1 M}
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
  {γ : ℝ → M} {t : ℝ}

/-- The chart `φ` of the foliation `F` is continuously differentiable, with continuously
differentiable inverse. -/
structure IsC1Chart (I : ModelWithCorners ℝ V H) (F : CodimensionFoliation n 1 M)
    (φ : OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))) : Prop where
  /-- It is a chart of the foliation. -/
  mem_charts : φ ∈ F.charts
  /-- It is continuously differentiable. -/
  contMDiffOn : ContMDiffOn I
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) 1 φ φ.source
  /-- Its inverse is continuously differentiable. -/
  contMDiffOn_symm : ContMDiffOn
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) I 1 φ.symm φ.target

/-- The curve `γ` crosses the leaves of `F` at the parameter `t` with a speed other than zero: in
a continuously differentiable chart it is continuously differentiable near `t`, and the
derivative of its transverse coordinate does not vanish at `t`. -/
def CrossesAt (I : ModelWithCorners ℝ V H) (F : CodimensionFoliation n 1 M) (γ : ℝ → M)
    (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ ∃ φ, IsC1Chart I F φ ∧ γ t ∈ φ.source ∧
    ContDiffAt ℝ 1 (fun s => φ (γ s)) t ∧ deriv (fun s => (φ (γ s)).2 0) t ≠ 0

/-- Whether a curve crosses the leaves at a parameter depends only on the curve near it. -/
theorem CrossesAt.congr (h : CrossesAt I F γ t) {γ' : ℝ → M} (he : γ =ᶠ[𝓝 t] γ') :
    CrossesAt I F γ' t := by
  obtain ⟨hc, φ, hφ, ht, hd, h0⟩ := h
  refine ⟨hc.congr he, φ, hφ, he.self_of_nhds ▸ ht,
    hd.congr_of_eventuallyEq (he.mono fun s hs => by simp only [hs]), ?_⟩
  have he' : (fun s => (φ (γ' s)).2 0) =ᶠ[𝓝 t] fun s => (φ (γ s)).2 0 :=
    he.mono fun s hs => by simp only [hs]
  rwa [he'.deriv_eq]

/-- The inverse of a continuously differentiable chart of a foliation is continuously differentiable
at each point of its domain. -/
theorem IsC1Chart.contMDiffAt_symm (hφ : IsC1Chart I F φ)
    {p : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)} (hp : p ∈ φ.target) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) I 1 φ.symm p :=
  hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hp)

/-- A curve is continuously differentiable where it is so in a continuously differentiable
chart. -/
theorem IsC1Chart.contMDiffAt_of_contDiffAt (hφ : IsC1Chart I F φ) (hc : ContinuousAt γ t)
    (ht : γ t ∈ φ.source) (h : ContDiffAt ℝ 1 (fun s => φ (γ s)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := by
  refine ((hφ.contMDiffAt_symm (φ.map_source ht)).comp t h.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (φ.open_source.mem_nhds ht)] with s hs
  exact (φ.left_inv hs).symm

/-- Along a curve that is continuously differentiable, so are its coordinates in a continuously
differentiable chart. -/
theorem IsC1Chart.contDiffAt_comp (hφ : IsC1Chart I F φ) (ht : γ t ∈ φ.source)
    (h : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) : ContDiffAt ℝ 1 (fun s => φ (γ s)) t :=
  ((hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds ht)).comp t h).contDiffAt

/-- The derivative of the transverse coordinate is the coordinate of the derivative. -/
theorem deriv_snd_apply {p : ℝ → EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)}
    (hp : DifferentiableAt ℝ p t) : deriv (fun s => (p s).2 0) t = (deriv p t).2 0 :=
  ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1)))
      (EuclideanSpace ℝ (Fin 1)))).hasFDerivAt.comp_hasDerivAt t hp.hasDerivAt |>.deriv

/-- Where a curve crosses the leaves with a speed other than zero, it does so in every
continuously differentiable chart. -/
theorem CrossesAt.deriv_ne_zero (h : CrossesAt I F γ t) (hφ : IsC1Chart I F φ)
    (ht : γ t ∈ φ.source) : ContDiffAt ℝ 1 (fun s => φ (γ s)) t ∧
      deriv (fun s => (φ (γ s)).2 0) t ≠ 0 := by
  obtain ⟨hc, ψ, hψ, hψt, hd, h0⟩ := h
  have hγ := hψ.contMDiffAt_of_contDiffAt hc hψt hd
  have hφd := hφ.contDiffAt_comp ht hγ
  refine ⟨hφd, fun hz => h0 ?_⟩
  -- near `γ t` the transverse coordinate of `ψ` is a differentiable function of that of `φ`
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ.mem_charts hψ.mem_charts ht hψt
  set q := φ (γ t) with hq
  have hqt : q ∈ φ.target := φ.map_source ht
  let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y => (ψ (φ.symm (q.1, y))).2
  have hG : DifferentiableAt ℝ G q.2 := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) I 1 (fun y => φ.symm (q.1, y)) q.2 :=
      (hφ.contMDiffAt_symm hqt).comp q.2
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) 1 ψ
        (φ.symm (q.1, q.2)) := by
      rw [Prod.mk.eta, hq, φ.left_inv ht]
      exact hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψt)
    exact ((h2.comp q.2 h1).contDiffAt.differentiableAt one_ne_zero).snd
  have hgG : G =ᶠ[𝓝 q.2] g := by
    have hc : ContinuousAt (fun y => φ.symm (q.1, y)) q.2 :=
      ContinuousAt.comp (f := fun y => (q.1, y)) (φ.continuousAt_symm hqt)
        (continuous_const.prodMk continuous_id).continuousAt
    have he' : ∀ᶠ w in 𝓝 (φ.symm (q.1, q.2)), (ψ w).2 = g (φ w).2 := by
      rwa [Prod.mk.eta, hq, φ.left_inv ht]
    filter_upwards [hc.eventually he',
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (φ.open_target.mem_nhds hqt)] with y hy hy'
    show (ψ (φ.symm (q.1, y))).2 = g y
    rw [hy, φ.right_inv (show (q.1, y) ∈ φ.target from hy')]
  have hps : (fun s => (ψ (γ s)).2) =ᶠ[𝓝 t] fun s => G (φ (γ s)).2 := by
    have h1 : Tendsto (fun s => (φ (γ s)).2) (𝓝 t) (𝓝 q.2) :=
      (continuous_snd.continuousAt.comp ((φ.continuousAt ht).comp hc)).tendsto
    filter_upwards [hc.eventually he, h1.eventually hgG] with s hs hs'
    rw [hs, hs']
  have hd0 : deriv (fun s => (φ (γ s)).2) t = 0 := by
    have h1 := deriv_snd_apply (hφd.differentiableAt one_ne_zero)
    rw [hz] at h1
    have h2 : HasDerivAt (fun s => (φ (γ s)).2) (deriv (fun s => φ (γ s)) t).2 t :=
      (hφd.differentiableAt one_ne_zero).hasDerivAt.snd
    rw [h2.deriv]
    ext i
    fin_cases i
    exact h1.symm
  have hd1 : HasDerivAt (fun s => (ψ (γ s)).2) 0 t := by
    have h2 : HasDerivAt (fun s => (φ (γ s)).2) 0 t := by
      rw [← hd0]
      exact ((hφd.differentiableAt one_ne_zero).snd).hasDerivAt
    have h3 := (hG.hasFDerivAt.comp_hasDerivAt t h2).congr_of_eventuallyEq hps
    rwa [map_zero] at h3
  rw [deriv_snd_apply (hd.differentiableAt one_ne_zero)]
  have h4 := hd1.unique (hd.differentiableAt one_ne_zero).hasDerivAt.snd
  rw [← h4]
  rfl

variable [IsManifold I 1 M]

/-- A foliation with continuously differentiable charts has a continuous field of tangent
planes. -/
theorem hasContinuousTangentField_of_isC1Chart
    (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) : HasContinuousTangentField I F := fun x =>
  let ⟨φ, hφ, hx⟩ := hF x
  ⟨φ, hφ.mem_charts, hx, isLeafwiseC1Chart_of_contMDiffOn hφ.contMDiffOn hφ.contMDiffOn_symm⟩

/-- A continuously differentiable curve is transverse to the leaves at a parameter at which the
derivative of the transverse coordinate does not vanish. -/
theorem CrossesAt.velocity_notMem (h : CrossesAt I F γ t)
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hχ : χ ∈ F.charts) (hL : IsLeafwiseC1Chart I χ) (ht : γ t ∈ χ.source) :
    (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : V) ∉
      Set.range fun v : EuclideanSpace ℝ (Fin (n - 1)) =>
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
          (fun u => χ.symm (u, (χ (γ t)).2)) (χ (γ t)).1 v : V) := by
  rintro ⟨v, hv⟩
  obtain ⟨hc, φ, hφ, hφt, hd, h0⟩ := h
  refine h0 ?_
  set q := χ (γ t) with hq
  have hqt : q ∈ χ.target := χ.map_source ht
  set P : EuclideanSpace ℝ (Fin (n - 1)) → M := fun u => χ.symm (u, q.2) with hP
  have hPq : P q.1 = γ t := χ.left_inv ht
  have hφd : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) φ (γ t) :=
    (hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hφt)).mdifferentiableAt one_ne_zero
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hφ.contMDiffAt_of_contDiffAt hc hφt hd).mdifferentiableAt one_ne_zero
  -- the transverse coordinate of `φ` is constant on the plaque of `χ`
  obtain ⟨g, -, he⟩ := eventually_snd_transition hχ hφ.mem_charts ht hφt
  have hconst : (fun u => (φ (P u)).2) =ᶠ[𝓝 q.1] fun _ => g q.2 := by
    have hcP : ContinuousAt P q.1 :=
      ContinuousAt.comp (f := fun u => (u, q.2)) (χ.continuousAt_symm hqt)
        (continuous_id.prodMk continuous_const).continuousAt
    have he' : ∀ᶠ w in 𝓝 (P q.1), (φ w).2 = g (χ w).2 := by rwa [hPq]
    filter_upwards [hcP.eventually he',
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (χ.open_target.mem_nhds hqt)] with u hu hu'
    rw [hu, hP, χ.right_inv (show (u, q.2) ∈ χ.target from hu')]
  have h1 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ (φ ∘ P) q.1 v) t := by
    have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))
        (φ ∘ γ) t (1 : ℝ) : EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) =
        fderiv ℝ (φ ∘ P) q.1 v := by
      rw [← mfderiv_eq_fderiv]
      have h3 := mfderiv_comp_apply q.1 (show MDifferentiableAt I _ φ (P q.1) from hPq ▸ hφd)
        (hL.1 q hqt).1 v
      refine (mfderiv_comp_apply t hφd hγd (1 : ℝ)).trans (Eq.trans ?_ h3.symm)
      rw [← hPq] at hv ⊢
      exact congrArg _ hv.symm
    rw [← h2, mfderiv_eq_fderiv]
    exact (hd.differentiableAt one_ne_zero).hasDerivAt.congr_deriv
      (fderiv_apply_one_eq_deriv (f := fun s => φ (γ s))).symm
  have h4 : (fderiv ℝ (φ ∘ P) q.1 v).2 = 0 := by
    have h5 : DifferentiableAt ℝ (φ ∘ P) q.1 := by
      refine MDifferentiableAt.differentiableAt (MDifferentiableAt.comp (I' := I) q.1 ?_
        (hL.1 q hqt).1)
      exact hPq ▸ hφd
    have h6 := (h5.hasFDerivAt.snd.congr_of_eventuallyEq hconst.symm).unique
      (hasFDerivAt_const (g q.2) q.1)
    exact DFunLike.congr_fun h6 v
  rw [deriv_snd_apply (hd.differentiableAt one_ne_zero), h1.deriv, h4]
  rfl

/-- A closed transversal crosses the leaves with a speed other than zero, read in any continuously
differentiable chart. -/
theorem crossesAt_of_isC1ClosedTransversal (h : IsC1ClosedTransversal I F γ)
    (hφ : IsC1Chart I F φ) (ht : γ t ∈ φ.source) : CrossesAt I F γ t := by
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := h.2.1.mdifferentiableAt one_ne_zero
  have hd := hφ.contDiffAt_comp ht h.2.1.contMDiffAt
  refine ⟨h.2.1.continuous.continuousAt, φ, hφ, ht, hd, fun h0 => ?_⟩
  refine h.2.2.2 t φ hφ.mem_charts
    (isLeafwiseC1Chart_of_contMDiffOn hφ.contMDiffOn hφ.contMDiffOn_symm) ht ?_
  set q := φ (γ t) with hq
  have hqt : q ∈ φ.target := φ.map_source ht
  have hsymm : MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) I φ.symm q :=
    (hφ.contMDiffAt_symm hqt).mdifferentiableAt one_ne_zero
  set w := deriv (fun s => φ (γ s)) t with hw
  have hw2 : w.2 = 0 := by
    ext i
    fin_cases i
    exact (deriv_snd_apply (hd.differentiableAt one_ne_zero)).symm.trans h0
  refine ⟨w.1, ?_⟩
  have h1 :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I (fun u => φ.symm (u, q.2)) q.1 w.1 : V) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) I φ.symm q w := by
    have hj := hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2
    refine (mfderiv_comp_apply q.1 (g := φ.symm) (f := fun u => (u, q.2)) hsymm
      hj.differentiableAt.mdifferentiableAt w.1).trans ?_
    rw [mfderiv_eq_fderiv, hj.fderiv]
    exact congrArg _ (Prod.ext rfl hw2.symm)
  have h2 : (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : V) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)) I φ.symm q w := by
    have he : γ =ᶠ[𝓝 t] φ.symm ∘ fun s => φ (γ s) := by
      filter_upwards [h.2.1.continuous.continuousAt.eventually (φ.open_source.mem_nhds ht)]
        with s hs
      exact (φ.left_inv hs).symm
    rw [he.mfderiv_eq]
    refine (mfderiv_comp_apply t (g := φ.symm) hsymm
      (hd.differentiableAt one_ne_zero).mdifferentiableAt (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg _ (fderiv_apply_one_eq_deriv (f := fun s => φ (γ s)))
  exact h1.trans h2.symm

/-- For a foliation with continuously differentiable charts, the `C¹` closed transversals are the
periodic curves that cross the leaves everywhere with a speed other than zero. -/
theorem isC1ClosedTransversal_iff (hF : ∀ x, ∃ φ, IsC1Chart I F φ ∧ x ∈ φ.source) :
    IsC1ClosedTransversal I F γ ↔ Function.Periodic γ 1 ∧ ∀ t, CrossesAt I F γ t := by
  refine ⟨fun h => ⟨h.2.2.1, fun t => ?_⟩, fun h => ⟨hasContinuousTangentField_of_isC1Chart hF,
    fun t => ?_, h.1, fun t χ hχ hL ht => (h.2 t).velocity_notMem hχ hL ht⟩⟩
  · obtain ⟨φ, hφ, ht⟩ := hF (γ t)
    exact crossesAt_of_isC1ClosedTransversal h hφ ht
  · obtain ⟨hc, φ, hφ, hφt, hd, -⟩ := h.2 t
    exact hφ.contMDiffAt_of_contDiffAt hc hφt hd

end FurtherNotions
