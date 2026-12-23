import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.SubmersiveLevelSet

/-!
# Regular zero sets in manifolds

Let `f 1, …, f j` be smooth real functions on a manifold of dimension `k + j`, with differentials
jointly onto `ℝʲ` at their common zeros, all of which are interior points.  The common zero set
is a manifold of dimension `k`.  `Canon.Lemmas.Manifold.SubmersiveLevelSet` treats the case of a
vector space.

## Main definitions and results

* `Manifold.IsRegularZeroSet I k f`: the hypotheses.
* `FurtherProofs.DInvariant.Manifold.ZeroSetChart`: a chart of the manifold whose first component
  is `f`.
* `FurtherProofs.DInvariant.Manifold.IsRegularZeroSet.chartedSpace`,
  `FurtherProofs.DInvariant.Manifold.IsRegularZeroSet.isManifold`: the structure.
* `FurtherProofs.DInvariant.Manifold.IsRegularZeroSet.contMDiff_val`,
  `FurtherProofs.DInvariant.Manifold.IsRegularZeroSet.contMDiffOn_of_comp_val`: the inclusion is
  smooth, and a map into the zero set is smooth as soon as it is smooth as a map into the manifold.
  -/

open scoped Manifold ContDiff Topology

open Set Function Module

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {j k : ℕ} {f : Fin j → M → ℝ}

/-- The common zero set of the functions `f l`. -/
def zeroSet (f : Fin j → M → ℝ) : Set M := {x | ∀ l, f l x = 0}

variable (I f k) in
/-- The functions `f l` cut out a manifold of dimension `k`: they are smooth, and at their common
zeros, which are interior points, their differentials are jointly onto. -/
structure IsRegularZeroSet : Prop where
  /-- The functions are smooth. -/
  contMDiff : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)
  /-- The common zeros are interior points. -/
  isInteriorPoint : ∀ x ∈ zeroSet f, I.IsInteriorPoint x
  /-- The dimension of the manifold is `k + j`. -/
  finrank_eq : finrank ℝ E = k + j
  /-- The differentials are jointly onto. -/
  surjective : ∀ x ∈ zeroSet f, ∀ w : Fin j → ℝ,
    ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l

variable (I f k) in
/-- A chart of the manifold at the common zero `p` whose first component is `f`. -/
structure ZeroSetChart (p : zeroSet f) where
  /-- The chart, into `ℝʲ × ℝᵏ`. -/
  toFlat : PartialDiffeomorph I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) M
    ((Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) ∞
  /-- The point is in the domain. -/
  mem_source : (p : M) ∈ toFlat.source
  /-- The first component is `f`. -/
  fst_eq : ∀ x ∈ toFlat.source, (toFlat x).1 = fun l => f l x

namespace ZeroSetChart

variable {p : zeroSet f} (d : ZeroSetChart I k f p)

/-- A chart sends the common zeros to the slice `0 × ℝᵏ`. -/
theorem eq_zero_prod {z : zeroSet f} (hz : (z : M) ∈ d.toFlat.source) :
    d.toFlat z.1 = (0, (d.toFlat z.1).2) :=
  Prod.ext ((d.fst_eq _ hz).trans (funext z.2)) rfl

/-- The preimage of the slice consists of common zeros. -/
theorem symm_zero_mem {u : EuclideanSpace ℝ (Fin k)}
    (hu : ((0 : Fin j → ℝ), u) ∈ d.toFlat.target) : d.toFlat.symm (0, u) ∈ zeroSet f := fun l => by
  have h := d.fst_eq _ (d.toFlat.map_target hu)
  exact (congrFun h l).symm.trans (congrFun (congrArg Prod.fst (d.toFlat.right_inv hu)) l)

open Classical in
/-- The inverse of the chart of the zero set. -/
def chartInv (u : EuclideanSpace ℝ (Fin k)) : zeroSet f :=
  if hu : ((0 : Fin j → ℝ), u) ∈ d.toFlat.target then ⟨d.toFlat.symm (0, u), d.symm_zero_mem hu⟩
  else p

/-- The inverse of the chart is `u ↦ Φ⁻¹ (0, u)`. -/
theorem chartInv_val {u : EuclideanSpace ℝ (Fin k)}
    (hu : ((0 : Fin j → ℝ), u) ∈ d.toFlat.target) :
    (d.chartInv u : M) = d.toFlat.symm (0, u) := by
  rw [chartInv, dif_pos hu]

/-- The chart of the zero set: the second component of the chart of the manifold. -/
def chart : OpenPartialHomeomorph (zeroSet f) (EuclideanSpace ℝ (Fin k)) where
  toFun z := (d.toFlat z.1).2
  invFun := d.chartInv
  source := {z | (z : M) ∈ d.toFlat.source}
  target := {u | ((0 : Fin j → ℝ), u) ∈ d.toFlat.target}
  map_source' z hz := by
    show ((0 : Fin j → ℝ), (d.toFlat z.1).2) ∈ d.toFlat.target
    rw [← d.eq_zero_prod hz]
    exact d.toFlat.map_source hz
  map_target' u hu := by
    show (d.chartInv u : M) ∈ d.toFlat.source
    rw [d.chartInv_val hu]
    exact d.toFlat.map_target hu
  left_inv' z hz := by
    have h2 : ((0 : Fin j → ℝ), (d.toFlat z.1).2) ∈ d.toFlat.target := by
      rw [← d.eq_zero_prod hz]
      exact d.toFlat.map_source hz
    apply Subtype.ext
    rw [d.chartInv_val h2, ← d.eq_zero_prod hz]
    exact d.toFlat.left_inv hz
  right_inv' u hu := by
    show (d.toFlat (d.chartInv u : M)).2 = u
    rw [d.chartInv_val hu]
    exact congrArg Prod.snd (d.toFlat.right_inv hu)
  open_source := d.toFlat.open_source.preimage continuous_subtype_val
  open_target := d.toFlat.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (d.toFlat.contMDiffOn.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => hz)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin k) => d.toFlat.symm ((0 : Fin j → ℝ), u))
        {u | ((0 : Fin j → ℝ), u) ∈ d.toFlat.target} :=
      d.toFlat.contMDiffOn_invFun.continuousOn.comp (Continuous.continuousOn (by fun_prop))
        fun u hu => hu
    exact h1.congr fun u hu => d.chartInv_val hu

/-- The inverse of the chart, into the manifold, is smooth. -/
theorem contMDiffOn_val_chart_symm :
    ContMDiffOn (𝓡 k) I ∞ (fun u => ((d.chart.symm u : zeroSet f) : M)) d.chart.target :=
  (d.toFlat.contMDiffOn_invFun.comp
    ((contDiff_prodMk_right (0 : Fin j → ℝ)).contMDiff.contMDiffOn (s := d.chart.target))
    fun _ hu => hu).congr fun u hu => d.chartInv_val hu

end ZeroSetChart

namespace IsRegularZeroSet

variable (h : IsRegularZeroSet I k f)

include h

/-- The zero set is closed. -/
theorem isClosed : IsClosed (zeroSet f) := by
  simp only [zeroSet, ofPred_forall]
  exact isClosed_iInter fun l => isClosed_eq (h.contMDiff l).continuous continuous_const

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- There is a chart at every common zero. -/
theorem nonempty_zeroSetChart (p : zeroSet f) : Nonempty (ZeroSetChart I k f p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let G' : E →L[ℝ] (Fin j → ℝ) := ContinuousLinearMap.pi fun l => mfderiv I 𝓘(ℝ, ℝ) (f l) p.1
  have hG' : Surjective G' := fun w => by
    obtain ⟨v, hv⟩ := h.surjective p p.2 w
    exact ⟨v, funext hv⟩
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := k)
    (by rw [h.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]) hG'
  let F : M → (Fin j → ℝ) × EuclideanSpace ℝ (Fin k) := fun y =>
    (fun l => f l y, π (extChartAt I p.1 y))
  have hF : ∀ᶠ y in 𝓝 (p : M),
      ContMDiffAt I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) ∞ F y := by
    filter_upwards [chart_source_mem_nhds H (p : M)] with y hy
    exact (contMDiffAt_pi_space.2 fun l => h.contMDiff l y).prodMk_space
      (π.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy))
  have hd : HasMFDerivAt I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) F p.1
      (G'.prod (π.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1))) := by
    have h1 : HasMFDerivAt I 𝓘(ℝ, Fin j → ℝ) (fun y l => f l y) p.1 G' :=
      ⟨continuousAt_pi.2 fun l => (h.contMDiff l p.1).continuousAt, hasFDerivWithinAt_pi.2 fun l =>
        ((h.contMDiff l p.1).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
    have h2 := π.hasMFDerivAt.comp p.1
      ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := p.1)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hid : ∀ v : E, mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1 v = v := fun v => by
    rw [mfderiv_extChartAt_self]
    rfl
  have hbij : Bijective
      (mfderiv I 𝓘(ℝ, (Fin j → ℝ) × EuclideanSpace ℝ (Fin k)) F p.1) := by
    rw [hd.mfderiv]
    have heq : ⇑(G'.prod (π.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) p.1))) =
        fun v : E => Prod.swap (T v) := funext fun v => by
      rw [show T v = π.prod G' v from congrArg (fun L : E →L[ℝ] _ => L v) hT]
      exact Prod.ext rfl (congrArg π (hid v))
    exact heq ▸ Prod.swap_bijective.comp T.bijective
  obtain ⟨Φ, hp, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (h.isInteriorPoint p p.2) hF hbij
  exact ⟨⟨Φ, hp, fun x hx => congrArg Prod.fst (hΦ hx).symm⟩⟩

/-- The atlas of the charts of the zero set. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin k)) (zeroSet f) where
  atlas := {c | ∃ (p : zeroSet f) (d : ZeroSetChart I k f p), c = d.chart}
  chartAt p := (Classical.choice (h.nonempty_zeroSetChart p)).chart
  mem_chart_source p := (Classical.choice (h.nonempty_zeroSetChart p)).mem_source
  chart_mem_atlas p := ⟨p, _, rfl⟩

/-- The atlas of the zero set is smooth. -/
theorem isManifold : letI := h.chartedSpace; IsManifold (𝓡 k) ∞ (zeroSet f) := by
  let _ := h.chartedSpace
  refine isManifold_of_contDiffOn (𝓡 k) ∞ (zeroSet f) ?_
  rintro e e' ⟨p, d, rfl⟩ ⟨p', d', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  refine contMDiffOn_iff_contDiffOn.1 ?_
  exact (contDiff_snd.contMDiff.comp_contMDiffOn (d'.toFlat.contMDiffOn.comp
    (d.contMDiffOn_val_chart_symm.mono inter_subset_left) fun u hu => hu.2)).congr
      fun u _ => rfl

/-- The inclusion of the zero set is smooth. -/
theorem contMDiff_val : letI := h.chartedSpace;
    ContMDiff (𝓡 k) I ∞ (Subtype.val : zeroSet f → M) := by
  let _ := h.chartedSpace
  have := h.isManifold
  intro x
  let d := Classical.choice (h.nonempty_zeroSetChart x)
  have h1 : ContMDiffAt (𝓡 k) (𝓡 k) ∞ d.chart x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨x, d, rfl⟩) d.mem_source
  refine ((d.contMDiffOn_val_chart_symm.contMDiffAt
    (d.chart.open_target.mem_nhds (d.chart.map_source d.mem_source))).comp x
      h1).congr_of_eventuallyEq ?_
  filter_upwards [d.chart.open_source.mem_nhds d.mem_source] with y hy
  exact congrArg Subtype.val (d.chart.left_inv hy).symm

/-- A map into the zero set is smooth where it is smooth as a map into the manifold. -/
theorem contMDiffOn_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] {g : P → zeroSet f} {s : Set P}
    (hg : ContMDiffOn J I ∞ (fun y => (g y : M)) s) :
    letI := h.chartedSpace; ContMDiffOn J (𝓡 k) ∞ g s := by
  let _ := h.chartedSpace
  have := h.isManifold
  intro y hy
  let d := Classical.choice (h.nonempty_zeroSetChart (g y))
  have hsrc : (g y : M) ∈ d.toFlat.source := d.mem_source
  have hev : ∀ᶠ z in 𝓝[s] y, (g z : M) ∈ d.toFlat.source :=
    (hg y hy).continuousWithinAt (d.toFlat.open_source.mem_nhds hsrc)
  have h2 : ContMDiffWithinAt J (𝓡 k) ∞ (fun z => d.chart (g z)) s y :=
    (contDiff_snd.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
      (((d.toFlat.contMDiffOn _ hsrc).contMDiffAt
        (d.toFlat.open_source.mem_nhds hsrc)).comp_contMDiffWithinAt y (hg y hy)))
  have h3 : ContMDiffAt (𝓡 k) (𝓡 k) ∞ d.chart.symm (d.chart (g y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨g y, d, rfl⟩)
      (d.chart.map_source d.mem_source)
  refine (h3.comp_contMDiffWithinAt y h2).congr_of_eventuallyEq ?_
    (d.chart.left_inv d.mem_source).symm
  filter_upwards [hev] with z hz
  exact (d.chart.left_inv hz).symm

end IsRegularZeroSet

end FurtherProofs.DInvariant.Manifold
