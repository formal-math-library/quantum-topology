/-
Slices from sums with Hopf links which are cut along tori.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ComponentSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusLine
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.OddTorus
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum

/-!
# The components of the new orbifold

A closed manifold and copies of the three-sphere are cut along tori and glued crosswise.  All
components of the result contain such tori, over which the bundle is odd, so they are slices with
data of instanton homology.

## Main results

* `FurtherProofs.TightWeb.IsHopfSum.exists_isOddTorus`: odd tori.
* `FurtherProofs.TightWeb.IsHopfSum.exists_isDivision`: **the slices**.
-/

open Set
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open FarTopology.Excision (torusAngles)
open Manifold (FlatTorus)
open Orbifold Orbifold.OrbifoldSpace

variable {Z ι Y Y' : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀} {o : Manifold.Orientation (𝓡 3) Z}
  {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {U : ι → (Circle × Circle) × ℝ → Z}
  [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3}
  {F : QuaternionBundle T} {a : Z → Y}
  {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y}
  [OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle)]
  {TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2} {G : QuaternionBundle TS}
  [TopologicalSpace Y'] [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3}
  {F' : QuaternionBundle T'} {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y'}
  {Ψ : Y ≃ Y'}

namespace IsHopfSum

/-- **The tori are odd**, also in the new orbifold. -/
theorem exists_isOddTorus (hY : IsHopfSum F₀ o P U F a b u) (hΨ : Join.IsCrossing G F F' u v Ψ)
    (hs : IsSharp (𝓡 3) Y')
    (hU : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i))
    (hP : ∀ i p, P (U i p) = torusLine p.1) (s : Bool) (i : ι) :
    ∃ φ : ℝ × ℝ → RegularPart (𝓡 3) Y', F'.onRegular.IsOddTorus φ ∧
      ∃ x z, (φ 0).val = v s (x, ⟨i, z⟩) := by
  obtain ⟨TZ, FZ, -, hFZ, hw⟩ := hY.isWindow
  let e (z : ℝ × ℝ) : Circle × Circle := torusAngles (FlatTorus.proj !₂[z.1, z.2])
  have he : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ e :=
    torusAngles.contMDiff.comp ((FlatTorus.contMDiff_proj ∞).comp (contDiff_euclidean.2 fun i => by
      fin_cases i
      exacts [contDiff_fst, contDiff_snd]).contMDiff)
  have h1 (z : ℝ × ℝ) : e (z + (1, 0)) = e z ∧ e (z + (0, 1)) = e z := by
    constructor <;> refine congrArg torusAngles (FlatTorus.proj_eq_proj_iff.2 fun i => ?_) <;>
      fin_cases i
    exacts [⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨-1, by simp⟩]
  have h2 : FZ.IsOddTorus fun z => U i (e z, 0) := by
    refine hFZ.isOfLine.isOddTorus_of_isLineOf (x := torusAngles.symm 1) (a := 0) (b := 1)
      (u := fun _ => 1) (c := 0) (g := fun x => torusLine (torusAngles x)) ?_
      ((hU i).contMDiff.comp (he.prodMk contMDiff_const)) (fun z => by rw [(h1 z).1])
      (fun z => by rw [(h1 z).2]) (differentiable_const _) (fun _ => one_ne_zero) (fun z => ?_)
      fun z => ?_
    · have h3 := isLineOf_torusLine.comp torusAngles.contMDiff fun x _ =>
        (torusAngles.mfderivToContinuousLinearEquiv (by simp) x).surjective
      rwa [show torusAngles ⁻¹' {1} = {torusAngles.symm 1} from
        ext fun x => torusAngles.toEquiv.eq_symm_apply.symm] at h3
    all_goals rw [hP, one_mul, add_zero]
  have h3 (z) : a (U i (e z, 0)) = u true (0, ⟨i, e z⟩) := (hY.apply_true _ _ _).symm
  have h4 (z) : (u true).symm (a (U i (e z, 0))) = (0, ⟨i, e z⟩) := by
    rw [h3, (u true).left_inv (hΨ.isPair.mem_source _ _)]
  obtain ⟨ψ, hψ, h5⟩ := hw.exists_isOddTorus ((hΨ.agreesAlong true).symm.trans
    (hΨ.agreesAlong' s)) hs h2 fun z =>
      ⟨h3 z ▸ (u true).map_source (hΨ.isPair.mem_source _ _), hΨ.isPair'.mem_source _ _⟩
  exact ⟨ψ, hψ, 0, e 0, (h5 0).trans (congrArg (v s) (h4 0))⟩

/-- Each component of the new orbifold contains one of the collars. -/
theorem exists_mem_connectedComponent [ConnectedSpace Z] [Nonempty ι]
    (hY : IsHopfSum F₀ o P U F a b u) (hΨ : Join.IsCrossing G F F' u v Ψ) (y : Y') :
    ∃ s i, ∀ x z, v s (x, ⟨i, z⟩) ∈ connectedComponent y := by
  have := locallyConnectedSpace_quotient (𝓡 3) Y'
  have hC : IsClopen (connectedComponent y) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  by_contra! h
  have h1 (s i x z) : v s (x, ⟨i, z⟩) ∉ connectedComponent y := fun h1 => by
    obtain ⟨x', z', h2⟩ := h s i
    refine h2 ((isPreconnected_range (f := fun p : ℝ × Circle × Circle => v s (p.1, ⟨i, p.2⟩))
      ?_).subset_isClopen hC ⟨_, ⟨(x, z), rfl⟩, h1⟩ ⟨(x', z'), rfl⟩)
    exact (continuousOn_univ.1 (hΨ.isPair'.source_eq s ▸ (v s).continuousOn)).comp
      (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd))
  have h2 (s i x z) : Ψ (u s (x, ⟨i, z⟩)) ∉ connectedComponent y := by
    rcases le_or_gt x 0 with hx | hx
    · exact hΨ.apply_of_nonpos s x _ hx ▸ h1 _ _ _ _
    · exact hΨ.apply_of_pos s x _ hx ▸ h1 _ _ _ _
  have h3 {x : Y} (hx : ∀ s z, u s (0, z) ≠ x) : ContinuousAt Ψ x := (hΨ.agreesAt x hx).continuousAt
  have h3 : IsClopen (Ψ ⁻¹' connectedComponent y) := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => (h3 fun s z hz => ?_).preimage_mem_nhds (hC.2.mem_nhds hx)⟩
    · by_cases hxu : ∃ s z, u s (0, z) = x
      · obtain ⟨s, z, rfl⟩ := hxu
        filter_upwards [(u s).open_target.mem_nhds ((u s).map_source (hΨ.isPair.mem_source s _))]
          with w hw
        rw [← (u s).right_inv hw]
        exact h2 _ _ _ _
      · exact (h3 fun s z hz => hxu ⟨s, z, hz⟩).preimage_mem_nhds (hC.compl.2.mem_nhds hx)
    · exact h2 s z.1 0 z.2 (hz ▸ hx)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h4 : Ψ.symm y ∈ Ψ ⁻¹' connectedComponent y := by
    simpa using mem_connectedComponent
  by_cases h5 : Ψ.symm y ∈ range a
  · obtain ⟨TZ, FZ, -, -, hw⟩ := hY.isWindow
    refine h2 true i₀ 0 1 (hY.apply_true _ _ _ ▸ (isPreconnected_range
      hw.isOpenEmbedding.continuous).subset_isClopen h3 ⟨_, h5, h4⟩ ⟨_, rfl⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hY.compl_range.subset h5)
    have h6 : IsPreconnected (b i).target := by
      have := Manifold.connectedSpace_sphere 3
      rw [← (b i).image_source_eq_target, hY.source_eq]
      exact isPreconnected_univ.image _ (hY.source_eq i ▸ (b i).continuousOn)
    refine h2 false i 0 1 (hY.apply_false _ _ _ ▸ h6.subset_isClopen h3 ⟨_, hi, h4⟩ ?_)
    exact (b i).map_source (hY.source_eq i ▸ trivial)

/-- **A one-form** on the new orbifold which is not zero at the singular points. -/
private theorem exists_forms [Finite ι] [T2Space Y']
    (hY : IsHopfSum F₀ o P U F a b u) (hΨ : Join.IsCrossing G F F' u v Ψ) (hs : IsSharp (𝓡 3) Y')
    {H : FloerSlice} {a₁ : H.Space → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {m₁ : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hH : IsDivision (fun _ : Unit => H) F₀ (fun _ => a₁) fun _ => m₁) :
    ∃ w : Y' → PiLp 2 fun _ : Fin 3 => ℝ, (MetricBundle.trivial T' ℝ).forms.IsSmooth w ∧
      ∀ y, lift y ∉ (regular : Set (Cover (𝓡 3) Y')) → w y ≠ 0 := by
  cases nonempty_fintype ι
  obtain ⟨TZ, FZ, -, -, hW⟩ := hY.isWindow
  -- the collars are regular
  have h1 (s) (p : ℝ × Σ _ : ι, Circle × Circle) :
      lift (v s p) ∈ (regular : Set (Cover (𝓡 3) Y')) := by
    have h2 : a (U p.2.1 (p.2.2, p.1)) = u true p := (hY.apply_true _ _ _).symm
    have h3 : (u true).symm (a (U p.2.1 (p.2.2, p.1))) = p := by
      rw [h2, (u true).left_inv (hΨ.isPair.mem_source _ _)]
    have h4 := hW.lift_mem_regular ((hΨ.agreesAlong true).symm.trans (hΨ.agreesAlong' s)) hs
      (x := U p.2.1 (p.2.2, p.1))
      ⟨h2 ▸ (u true).map_source (hΨ.isPair.mem_source _ _), hΨ.isPair'.mem_source _ _⟩
    exact (congrArg (fun q => lift (v s q) ∈ (regular : Set (Cover (𝓡 3) Y'))) h3).mp h4
  have h2 (s) (p : ℝ × Σ _ : ι, Circle × Circle) :
      lift (u s p) ∈ (regular : Set (Cover (𝓡 3) Y)) :=
    ((hΨ.agreesAlong s).isPositive.lift_mem_regular_iff (hΨ.isPair.mem_source s p)).2
      (((hΨ.agreesAlong' s).isPositive.lift_mem_regular_iff (hΨ.isPair'.mem_source s p)).1 (h1 s p))
  -- the singular points of the spheres
  let K : Set H.Space := {x | lift x ∉ (regular : Set (Cover (𝓡 3) H.Space))}
  have hK : IsCompact K := by
    have h3 : range (RegularPart.val (I := 𝓡 3) (X := H.Space)) = Kᶜ :=
      Subtype.range_val.trans (compl_compl _).symm
    exact (isOpen_compl_iff.1 (h3 ▸ RegularPart.isOpenEmbedding_val.isOpen_range)).isCompact
  have h3 (i) (x : H.Space) := ((hY.agreesAlong i).agreesAt
    (hY.source_eq i ▸ trivial)).comp_isCoveredAt (hH.isCoveredAt () x)
  have h4 {Z : Type} [TopologicalSpace Z] [OrbifoldSpace (𝓡 3) Z] {TZ : MetricFrame (𝓡 3) Z 3}
      {B : QuaternionBundle TZ} {f : H.Space → Z} {x : H.Space}
      (hf : H.bundle.IsCoveredAt B.toMetricBundle f m₁ x) :
      lift (f x) ∈ (regular : Set (Cover (𝓡 3) Z)) ↔ x ∉ K := by
    obtain ⟨j, hx, hj, h5, -⟩ := hf
    rw [← hj.eq_of_nhds]
    exact (h5.lift_mem_regular_iff hx).trans not_not.symm
  have h5 (i) {x : H.Space} (hx : ∀ s z, u s (0, z) ≠ b i (a₁ x)) :
      H.bundle.IsCoveredAt F'.toMetricBundle (fun x => Ψ (b i (a₁ x))) m₁ x :=
    MetricBundle.AgreesAt.comp_isCoveredAt (a := b i ∘ a₁) (w := x) (hΨ.agreesAt _ hx) (h3 i x)
  have h6 (i) : ∃ w : Y' → PiLp 2 fun _ : Fin 3 => ℝ,
      (MetricBundle.trivial T' ℝ).forms.IsSmooth w ∧ (∀ x ∈ K, w (Ψ (b i (a₁ x))) ≠ 0) ∧
        ∀ y ∉ (b i).target, w (Ψ y) = 0 := by
    have hO : IsOpen {x | H.bundle.IsCoveredAt F'.toMetricBundle (fun x => Ψ (b i (a₁ x))) m₁ x} :=
      isOpen_iff_mem_nhds.2 fun x ⟨j, hx, hj, h⟩ => by
        filter_upwards [j.open_source.mem_nhds hx, hj.eventually_nhds] with y hy hy'
          using ⟨j, hy, hy', h⟩
    obtain ⟨j, hj, hj', h7, -⟩ := MetricBundle.exists_isCovered_of_isCoveredAt hO
      (fun x _ y _ hxy => eq_of_heq (Sigma.ext_iff.1 (@hH.bijective.1 ⟨(), x⟩ ⟨(), y⟩
        ((b i).injOn (hY.source_eq i ▸ trivial) (hY.source_eq i ▸ trivial)
          (Ψ.injective hxy)))).2) fun x hx => hx
    obtain ⟨w, hw, hw1, hw0⟩ := h7.exists_forms hK (fun x hx => hj ▸ h5 i fun s z hz =>
      (h4 (h3 i x)).1 (mem_of_eq_of_mem (congrArg lift hz.symm) (h2 s (0, z))) hx)
      H.isSmooth_unitForm
    refine ⟨w, hw, fun x hx h0 => ?_, fun y hy => hw0 _ fun hy' => hy ?_⟩
    · have h8 := H.unitForm.norm_eq_one x
      rw [hw1 x hx ((congrArg w (hj' x)).trans h0), norm_zero] at h8
      exact zero_ne_one h8
    · have h8 := (hj' _).symm.trans (j.right_inv hy')
      rw [← Ψ.injective h8]
      exact (b i).map_source (hY.source_eq i ▸ trivial)
  choose w hw hw1 hw0 using h6
  refine ⟨fun y => ∑ i, w i y, InstantonKnot.MetricBundle.isSmooth_sum _ hw, fun y hy => ?_⟩
  have h7 : ∀ s z, u s (0, z) ≠ Ψ.symm y := fun s z hz => hy (by
    rw [← Ψ.apply_symm_apply y, ← hz, hΨ.apply_of_nonpos s 0 z le_rfl]
    exact h1 s _)
  obtain ⟨i, x, hx, hxy⟩ : ∃ i, ∃ x ∈ K, b i (a₁ x) = Ψ.symm y := by
    by_cases h8 : Ψ.symm y ∈ range a
    · obtain ⟨z, hz⟩ := h8
      obtain ⟨j, hj, hj', h9⟩ := hΨ.agreesAt _ h7
      have h10 := hW.lift_mem_regular h9 hs (x := z) (hz ▸ hj)
      rw [hz, hj'.eq_of_nhds, Ψ.apply_symm_apply] at h10
      exact (hy h10).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hY.compl_range.subset h8)
      obtain ⟨⟨_, x⟩, hx⟩ := hH.bijective.2 ((b i).symm (Ψ.symm y))
      have h9 : b i (a₁ x) = Ψ.symm y := (congrArg (b i) hx).trans ((b i).right_inv hi)
      refine ⟨i, x, by_contra fun h => hy ?_, h9⟩
      have h10 := (h4 (h5 i (x := x) fun s z => h9 ▸ h7 s z)).2 h
      rwa [h9, Ψ.apply_symm_apply] at h10
  rw [← Ψ.apply_symm_apply y, ← hxy]
  have h8 : ∑ l, w l (Ψ (b i (a₁ x))) = w i (Ψ (b i (a₁ x))) :=
    Finset.sum_eq_single i (fun l _ hl => hw0 l _ fun h => disjoint_left.1 (hY.disjoint hl) h
      ((b i).map_source (hY.source_eq i ▸ trivial))) (by simp)
  exact h8.trans_ne (hw1 i x hx)

/-- **The new orbifold consists of slices** with data of instanton homology. -/
theorem exists_isDivision [ConnectedSpace Z] [Finite ι] [Nonempty ι] [T2Space Y'] [CompactSpace Y']
    [IsNearlyDouble (𝓡 3) Y'] (hY : IsHopfSum F₀ o P U F a b u)
    (hΨ : Join.IsCrossing G F F' u v Ψ) (hd : IsLocallyDouble (𝓡 3) Y')
    (hU : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i))
    (hP : ∀ i p, P (U i p) = torusLine p.1) {H : FloerSlice}
    {a₁ : H.Space → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {m₁ : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hH : IsDivision (fun _ : Unit => H) F₀ (fun _ => a₁) fun _ => m₁) :
    ∃ (κ : Type) (_ : Finite κ) (N : κ → FloerSlice) (y : ∀ k, (N k).Space → Y')
      (m : ∀ k, (N k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsDivision N F' y m := by
  obtain ⟨w, hw, hw0⟩ := hY.exists_forms hΨ IsNearlyDouble.isSharp hH
  refine F'.exists_isDivision_of_isOddTorus hd hw hw0 fun y => ?_
  obtain ⟨s, i, h⟩ := hY.exists_mem_connectedComponent hΨ y
  obtain ⟨φ, hφ, x, z, hx⟩ := hY.exists_isOddTorus hΨ IsNearlyDouble.isSharp hU hP s i
  exact ⟨φ, hφ, hx ▸ h x z⟩

end IsHopfSum

end FurtherProofs.TightWeb

end
