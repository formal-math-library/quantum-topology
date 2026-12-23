/-
Metrics on the manifold over an orbifold with cone angle `π` from local ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Oriented

/-!
# Metrics over manifolds with a surface of cone angle `π`

A metric off a surface of cone angle `π` determines its smooth extensions to the manifold over the
orbifold.  So if there are extensions near each point, then there is one.

## Main definition

* `FurtherProofs.Orbifold.ConeManifold.IsFormAt`: smooth extensions at a point.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.exists_isFormAt`: the extension.
* `FurtherProofs.Orbifold.ConeManifold.apply_move`: the moves of the orbifold keep it.
-/

open scoped ContDiff Topology
open Function Manifold Set
open FurtherProofs.InstantonKnot (contMDiffOn_push push_apply)

noncomputable section

namespace FurtherProofs.Orbifold.ConeManifold

open OrbifoldSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {y : Cover 𝓘(ℝ, F) (ConeManifold D)}

/-- The projection to the manifold. -/
def toManifold (y : Cover 𝓘(ℝ, F) (ConeManifold D)) : M := (proj y : ConeManifold D)

theorem contMDiff_toManifold :
    ContMDiff 𝓘(ℝ, F) J ∞ (toManifold : Cover 𝓘(ℝ, F) (ConeManifold D) → M) := contMDiff_proj

/-- The projection is a local diffeomorphism at regular points. -/
theorem isLocalDiffeomorphAt_toManifold (hy : y ∈ regular) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) J ∞ (toManifold : Cover 𝓘(ℝ, F) (ConeManifold D) → M) y := by
  obtain ⟨k, w, hk, hw⟩ := isCoverAt y
  exact hw.isLocalDiffeomorphAt_proj rfl
    ((D.eventually_contMDiffAt hk).self_of_nhds.mdifferentiableAt (by simp))
    (mt (D.isEquationSystem.eq_zero_iff hk).1 (mem_regular_iff.1 hy))

theorem injective_mfderiv_toManifold (hy : y ∈ regular) :
    Injective (mfderiv 𝓘(ℝ, F) J (toManifold : Cover 𝓘(ℝ, F) (ConeManifold D) → M) y) :=
  ((isLocalDiffeomorphAt_toManifold hy).mfderivToContinuousLinearEquiv (by simp)).injective

variable {n : ℕ} {l : (x : M) → TangentSpace J x → ℝ}
  {g g' : (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y)}

/-- The symmetric forms `g` are smooth at `y`.  If `y` is regular, then they are those with the
squares of lengths `l`. -/
structure IsFormAt (l : (x : M) → TangentSpace J x → ℝ)
    (g : (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y))
    (y : Cover 𝓘(ℝ, F) (ConeManifold D)) : Prop where
  contMDiffAt {ι : Type} {X : ι → (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → TangentSpace 𝓘(ℝ, F) y} :
    (∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun y => (⟨y, X i y⟩ : TangentBundle 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)))) y) →
        ∀ i j, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun z => g z (X i z) (X j z)) y
  symm (u v : TangentSpace 𝓘(ℝ, F) y) : g y u v = g y v u
  eq (u : TangentSpace 𝓘(ℝ, F) y) : y ∈ regular →
    g y u u =
    l (proj y : ConeManifold D) (mfderiv (M' := M) 𝓘(ℝ, F) J (proj : _ → ConeManifold D) y u)

/-- At a regular point the forms are determined. -/
private theorem apply_eq (hg : IsFormAt l g y) (hg' : IsFormAt l g' y) (hy : y ∈ regular) :
    g y = g' y :=
  LinearMap.BilinForm.ext_of_isSymm ⟨hg.symm⟩ ⟨hg'.symm⟩ fun u => (hg.eq u hy).trans
    (hg'.eq u hy).symm

/-- Forms which are continuous in frames are determined by those at the regular points. -/
private theorem eq_of_regular (T : InstantonKnot.MetricFrame 𝓘(ℝ, F)
    (Cover 𝓘(ℝ, F) (ConeManifold D)) n) {k : T.Index} (hk : y ∈ T.source k)
    (hg : ∀ i j, ContinuousAt (fun z => g z (T.gauge k i z) (T.gauge k j z)) y)
    (hg' : ∀ i j, ContinuousAt (fun z => g' z (T.gauge k i z) (T.gauge k j z)) y)
    (h : ∀ᶠ z in 𝓝 y, z ∈ regular → g z = g' z) : g y = g' y := by
  have : (𝓝[regular] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)
  refine LinearMap.BilinForm.ext_basis ((T.isLocalFrameOn_gauge k).toBasisAt hk) fun i j => ?_
  rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe]
  refine tendsto_nhds_unique_of_eventuallyEq ((hg i j).tendsto.mono_left nhdsWithin_le_nhds)
    ((hg' i j).tendsto.mono_left (nhdsWithin_le_nhds (s := regular))) ?_
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z h1 h2 using by rw [h1 h2]

/-- **The extension is unique.** -/
private theorem eq_of_isFormAt (T : InstantonKnot.MetricFrame 𝓘(ℝ, F)
    (Cover 𝓘(ℝ, F) (ConeManifold D)) n) (hg : ∀ᶠ z in 𝓝 y, IsFormAt l g z)
    (hg' : ∀ᶠ z in 𝓝 y, IsFormAt l g' z) : g y = g' y := by
  have hk := T.mem_source_index y
  have hX := (T.isLocalFrameOn_gauge (T.index y)).contMDiffAt (T.isOpen_source _) hk
  exact eq_of_regular T hk (fun i j => (hg.self_of_nhds.contMDiffAt hX i j).continuousAt)
    (fun i j => (hg'.self_of_nhds.contMDiffAt hX i j).continuousAt)
    ((hg.and hg').mono fun z h hz => apply_eq h.1 h.2 hz)

/-- **The moves keep the metric.** -/
theorem apply_move (T : InstantonKnot.MetricFrame 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)) n)
    (hg : ∀ z, IsFormAt l g z) {m : Move 𝓘(ℝ, F) (ConeManifold D)} (hy : y ∈ (move m).source)
    (u v : TangentSpace 𝓘(ℝ, F) y) : g (move m y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y u)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y v) = g y u v := by
  have hk := T.mem_source_index y
  set k := T.index y
  let b (z : Cover 𝓘(ℝ, F) (ConeManifold D)) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) z) :=
    (g (move m z)).compl₁₂ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) z).toLinearMap
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) z).toLinearMap
  suffices h : b y = g y from LinearMap.congr_fun₂ h u v
  have hX := (T.isLocalFrameOn_gauge k).contMDiffOn
  refine eq_of_regular T hk (fun i j => ?_) (fun i j => ((hg y).contMDiffAt (fun i =>
    (hX i).contMDiffAt ((T.isOpen_source k).mem_nhds hk)) i j).continuousAt) ?_
  · have h1 (i : Fin n) := (contMDiffOn_push (contMDiffOn_move m) (contMDiffOn_move_symm m)
      (hX i)).contMDiffAt (((move m).isOpen_inter_preimage_symm (T.isOpen_source k)).mem_nhds
        (x := move m y) ⟨(move m).map_source hy, by rwa [mem_preimage, (move m).left_inv hy]⟩)
    refine (((hg _).contMDiffAt h1 i j).continuousAt.comp ((move m).continuousAt hy)).congr ?_
    filter_upwards [(move m).open_source.mem_nhds hy] with z hz
    exact congrArg₂ (fun u v => g (move m z) u v) (push_apply _ hz) (push_apply _ hz)
  · filter_upwards [(move m).open_source.mem_nhds hy] with z hz hz'
    refine LinearMap.BilinForm.ext_of_isSymm ⟨fun u v => (hg _).symm _ _⟩ ⟨(hg z).symm⟩ fun u => ?_
    have h1 : toManifold ∘ move m =ᶠ[𝓝 z] (toManifold : Cover 𝓘(ℝ, F) (ConeManifold D) → M) :=
      ((move m).open_source.eventually_mem hz).mono fun w hw => proj_move m hw
    have h2 := mfderiv_comp z ((contMDiff_toManifold (D := D) (move m z)).mdifferentiableAt
      (by simp)) (((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds hz)).mdifferentiableAt (by simp))
    refine ((hg _).eq _ ((move_mem_regular_iff m hz).2 hz')).trans (Eq.trans ?_
      ((hg z).eq u hz').symm)
    exact congrArg₂ (fun (x : M) (v : F) => l x v) h1.self_of_nhds
      (congrArg (fun L : F →L[ℝ] F => L u) (h2.symm.trans h1.mfderiv_eq))

/-- **The metric** is given if it has extensions near each point. -/
theorem exists_isFormAt (T : InstantonKnot.MetricFrame 𝓘(ℝ, F)
    (Cover 𝓘(ℝ, F) (ConeManifold D)) n)
    (h : ∀ y : Cover 𝓘(ℝ, F) (ConeManifold D), ∃ g, (∀ᶠ z in 𝓝 y, IsFormAt l g z) ∧
      ∀ u : TangentSpace 𝓘(ℝ, F) y, u ≠ 0 → 0 < g y u u) :
    ∃ g, ∀ y : Cover 𝓘(ℝ, F) (ConeManifold D), IsFormAt l g y ∧
      ∀ u : TangentSpace 𝓘(ℝ, F) y, u ≠ 0 → 0 < g y u u := by
  choose g hg hp using h
  refine ⟨fun y => g y y, fun y => ⟨⟨fun {ι X} hX i j => ?_, (hg y).self_of_nhds.symm,
    (hg y).self_of_nhds.eq⟩, hp y⟩⟩
  refine ((hg y).self_of_nhds.contMDiffAt hX i j).congr_of_eventuallyEq ?_
  filter_upwards [(hg y).eventually_nhds] with z hz
  exact congrArg (fun b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) z) => b (X i z) (X j z))
    (eq_of_isFormAt T (hg z) hz)

end FurtherProofs.Orbifold.ConeManifold
