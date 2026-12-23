/-
Sections of flat bundles over orbifolds near singular points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# Sections of flat bundles near singular points

Near a point of an orbifold let all regular points lie in one simply connected open set of regular
points.  A flat bundle has parallel sections over this set with any given value, and these extend to
the point.  So the isotropy of the orbifold does not act on the fibre there.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_apply_eq`: smooth sections with any value.
-/

open scoped Topology
open Set Filter Topology

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {Z : Type*} [TopologicalSpace Z] {x : X}

/-- **Smooth sections with any value** at a point, for a flat bundle, if all regular points near it
lie in a simply connected open set of regular points. -/
theorem exists_isSmooth_apply_eq [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hF : ∀ i j x, F.curvatureMap i j x = 0) (hS : IsSlight I (regular : Set (Cover I X))ᶜ)
    {f : Z → RegularPart I X} (hf : IsOpenEmbedding f)
    (hx : ∀ᶠ y in 𝓝 x, ∀ hy : lift y ∈ (regular : Set (Cover I X)), ⟨y, hy⟩ ∈ range f) (v : V) :
    ∃ φ, F.IsSmooth φ ∧ φ x = v := by
  have hFc (i j : Fin n) (y : Cover I X) : F.cover.curvatureMap i j y = 0 :=
    (F.curvatureMap_proj i j y).symm.trans (hF i j _)
  -- a parallel section on the manifold over the orbifold
  obtain ⟨τ, hτv, hτ⟩ := InstantonKnot.MetricBundle.exists_gradient_eq_zero (F := F.cover)
    (x := lift x) (.of_forall fun y i j => hFc i j y) v
  obtain ⟨R, hRf, hR, hxR⟩ := eventually_nhds_iff.1 hx
  obtain ⟨O, hO', hO, hxO, hOc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
    (inter_mem hτ ((hR.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])))
  obtain ⟨y, hyO, hyr⟩ := dense_regular.inter_open_nonempty O hO ⟨_, hxO⟩
  -- the parallel section over the regular points with the same value at one point
  obtain ⟨z, hz⟩ := hRf (proj y) (hO' hyO).2 (lift_mem_regular_iff.2 hyr)
  obtain ⟨u, hu, huz⟩ := InstantonKnot.MetricBundle.exists_isParallelAlong (F := F.onRegular)
    hf.continuous (fun z => .of_forall fun w i j => ((F.isIdentification_sheet
      (isSheet_sheetAt w)).curvatureMap_eq (mem_source_sheetAt w) i j).trans (hFc i j _)) z (τ y)
  obtain ⟨s, hs, hsu⟩ := hu.exists_section hf.isOpenMap fun a b h => congrArg u (hf.injective h)
  have hval : Function.extend val s 0 ∘ val = s :=
    Function.extend_comp isOpenEmbedding_val.injective s 0
  -- it extends to the orbifold
  obtain ⟨φ, hφ, hφs⟩ := exists_isSmoothAt_of_isSlight (F := F) (b := 0)
    (D := {x | lift x ∈ (regular : Set (Cover I X))}) (f := Function.extend val s 0)
    ((congrArg (fun A => IsSlight I Aᶜ) (Set.ext fun _ => lift_mem_regular_iff)).mpr hS) hR
    (fun x _ => isSmooth_zero.isSmoothAt x) fun w hw => by
      obtain ⟨a, ha⟩ := hRf w hw.1 hw.2
      obtain ⟨h1, h2⟩ := hs a
      rw [ha, ← hval] at h1 h2
      have h3 := F.isBelow_onRegular.isSmoothAt_comp_iff.1 h1
      exact ⟨h3, (F.isBelow_onRegular.gradient_comp h3.isDiffAt).symm.trans h2⟩
  obtain ⟨ψ, hψ, hψφ⟩ := exists_isSmooth_eventuallyEq (F := F) (isClosed_singleton (x := x)) hR
    (singleton_subset_iff.2 hxR) fun y hy => (hφ y hy).1
  refine ⟨ψ, hψ, (hψφ x rfl).self_of_nhds.trans ?_⟩
  have h1 := InstantonKnot.MetricBundle.eqOn_of_isParallelAt (F := F.cover) hO hOc
    (s := φ ∘ proj) (t := τ) (fun w hw => ?_) (fun w hw => (hO' hw).1) hyO ?_ hxO
  · rw [← hτv, ← h1, Function.comp_apply, proj_lift]
  · obtain ⟨h1, h2⟩ := hφ (proj w) (hO' hw).2
    exact ⟨isSmoothAt_proj.1 h1, (F.isBelow_cover.gradient_comp h1.isDiffAt).trans h2⟩
  · exact (hφs ⟨(hO' hyO).2, lift_mem_regular_iff.2 hyr⟩).trans ((congrFun hval ⟨proj y, _⟩).trans
      ((congrArg s hz.symm).trans ((hsu z).trans huz)))

end FurtherProofs.Orbifold.MetricBundle
