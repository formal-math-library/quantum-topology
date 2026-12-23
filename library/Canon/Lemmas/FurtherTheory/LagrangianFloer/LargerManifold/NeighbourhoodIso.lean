/-
Isomorphisms between neighbourhoods of the Lagrangians of two pairs.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold.ExistsSpinMap
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Isomorphisms between neighbourhoods of the Lagrangians of two pairs

Charts of one pair give charts of the other one.  So if the Lagrangians are simply connected, then
both pairs have the same perverse sheaf.

## Main definitions

* `FurtherTheory.LagrangianFloer.NeighbourhoodIso P P'`: the isomorphisms of complex symplectic
  manifolds between neighbourhoods of the Lagrangians.

## Main results

* `FurtherTheory.LagrangianFloer.NeighbourhoodIso.isPerverseSheafOfPair`
-/

open Topology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

/-- An isomorphism of complex symplectic manifolds from a neighbourhood of the Lagrangians of a pair
to one of those of another pair, which identifies the Lagrangians. -/
structure NeighbourhoodIso (P P' : LagrangianPair n) where
  /-- The isomorphism. -/
  toHomeo : OpenPartialHomeomorph P.ambient P'.ambient
  contMDiffOn : ContMDiffOn 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω toHomeo toHomeo.source
  contMDiffOn_symm :
    ContMDiffOn 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω toHomeo.symm toHomeo.target
  form_eq : ∀ x ∈ toHomeo.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x,
    P'.form (toHomeo x) ![mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) toHomeo x v,
      mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) toHomeo x w] = P.form x ![v, w]
  fst_subset : P.fst.carrier ⊆ toHomeo.source
  snd_subset : P.snd.carrier ⊆ toHomeo.source
  image_fst : toHomeo '' P.fst.carrier = P'.fst.carrier
  image_snd : toHomeo '' P.snd.carrier = P'.snd.carrier

namespace NeighbourhoodIso

variable {P P' : LagrangianPair n} (e : NeighbourhoodIso P P')

theorem mdifferentiableAt {x : P.ambient} (hx : x ∈ e.toHomeo.source) :
    MDifferentiableAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e.toHomeo x :=
  (e.contMDiffOn.contMDiffAt (e.toHomeo.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The derivatives of the isomorphism and of its inverse. -/
theorem mfderiv_mfderiv_symm {x : P'.ambient} (hx : x ∈ e.toHomeo.target)
    (v : TangentSpace 𝓘(ℂ, Coord n × Coord n) x) :
    (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e.toHomeo (e.toHomeo.symm x)
      (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e.toHomeo.symm x v) :
        Coord n × Coord n) = v := by
  have h : e.toHomeo ∘ e.toHomeo.symm =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (e.toHomeo.open_target.mem_nhds hx) fun y hy => e.toHomeo.right_inv hy
  have h' := (h.mfderiv_eq (I := 𝓘(ℂ, Coord n × Coord n)) (I' := 𝓘(ℂ, Coord n × Coord n)))
  rw [mfderiv_id, mfderiv_comp x (e.mdifferentiableAt (e.toHomeo.map_target hx))
    ((e.contMDiffOn_symm.contMDiffAt (e.toHomeo.open_target.mem_nhds hx)).mdifferentiableAt
      (by simp))] at h'
  exact congrArg (fun f : Coord n × Coord n →L[ℂ] Coord n × Coord n => f v) h'

/-- The inverse isomorphism. -/
def symm : NeighbourhoodIso P' P where
  toHomeo := e.toHomeo.symm
  contMDiffOn := e.contMDiffOn_symm
  contMDiffOn_symm := by simpa using e.contMDiffOn
  form_eq x hx v w := by
    have h (y) (hy : y = x) (a b : Coord n × Coord n) : P'.form y ![a, b] = P'.form x ![a, b] := by
      subst hy
      rfl
    refine (e.form_eq _ (e.toHomeo.map_target hx) _ _).symm.trans
      ((h _ (e.toHomeo.right_inv hx) _ _).trans ?_)
    exact congrArg₂ (fun a b : Coord n × Coord n => P'.form x ![a, b]) (e.mfderiv_mfderiv_symm hx v)
      (e.mfderiv_mfderiv_symm hx w)
  fst_subset := e.image_fst ▸ (image_mono e.fst_subset).trans e.toHomeo.image_source_eq_target.le
  snd_subset := e.image_snd ▸ (image_mono e.snd_subset).trans e.toHomeo.image_source_eq_target.le
  image_fst := e.image_fst ▸ e.toHomeo.toPartialEquiv.symm_image_image_of_subset_source e.fst_subset
  image_snd := e.image_snd ▸ e.toHomeo.toPartialEquiv.symm_image_image_of_subset_source e.snd_subset

theorem mem_fst_iff {x : P.ambient} (hx : x ∈ e.toHomeo.source) :
    x ∈ P.fst.carrier ↔ e.toHomeo x ∈ P'.fst.carrier := by
  rw [← e.image_fst]
  exact (e.toHomeo.injOn.mem_image_iff e.fst_subset hx).symm

theorem mem_snd_iff {x : P.ambient} (hx : x ∈ e.toHomeo.source) :
    x ∈ P.snd.carrier ↔ e.toHomeo x ∈ P'.snd.carrier := by
  rw [← e.image_snd]
  exact (e.toHomeo.injOn.mem_image_iff e.snd_subset hx).symm

theorem symm_zero_mem (c : LZeroChart P') {q : Coord n} (hq : (q, 0) ∈ c.iso.target) :
    c.iso.symm (q, 0) ∈ e.toHomeo.target :=
  e.symm.fst_subset ((c.iso_mem_fst_iff _ (c.iso.map_target hq)).2 (by rw [c.iso.right_inv hq]))

theorem symm_graph_mem (c : LZeroChart P') {q : Coord n} (hq : (q, 0) ∈ c.iso.target) :
    c.iso.symm (q, differential c.potential q) ∈ e.toHomeo.target :=
  e.symm.snd_subset ((c.iso_mem_snd_iff _ (c.iso.map_target (c.iso_graph_mem q hq))).2
    (by rw [c.iso.right_inv (c.iso_graph_mem q hq)]))

/-- A chart of one pair gives a chart of the other one. -/
def chart (c : LZeroChart P') : LZeroChart P where
  iso := e.toHomeo.trans c.iso
  potential := c.potential
  iso_mem_maximalAtlas := OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((contMDiffOn_of_mem_maximalAtlas c.iso_mem_maximalAtlas).comp
      (e.contMDiffOn.mono inter_subset_left) fun _ hx => hx.2)
    (e.contMDiffOn_symm.comp ((contMDiffOn_symm_of_mem_maximalAtlas c.iso_mem_maximalAtlas).mono
      inter_subset_left) fun _ hx => hx.2)
  iso_form_eq x hx v w := by
    have h : mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) (e.toHomeo.trans c.iso) x =
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso (e.toHomeo x)).comp
          (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e.toHomeo x) :=
      mfderiv_comp x (((contMDiffOn_of_mem_maximalAtlas c.iso_mem_maximalAtlas).contMDiffAt
        (c.iso.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp)) (e.mdifferentiableAt hx.1)
    rw [h]
    exact (e.form_eq x hx.1 v w).symm.trans (c.iso_form_eq _ hx.2 _ _)
  iso_zero_mem a ha := ⟨c.iso_zero_mem a ha.1, e.symm_zero_mem c (c.iso_zero_mem a ha.1)⟩
  iso_analyticOn := c.iso_analyticOn.mono fun q hq => hq.1
  iso_graph_mem q hq := ⟨c.iso_graph_mem q hq.1, e.symm_graph_mem c hq.1⟩
  iso_mem_fst_iff x hx := (e.mem_fst_iff hx.1).trans (c.iso_mem_fst_iff _ hx.2)
  iso_mem_snd_iff x hx := (e.mem_snd_iff hx.1).trans (c.iso_mem_snd_iff _ hx.2)

theorem toChart_chart (c : LZeroChart P') :
    (e.chart c).toChart = e.toHomeo.trans c.toChart :=
  OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (Set.ext fun _ => and_assoc)

theorem mem_source_chart {c : LZeroChart P'} {x : P.ambient} (hx : x ∈ e.toHomeo.source) :
    x ∈ (e.chart c).toChart.source ↔ e.toHomeo x ∈ c.toChart.source := by
  rw [e.toChart_chart]
  exact and_iff_right hx

/-- A family of charts of one pair gives one of the other one. -/
def family {d : ℕ} (F : LZeroChartFamily P' d) : LZeroChartFamily P d := by
  refine ⟨fun t => e.chart (F.chart t), ?_⟩
  simp only [LZeroChart.base, e.toChart_chart]
  exact ⟨F.contMDiffOn_symm.continuousOn.isOpen_inter_preimage F.isOpen_target
    e.toHomeo.open_target,
    e.contMDiffOn_symm.comp (F.contMDiffOn_symm.mono fun _ hx => hx.1) fun _ hx => hx.2,
    F.analyticOn_potential.mono fun _ hz => hz.1⟩

theorem isRestriction_chart {c' c : LZeroChart P'} (h : c'.IsRestriction c) :
    (e.chart c').IsRestriction (e.chart c) := by
  rw [LZeroChart.IsRestriction, LZeroChart.base, e.toChart_chart, e.toChart_chart]
  exact ⟨fun _ hx => ⟨hx.1, h.source_subset hx.2⟩, fun _ hx => h.eqOn hx.2,
    h.potential_eqOn.mono fun _ hq => hq.1⟩

/-- The isomorphism is holomorphic on a Lagrangian. -/
theorem contMDiff_restrict {Λ : SpinLagrangian P.isSymplectic} {Λ' : SpinLagrangian P'.isSymplectic}
    (hs : Λ.carrier ⊆ e.toHomeo.source) (hi : ∀ x : Λ.carrier, e.toHomeo x ∈ Λ'.carrier) :
    ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω
      fun x : Λ.carrier => (⟨e.toHomeo x, hi x⟩ : Λ'.carrier) :=
  have h := e.contMDiffOn.comp_contMDiff Λ.isSmoothEmbedding.contMDiff fun x => hs x.2
  (ContMDiff.iff_comp_isImmersion Λ'.isSmoothEmbedding.isImmersion).2
    ⟨h.continuous.subtype_mk _, h⟩

/-- The isomorphism on the first Lagrangian. -/
def fst : P.fst.carrier ≃ₘ^ω⟮𝓘(ℂ, Coord n), 𝓘(ℂ, Coord n)⟯ P'.fst.carrier where
  toFun x := ⟨e.toHomeo x, (e.mem_fst_iff (e.fst_subset x.2)).1 x.2⟩
  invFun x := ⟨e.toHomeo.symm x, (e.symm.mem_fst_iff (e.symm.fst_subset x.2)).1 x.2⟩
  left_inv x := Subtype.ext (e.toHomeo.left_inv (e.fst_subset x.2))
  right_inv x := Subtype.ext (e.toHomeo.right_inv (e.symm.fst_subset x.2))
  contMDiff_toFun := e.contMDiff_restrict e.fst_subset _
  contMDiff_invFun := e.symm.contMDiff_restrict e.symm.fst_subset _

/-- The isomorphism on the second Lagrangian. -/
def snd : P.snd.carrier ≃ₘ^ω⟮𝓘(ℂ, Coord n), 𝓘(ℂ, Coord n)⟯ P'.snd.carrier where
  toFun x := ⟨e.toHomeo x, (e.mem_snd_iff (e.snd_subset x.2)).1 x.2⟩
  invFun x := ⟨e.toHomeo.symm x, (e.symm.mem_snd_iff (e.symm.snd_subset x.2)).1 x.2⟩
  left_inv x := Subtype.ext (e.toHomeo.left_inv (e.snd_subset x.2))
  right_inv x := Subtype.ext (e.toHomeo.right_inv (e.symm.snd_subset x.2))
  contMDiff_toFun := e.contMDiff_restrict e.snd_subset _
  contMDiff_invFun := e.symm.contMDiff_restrict e.symm.snd_subset _

variable [SimplyConnectedSpace P'.fst.carrier] [SimplyConnectedSpace P'.snd.carrier] {k : Type}
  [CommRing k] {X : TopCat.{0}} {j : X → P.ambient} {j' : X → P'.ambient} {hj : IsIntersection P j}
  {hj' : IsIntersection P' j'} (hjj' : ∀ x, e.toHomeo (j x) = j' x)
  {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}

include e hjj' in
/-- **The perverse sheaf depends only on a neighbourhood of the Lagrangians.** -/
theorem isPerverseSheafOfPair (hK : IsPerverseSheafOfPair k hj K) :
    IsPerverseSheafOfPair k hj' K := by
  have hinj {L L' : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L] [TopologicalSpace L']
      [ChartedSpace (Coord n) L'] (φ : L ≃ₘ^ω⟮𝓘(ℂ, Coord n), 𝓘(ℂ, Coord n)⟯ L') (x : L) :
      Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨s, hs₀, hs₁, hs⟩ := SpinMap.exists_of_simplyConnected (P' := P') (P := P)
    e.fst.symm.contMDiff (hinj e.fst.symm) e.snd.symm.contMDiff (hinj e.snd.symm)
  have hx (x : X) : j x ∈ e.toHomeo.source :=
    e.fst_subset (hj.range_eq.subset (mem_range_self x)).1
  refine s.isPerverseSheafOfPair (τ := e.family) (fun x h => ?_)
    (fun F t => hs _ _ (fun x h => ?_) (fun x h => ?_) fun _ _ => rfl)
    (fun g => ⟨fun t ⟨y, hy⟩ => g.analyticAt_param t ⟨e.toHomeo y, (and_assoc.1 hy).2⟩,
      fun t => e.isRestriction_chart (g.isRestriction t)⟩) hK fun x => ?_
  · rw [hs₀]
    exact (congrArg e.toHomeo.symm (hjj' x).symm).trans (e.toHomeo.left_inv (hx x))
  · have hr := e.toHomeo.right_inv (e.symm.fst_subset x.2)
    exact ⟨(e.mem_source_chart (e.toHomeo.map_target (e.symm.fst_subset x.2))).2
      (mem_of_eq_of_mem hr h), congrArg (F.chart t).toChart hr⟩
  · have hr := e.toHomeo.right_inv (e.symm.snd_subset x.2)
    exact ⟨(e.mem_source_chart (e.toHomeo.map_target (e.symm.snd_subset x.2))).2
      (mem_of_eq_of_mem hr h), congrArg (F.chart t).toChart hr⟩
  · obtain ⟨c, hc⟩ := hK.1 x
    rw [← hjj' x]
    exact ⟨e.symm.chart c, (e.symm.mem_source_chart (e.toHomeo.map_source (hx x))).2
      (mem_of_eq_of_mem (e.toHomeo.left_inv (hx x)) hc)⟩

end NeighbourhoodIso

end FurtherTheory.LagrangianFloer

end
