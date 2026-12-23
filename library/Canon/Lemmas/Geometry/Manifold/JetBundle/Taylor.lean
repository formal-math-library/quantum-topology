import Canon.Lemmas.Geometry.Manifold.JetBundle.Multijet
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Taylor coordinates on the multijet space

For manifolds without boundary on finite-dimensional models the multijet space is a manifold on a
Euclidean space, with one chart for every choice of charts of the source and of the target, one
for each slot. Read in all continuous multilinear maps the coordinates of such a chart are a
smooth embedding, whose image is an open set of the tuples of symmetric multilinear maps.

## Main definitions

* `Manifold.JetSpace.Model.toFull`: a point of the model as a point and a tuple of multilinear
  maps, the symmetry forgotten.
* `Manifold.MultijetSpace.taylorChart`: the chart given by charts in each slot.
* `Manifold.MultijetSpace.taylorChartedSpace`: the charted space of these charts.
-/

open Set Filter IsManifold Topology
open scoped Manifold ContDiff

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The continuous multilinear maps between finite-dimensional spaces form a finite-dimensional
space. -/
theorem finiteDimensional_continuousMultilinearMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] E') :=
  Module.Finite.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear
      (R' := ℝ) (A := ℝ) (M₁ := fun _ : Fin m => E) (M₂ := E'))
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- The symmetric multilinear maps between finite-dimensional spaces form a finite-dimensional
space. -/
instance instFiniteDimensionalSymMultilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (m : ℕ) : FiniteDimensional ℝ (JetSpace.symMultilinear E E' m) :=
  haveI := finiteDimensional_continuousMultilinearMap (E := E) (E' := E') m
  inferInstance

namespace JetSpace.Model

/-- A point of the model as a point of `E` and a tuple of continuous multilinear maps, the
symmetry forgotten. -/
def toFull (k : ℕ) : Model E E' k →L[ℝ]
    E × ((m : Fin (k + 1)) → E [×(m : ℕ)]→L[ℝ] E') :=
  (ContinuousLinearMap.fst ℝ E _).prod
    (ContinuousLinearMap.pi fun m : Fin (k + 1) => (symMultilinear E E' m).subtypeL.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun m : Fin (k + 1) => symMultilinear E E' m) m).comp
        (ContinuousLinearMap.snd ℝ E _)))

/-- The point of the model given by a point of `E` and a tuple of multilinear maps, these being
symmetrised. -/
def ofFull (k : ℕ) : (E × ((m : Fin (k + 1)) → E [×(m : ℕ)]→L[ℝ] E')) →L[ℝ] Model E E' k :=
  (ContinuousLinearMap.fst ℝ E _).prod
    (ContinuousLinearMap.pi fun m : Fin (k + 1) => (symRetract E E' m).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun m : Fin (k + 1) => E [×(m : ℕ)]→L[ℝ] E') m).comp
        (ContinuousLinearMap.snd ℝ E _)))

/-- Symmetrising the maps of a point of the model gives the point back. -/
theorem ofFull_toFull (k : ℕ) (q : Model E E' k) : ofFull k (toFull k q) = q :=
  Prod.ext rfl (funext fun m => symRetract_coe (q.2 m))

/-- The map forgetting symmetry, in every slot of a tuple. -/
def toFullPi {s : ℕ} (k : Fin s → ℕ) : ((i : Fin s) → Model E E' (k i)) →L[ℝ]
    (i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E') :=
  ContinuousLinearMap.pi fun i => (toFull (k i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin s => Model E E' (k i)) i)

/-- Symmetrisation, in every slot of a tuple. -/
def ofFullPi {s : ℕ} (k : Fin s → ℕ) :
    ((i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) →L[ℝ]
      (i : Fin s) → Model E E' (k i) :=
  ContinuousLinearMap.pi fun i => (ofFull (k i)).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin s => E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) i)

/-- Symmetrisation is a left inverse of forgetting the symmetry. -/
theorem ofFullPi_toFullPi {s : ℕ} (k : Fin s → ℕ) (q : (i : Fin s) → Model E E' (k i)) :
    ofFullPi k (toFullPi k q) = q :=
  funext fun i => ofFull_toFull (k i) (q i)

end JetSpace.Model

namespace MultijetSpace

variable (M N) in
/-- The dimension of the multijet space. -/
def taylorDim [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {s : ℕ} (k : Fin s → ℕ) : ℕ :=
  Module.finrank ℝ ((i : Fin s) → JetSpace.Model E E' (k i))

/-- The tuples of points of the models, identified with a Euclidean space. -/
def modelEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {s : ℕ} (k : Fin s → ℕ) :
    ((i : Fin s) → JetSpace.Model E E' (k i)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k)) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

/-- The jet space of each slot of a nonempty multijet space is nonempty. -/
theorem nonempty_jetSpace {s : ℕ} {k : Fin s → ℕ} (hne : Nonempty (MultijetSpace I I' M N k))
    (i : Fin s) : Nonempty (JetSpace I I' M N (k i)) :=
  hne.map fun p => p.1 i

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [IsManifold I ∞ M]
  [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless]

/-- The chart of the multijet space given by a chart of `M` and one of `N` in each slot: the
coordinates of the jets, read in a Euclidean space. -/
def taylorChart {s : ℕ} (k : Fin s → ℕ) (hne : Nonempty (MultijetSpace I I' M N k))
    {φ : Fin s → OpenPartialHomeomorph M H} {ψ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ maximalAtlas I ∞ M) (hψ : ∀ i, ψ i ∈ maximalAtlas I' ∞ N) :
    OpenPartialHomeomorph (MultijetSpace I I' M N k)
      (EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k))) :=
  haveI := nonempty_jetSpace I I' hne
  (((OpenPartialHomeomorph.pi fun i => JetSpace.chart I I' (k i) (hφ i) (hψ i)).subtypeRestr
    (s := opens I I' k) hne) ≫ₕ (modelEquiv k).toHomeomorph.toOpenPartialHomeomorph :
      OpenPartialHomeomorph (opens I I' k) _)

/-- The value of the chart given by charts in each slot. -/
theorem taylorChart_apply {s : ℕ} (k : Fin s → ℕ) (hne : Nonempty (MultijetSpace I I' M N k))
    {φ : Fin s → OpenPartialHomeomorph M H} {ψ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ maximalAtlas I ∞ M) (hψ : ∀ i, ψ i ∈ maximalAtlas I' ∞ N)
    (p : MultijetSpace I I' M N k) :
    taylorChart I I' k hne hφ hψ p =
      modelEquiv k fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1 i) :=
  rfl

/-- The chart given by charts in each slot is defined on the multijets with sources and targets
in the domains of these charts. -/
theorem taylorChart_source {s : ℕ} (k : Fin s → ℕ) (hne : Nonempty (MultijetSpace I I' M N k))
    {φ : Fin s → OpenPartialHomeomorph M H} {ψ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ maximalAtlas I ∞ M) (hψ : ∀ i, ψ i ∈ maximalAtlas I' ∞ N) :
    (taylorChart I I' k hne hφ hψ).source = {p : MultijetSpace I I' M N k |
      ∀ i, (p.1 i).ends.1 ∈ (φ i).source ∧ (p.1 i).ends.2 ∈ (ψ i).source} := by
  have := nonempty_jetSpace I I' hne
  have hs := OpenPartialHomeomorph.subtypeRestr_source
    (OpenPartialHomeomorph.pi fun i => JetSpace.chart I I' (k i) (hφ i) (hψ i))
    (s := opens I I' k) (hne : Nonempty (opens I I' k))
  have h : ∀ p : MultijetSpace I I' M N k, p ∈ (taylorChart I I' k hne hφ hψ).source ↔
      ∀ i, p.1 i ∈ JetSpace.chartSet I I' (k i) (φ i) (ψ i) univ := fun p =>
    ⟨fun hp i => ((Set.ext_iff.1 hs p).1 hp.1) i (mem_univ i),
      fun hp => ⟨(Set.ext_iff.1 hs p).2 fun i _ => hp i, mem_univ _⟩⟩
  ext p
  rw [h, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  obtain ⟨f, x, hfx⟩ := JetSpace.exists_jet_eq I I' (k i) (p.1 i)
  rw [← hfx, JetSpace.jet_mem_chartSet_iff I I' (k i) f x (hφ i) (hψ i), JetSpace.ends_jet]
  simp

/-- Two charts given by charts in each slot are smoothly compatible. -/
theorem contDiffOn_taylorChart_symm_trans {s : ℕ} (k : Fin s → ℕ)
    (hne : Nonempty (MultijetSpace I I' M N k))
    {φ φ₂ : Fin s → OpenPartialHomeomorph M H} {ψ ψ₂ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ maximalAtlas I ∞ M) (hψ : ∀ i, ψ i ∈ maximalAtlas I' ∞ N)
    (hφ₂ : ∀ i, φ₂ i ∈ maximalAtlas I ∞ M) (hψ₂ : ∀ i, ψ₂ i ∈ maximalAtlas I' ∞ N) :
    ContDiffOn ℝ ∞ ((taylorChart I I' k hne hφ hψ).symm ≫ₕ taylorChart I I' k hne hφ₂ hψ₂)
      ((taylorChart I I' k hne hφ hψ).symm ≫ₕ taylorChart I I' k hne hφ₂ hψ₂).source := by
  have := nonempty_jetSpace I I' hne
  set L := modelEquiv (E := E) (E' := E') k
  set c₁ := fun i => JetSpace.chart I I' (k i) (hφ i) (hψ i)
  set c₂ := fun i => JetSpace.chart I I' (k i) (hφ₂ i) (hψ₂ i)
  have hne' : Nonempty (opens I I' k) := hne
  set r₁ := (OpenPartialHomeomorph.pi c₁).subtypeRestr (s := opens I I' k) hne'
  set r₂ := (OpenPartialHomeomorph.pi c₂).subtypeRestr (s := opens I I' k) hne'
  have hsub : (r₁.symm ≫ₕ r₂) ≈ _ :=
    OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hne'
      (OpenPartialHomeomorph.pi c₁) (OpenPartialHomeomorph.pi c₂)
  have hmem : ∀ u ∈ ((taylorChart I I' k hne hφ hψ).symm ≫ₕ
      taylorChart I I' k hne hφ₂ hψ₂).source, L.symm u ∈ (r₁.symm ≫ₕ r₂).source :=
    fun u hu => ⟨hu.1.2, hu.2.1⟩
  have hi : ∀ u ∈ ((taylorChart I I' k hne hφ hψ).symm ≫ₕ
      taylorChart I I' k hne hφ₂ hψ₂).source, ∀ i,
        L.symm u i ∈ ((c₁ i).symm ≫ₕ c₂ i).source := fun u hu i => by
    have h := hsub.source_eq ▸ hmem u hu
    have h' : L.symm u ∈ ((OpenPartialHomeomorph.pi c₁).symm ≫ₕ
        OpenPartialHomeomorph.pi c₂).source := h.1
    exact ⟨h'.1 i (mem_univ i), h'.2 i (mem_univ i)⟩
  refine ((L.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i =>
    (JetSpace.contDiffOn_chart_symm_trans_chart I I' (k i) (hφ i) (hψ i) (hφ₂ i) (hψ₂ i)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin s => JetSpace.Model E E' (k i))
        i).contDiff.comp L.symm.contDiff).contDiffOn fun u hu => hi u hu i))).congr fun u hu => ?_
  exact congrArg L (hsub.eqOn (hmem u hu))

open scoped Classical in
/-- The multijet space with its charts given by charts of the atlases in each slot. -/
@[instance_reducible]
def taylorChartedSpace {s : ℕ} (k : Fin s → ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k)))
      (MultijetSpace I I' M N k) where
  atlas := {c | ∃ (hne : Nonempty (MultijetSpace I I' M N k))
    (φ : Fin s → OpenPartialHomeomorph M H) (ψ : Fin s → OpenPartialHomeomorph N H')
    (hφ : ∀ i, φ i ∈ atlas H M) (hψ : ∀ i, ψ i ∈ atlas H' N),
    c = taylorChart I I' k hne (fun i => subset_maximalAtlas (hφ i))
      (fun i => subset_maximalAtlas (hψ i))}
  chartAt p := taylorChart I I' k ⟨p⟩
    (fun i => chart_mem_maximalAtlas (I := I) (n := ∞) (p.1 i).ends.1)
    (fun i => chart_mem_maximalAtlas (I := I') (n := ∞) (p.1 i).ends.2)
  mem_chart_source p := by
    rw [taylorChart_source]
    exact fun i => ⟨mem_chart_source H _, mem_chart_source H' _⟩
  chart_mem_atlas p := ⟨⟨p⟩, _, _, fun i => chart_mem_atlas H _, fun i => chart_mem_atlas H' _, rfl⟩

/-- The multijet space with these charts is a smooth manifold. -/
theorem isManifold_taylorChartedSpace {s : ℕ} (k : Fin s → ℕ) :
    letI := taylorChartedSpace I I' (M := M) (N := N) k
    IsManifold (𝓡 (taylorDim (E := E) (E' := E') k)) ∞ (MultijetSpace I I' M N k) := by
  let := taylorChartedSpace I I' (M := M) (N := N) k
  refine isManifold_of_contDiffOn _ ∞ _ ?_
  rintro _ _ ⟨hne, φ₁, ψ₁, hφ₁, hψ₁, rfl⟩ ⟨_, φ₂, ψ₂, hφ₂, hψ₂, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, preimage_id, inter_univ] using
    contDiffOn_taylorChart_symm_trans I I' k hne (fun i => subset_maximalAtlas (hφ₁ i))
      (fun i => subset_maximalAtlas (hψ₁ i)) (fun i => subset_maximalAtlas (hφ₂ i))
      (fun i => subset_maximalAtlas (hψ₂ i))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [I'.Boundaryless] in
/-- The Taylor coordinates of a multijet, computed from any representatives, are its coordinates
in the model with the symmetry forgotten. -/
theorem taylor_eq_toFullPi {s : ℕ} (k : Fin s → ℕ) {φ : Fin s → OpenPartialHomeomorph M H}
    {ψ : Fin s → OpenPartialHomeomorph N H'} (hφ : ∀ i, φ i ∈ atlas H M)
    (hψ : ∀ i, ψ i ∈ atlas H' N) (p : MultijetSpace I I' M N k)
    (hp : ∀ i, (p.1 i).ends.1 ∈ (φ i).source ∧ (p.1 i).ends.2 ∈ (ψ i).source)
    (f : Fin s → C^∞⟮I, M; I', N⟯) (hf : ∀ i, jet I I' (k i) (f i) (p.1 i).ends.1 = p.1 i) :
    (fun i => ((φ i).extend I (p.1 i).ends.1, fun m : Fin (k i + 1) => iteratedFDerivWithin ℝ m
        ((ψ i).extend I' ∘ f i ∘ ((φ i).extend I).symm) (range I)
        ((φ i).extend I (p.1 i).ends.1))) =
      JetSpace.Model.toFullPi k fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1 i) := by
  funext i
  obtain ⟨hx, hy⟩ := hp i
  set x := (p.1 i).ends.1 with hxdef
  have hy' : f i x ∈ (ψ i).source := by
    rw [← hf i] at hy
    exact hy
  have hc := JetSpace.incl_coord_jet I I' (k i) (f i) (subset_maximalAtlas (hφ i))
    (subset_maximalAtlas (hψ i)) hx hy'
  rw [hf i] at hc
  refine Prod.ext ?_ (funext fun m => ?_)
  · exact (congrArg Prod.fst hc).symm
  · have h := congrFun (congrArg Prod.snd hc) (m : ℕ)
    rw [JetSpace.Model.incl_snd] at h
    refine Eq.trans ?_ h.symm
    simp [jetCoord, Nat.lt_succ_iff.1 m.2]

/-- Over the domains of a chart in each slot, the Taylor coordinates are a smooth embedding. -/
theorem isSmoothEmbedding_taylor {s : ℕ} (k : Fin s → ℕ)
    (hne : Nonempty (MultijetSpace I I' M N k))
    {φ : Fin s → OpenPartialHomeomorph M H} {ψ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ atlas H M) (hψ : ∀ i, ψ i ∈ atlas H' N) :
    letI := taylorChartedSpace I I' (M := M) (N := N) k
    IsSmoothEmbedding (𝓡 (taylorDim (E := E) (E' := E') k))
      𝓘(ℝ, (i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) ∞
      fun p : (⟨(taylorChart I I' k hne (fun i => subset_maximalAtlas (hφ i))
          (fun i => subset_maximalAtlas (hψ i))).source,
          OpenPartialHomeomorph.open_source _⟩ : TopologicalSpace.Opens (MultijetSpace I I' M N k)) =>
        JetSpace.Model.toFullPi k fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1.1 i) := by
  let := taylorChartedSpace I I' (M := M) (N := N) k
  have := isManifold_taylorChartedSpace I I' (M := M) (N := N) k
  set D := taylorChart I I' k hne (fun i => subset_maximalAtlas (hφ i))
    (fun i => subset_maximalAtlas (hψ i)) with hD
  set U : TopologicalSpace.Opens (MultijetSpace I I' M N k) := ⟨D.source, D.open_source⟩
  set L := modelEquiv (E := E) (E' := E') k
  let T := JetSpace.Model.toFullPi (E := E) (E' := E') k
  let R := JetSpace.Model.ofFullPi (E := E) (E' := E') k
  have hRT : ∀ q, R (T q) = q := JetSpace.Model.ofFullPi_toFullPi k
  let T' := T.comp L.symm.toContinuousLinearMap
  have hτ : (fun p : U => T fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1.1 i)) =
      T' ∘ fun p : U => D p.1 := funext fun p =>
    congrArg T (L.symm_apply_apply _).symm
  have hcont : Continuous fun p : U => D p.1 :=
    D.continuousOn.comp_continuous continuous_subtype_val fun p => p.2
  let P : ((i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) →L[ℝ]
      EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k)) :=
    L.toContinuousLinearMap.comp R
  have hPT : ∀ u, P (T' u) = u := fun u => by
    change L (R (T (L.symm u))) = u
    rw [hRT, L.apply_symm_apply]
  let C := LinearMap.ker P.toLinearMap
  let S : ((i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) →L[ℝ] C :=
    (ContinuousLinearMap.id ℝ _ - T'.comp P).codRestrict C fun x => by
      change P (x - T' (P x)) = 0
      rw [map_sub, hPT, sub_self]
  let eq : (EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k)) × C) ≃L[ℝ]
      ((i : Fin s) → E × ((m : Fin (k i + 1)) → E [×(m : ℕ)]→L[ℝ] E')) :=
    ContinuousLinearEquiv.equivOfInverse (T'.coprod C.subtypeL) (P.prod S)
      (fun x => by
        obtain ⟨u, c⟩ := x
        have hc : P c.1 = 0 := c.2
        have h1 : P (T' u + c.1) = u := by rw [map_add, hPT, hc, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        change T' u + c.1 - T' (P (T' u + c.1)) = c.1
        rw [h1, add_sub_cancel_left])
      (fun x => by
        change T' (P x) + (x - T' (P x)) = x
        rw [add_sub_cancel])
  change IsSmoothEmbedding _ _ ∞ fun p : U => T fun i =>
    JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1.1 i)
  rw [hτ]
  refine ⟨⟨C, inferInstance, inferInstance, fun p => ?_⟩, ?_⟩
  · haveI : Nonempty U := ⟨p⟩
    refine IsImmersionAtOfComplement.mk_of_continuousAt (T'.continuous.comp hcont).continuousAt eq
      (D.subtypeRestr (s := U) ⟨p⟩) (chartAt _ _) ?_ (mem_chart_source _ _)
      ((contDiffGroupoid ∞ (𝓡 _)).subtypeRestr_mem_maximalAtlas
        (show D ∈ atlas (EuclideanSpace ℝ (Fin (taylorDim (E := E) (E' := E') k)))
          (MultijetSpace I I' M N k) from ⟨hne, φ, ψ, hφ, hψ, rfl⟩) ⟨p⟩)
      (chart_mem_maximalAtlas _) ?_
    · rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact p.2
    · intro u hu
      have hu' : u ∈ (D.subtypeRestr (s := U) ⟨p⟩).target := by simpa using hu
      have h := (D.subtypeRestr (s := U) ⟨p⟩).right_inv hu'
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_apply,
        OpenPartialHomeomorph.extend, PartialEquiv.trans_apply, PartialEquiv.coe_trans_symm,
        OpenPartialHomeomorph.toFun_eq_coe, modelWithCornersSelf_coe, id_eq,
        ModelWithCorners.toPartialEquiv_coe, ModelWithCorners.toPartialEquiv_coe_symm,
        modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
      refine (congrArg T' h).trans ?_
      change T' u = T' u + 0
      rw [add_zero]
  · refine (Function.LeftInverse.isEmbedding hPT P.continuous T'.continuous).comp ?_
    have : (fun p : U => D p.1) = Subtype.val ∘ D.toHomeomorphSourceTarget := rfl
    rw [this]
    exact IsEmbedding.subtypeVal.comp D.toHomeomorphSourceTarget.isEmbedding

/-- The image of the Taylor coordinates over the domains of charts is an open set of the tuples of
symmetric multilinear maps, with the symmetry forgotten. -/
theorem exists_isOpen_range_coord {s : ℕ} (k : Fin s → ℕ)
    {φ : Fin s → OpenPartialHomeomorph M H} {ψ : Fin s → OpenPartialHomeomorph N H'}
    (hφ : ∀ i, φ i ∈ atlas H M) (hψ : ∀ i, ψ i ∈ atlas H' N) :
    ∃ O : Set ((i : Fin s) → JetSpace.Model E E' (k i)), IsOpen O ∧
      (fun p : MultijetSpace I I' M N k => JetSpace.Model.toFullPi k
          fun i => JetSpace.coord I I' (φ i) (ψ i) (k i) (p.1 i)) ''
        {p | ∀ i, (p.1 i).ends.1 ∈ (φ i).source ∧ (p.1 i).ends.2 ∈ (ψ i).source} =
        JetSpace.Model.toFullPi k '' O := by
  rcases isEmpty_or_nonempty (MultijetSpace I I' M N k) with he | hne
  · refine ⟨∅, isOpen_empty, Set.ext fun x => ?_⟩
    exact ⟨fun ⟨p, _⟩ => he.elim p, fun ⟨q, hq, _⟩ => hq.elim⟩
  set D := taylorChart I I' k hne (fun i => subset_maximalAtlas (hφ i))
    (fun i => subset_maximalAtlas (hψ i))
  set L := modelEquiv (E := E) (E' := E') k
  refine ⟨L ⁻¹' D.target, D.open_target.preimage L.continuous, ?_⟩
  rw [← taylorChart_source I I' k hne (fun i => subset_maximalAtlas (hφ i))
    (fun i => subset_maximalAtlas (hψ i))]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, D.map_source hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨D.symm (L q), D.map_target hq, congrArg _ (L.injective ?_)⟩
    exact D.right_inv hq

end MultijetSpace

end Manifold
