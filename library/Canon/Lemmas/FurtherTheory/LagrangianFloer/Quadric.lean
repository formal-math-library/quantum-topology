/-
Clean intersections of the zero section of a cotangent bundle with a graph.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorNaturality
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorSystem
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Cotangent

/-!
# Graphs of differentials of quadrics

The graph of the differential of `x₁² + ⋯ + xₐ²`, a function on an open subset of `ℂ^{m+a}`, meets
the zero section cleanly in the points with `x₁ = ⋯ = xₐ = 0`.  Where the ratio of the volume forms
of the two Lagrangians has a square root, the vanishing cycles of all charts have natural generators
in degree `-m`.

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.pairData`: the zero section and a graph with volume
  forms.
* `FurtherTheory.LagrangianFloer.Cotangent.quadricOn m a U`: the quadric on an open set.
* `FurtherTheory.LagrangianFloer.Cotangent.quadricPair m a S₀ S₁`: the two Lagrangians.
* `FurtherTheory.LagrangianFloer.Cotangent.linePair l`: the zero section over the punctured line
  with two spin structures.

## Main results

* `FurtherTheory.LagrangianFloer.Cotangent.isCleanAt_of_differential`
* `FurtherTheory.LagrangianFloer.Cotangent.nonempty_stalkGenerators`
-/

open Set Function Module Manifold Topology Bundle TopologicalSpace Filter
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The intersection of the two Lagrangians as a subspace of the manifold. -/
abbrev LagrangianPair.intersection {n : ℕ} (L : LagrangianPair n) : TopCat.{0} :=
  TopCat.of ↥(L.fst.carrier ∩ L.snd.carrier)

namespace Cotangent

section PairData

variable {n : ℕ} {U : Opens (Coord n)} (f : HolomorphicOn U)

/-- The graph is parametrised by its projection. -/
theorem isParametrisation_graph {x : Coord n × Coord n} (hx : x ∈ graph f) :
    IsParametrisation (graph f) x fun s => graphMap f (x.1 + s) := by
  have h0 : x.1 + 0 ∈ U := by rw [add_zero]; exact hx.1
  have hd : HasFDerivAt (fun s : Coord n => x.1 + s) (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id _).const_add _
  have hc := HasFDerivAt.comp (g := graphMap f) (0 : Coord n) (hasFDerivAt_graphMap f h0) hd
  have hcont : Continuous fun s : Coord n => x.1 + s := by fun_prop
  refine ⟨(analyticOnNhd_graphMap f _ h0).comp (f := fun s : Coord n => x.1 + s)
    (analyticAt_const.add analyticAt_id), ?_, ?_, ?_, ?_⟩
  · show graphMap f (x.1 + 0) = x
    rw [add_zero]
    exact Prod.ext rfl hx.2.symm
  · rw [show (fun s => graphMap f (x.1 + s)) = graphMap f ∘ fun s => x.1 + s from rfl, hc.fderiv]
    exact fun u v h => congrArg Prod.fst h
  · filter_upwards [hcont.continuousAt.eventually_mem (U.isOpen.mem_nhds h0)] with s hs
    exact ⟨hs, rfl⟩
  · refine fun A hA => mem_nhdsWithin_iff_eventually.2 ?_
    have h : Tendsto (fun y : Coord n × Coord n => y.1 - x.1) (𝓝 x) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
    filter_upwards [h.eventually hA] with y hy hyg
    have e : graphMap f (x.1 + (y.1 - x.1)) = y := by
      rw [add_sub_cancel]
      exact Prod.ext rfl hyg.2.symm
    exact e ▸ hy

/-- The volume form of the base, on the cotangent bundle. -/
def baseVolume (n : ℕ) : (Coord n × Coord n) [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (coordVolume n).toAlternatingMap.compLinearMap (LinearMap.fst ℂ _ _)

/-- The volume form is continuous. -/
theorem continuous_baseVolume : Continuous fun v : Fin n → Coord n × Coord n => baseVolume n v :=
  (coordVolume n).cont.comp (continuous_pi fun i => continuous_fst.comp (continuous_apply i))

/-- The graph is a Lagrangian with the volume form `w dq₁ ∧ ⋯ ∧ dqₙ`. -/
theorem isLagrangianAt_graph {x : Coord n × Coord n} (hx : x ∈ graph f) {w : Coord n → ℂ}
    (hw0 : w x.1 ≠ 0) : IsLagrangianAt n (graph f) (fun _ => bilin n)
      (fun y => w y.1 • baseVolume n) x := by
  have h0 : x.1 + 0 ∈ U := by rw [add_zero]; exact hx.1
  have hd : HasFDerivAt (fun s : Coord n => x.1 + s) (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id _).const_add _
  have hc := HasFDerivAt.comp (g := graphMap f) (0 : Coord n)
    (hasFDerivAt_graphMap f h0).differentiableAt.hasFDerivAt hd
  have hc' : fderiv ℂ (fun s => graphMap f (x.1 + s)) 0 = fderiv ℂ (graphMap f) (x.1 + 0) :=
    hc.fderiv.trans (ContinuousLinearMap.comp_id _)
  refine ⟨_, isParametrisation_graph f hx, fun u v => ?_, ?_⟩
  · rw [pullbackCoeff, hc']
    exact bilin_fderiv_graphMap f h0 u v
  · rw [hc', (hasFDerivAt_graphMap f h0).fderiv]
    exact mul_ne_zero hw0 ((det_coordVectors n).trans_ne one_ne_zero)

/-- The cotangent bundle is a symplectic manifold. -/
theorem isSymplecticAt_univ (x : Coord n × Coord n) :
    IsSymplecticAt n univ (fun _ => bilin n) x := by
  have hd : fderiv ℂ (fun a : Coord n × Coord n => x + a) = fun _ => ContinuousLinearMap.id ℂ _ :=
    funext fun a => ((hasFDerivAt_id a).const_add x).fderiv
  have hc (u v : Coord n × Coord n) : pullbackCoeff (fun _ => bilin n) (fun a => x + a) u v =
      fun _ => canonicalForm u v := funext fun a => by
    rw [pullbackCoeff, hd]
    rfl
  refine ⟨fun a => x + a, ⟨analyticAt_const.add analyticAt_id, add_zero x, ?_,
    Eventually.of_forall fun _ => trivial, ?_⟩, fun u v => ?_, fun u v w => ?_, fun u h => ?_⟩
  · rw [hd]
    exact injective_id
  · rw [nhdsWithin_univ]
    exact (((Homeomorph.addLeft x).map_nhds_eq 0).trans (by simp)).ge
  · rw [hc]
    exact analyticAt_const
  · simp [hc]
  · simp only [hc] at h
    exact (isHolomorphicSymplecticForm_form (n := n)).1.2 x u h

/-- The zero section and the graph of the differential of `f`, with the volume forms
`dq₁ ∧ ⋯ ∧ dqₙ` and `w dq₁ ∧ ⋯ ∧ dqₙ`. -/
abbrev pairData {w : Coord n → ℂ} (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0) :
    PairData (Coord n × Coord n) where
  halfDim := n
  ambient := univ
  fst := graph (zeroOn U)
  snd := graph f
  fst_subset := subset_univ _
  snd_subset := subset_univ _
  form _ := bilin n
  form_isAlt _ := bilin_isAlt
  fstVolume _ := baseVolume n
  sndVolume x := w x.1 • baseVolume n
  fstVolume_continuousOn := (continuous_baseVolume.comp continuous_snd).continuousOn
  sndVolume_continuousOn := (hw.comp (continuous_fst.comp continuous_fst).continuousOn
    fun p hp => hp.1.1).mul (continuous_baseVolume.comp continuous_snd).continuousOn
  isSymplecticAt x _ := isSymplecticAt_univ x
  fst_isLagrangianAt x hx := by
    simpa using isLagrangianAt_graph (zeroOn U) hx (w := fun _ => 1) one_ne_zero
  snd_isLagrangianAt x hx := isLagrangianAt_graph f hx (hw0 _ hx.1)

/-- A tangent vector of the graph is determined by its projection. -/
theorem fderiv_graphMap_of_mem_tangentConeAt {x : Coord n × Coord n} (hx : x ∈ graph f)
    {v : Coord n × Coord n} (hv : v ∈ tangentConeAt ℂ (graph f) x) :
    fderiv ℂ (graphMap f) x.1 v.1 = v := by
  have hg : HasFDerivAt (fun y : Coord n × Coord n => graphMap f y.1 - y)
      ((fderiv ℂ (graphMap f) x.1).comp (ContinuousLinearMap.fst ℂ _ _) -
        ContinuousLinearMap.id ℂ _) x :=
    ((hasFDerivAt_graphMap f hx.1).differentiableAt.hasFDerivAt.comp x hasFDerivAt_fst).sub
      (hasFDerivAt_id x)
  have h0 : ∀ y ∈ graph f, graphMap f y.1 - y = 0 := fun y hy =>
    sub_eq_zero.2 (Prod.ext rfl hy.2.symm)
  have h := hg.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have h' := tangentConeAt_mono (𝕜 := ℂ) (show (fun y : Coord n × Coord n => graphMap f y.1 - y) ''
    graph f ⊆ {0} from image_subset_iff.2 h0) h
  refine sub_eq_zero.1 (tangentConeAt_subset_zero (fun hP => ?_) h')
  obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.1 hP univ univ_mem
  exact hne (hy.trans (h0 x hx).symm)

/-- The tangent vectors of the zero section. -/
theorem snd_eq_zero_of_mem_tangentConeAt {x : Coord n × Coord n} (hx : x ∈ graph (zeroOn U))
    {v : Coord n × Coord n} (hv : v ∈ tangentConeAt ℂ (graph (zeroOn U)) x) : v.2 = 0 := by
  have h : graphMap (zeroOn U) = ContinuousLinearMap.inl ℂ _ _ := funext fun q => Prod.ext rfl
    (funext fun i => by simp [graphMap, zeroOn])
  have := fderiv_graphMap_of_mem_tangentConeAt (zeroOn U) hx hv
  rw [h, ContinuousLinearMap.fderiv] at this
  exact (congrArg Prod.snd this).symm

end PairData

variable (m a : ℕ)

/-- The function `x₁² + ⋯ + xₐ²` of the last coordinates of `ℂ^{m+a}`. -/
def quadric (q : Coord (m + a)) : ℂ :=
  ∑ i : Fin a, q (Fin.natAdd m i) ^ 2

/-- The differential of the quadric, as a linear map. -/
def quadricDeriv : Coord (m + a) →L[ℂ] Coord (m + a) :=
  ContinuousLinearMap.pi fun i => Fin.addCases (fun _ => 0)
    (fun j => (2 : ℂ) • ContinuousLinearMap.proj (Fin.natAdd m j)) i

variable {m a}

/-- The differential has no components along the first coordinates. -/
theorem quadricDeriv_castAdd (q : Coord (m + a)) (j : Fin m) :
    quadricDeriv m a q (Fin.castAdd a j) = 0 := by
  simp [quadricDeriv]

/-- The differential along the last coordinates. -/
theorem quadricDeriv_natAdd (q : Coord (m + a)) (i : Fin a) :
    quadricDeriv m a q (Fin.natAdd m i) = 2 * q (Fin.natAdd m i) := by
  simp [quadricDeriv]

/-- The differential vanishes where the last coordinates do. -/
theorem quadricDeriv_eq_zero_iff {q : Coord (m + a)} :
    quadricDeriv m a q = 0 ↔ ∀ i : Fin a, q (Fin.natAdd m i) = 0 := by
  refine ⟨fun h i => ?_, fun h => funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i⟩
  · have := congrFun h (Fin.natAdd m i)
    rw [quadricDeriv_natAdd] at this
    simpa using this
  · exact quadricDeriv_castAdd q j
  · rw [quadricDeriv_natAdd, h j, mul_zero]
    rfl

/-- The differential of the quadric. -/
theorem differential_quadric (q : Coord (m + a)) :
    differential (quadric m a) q = quadricDeriv m a q := by
  have hd : HasFDerivAt (quadric m a) (∑ i : Fin a, (2 * q (Fin.natAdd m i)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd m i)) q := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h : HasFDerivAt (fun q : Coord (m + a) => q (Fin.natAdd m i))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd m i)) q :=
      hasFDerivAt_apply _ _
    exact (h.pow 2).congr_fderiv (by ext; simp)
  funext i
  rw [differential, hd.fderiv]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : ∀ x, Fin.natAdd m x ≠ Fin.castAdd a j := fun x e => by
      have := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [quadricDeriv, h]
  · simp [quadricDeriv, Pi.single_apply]

/-- The quadric vanishes at its critical points. -/
theorem quadric_eq_zero (q : Coord (m + a)) (h : differential (quadric m a) q = 0) :
    quadric m a q = 0 := by
  rw [differential_quadric, quadricDeriv_eq_zero_iff] at h
  simp [quadric, h]

variable (m a) in
/-- The quadric on an open set. -/
def quadricOn (U : Opens (Coord (m + a))) : HolomorphicOn U :=
  ⟨quadric m a, fun q _ => Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + a) => ℂ)
      (Fin.natAdd m i)).analyticAt q).pow 2⟩

section Clean

variable {U : Opens (Coord (m + a))} {f : HolomorphicOn U}
  (hf : ∀ q ∈ U, differential f.1 q = quadricDeriv m a q)
include hf

/-- The derivative of the parametrisation of the graph. -/
theorem fderiv_graphMap_of_differential {q : Coord (m + a)} (hq : q ∈ U) :
    fderiv ℂ (graphMap f) q = (ContinuousLinearMap.id ℂ _).prod (quadricDeriv m a) := by
  have h : graphMap f =ᶠ[𝓝 q] (ContinuousLinearMap.id ℂ _).prod (quadricDeriv m a) :=
    eventually_of_mem (U.isOpen.mem_nhds hq) fun q hq => Prod.ext rfl (hf q hq)
  rw [h.fderiv_eq, ContinuousLinearMap.fderiv]

/-- The common points of the zero section and the graph. -/
theorem mem_graph_inter_iff {x : Coord (m + a) × Coord (m + a)} :
    x ∈ graph (zeroOn U) ∩ graph f ↔
      x.1 ∈ U ∧ x.2 = 0 ∧ ∀ i : Fin a, x.1 (Fin.natAdd m i) = 0 := by
  rw [mem_inter_iff, mem_graph_zeroOn, ← quadricDeriv_eq_zero_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2, (hf _ h.1.1).symm.trans (h.2.2.symm.trans h.1.2)⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.1.trans (h.2.2.symm.trans (hf _ h.1).symm)⟩⟩

/-- The common tangent vectors of the zero section and the graph. -/
theorem eq_zero_of_mem_tangentConeAt {x : Coord (m + a) × Coord (m + a)}
    (hx : x ∈ graph (zeroOn U) ∩ graph f) {v : Coord (m + a) × Coord (m + a)}
    (hv : v ∈ tangentConeAt ℂ (graph (zeroOn U)) x ∧ v ∈ tangentConeAt ℂ (graph f) x) :
    v.2 = 0 ∧ ∀ i : Fin a, v.1 (Fin.natAdd m i) = 0 := by
  have h₀ := snd_eq_zero_of_mem_tangentConeAt hx.1 hv.1
  have h₁ := fderiv_graphMap_of_mem_tangentConeAt _ hx.2 hv.2
  rw [fderiv_graphMap_of_differential hf hx.1.1] at h₁
  exact ⟨h₀, quadricDeriv_eq_zero_iff.1 ((congrArg Prod.snd h₁).trans h₀)⟩

variable {w : Coord (m + a) → ℂ} (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0)

/-- The Lagrangians meet cleanly. -/
theorem isCleanAt_of_differential {x : Coord (m + a) × Coord (m + a)}
    (hx : x ∈ graph (zeroOn U) ∩ graph f) : IsCleanAt (pairData f hw hw0) m x := by
  have hx' := (mem_graph_inter_iff hf).1 hx
  let ι₀ : Coord m →L[ℂ] Coord (m + a) :=
    ContinuousLinearMap.pi fun i =>
      Fin.addCases (fun j => ContinuousLinearMap.proj j) (fun _ => 0) i
  have hι (s : Coord m) (j : Fin m) : ι₀ s (Fin.castAdd a j) = s j := by simp [ι₀]
  have hι' (s : Coord m) (i : Fin a) : ι₀ s (Fin.natAdd m i) = 0 := by simp [ι₀]
  let ι : Coord m →L[ℂ] Coord (m + a) × Coord (m + a) := ι₀.prod 0
  have hd : HasFDerivAt (fun s => x + ι s) ι 0 := ι.hasFDerivAt.const_add x
  obtain ⟨χ, ⟨h₁, h₂, h₃, -, h₄⟩, -⟩ := isSymplecticAt_univ x
  refine ⟨⟨χ, h₁, h₂, h₃, h₄⟩, fun s => x + ι s, analyticAt_const.add (ι.analyticAt 0), by simp,
    ?_, ?_, fun v hv => ?_⟩
  · rw [hd.fderiv]
    exact fun s t h => funext fun j => ((hι s j).symm.trans
      (congrFun (congrArg Prod.fst h) (Fin.castAdd a j))).trans (hι t j)
  · have hc : Continuous fun s : Coord m => (x + ι s).1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_mem (U.isOpen.mem_nhds
      (show (x + ι 0).1 ∈ U by simpa using hx'.1))] with s hs
    exact (mem_graph_inter_iff hf).2 ⟨hs, by simp [ι, hx'.2.1], fun i =>
      (congrArg₂ (· + ·) (hx'.2.2 i) (hι' s i)).trans (add_zero 0)⟩
  · obtain ⟨h₀, h₁⟩ := eq_zero_of_mem_tangentConeAt hf hx hv
    refine ⟨fun j => v.1 (Fin.castAdd a j), ?_⟩
    rw [hd.fderiv]
    exact Prod.ext (funext fun i => Fin.addCases (hι _) (fun j => (hι' _ j).trans (h₁ j).symm) i)
      h₀.symm

omit hf

variable (m a) in
/-- The splitting of the coordinates. -/
def splitFrame : Fin (m + a) ≃ Fin a ⊕ Fin m :=
  finSumFinEquiv.symm.trans (Equiv.sumComm _ _)

/-- The volume of a frame which contains common tangent vectors. -/
theorem baseVolume_split {v : Fin m → Coord (m + a) × Coord (m + a)}
    (hv : ∀ j i, (v j).1 (Fin.natAdd m i) = 0) (u : Fin a → Coord (m + a) × Coord (m + a)) :
    baseVolume (m + a) (fun i => Sum.elim u v (splitFrame m a i)) =
      (Matrix.of fun i j => (v i).1 (Fin.castAdd a j)).det *
        (Matrix.of fun i j => (u i).1 (Fin.natAdd m j)).det := by
  refine (coordVolume_apply _).trans ?_
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm,
    ← Matrix.det_fromBlocks_zero₁₂ _ (Matrix.of fun i j => (u i).1 (Fin.castAdd a j))]
  congr 1
  ext (i | i) (j | j) <;> simp [splitFrame, hv]

variable (m a) in
/-- The volume form of the first coordinates, multiplied by a number. -/
def commonVolume (c : ℂ) : (Coord (m + a) × Coord (m + a)) [⋀^Fin m]→ₗ[ℂ] ℂ :=
  c • (coordVolume m).toAlternatingMap.compLinearMap
    ((LinearMap.funLeft ℂ ℂ (Fin.castAdd a)).comp (LinearMap.fst ℂ _ _))

/-- The volume form of the first coordinates is a determinant. -/
theorem commonVolume_apply (c : ℂ) (v : Fin m → Coord (m + a) × Coord (m + a)) :
    commonVolume m a c v = c * (Matrix.of fun i j => (v i).1 (Fin.castAdd a j)).det :=
  congrArg (c * ·) (coordVolume_apply _)

include hf in
/-- A square root of the ratio of the volume forms orients the common tangent vectors. -/
theorem isOrientingForm_commonVolume {X : Set (Coord (m + a) × Coord (m + a))}
    (hX : X ⊆ graph (zeroOn U) ∩ graph f) {r : Coord (m + a) × Coord (m + a) → ℂ}
    (hr : ContinuousOn r X) (hrw : ∀ x ∈ X, r x ^ 2 * (-2) ^ a = w x.1) :
    IsOrientingForm (pairData f hw hw0) (splitFrame m a) X fun x => commonVolume m a (r x) := by
  refine ⟨?_, fun x hx v u t hv hu ht => ?_⟩
  · simp only [commonVolume_apply]
    exact (hr.comp continuous_fst.continuousOn fun p hp => hp.1).mul
      (Continuous.matrix_det (by fun_prop)).continuousOn
  have hv₁ : ∀ j i, (v j).1 (Fin.natAdd m i) = 0 := fun j =>
    (eq_zero_of_mem_tangentConeAt hf (hX hx) (hv j)).2
  have hu₂ : ∀ i, (u i).2 = 0 := fun i => snd_eq_zero_of_mem_tangentConeAt (hX hx).1 (hu i)
  have ht₂ : ∀ i, (t i).2 = quadricDeriv m a (t i).1 := fun i => by
    have h₁ := fderiv_graphMap_of_mem_tangentConeAt _ (hX hx).2 (ht i)
    rw [fderiv_graphMap_of_differential hf (hX hx).1.1] at h₁
    exact (congrArg Prod.snd h₁).symm
  have hform : (Matrix.of fun i j => bilin (m + a) (u i) (t j)) =
      (-2 : ℂ) • ((Matrix.of fun i j => (u i).1 (Fin.natAdd m j)) *
        (Matrix.of fun i j => (t i).1 (Fin.natAdd m j)).transpose) := by
    ext i j
    have e : bilin (m + a) (u i) (t j) = ∑ l, ((u i).2 l * (t j).1 l - (t j).2 l * (u i).1 l) := rfl
    simp only [Matrix.of_apply, e, hu₂, ht₂, Fin.sum_univ_add, quadricDeriv_castAdd,
      quadricDeriv_natAdd, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, Finset.mul_sum, Pi.zero_apply, zero_mul, sub_zero, Finset.sum_const_zero,
      zero_add]
    exact Finset.sum_congr rfl fun l _ => by ring
  show commonVolume m a (r x) v ^ 2 * (Matrix.of fun i j => bilin (m + a) (u i) (t j)).det =
    baseVolume (m + a) _ * (w x.1 * baseVolume (m + a) _)
  rw [baseVolume_split hv₁, baseVolume_split hv₁, hform, commonVolume_apply, Matrix.det_smul,
    Matrix.det_mul, Matrix.det_transpose, ← hrw x hx, Fintype.card_fin]
  ring

include hf in
/-- **The vanishing cycles of all charts have natural generators** in degree `-m`, if the ratio of
the volume forms has a square root. -/
theorem nonempty_stalkGenerators (k : Type) [Field k] {r : Coord (m + a) × Coord (m + a) → ℂ}
    (hr : ContinuousOn r (graph (zeroOn U) ∩ graph f))
    (hrw : ∀ x ∈ graph (zeroOn U) ∩ graph f, r x ^ 2 * (-2) ^ a = w x.1) :
    Nonempty (StalkGenerators (pairData f hw hw0) k (fun _ : Unit => ⊤) fun _ => -(m : ℤ)) := by
  have hX : Subtype.val '' (((⊤ : Opens (pairData f hw hw0).intersection)) :
      Set (pairData f hw hw0).intersection) ⊆ graph (zeroOn U) ∩ graph f := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  exact nonempty_stalkGenerators_of_pullback k (fun _ _ h => absurd (Subsingleton.elim _ _) h)
    (kk := fun _ => m) (mm := fun _ => a) (fun _ x _ => isCleanAt_of_differential hf hw hw0 x.2)
    (fun _ => splitFrame m a) (fun _ x => commonVolume m a (r x))
    (fun _ => isOrientingForm_commonVolume hf hw hw0 hX (hr.mono hX) fun x hx => hrw x (hX hx))
    fun _ _ g _ _ D => D.stalkHomologyMap_element k g

end Clean

attribute [local instance] graphChartedSpace graph_isManifold

/-- The spin structure of the graph with a section whose square is `w dq₁ ∧ ⋯ ∧ dqₙ`, for a function
`w` on the base. -/
abbrev rootOn {n : ℕ} {U : Opens (Coord n)} [Nonempty U] (f : HolomorphicOn U) {w : Coord n → ℂ}
    (hw : ContinuousOn w U) (hw0 : ∀ q ∈ U, w q ≠ 0) : CanonicalRoot n (graph f) :=
  root f (w := fun x => w x.1.1) (hw.comp_continuous (by fun_prop) fun x => x.2.1) fun x =>
    hw0 _ x.2.1

instance {n : ℕ} : Nonempty (⊤ : Opens (Coord n)) :=
  ⟨⟨0, trivial⟩⟩

variable (m a) in
/-- The zero section of `T*ℂ^{m+a}` and the graph of the differential of `x₁² + ⋯ + xₐ²`, with
spin structures. -/
abbrev quadricPair (S₀ : CanonicalRoot (m + a) (graph (zeroOn (⊤ : Opens (Coord (m + a))))))
    (S₁ : CanonicalRoot (m + a) (graph (quadricOn m a ⊤))) : LagrangianPair (m + a) :=
  pair (quadricOn m a ⊤) S₀ S₁

/-- The chart of the whole cotangent bundle. -/
abbrev quadricChart (S₀ : CanonicalRoot (m + a) (graph (zeroOn (⊤ : Opens (Coord (m + a))))))
    (S₁ : CanonicalRoot (m + a) (graph (quadricOn m a ⊤))) : LZeroChart (quadricPair m a S₀ S₁) :=
  chart (quadricOn m a ⊤) S₀ S₁

/-- The function has no critical value but `0`, and so its chart is unrestricted. -/
theorem mem_source_quadricChart {S₀ : CanonicalRoot (m + a) (graph (zeroOn ⊤))}
    {S₁ : CanonicalRoot (m + a) (graph (quadricOn m a ⊤))} {x : (quadricPair m a S₀ S₁).ambient} :
    x ∈ (quadricChart S₀ S₁).toChart.source :=
  (LZeroChart.mem_source_iff _).2 ⟨trivial, .of_forall fun q => quadric_eq_zero q⟩

/-- The complex line without its origin. -/
def puncturedLine : Opens (Coord 1) :=
  ⟨{q | q 0 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩

instance : Nonempty puncturedLine :=
  ⟨⟨fun _ => 1, one_ne_zero (α := ℂ)⟩⟩

/-- The zero section over the punctured line, taken twice, with the spin structures which have
sections with the squares `dq` and `qˡ dq`. -/
abbrev linePair (l : ℕ) : LagrangianPair 1 :=
  pair (zeroOn puncturedLine)
    (rootOn (zeroOn puncturedLine) (w := fun _ => 1) continuousOn_const fun _ _ => one_ne_zero)
    (rootOn (zeroOn puncturedLine) (w := fun q => q 0 ^ l) (by fun_prop) fun _ h => pow_ne_zero l h)

end Cotangent

end FurtherTheory.LagrangianFloer

end
