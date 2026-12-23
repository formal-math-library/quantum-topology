import Canon.Lemmas.Geometry.Manifold.JetBundle.Smooth
import Canon.Lemmas.Geometry.Manifold.CoordinateJet

/-!
# Jets of maps between normed spaces

For normed spaces `E`, of finite dimension, and `E'`, complete, the jet space `J^k(E, E')` has
one chart, given by the identity charts of `E` and `E'`: the jet of `f` at `x` has the
coordinates `(x, f x, Df x, …, D^k f x)`, and the chart is a homeomorphism of `J^k(E, E')` with
its model. A function of these coordinates is as smooth on the jet space as it is on the model,
and the differential and the higher derivatives of a jet are among them.

## Main definitions

* `Manifold.JetSpace.vecChart`: the chart of `J^k(E, E')`.
* `Manifold.JetSpace.Model.evalL`: the value of the term of order `m` of a point of the model on
  a tuple of vectors, as a continuous linear map.

## Main statements

* `Manifold.JetSpace.vecChart_source`, `Manifold.JetSpace.vecChart_target`: the chart is global.
* `Manifold.JetSpace.vecChart_jet_snd`: the coordinates of the jet of `f` at `x`.
* `Manifold.JetSpace.iteratedDerivative_eq_vecChart`,
  `Manifold.JetSpace.differential_eq_vecChart`: the derivatives of a jet are its coordinates.
* `Manifold.JetSpace.contMDiff_comp_vecChart`, `Manifold.JetSpace.hasMFDerivAt_comp_vecChart`: a
  smooth function of the coordinates is smooth on the jet space, with the same differential.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The value of the term of order `m` of a point of the model of `J^k(E, E')` on a tuple of
vectors, as a continuous linear map of the point. -/
def Model.evalL (k : ℕ) (m : Fin (k + 1)) (v : Fin m → E) : Model E E' k →L[ℝ] E' :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) E' v).comp
    ((symMultilinear E E' m).subtypeL.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun m : Fin (k + 1) => symMultilinear E E' m)
        m).comp (ContinuousLinearMap.snd ℝ E _)))

/-- `Model.evalL` evaluates the term of order `m` of a point of the model on the tuple. -/
theorem Model.evalL_apply (k : ℕ) (m : Fin (k + 1)) (v : Fin m → E) (q : Model E E' k) :
    Model.evalL k m v q = (q.2 m).1 v := rfl

/-- The symmetric multilinear maps form a closed subspace of the continuous multilinear maps. -/
theorem isClosed_symMultilinear (m : ℕ) :
    IsClosed (symMultilinear E E' m : Set (E [×m]→L[ℝ] E')) := by
  have h : (symMultilinear E E' m : Set (E [×m]→L[ℝ] E')) = {A | symmetrize E E' m A = A} :=
    Set.ext fun A => ⟨fun hA => symmetrize_of_mem hA, fun hA => hA ▸ symmetrize_mem m A⟩
  rw [h]
  exact isClosed_eq (symmetrize E E' m).continuous continuous_id

instance instCompleteSpaceSymMultilinear [CompleteSpace E'] (m : ℕ) :
    CompleteSpace (symMultilinear E E' m) :=
  (isClosed_symMultilinear m).completeSpace_coe

/-- The identity chart of a normed space belongs to its maximal atlas. -/
theorem refl_mem_maximalAtlas_self (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    OpenPartialHomeomorph.refl V ∈ maximalAtlas 𝓘(ℝ, V) ∞ V :=
  chart_mem_maximalAtlas (0 : V)

variable (E E') in
instance instNonemptyVec (k : ℕ) : Nonempty (JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) :=
  ⟨jet 𝓘(ℝ, E) 𝓘(ℝ, E') k (ContMDiffMap.const 0) 0⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E']

variable (E E') in
/-- The chart of `J^k(E, E')` given by the identity charts of `E` and `E'`. -/
def vecChart (k : ℕ) :
    OpenPartialHomeomorph (JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) (Model E E' k) :=
  chart 𝓘(ℝ, E) 𝓘(ℝ, E') k (refl_mem_maximalAtlas_self E) (refl_mem_maximalAtlas_self E')

/-- The chart of `J^k(E, E')` is defined on the whole jet space. -/
theorem vecChart_source (k : ℕ) : (vecChart E E' k).source = univ := by
  refine eq_univ_of_forall fun σ => ?_
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') k σ
  exact (jet_mem_chartSet_iff 𝓘(ℝ, E) 𝓘(ℝ, E') k f x (refl_mem_maximalAtlas_self E)
    (refl_mem_maximalAtlas_self E') univ).2 ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The chart of `J^k(E, E')` takes every value of the model. -/
theorem vecChart_target (k : ℕ) : (vecChart E E' k).target = univ := by
  refine eq_univ_of_forall fun q => ?_
  change q ∈ chartTarget 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E)
    (OpenPartialHomeomorph.refl E') k
  simp [chartTarget]

/-- The chart of `J^k(E, E')` belongs to the maximal smooth atlas of the jet space. -/
theorem vecChart_mem_maximalAtlas (k : ℕ) :
    vecChart E E' k ∈
      maximalAtlas 𝓘(ℝ, Model E E' k) ∞ (JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) :=
  mem_maximalAtlas_chart 𝓘(ℝ, E) 𝓘(ℝ, E') k _ _

/-- The chart of `J^k(E, E')` is a right inverse of its inverse at every point of the model. -/
theorem vecChart_vecChart_symm (k : ℕ) (q : Model E E' k) :
    vecChart E E' k ((vecChart E E' k).symm q) = q :=
  (vecChart E E' k).right_inv (by rw [vecChart_target]; exact mem_univ q)

/-- The chart of `J^k(E, E')` takes the jet of `f` at `x` to the point of the model whose term of
order `m` is the derivative `D^m f x`. -/
theorem vecChart_jet_snd (k : ℕ) (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E'), E'⟯) (x : E)
    (m : Fin (k + 1)) :
    ((vecChart E E' k (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f x)).2 m : E [×m]→L[ℝ] E') =
      iteratedFDeriv ℝ m f x := by
  have h3 := incl_coord_jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f (refl_mem_maximalAtlas_self E)
    (refl_mem_maximalAtlas_self E') (mem_univ x) (mem_univ (f x))
  have h4 := (Model.incl_snd k _ m).symm.trans (congrFun (congrArg Prod.snd h3) m)
  change ((coord 𝓘(ℝ, E) 𝓘(ℝ, E') (OpenPartialHomeomorph.refl E) (OpenPartialHomeomorph.refl E')
    k (jet 𝓘(ℝ, E) 𝓘(ℝ, E') k f x)).2 m).1 = _
  rw [h4]
  have hF : ((OpenPartialHomeomorph.refl E').extend 𝓘(ℝ, E') ∘ f ∘
      ((OpenPartialHomeomorph.refl E).extend 𝓘(ℝ, E)).symm) = f := by
    funext y; simp
  have hm : (m : ℕ) ≤ k := Nat.lt_succ_iff.1 m.2
  simp only [jetCoord, hm, if_true, hF, modelWithCornersSelf_coe, range_id]
  rw [iteratedFDerivWithin_univ]
  simp

/-- The term of order `n` of the coordinates of a jet is its derivative of order `n`. -/
theorem iteratedDerivative_eq_vecChart {k n : ℕ} (hn : n ≤ k)
    (σ : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k) :
    iteratedDerivative n hn σ =
      ((vecChart E E' k σ).2 ⟨n, Nat.lt_succ_iff.2 hn⟩ : E [×n]→L[ℝ] E') := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') k σ
  rw [iteratedDerivative_jet_vec hn f x]
  exact (vecChart_jet_snd k f x ⟨n, Nat.lt_succ_iff.2 hn⟩).symm

/-- The differential of a jet is the term of order `1` of its coordinates. -/
theorem differential_eq_vecChart {k : ℕ} (hk : 1 ≤ k) (σ : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k)
    (v : E) :
    differential hk σ v = Model.evalL k ⟨1, Nat.lt_succ_iff.2 hk⟩ (fun _ => v)
      (vecChart E E' k σ) := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, E') k σ
  rw [differential_jet_vec hk f x, Model.evalL_apply,
    vecChart_jet_snd k f x ⟨1, Nat.lt_succ_iff.2 hk⟩]
  exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := ⇑f) (x := x) fun _ => v).symm

/-- The chart of `J^k(E, E')` is smooth. -/
theorem contMDiff_vecChart (k : ℕ) :
    ContMDiff 𝓘(ℝ, Model E E' k) 𝓘(ℝ, Model E E' k) ∞ (vecChart E E' k) := by
  have h : ContMDiffOn 𝓘(ℝ, Model E E' k) 𝓘(ℝ, Model E E' k) ∞ (vecChart E E' k)
      (vecChart E E' k).source := contMDiffOn_of_mem_maximalAtlas (vecChart_mem_maximalAtlas k)
  rwa [vecChart_source, contMDiffOn_univ] at h

/-- A smooth function of the coordinates is a smooth function on `J^k(E, E')`. -/
theorem contMDiff_comp_vecChart (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Model E E' k → F} (hP : ContDiff ℝ ∞ P) :
    ContMDiff 𝓘(ℝ, Model E E' k) 𝓘(ℝ, F) ∞ (P ∘ vecChart E E' k) :=
  hP.contMDiff.comp (contMDiff_vecChart k)

/-- The differential on `J^k(E, E')` of a function of the coordinates is its derivative on the
model: the tangent spaces of the jet space are read in the chart. -/
theorem hasMFDerivAt_comp_vecChart (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Model E E' k → F} (σ : JetSpace 𝓘(ℝ, E) 𝓘(ℝ, E') E E' k)
    {P' : Model E E' k →L[ℝ] F} (hP : HasFDerivAt P P' (vecChart E E' k σ)) :
    HasMFDerivAt 𝓘(ℝ, Model E E' k) 𝓘(ℝ, F) (P ∘ vecChart E E' k) σ P' := by
  refine ⟨hP.continuousAt.comp ((contMDiff_vecChart k).continuous.continuousAt), ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, Model E E' k) 𝓘(ℝ, F) σ (P ∘ vecChart E E' k) = P := by
    funext q
    change P (vecChart E E' k ((vecChart E E' k).symm q)) = P q
    rw [vecChart_vecChart_symm]
  rw [modelWithCornersSelf_coe, range_id, hev]
  exact hP.hasFDerivWithinAt

end Manifold.JetSpace
