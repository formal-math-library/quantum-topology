/-
The resolved conifold as a smooth manifold with a symplectic form.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Canon.Lemmas.Geometry.Conifold.TangentVelocity
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Embedded copies of the resolved conifold

The bundle `O(-1) ⊕ O(-1)` is trivial as a real bundle: the projection on the line of `n` maps the
quaternions, as complex `2 × 2` matrices, isomorphically onto the fibre over `n`.  So the resolved
conifold is the image of an embedding of `S² × ℝ⁴`.

## Main results

* `SkeinCount.ConifoldProduct.embed`: the embedding, with `isSmoothEmbedding_embed`, `range_embed`.
* `SkeinCount.range_mfderiv_eq`: the tangent spaces of an embedded copy.
* `SkeinCount.exists_symplecticForm_apply`: Kähler forms restrict to symplectic forms.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SkeinCount

open ConifoldTransition

/-- The product of the unit sphere of `ℝ³` with the quaternions. -/
def ConifoldProduct : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 2 → ℂ)

namespace ConifoldProduct

instance : TopologicalSpace ConifoldProduct :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 2 → ℂ)))

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℂ))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 2 → ℂ)))

instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ∞ ConifoldProduct := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2 → ℂ)

/-- The embedding with image the resolved conifold: the quaternion `a + b j`, as a matrix, is
projected on the line. -/
def embed (x : ConifoldProduct) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (WithLp.ofLp x.1.1, Matrix.of.symm (lineProjection (WithLp.ofLp x.1.1) *
    !![x.2 0, -conj (x.2 1); x.2 1, conj (x.2 0)]))

/-- The real linear map that reads the quaternion back. -/
def readQuaternion : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (WithLp.toLp 2 y.1, ![y.2 0 0 + conj (y.2 1 1), y.2 1 0 - conj (y.2 0 1)])
      map_add' := fun x y => by
        refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i
        · simp
        · simp; ring }

/-- The quaternion is read back from the matrix. -/
theorem readQuaternion_embed (x : ConifoldProduct) : readQuaternion (embed x) = (x.1.1, x.2) := by
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [readQuaternion, embed, lineProjection, h2] <;> ring

/-- The points of the sphere are unit vectors. -/
theorem dotProduct_self (x : ConifoldProduct) :
    WithLp.ofLp x.1.1 ⬝ᵥ WithLp.ofLp x.1.1 = 1 := by
  have h : ‖x.1.1‖ = 1 := by simp
  have h' := EuclideanSpace.real_norm_sq_eq x.1.1
  rw [h] at h'
  simp only [dotProduct, ← sq]
  linarith

/-- The image is the resolved conifold. -/
theorem range_embed : range embed = resolvedConifold := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨dotProduct_self x, ?_⟩
    show lineProjection (WithLp.ofLp x.1.1) * (lineProjection (WithLp.ofLp x.1.1) * _) =
      lineProjection (WithLp.ofLp x.1.1) * _
    rw [← Matrix.mul_assoc, lineProjection_mul_self (dotProduct_self x)]
  · obtain ⟨n, W⟩ := y
    have hn : ‖(WithLp.toLp 2 n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have h := hy.1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, ← sq] using h
    refine ⟨(⟨WithLp.toLp 2 n, by simpa using hn⟩,
      ![W 0 0 + conj (W 1 1), W 1 0 - conj (W 0 1)]), Prod.ext rfl ?_⟩
    rw [mem_resolvedConifold_iff] at hy
    obtain ⟨h1, h⟩ := hy
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    obtain ⟨a, b⟩ := h 0
    obtain ⟨c, d⟩ := h 1
    have a' := congrArg conj a
    have b' := congrArg conj b
    have c' := congrArg conj c
    have d' := congrArg conj d
    simp at a' b' c' d'
    funext i j
    fin_cases i <;> fin_cases j <;> simp [embed, lineProjection]
    · linear_combination a / 2 - d' / 2
    · linear_combination c / 2 + b' / 2
    · linear_combination b / 2 + c' / 2
    · linear_combination d / 2 - a' / 2

/-- The embedding is smooth. -/
theorem contMDiff_embed : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ))
    𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ embed := by
  let F : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) := fun y =>
    (WithLp.ofLp y.1, Matrix.of.symm (lineProjection (WithLp.ofLp y.1) *
      !![y.2 0, -conj (y.2 1); y.2 1, conj (y.2 0)]))
  have hF : ContDiff ℝ ∞ F := by
    have hn : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) => (y.1 k : ℂ) :=
      fun k => Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have hc : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) => conj (y.2 k) :=
      fun k => Complex.conjCLE.contDiff.comp (by fun_prop)
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
    have h : ∀ k, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ) =>
        lineProjection (WithLp.ofLp y.1) i k *
          !![y.2 0, -conj (y.2 1); y.2 1, conj (y.2 0)] k j := fun k => by
      refine ContDiff.mul ?_ ?_
      · fin_cases i <;> fin_cases k <;> simp [lineProjection] <;>
        exact contDiff_const.mul (by fun_prop)
      · fin_cases k <;> fin_cases j <;> simp <;> fun_prop
    have hs := ContDiff.sum (s := Finset.univ) fun k _ => h k
    exact hs
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) ∞
      fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (Fin 2 → ℂ) => (x.1.1, x.2) :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp
      contMDiff_fst).prodMk_space contMDiff_snd
  rw [modelWithCornersSelf_prod]
  exact hF.contMDiff.comp hι

/-- The embedding is an immersion. -/
theorem injective_mfderiv_embed (x : ConifoldProduct) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ))
      𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) embed x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : readQuaternion ∘ embed = fun y => (y.1.1, y.2) := funext readQuaternion_embed
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ))
      𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) embed x :=
    (contMDiff_embed x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x readQuaternion.mdifferentiableAt h1
  rw [hc] at h
  have h2 := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ, Fin 2 → ℂ))
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (J' := 𝓘(ℝ, Fin 2 → ℂ)) (p := x) (f := Subtype.val)
    (g := id) ((contMDiff_coe_sphere (m := ∞) x.1).mdifferentiableAt (by simp)) mdifferentiableAt_id
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    mfderiv_id] at h2
  have h3 : Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val x.1) := by
    convert! injective_mvfderiv_subtypeVal_sphere x.1
  have hp : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) (fun y : ConifoldProduct => (y.1.1, y.2)) x) :=
    fun u v huv => h3.prodMap injective_id
      (((congrArg (fun L => L u) h2).symm.trans huv).trans (congrArg (fun L => L v) h2))
  rw [h] at hp
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × (Fin 2 → ℂ)) readQuaternion (embed x)) hp

/-- The embedding is one of manifolds. -/
theorem isSmoothEmbedding_embed :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ))
      𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ embed := by
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_embed
    injective_mfderiv_embed, ?_⟩
  refine Topology.IsEmbedding.of_comp contMDiff_embed.continuous readQuaternion.continuous ?_
  have hc : readQuaternion ∘ embed = Prod.map Subtype.val id := funext readQuaternion_embed
  rw [hc]
  exact Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id

end ConifoldProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- Combinations of two tangent vectors are tangent. -/
theorem add_smul_mem_tangent {y v w : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hv : v ∈ resolvedConifoldTangent y) (hw : w ∈ resolvedConifoldTangent y) (a : ℝ) :
    v + a • w ∈ resolvedConifoldTangent y := by
  have h := sum_smul_mem_resolvedConifoldTangent hv.1 (v := ![v, w])
    (Fin.forall_fin_two.2 ⟨hv, hw⟩) ![1, a]
  simpa using h

/-- The complex structure preserves the tangent spaces. -/
theorem complexStructure_mem_tangent {y v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hv : v ∈ resolvedConifoldTangent y) : complexStructure y v ∈ resolvedConifoldTangent y := by
  have h0 : (0 : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ resolvedConifoldTangent y := by
    simpa using add_smul_mem_tangent hv hv (-1)
  simpa using add_complexStructure_mem_tangent hv.1 h0 hv

/-- The differential of an embedding onto the resolved conifold has its tangent spaces as ranges. -/
theorem range_mfderiv_eq [IsManifold 𝓘(ℝ, E) ∞ X]
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = resolvedConifold) (x : X) :
    range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x) =
      resolvedConifoldTangent (e x) := by
  have : Nonempty X := ⟨x⟩
  have hs := he.contMDiff
  obtain ⟨U, r, hU, hrU, hmem, hre⟩ := StatementNotions.CurveArea.exists_conifoldRetraction
    he.isEmbedding hs (he.isImmersion.injective_mfderiv (by simp)) hr
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    let f : E → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) := fun u => e ((chartAt E x).symm u)
    have hx := mem_chart_source E x
    have hf : DifferentiableAt ℝ f (chartAt E x x) := by
      have h := (contMDiffAt_iff.1 (hs x)).2
      simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
      exact h.differentiableAt (by simp)
    have h := fderiv_mem_resolvedConifoldTangent hf
      (Filter.Eventually.of_forall fun u => hr ▸ mem_range_self _) v
    rw [show f (chartAt E x x) = e x from congrArg e ((chartAt E x).left_inv hx)] at h
    have hm := ((hs x).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at hm
    rw [hm]
    exact h
  · obtain ⟨c, hc0, hc, hcv⟩ := (mem_resolvedConifoldTangent_iff_exists_curve
      (hr ▸ mem_range_self x) v).1 hv
    have hrx : ContMDiffAt 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) 𝓘(ℝ, E) ∞ r (e x) :=
      hrU.contMDiffAt (hU.mem_nhds (hmem x))
    have hd := (hs (r (e x))).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (e x) hd (hrx.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hcomp
    have her : DifferentiableAt ℝ (e ∘ r) (e x) :=
      (hd.comp (e x) (hrx.mdifferentiableAt (by simp))).differentiableAt
    have h1 : HasDerivAt ((e ∘ r) ∘ c) (fderiv ℝ (e ∘ r) (e x) v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 her.hasFDerivAt hcv hc0.symm
    have h2 := h1.unique (hcv.congr_of_eventuallyEq (hc.mono fun t ht => by
      obtain ⟨y, hy⟩ := hr.symm ▸ ht
      simp [← hy, hre]))
    have key : ∀ y, y = x → ∀ u : E,
        (show E →L[ℝ] _ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e y) u =
          (show E →L[ℝ] _ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x) u := by
      rintro _ rfl u; rfl
    rw [← h2]
    exact ⟨mfderiv 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) 𝓘(ℝ, E) r (e x) v,
      ((congrArg (fun L => L v) hcomp).trans (key _ (hre x) _)).symm⟩

omit [FiniteDimensional ℝ E] in
/-- The opposite of a symplectic form is a symplectic form. -/
theorem exists_symplecticForm_neg [IsManifold 𝓘(ℝ, E) ∞ X] (σ : SymplecticForm 𝓘(ℝ, E) X) :
    ∃ τ : SymplecticForm 𝓘(ℝ, E) X, ∀ x, τ.toFun x = -σ.toFun x := by
  have h : ∀ x, Manifold.localTwoForm 𝓘(ℝ, E) X (fun x => -σ.toFun x) x =
      (-1 : ℝ) • Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun x := fun x =>
    funext fun y => ContinuousAlternatingMap.ext fun v => neg_eq_neg_one_mul _
  refine ⟨⟨fun x => -σ.toFun x, fun x => ?_, fun x => ?_, fun x v hv =>
    σ.nondegenerate x v fun w => neg_eq_zero.1 (hv w)⟩, fun x => rfl⟩
  · rw [h]
    exact contDiffWithinAt_const.smul (σ.contDiffWithinAt x)
  · rw [h, extDerivWithin_smul _ _ (by simp), σ.closed, smul_zero]

/-- A Kähler form of the resolved conifold restricts to a symplectic form of every embedded copy. -/
theorem exists_symplecticForm_apply [IsManifold 𝓘(ℝ, E) ∞ X]
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = resolvedConifold) {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η) :
    ∃ σ : SymplecticForm 𝓘(ℝ, E) X, ∀ x v w, σ.toFun x ![v, w] =
      η (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x w] := by
  have hs := he.contMDiff
  have hηs : Manifold.IsSmoothForm 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) η :=
    (Manifold.isSmoothForm_self_iff η).2 hη.1
  have hpair : ∀ x v w, Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e η x
      ![v, w] = η (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x w] := fun x v w => by
    exact congrArg (η (e x)) (funext fun i => by fin_cases i <;> rfl)
  have hc : Manifold.extDeriv 𝓘(ℝ, E)
      (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e η) = 0 := by
    rw [Manifold.extDeriv_pullback hηs hs]
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : ∀ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (v i) ∈
        resolvedConifoldTangent (e x) := fun i => (range_mfderiv_eq he hr x).le (mem_range_self _)
    refine Eq.trans ?_ ((hη.2 (e x) (hr ▸ mem_range_self x)).1 _ (hv 0) _ (hv 1) _ (hv 2))
    refine (congrArg (fun ξ => ξ (e x) fun i => mfderiv 𝓘(ℝ, E)
      𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) e x (v i)) (Manifold.extDeriv_self η)).trans ?_
    exact congrArg (extDeriv η (e x)) (funext fun i => by fin_cases i <;> rfl)
  obtain ⟨σ, hσ⟩ := Manifold.exists_symplecticForm (hηs.pullback hs) hc fun x v hv => by
    have hv' := (range_mfderiv_eq he hr x).le (mem_range_self v)
    obtain ⟨w, hw⟩ := (range_mfderiv_eq he hr x).ge (complexStructure_mem_tangent hv')
    refine he.isImmersion.injective_mfderiv (by simp) x ?_
    rw [map_zero]
    by_contra h0
    have hpos := (hη.2 (e x) (hr ▸ mem_range_self x)).2.2 _ hv' h0
    exact hpos.ne' (((congrArg (fun u => η (e x) ![_, u]) hw).symm.trans (hpair x v w).symm).trans
      (hv w))
  exact ⟨σ, fun x v w => by rw [hσ]; exact hpair x v w⟩

end SkeinCount
