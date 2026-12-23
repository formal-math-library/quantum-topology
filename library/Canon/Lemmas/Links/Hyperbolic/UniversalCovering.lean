import Canon.Published.Hyperbolic.UniversalCovering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covering transformations of the universal covering by hyperbolic space

Hyperbolic space is simply connected. So two universal coverings of one hyperbolic manifold by
hyperbolic space differ by an isometry of hyperbolic space, and the isometries that preserve such a
covering permute the points of each fibre transitively.
-/

open scoped Manifold ContDiff Topology
open Bundle

namespace Published.Hyperbolic

/-- Hyperbolic `n`-space is simply connected. -/
theorem simplyConnectedSpace_hyperbolic (n : ℕ) :
    SimplyConnectedSpace (SpaceForm.model .neg n).carrier := by
  have h : ContractibleSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, by simp⟩
  let e : SpaceForm.upperSheet n ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.Set.univ _).symm.trans (SpaceForm.centralChart n).toHomeomorphSourceTarget
  have h' : ContractibleSpace (SpaceForm.upperSheet n) := e.contractibleSpace
  exact (inferInstance : SimplyConnectedSpace (SpaceForm.upperSheet n))

/-- Hyperbolic `n`-space is locally path-connected. -/
theorem locallyPathConnectedSpace_hyperbolic (n : ℕ) :
    LocallyPathConnectedSpace (SpaceForm.model .neg n).carrier :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _

variable {n : ℕ}

/-- A continuous map `f` is smooth if its composition with a local diffeomorphism `q` is. -/
theorem contMDiff_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
    {f : X → Y} {q : Y → Z} (hf : Continuous f) (hq : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ q)
    (h : ContMDiff (𝓡 n) (𝓡 n) ∞ (q ∘ f)) : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  have hx := hq (f x)
  refine (hx.localInverse_contMDiffAt.comp x (h x)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hx.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {p q : (SpaceForm.model .neg n).carrier → M}

/-- Two universal coverings `p` and `q` of one hyperbolic manifold by hyperbolic space differ by an
isometry `φ` of hyperbolic space, `q ∘ φ = p`, which can be chosen to carry a given point `x` to any
given point `y` with `q y = p x`. -/
theorem IsUniversalCovering.exists_isometry (hp : IsUniversalCovering g p)
    (hq : IsUniversalCovering g q) {x y : (SpaceForm.model .neg n).carrier} (hxy : p x = q y) :
    ∃ φ : (SpaceForm.model .neg n).carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ (SpaceForm.model .neg n).carrier,
      (∀ z, q (φ z) = p z) ∧ φ x = y ∧
      ∀ (z : (SpaceForm.model .neg n).carrier) (v w : TangentSpace (𝓡 n) z),
        (SpaceForm.model .neg n).metric (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v)
          (mfderiv (𝓡 n) (𝓡 n) φ z w) = (SpaceForm.model .neg n).metric z v w := by
  have := simplyConnectedSpace_hyperbolic n
  have := locallyPathConnectedSpace_hyperbolic n
  obtain ⟨hpc, -, hpd, hpm⟩ := hp
  obtain ⟨hqc, -, hqd, hqm⟩ := hq
  obtain ⟨a, ⟨hax, ha⟩, -⟩ :=
    hqc.existsUnique_continuousMap_lifts ⟨p, hpc.continuous⟩ x y hxy.symm
  obtain ⟨b, ⟨hby, hb⟩, -⟩ :=
    hpc.existsUnique_continuousMap_lifts ⟨q, hqc.continuous⟩ y x hxy
  have ha' : ∀ z, q (a z) = p z := congrFun ha
  have hb' : ∀ z, p (b z) = q z := congrFun hb
  have hba : b.comp a = ContinuousMap.id _ :=
    (hpc.existsUnique_continuousMap_lifts ⟨p, hpc.continuous⟩ x x rfl).unique
      ⟨by simp [hax, hby], funext fun z => by simp [ha', hb']⟩ ⟨rfl, rfl⟩
  have hab : a.comp b = ContinuousMap.id _ :=
    (hqc.existsUnique_continuousMap_lifts ⟨q, hqc.continuous⟩ y y rfl).unique
      ⟨by simp [hax, hby], funext fun z => by simp [ha', hb']⟩ ⟨rfl, rfl⟩
  have has : ContMDiff (𝓡 n) (𝓡 n) ∞ a :=
    contMDiff_of_comp a.continuous hqd (by rw [ha]; exact hpd.contMDiff)
  have hbs : ContMDiff (𝓡 n) (𝓡 n) ∞ b :=
    contMDiff_of_comp b.continuous hpd (by rw [hb]; exact hqd.contMDiff)
  refine ⟨⟨⟨a, b, DFunLike.congr_fun hba, DFunLike.congr_fun hab⟩, has, hbs⟩, ha', hax, ?_⟩
  intro z v w
  have hd : mfderiv (𝓡 n) (𝓡 n) p z =
      (mfderiv (𝓡 n) (𝓡 n) q (a z)).comp (mfderiv (𝓡 n) (𝓡 n) a z) := by
    rw [← mfderiv_comp z (hqd.mdifferentiable (by simp) _) (has.mdifferentiable (by simp) z), ha]
    rfl
  have h := hpm z v w
  rw [hd] at h
  rw [← h, ← hqm]
  have key : ∀ {m m' : M} (_ : m = m') (u u' : EuclideanSpace ℝ (Fin n)),
      g.inner m u u' = g.inner m' u u' := by
    rintro m _ rfl u u'
    rfl
  exact key (ha' z) _ _

end Published.Hyperbolic
