/-
Oriented Euclidean bundles of rank three with connection over manifolds, and their pull-backs.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.LinearAlgebra.Orientation

/-!
# SO(3) connections on vector bundles

An oriented vector bundle of rank three over a manifold with an `SO(3)` connection is a vector
bundle with a metric, an orientation and a covariant derivative which preserves the metric.  Here
are these data, in terms of the vector bundles and covariant derivatives of Mathlib, and their
pull-backs.

## Main definitions

* `InstantonWeb.SO3Connection`: oriented bundles of rank three with an `SO(3)` connection.
* `InstantonWeb.SO3Connection.IsPullback`: pull-backs along smooth maps.

## Main results

* `InstantonWeb.SO3Connection.PullsBackAt.of_frame`: it is enough to look at a frame.
* `InstantonWeb.SO3Connection.PullsBackAt.comp`, `InstantonWeb.SO3Connection.PullsBackAt.factor`:
  composites, and the universal property.
* `InstantonWeb.SO3Connection.PullsBackAt.descend`: maps of bundles may be tested on a pull-back
  along a local diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace InstantonWeb

/-- The standard orientation of Euclidean three-space. -/
def standardOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- An oriented vector bundle of rank three over the manifold `N` with an `SO(3)` connection: a
smooth vector bundle with a smooth metric, an orientation of the fibres for which there are smooth
positive orthonormal frames near each point, and a smooth covariant derivative which preserves the
metric. -/
structure SO3Connection {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) (N : Type*) [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] where
  /-- The fibres. -/
  Fibre : N → Type
  /-- They are normed. -/
  [normed : ∀ p, NormedAddCommGroup (Fibre p)]
  /-- They are Euclidean. -/
  [innerProduct : ∀ p, InnerProductSpace ℝ (Fibre p)]
  /-- The topology of the total space. -/
  [topology : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) Fibre)]
  /-- The fibres form a bundle. -/
  [fiberBundle : FiberBundle (EuclideanSpace ℝ (Fin 3)) Fibre]
  /-- It is a vector bundle. -/
  [vectorBundle : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) Fibre]
  /-- It is smooth. -/
  [smooth : ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 3)) Fibre J]
  /-- The metric is smooth. -/
  [riemannian : IsContMDiffRiemannianBundle J ∞ (EuclideanSpace ℝ (Fin 3)) Fibre]
  /-- The orientation of the fibres. -/
  orientation : ∀ p, Orientation ℝ (Fibre p) (Fin 3)
  /-- There are smooth positive orthonormal frames. -/
  exists_frame : ∀ p, ∃ e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Fibre q, ∀ᶠ q in 𝓝 p,
    (∀ u, ContMDiffAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q (e q u)) q) ∧
      Orientation.map (Fin 3) (e q).toLinearEquiv standardOrientation = orientation q
  /-- The connection. -/
  cov : CovariantDerivative J (EuclideanSpace ℝ (Fin 3)) Fibre
  /-- It is smooth. -/
  contMDiff_cov : cov.ContMDiffCovariantDerivative ∞
  /-- It preserves the metric. -/
  isMetricCompatible : cov.IsMetricCompatible

namespace SO3Connection

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  [IsManifold J' ∞ N'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J'' : ModelWithCorners ℝ E'' H''} {N'' : Type*} [TopologicalSpace N''] [ChartedSpace H'' N'']
  [IsManifold J'' ∞ N'']

section Instances

variable (V : SO3Connection J N)

/-- The fibres are normed. -/
instance (p : N) : NormedAddCommGroup (V.Fibre p) := V.normed p

/-- The fibres are Euclidean. -/
instance (p : N) : InnerProductSpace ℝ (V.Fibre p) := V.innerProduct p

/-- The topology of the total space. -/
instance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) V.Fibre) := V.topology

/-- The fibres form a bundle. -/
instance : FiberBundle (EuclideanSpace ℝ (Fin 3)) V.Fibre := V.fiberBundle

/-- It is a vector bundle. -/
instance : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) V.Fibre := V.vectorBundle

/-- It is smooth. -/
instance : ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 3)) V.Fibre J := V.smooth

/-- The metric is smooth. -/
instance : IsContMDiffRiemannianBundle J ∞ (EuclideanSpace ℝ (Fin 3)) V.Fibre := V.riemannian

end Instances

/-- The section `σ` is smooth at the point `p`. -/
def SmoothAt (V : SO3Connection J N) (σ : ∀ p, V.Fibre p) (p : N) : Prop :=
  ContMDiffAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun q => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q (σ q)) p

/-- At the point `x` the bundle `W` with its connection is the pull-back of `V` along `f`, through
the isometries `Φ` of the fibres: a section `σ` of `V` which is smooth at `f x` pulls back to a
section of `W` which is smooth at `x`, and its derivative along `v` is the one of `σ` along the
image of `v`. -/
def PullsBackAt (W : SO3Connection J' N') (V : SO3Connection J N) (f : N' → N)
    (Φ : ∀ x, W.Fibre x ≃ₗᵢ[ℝ] V.Fibre (f x)) (x : N') : Prop :=
  ∀ σ, V.SmoothAt σ (f x) → W.SmoothAt (fun y => (Φ y).symm (σ (f y))) x ∧
    ∀ v, Φ x (W.cov (fun y => (Φ y).symm (σ (f y))) x v) = V.cov σ (f x) (mfderiv J' J f x v)

/-- The bundle `W` with its connection is the pull-back of `V` along the smooth map `f`, through the
isometries `Φ` of the fibres, which preserve the orientations. -/
structure IsPullback (W : SO3Connection J' N') (V : SO3Connection J N) (f : N' → N)
    (Φ : ∀ x, W.Fibre x ≃ₗᵢ[ℝ] V.Fibre (f x)) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff J' J ∞ f
  /-- The isometries preserve the orientations. -/
  map_orientation : ∀ x,
    Orientation.map (Fin 3) (Φ x).toLinearEquiv (W.orientation x) = V.orientation (f x)
  /-- Sections and their derivatives pull back. -/
  pullsBackAt : ∀ x, W.PullsBackAt V f Φ x

/-- A vector of Euclidean space by its coordinates. -/
theorem eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ k, u k • EuclideanSpace.single k (1 : ℝ) := by
  simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm

section Frame

variable {V : SO3Connection J N} {e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q} {p : N}
  {c : N → EuclideanSpace ℝ (Fin 3)}
  {σ τ : ∀ q, V.Fibre q}

/-- A smooth section is differentiable. -/
theorem SmoothAt.mdifferentiableAt (h : V.SmoothAt σ p) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun q => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q (σ q)) p :=
  ContMDiffAt.mdifferentiableAt h (by simp)

/-- A combination of the vectors of a frame. -/
theorem apply_eq_sum (e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q) (q : N)
    (u : EuclideanSpace ℝ (Fin 3)) :
    e q u = ∑ k, u k • e q (EuclideanSpace.single k (1 : ℝ)) := by
  conv_lhs => rw [eq_sum_single u, map_sum]
  simp

/-- A section with smooth coordinates in a smooth frame is smooth. -/
theorem SmoothAt.frame_apply (he : ∀ u, V.SmoothAt (fun q => e q u) p)
    (hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c p) :
    V.SmoothAt (fun q => e q (c q)) p := by
  have h (k : Fin 3) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun q => c q k) p :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.contMDiffAt.comp p hc
  refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.sum_section (s := Finset.univ)
    (t := fun (k : Fin 3) q => c q k • e q (EuclideanSpace.single k (1 : ℝ)))
    fun k _ => (h k).smul_section (he (EuclideanSpace.single k 1)))
    (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q) (apply_eq_sum e q (c q))

/-- A smooth section has smooth coordinates in a smooth frame. -/
theorem SmoothAt.coordinates (he : ∀ u, V.SmoothAt (fun q => e q u) p) (hσ : V.SmoothAt σ p) :
    ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q => (e q).symm (σ q)) p := by
  have h (k : Fin 3) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun q => (e q).symm (σ q) k) p := by
    refine (ContMDiffAt.inner_bundle (he (EuclideanSpace.single k 1)) hσ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => ?_)
    have h2 := (e q).inner_map_map (EuclideanSpace.single k (1 : ℝ)) ((e q).symm (σ q))
    rw [LinearIsometryEquiv.apply_symm_apply] at h2
    refine Eq.trans ?_ h2.symm
    simp [EuclideanSpace.inner_single_left]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp p
    (contMDiffAt_pi_space.2 h)

/-- The derivative of a sum. -/
theorem cov_add (hσ : V.SmoothAt σ p) (hτ : V.SmoothAt τ p) (v : TangentSpace J p) :
    V.cov (σ + τ) p v = V.cov σ p v + V.cov τ p v :=
  DFunLike.congr_fun (V.cov.isCovariantDerivativeOnUniv.add hσ.mdifferentiableAt
    hτ.mdifferentiableAt) v

/-- The Leibniz rule. -/
theorem cov_smul {g : N → ℝ} (hg : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ g p) (hσ : V.SmoothAt σ p)
    (v : TangentSpace J p) : V.cov (g • σ) p v = g p • V.cov σ p v + mvfderiv J g p v • σ p :=
  DFunLike.congr_fun (V.cov.isCovariantDerivativeOnUniv.leibniz hσ.mdifferentiableAt
    (hg.mdifferentiableAt (by simp))) v

/-- The derivative of a multiple. -/
theorem cov_const_smul (a : ℝ) (hσ : V.SmoothAt σ p) (v : TangentSpace J p) :
    V.cov (a • σ) p v = a • V.cov σ p v :=
  DFunLike.congr_fun (V.cov.isCovariantDerivativeOnUniv.smul_const a hσ.mdifferentiableAt) v

omit [IsManifold J ∞ N] in
/-- The derivative of a coordinate. -/
theorem mvfderiv_coordinate (hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c p)
    (v : TangentSpace J p) (k : Fin 3) : mvfderiv J (fun q => c q k) p v = mvfderiv J c p v k :=
  DFunLike.congr_fun ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasMFDerivAt.comp p
    (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

/-- The derivative of a section by its coordinates in a frame. -/
theorem cov_frame_apply (he : ∀ u, V.SmoothAt (fun q => e q u) p)
    (hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c p) (v : TangentSpace J p) :
    V.cov (fun q => e q (c q)) p v =
      e p (mvfderiv J c p v) + V.cov (fun q => e q (c p)) p v := by
  let s (k : Fin 3) : ∀ q, V.Fibre q := fun q => e q (EuclideanSpace.single k (1 : ℝ))
  have hs (k : Fin 3) : V.SmoothAt (s k) p := he _
  have hg (k : Fin 3) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun q => c q k) p :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.contMDiffAt.comp p hc
  have hgs (k : Fin 3) : V.SmoothAt ((fun q => c q k) • s k) p := (hg k).smul_section (hs k)
  have has (k : Fin 3) : V.SmoothAt (c p k • s k) p := ContMDiffAt.const_smul_section (hs k)
  have h1 : (fun q => e q (c q)) =
      (fun q => c q 0) • s 0 + (fun q => c q 1) • s 1 + (fun q => c q 2) • s 2 :=
    funext fun q => (apply_eq_sum e q (c q)).trans (Fin.sum_univ_three _)
  have h2 : (fun q => e q (c p)) = c p 0 • s 0 + c p 1 • s 1 + c p 2 • s 2 :=
    funext fun q => (apply_eq_sum e q (c p)).trans (Fin.sum_univ_three _)
  have h3 : e p (mvfderiv J c p v) = mvfderiv J (fun q => c q 0) p v • s 0 p +
      mvfderiv J (fun q => c q 1) p v • s 1 p + mvfderiv J (fun q => c q 2) p v • s 2 p := by
    rw [mvfderiv_coordinate hc, mvfderiv_coordinate hc, mvfderiv_coordinate hc]
    exact (apply_eq_sum e p _).trans (Fin.sum_univ_three _)
  rw [h1, h2, h3, cov_add (ContMDiffAt.add_section (hgs 0) (hgs 1)) (hgs 2),
    cov_add (hgs 0) (hgs 1), cov_add (ContMDiffAt.add_section (has 0) (has 1)) (has 2),
    cov_add (has 0) (has 1), cov_smul (hg 0) (hs 0), cov_smul (hg 1) (hs 1),
    cov_smul (hg 2) (hs 2), cov_const_smul _ (hs 0), cov_const_smul _ (hs 1),
    cov_const_smul _ (hs 2)]
  abel

variable (V) in
/-- Near each point there is a smooth frame. -/
theorem exists_smooth_frame (p : N) :
    ∃ e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q, ∀ u, V.SmoothAt (fun q => e q u) p := by
  obtain ⟨e, he⟩ := V.exists_frame p
  exact ⟨e, he.self_of_nhds.1⟩

end Frame

section Pullback

variable {W : SO3Connection J' N'} {V : SO3Connection J N} {f : N' → N}
  {Φ : ∀ x, W.Fibre x ≃ₗᵢ[ℝ] V.Fibre (f x)} {x : N'}

omit [IsManifold J ∞ N] [IsManifold J' ∞ N'] in
/-- The chain rule. -/
theorem mvfderiv_comp_apply {c : N → EuclideanSpace ℝ (Fin 3)}
    (hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c (f x))
    (hf : ContMDiffAt J' J ∞ f x) (v : TangentSpace J' x) :
    mvfderiv J' (fun y => c (f y)) x v = mvfderiv J c (f x) (mfderiv J' J f x v) :=
  DFunLike.congr_fun ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

omit [IsManifold J ∞ N] [IsManifold J' ∞ N'] [IsManifold J'' ∞ N''] in
/-- The chain rule for maps of manifolds. -/
theorem mfderiv_comp_apply' {g : N'' → N'} {z : N''} (hf : ContMDiffAt J' J ∞ f (g z))
    (hg : ContMDiffAt J'' J' ∞ g z) (v : TangentSpace J'' z) :
    mfderiv J'' J (fun y => f (g y)) z v = mfderiv J' J f (g z) (mfderiv J'' J' g z v) :=
  DFunLike.congr_fun ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

/-- It is enough to look at a smooth frame. -/
theorem PullsBackAt.of_frame (hf : ContMDiffAt J' J ∞ f x)
    {e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q}
    (he : ∀ u, V.SmoothAt (fun q => e q u) (f x))
    (h : ∀ u, W.SmoothAt (fun y => (Φ y).symm (e (f y) u)) x ∧
      ∀ v, Φ x (W.cov (fun y => (Φ y).symm (e (f y) u)) x v) =
        V.cov (fun q => e q u) (f x) (mfderiv J' J f x v)) : W.PullsBackAt V f Φ x := by
  intro σ hσ
  let c : N → EuclideanSpace ℝ (Fin 3) := fun q => (e q).symm (σ q)
  let ε : ∀ y, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre y := fun y => (e (f y)).trans (Φ y).symm
  have hε (u : EuclideanSpace ℝ (Fin 3)) : W.SmoothAt (fun y => ε y u) x := (h u).1
  have hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c (f x) := hσ.coordinates he
  have hcf : ContMDiffAt J' 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => c (f y)) x := hc.comp x hf
  have h1 : (fun y => (Φ y).symm (σ (f y))) = fun y => ε y (c (f y)) :=
    funext fun y => congrArg (Φ y).symm ((e (f y)).apply_symm_apply (σ (f y))).symm
  have h2 : σ = fun q => e q (c q) := funext fun q => ((e q).apply_symm_apply (σ q)).symm
  refine ⟨h1 ▸ SmoothAt.frame_apply hε hcf, fun v => ?_⟩
  have h3 : Φ x (W.cov (fun y => ε y (c (f x))) x v) =
      V.cov (fun q => e q (c (f x))) (f x) (mfderiv J' J f x v) := (h (c (f x))).2 v
  rw [h1, cov_frame_apply hε hcf, map_add, h3, mvfderiv_comp_apply hc hf]
  conv_rhs => rw [h2, cov_frame_apply he hc]
  exact congrArg (· + _) ((Φ x).apply_symm_apply _)

section Composite

variable {X : SO3Connection J'' N''} {g : N'' → N'} {k : N'' → N}
  {G : ∀ z, X.Fibre z ≃ₗᵢ[ℝ] W.Fibre (g z)} {Ψ : ∀ z, X.Fibre z ≃ₗᵢ[ℝ] V.Fibre (k z)} {z : N''}

/-- A pull-back of a pull-back is a pull-back. -/
theorem PullsBackAt.comp (h : W.PullsBackAt V f Φ (g z)) (h' : X.PullsBackAt W g G z)
    (hf : ContMDiffAt J' J ∞ f (g z)) (hg : ContMDiffAt J'' J' ∞ g z)
    (hG : ∀ z u, TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f (g z)) (Φ (g z) (G z u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (k z) (Ψ z u)) :
    X.PullsBackAt V k Ψ z := by
  obtain rfl : k = fun z => f (g z) :=
    funext fun z => (congrArg TotalSpace.proj (hG z 0)).symm
  obtain rfl : Ψ = fun z => (G z).trans (Φ (g z)) :=
    funext fun z => LinearIsometryEquiv.ext fun u => by simpa using (hG z u).symm
  intro σ hσ
  obtain ⟨h1, h2⟩ := h σ hσ
  obtain ⟨h3, h4⟩ := h' _ h1
  refine ⟨h3, fun v => ?_⟩
  have h5 := congrArg (Φ (g z)) (h4 v)
  rw [h2] at h5
  exact h5.trans (congrArg (V.cov σ (f (g z))) (mfderiv_comp_apply' hf hg v).symm)

/-- **The universal property of pull-backs.**  A pull-back of `V` along a map through `N'` is a
pull-back of the pull-back of `V` to `N'`. -/
theorem PullsBackAt.factor (h : W.PullsBackAt V f Φ (g z)) (h' : X.PullsBackAt V k Ψ z)
    (hf : ContMDiffAt J' J ∞ f (g z)) (hg : ContMDiffAt J'' J' ∞ g z)
    (hG : ∀ z u, TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (f (g z)) (Φ (g z) (G z u)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (k z) (Ψ z u)) :
    X.PullsBackAt W g G z := by
  obtain rfl : k = fun z => f (g z) :=
    funext fun z => (congrArg TotalSpace.proj (hG z 0)).symm
  have hG' : ∀ z u, Φ (g z) (G z u) = Ψ z u := fun z u => by simpa using hG z u
  obtain ⟨e, he⟩ := V.exists_smooth_frame (f (g z))
  let ε : ∀ y, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre y := fun y => (e (f y)).trans (Φ y).symm
  refine PullsBackAt.of_frame hg (e := ε) (fun u => (h _ (he u)).1) fun u => ?_
  have h1 : (fun y => (G y).symm (ε (g y) u)) = fun y => (Ψ y).symm (e (f (g y)) u) := by
    funext y
    refine (Ψ y).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, ← hG', LinearIsometryEquiv.apply_symm_apply]
    exact (Φ (g y)).apply_symm_apply _
  rw [h1]
  refine ⟨(h' _ (he u)).1, fun v => (Φ (g z)).injective ?_⟩
  rw [hG', (h' _ (he u)).2 v, mfderiv_comp_apply' hf hg]
  exact ((h _ (he u)).2 _).symm

end Composite

/-- **Descent.**  A map `F` of bundles over `N` respects the connections at a point if it does so
after the pull-back along a map `f` which has a smooth inverse near the point. -/
theorem PullsBackAt.descend {V' : SO3Connection J N} {F : ∀ p, V.Fibre p ≃ₗᵢ[ℝ] V'.Fibre p}
    {Ψ : ∀ x, W.Fibre x ≃ₗᵢ[ℝ] V'.Fibre (f x)} (h : W.PullsBackAt V f Φ x)
    (h' : W.PullsBackAt V' f Ψ x) (hF : ∀ x u, F (f x) (Φ x u) = Ψ x u)
    (hf : ContMDiffAt J' J ∞ f x) {g : N → N'} (hg : ContMDiffAt J J' ∞ g (f x))
    (hgx : g (f x) = x) (hfg : ∀ᶠ q in 𝓝 (f x), f (g q) = q) :
    V.PullsBackAt V' id F (f x) := by
  intro σ (hσ : V'.SmoothAt σ (f x))
  obtain ⟨e, he⟩ := V.exists_smooth_frame (f x)
  let ε : ∀ y, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W.Fibre y := fun y => (e (f y)).trans (Φ y).symm
  have hε (u : EuclideanSpace ℝ (Fin 3)) : W.SmoothAt (fun y => ε y u) x := (h _ (he u)).1
  let c : N → EuclideanSpace ℝ (Fin 3) := fun q => (e q).symm ((F q).symm (σ q))
  have h1 : (fun y => c (f y)) = fun y => (ε y).symm ((Ψ y).symm (σ (f y))) := by
    funext y
    refine (ε y).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    refine (Ψ y).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, ← hF]
    simp only [ε, c, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  have hcf : ContMDiffAt J' 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => c (f y)) x := by
    rw [h1]
    exact (h' σ hσ).1.coordinates hε
  have hc : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ c (f x) := by
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun q => c (f (g q))) ?_ ?_
    · exact ContMDiffAt.comp (I' := J') (f x) (g := fun y => c (f y)) (hgx.symm ▸ hcf) hg
    · filter_upwards [hfg] with q hq
      rw [hq]
  have h2 : (fun q => (F q).symm (σ q)) = fun q => e q (c q) :=
    funext fun q => ((e q).apply_symm_apply _).symm
  refine ⟨?_, fun w => ?_⟩
  · show V.SmoothAt (fun q => (F q).symm (σ q)) (f x)
    rw [h2]
    exact SmoothAt.frame_apply he hc
  · obtain ⟨v, rfl⟩ : ∃ v : TangentSpace J' x, mfderiv J' J f x v = w := by
      have h3 := (hasMFDerivAt_id (I := J) (f x)).congr_of_eventuallyEq hfg
      have h4 := HasMFDerivAt.comp (f x)
        ((show ContMDiffAt J' J ∞ f (g (f x)) by rw [hgx]; exact hf).mdifferentiableAt
          (by simp)).hasMFDerivAt (hg.mdifferentiableAt (by simp)).hasMFDerivAt
      have h5 : ∀ y, y = x → ∀ v : TangentSpace J' y,
          ∃ v' : TangentSpace J' x, mfderiv J' J f x v' = mfderiv J' J f y v := by
        rintro y rfl v
        exact ⟨v, rfl⟩
      obtain ⟨v, hv⟩ := h5 _ hgx (mfderiv J J' g (f x) w)
      exact ⟨v, hv.trans (DFunLike.congr_fun (hasMFDerivAt_unique h4 h3) w)⟩
    have h3 : (fun y => (Ψ y).symm (σ (f y))) = fun y => ε y (c (f y)) := by
      funext y
      rw [show c (f y) = _ from congrFun h1 y, LinearIsometryEquiv.apply_symm_apply]
    have h4 := (h' σ hσ).2 v
    have h6 : Φ x (W.cov (fun q => ε q (c (f x))) x v) =
      V.cov (fun q => e q (c (f x))) (f x) (mfderiv J' J f x v) := (h _ (he (c (f x)))).2 v
    rw [h3, cov_frame_apply hε hcf, ← hF, map_add, h6, mvfderiv_comp_apply hc hf] at h4
    have h5 := cov_frame_apply he hc (mfderiv J' J f x v)
    rw [← h2] at h5
    refine (congrArg (F (f x)) h5).trans (Eq.trans ?_ (h4.trans ?_))
    · exact congrArg (fun a => F (f x) (a + _)) ((Φ x).apply_symm_apply _).symm
    · exact congrArg (V'.cov σ (f x)) (DFunLike.congr_fun (mfderiv_id (I := J) (x := f x)) _).symm

end Pullback

end SO3Connection

end InstantonWeb

end
