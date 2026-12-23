/-
Two parametrisations of one ball of a lasagna filling.
-/
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Two parametrisations of one ball

The balls of a lasagna filling are parametrised by the unit ball of `ℝ⁴`.  Two parametrisations of
one ball differ on the sphere by an orientation-preserving diffeomorphism of `S³`, and this
diffeomorphism carries the link in which a surface crosses the sphere, read in one parametrisation,
to the same link read in the other.

## Main results

* `FurtherNotions.LasagnaBalls.preservesAt_sphere_of_mapsTo`: the sphere as oriented boundary of the
  unit ball.
* `FurtherNotions.LasagnaBalls.exists_diffeomorph`: the change of parametrisation on the sphere.
* `FurtherNotions.LasagnaBalls.mem_tangents`, `FurtherNotions.LasagnaBalls.mem_framing`: the surface
  determines the link in which it crosses the sphere of a ball.
* `FurtherNotions.LasagnaBalls.isMappedTo`: the change of parametrisation carries link to link.
* `FurtherNotions.LasagnaBalls.exists_isCarriedTo_id`: fillings with the same surface and the same balls
  differ by a numbering and by changes of parametrisation.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Metric Filter

noncomputable section

namespace FurtherNotions.LasagnaBalls

universe u

open Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Outward stays outward.**  A map that keeps the closed unit ball and sends a point of the
sphere to the sphere, with surjective differential there, turns outward vectors outward. -/
theorem inner_fderiv_pos_of_mapsTo {T : E4 → E4} {p : E4} (hT : DifferentiableAt ℝ T p)
    (hb : Surjective (fderiv ℝ T p)) (hball : MapsTo T (closedBall 0 1) (closedBall 0 1))
    (hp : ‖p‖ = 1) (hTp : ‖T p‖ = 1) {a : E4} (ha : 0 < inner ℝ a p) :
    0 < inner ℝ (fderiv ℝ T p a) (T p) := by
  have hnn : ∀ w : E4, 0 < inner ℝ w p → 0 ≤ inner ℝ (fderiv ℝ T p w) (T p) := by
    intro w hw
    have hmax : IsLocalMaxOn (fun y => inner ℝ (T p) (T y)) (closedBall 0 1) p :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by
        show inner ℝ (T p) (T y) ≤ inner ℝ (T p) (T p)
        rw [real_inner_self_eq_norm_sq, hTp, one_pow]
        exact (real_inner_le_norm _ _).trans (by
          rw [hTp, one_mul]
          exact mem_closedBall_zero_iff.1 (hball hy))
    have hd : HasFDerivWithinAt (fun y => inner ℝ (T p) (T y))
        ((innerSL ℝ (T p)).comp (fderiv ℝ T p)) (closedBall 0 1) p :=
      ((innerSL ℝ (T p)).hasFDerivAt.comp p hT.hasFDerivAt).hasFDerivWithinAt
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    have hwn : 0 < ‖w‖ ^ 2 := by positivity
    set t : ℝ := inner ℝ w p / ‖w‖ ^ 2 with ht
    have ht0 : 0 < t := div_pos hw hwn
    have hcone : -(t • w) ∈ posTangentConeAt (closedBall (0 : E4) 1) p := by
      refine mem_posTangentConeAt_of_segment_subset
        ((convex_closedBall _ _).segment_subset (mem_closedBall_zero_iff.2 hp.le) ?_)
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← sub_eq_add_neg,
        norm_sub_sq_real, hp, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm]
      have : t * ‖w‖ ^ 2 = inner ℝ w p := by rw [ht]; field_simp
      nlinarith
    have h := hmax.hasFDerivWithinAt_nonpos hd hcone
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_neg, map_smul,
      smul_eq_mul] at h
    rw [real_inner_comm]
    nlinarith
  obtain ⟨w, hw⟩ := hb (T p)
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < inner ℝ (a - ε • w) p := by
    have hc : Tendsto (fun ε : ℝ => inner ℝ (a - ε • w) p) (𝓝[>] 0) (𝓝 (inner ℝ a p)) := by
      have : Continuous fun ε : ℝ => inner ℝ (a - ε • w) p := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((hc.eventually_const_lt ha).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have h := hnn _ hεa
  rw [map_sub, map_smul, hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hTp] at h
  linarith

/-- **The boundary orientation.**  Let a map of `ℝ⁴` keep the closed unit ball and preserve
orientation at a point of the sphere.  Its restriction to the sphere preserves orientation there. -/
theorem preservesAt_sphere_of_mapsTo {T : E4 → E4} {g : S3 → S3} {x : S3}
    (hT : DifferentiableAt ℝ T x) (hball : MapsTo T (closedBall 0 1) (closedBall 0 1))
    (ho : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) T x)
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g x) (hgT : ∀ y, (g y : E4) = T y) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) g x := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set D : E4 →L[ℝ] E4 := fderiv ℝ T x
  have hxn : ‖(x : E4)‖ = 1 := norm_eq_of_mem_sphere x
  have hTn : ‖T x‖ = 1 := hgT x ▸ norm_eq_of_mem_sphere (g x)
  have hdet : 0 < LinearMap.det (D : E4 →ₗ[ℝ] E4) := by
    have h := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 ho
    have h1 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp (D : E4 →ₗ[ℝ] E4)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [Basis.det_self, mul_one] at h1
    rw [← h1]
    convert h using 2
    funext j
    simp [D]
  let D' : E4 ≃ₗ[ℝ] E4 := LinearMap.equivOfDetNeZero (D : E4 →ₗ[ℝ] E4) hdet.ne'
  have hD' : ∀ v, D (D'.symm v) = v := D'.apply_symm_apply
  -- the preimage of the outward normal is outward
  have hout : 0 < inner ℝ (x : E4) (D'.symm (T x)) := by
    by_contra hle
    have hc : Tendsto (fun ε : ℝ => inner ℝ (D (ε • (x : E4) - D'.symm (T x))) (T x)) (𝓝[>] 0)
        (𝓝 (-1)) := by
      have h1 : Continuous fun ε : ℝ => inner ℝ (D (ε • (x : E4) - D'.symm (T x))) (T x) := by
        fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_smul, zero_sub, map_neg, hD', inner_neg_left, real_inner_self_eq_norm_sq, hTn,
        one_pow] at h2
    obtain ⟨ε, h1, h2⟩ := ((hc.eventually_lt_const (by norm_num : (-1 : ℝ) < 0)).and
      self_mem_nhdsWithin).exists
    refine h1.not_ge (inner_fderiv_pos_of_mapsTo hT (fun v => ⟨_, hD' v⟩) hball hxn hTn ?_).le
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxn,
      real_inner_comm]
    have : (0 : ℝ) < ε := h2
    linarith [not_lt.1 hle]
  set f : Dual ℝ E4 := (innerSL ℝ (x : E4)).toLinearMap
  set M : E4 →ₗ[ℝ] E4 :=
    (D : E4 →ₗ[ℝ] E4) ∘ₗ LinearMap.transvection f (D'.symm (T x) - (x : E4))
  have hMv : ∀ v, M v = D v + inner ℝ (x : E4) v • (T x - D x) := fun v => by
    simp [M, f, LinearMap.transvection.apply, hD']
  have hMdet : 0 < LinearMap.det M := by
    rw [LinearMap.det_comp, LinearMap.transvection.det]
    refine mul_pos hdet ?_
    simp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, hxn]
    linarith
  have hlin : ∀ v, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (g x) (mfderiv (𝓡 3) (𝓡 3) g x v) =
      M (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x v) := fun v => by
    have h1 := Manifold.mvfderiv_comp_mfderiv
      ((contMDiff_coe_sphere (m := 1) (g x)).mdifferentiableAt one_ne_zero) hg
    set u : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x v
    have hu : inner ℝ (x : E4) u = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 <| by
      rw [← range_mvfderiv_subtypeVal (n := 3) x]
      exact ⟨v, rfl⟩
    have h3 : (mfderiv (𝓡 3) 𝓘(ℝ, E4) (fun y : S3 => T y) x v : E4) = M u := by
      rw [Manifold.mfderiv_comp_coe_sphere (n := 3) T x hT, hMv, hu, zero_smul, add_zero]
      rfl
    refine (congrArg (fun L => L v) h1).symm.trans (Eq.trans ?_ h3)
    rw [show (fun y : S3 => T y) = Subtype.val ∘ g from funext fun y => (hgT y).symm]
    rfl
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) g x) := fun v w h => by
    have h1 := hlin v
    rw [h, hlin w] at h1
    exact injective_mvfderiv_subtypeVal_sphere x
      ((LinearMap.equivOfDetNeZero M hMdet.ne').injective h1.symm)
  let Df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) g x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveEndo (Df : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
  let A' : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (g x) := A₀
  refine ⟨A', fun v => rfl, (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_⟩
  refine (Manifold.map_sphereOrientation_eq_iff 3 x (g x) A' M ?_ hlin).2 hMdet
  rw [hMv, real_inner_self_eq_norm_sq, hxn, hgT]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- The points of the sphere lie in the closed ball. -/
private theorem mem_ball (p : S3) : (p : E4) ∈ closedBall (0 : E4) 1 :=
  sphere_subset_closedBall p.2

/-- The parametrisation of the sphere of a ball is injective. -/
private theorem injective_sphereMap (b : Ball o) : Injective b.sphereMap := fun p q e => by
  obtain ⟨U, -, hcU, -, hi, -, -⟩ := b.exists_open'
  exact Subtype.ext (hi (hcU (mem_ball p)) (hcU (mem_ball q)) e)

/-- The differential of a ball is injective. -/
private theorem injective_mfderiv (b : Ball o) (q : S3) :
    Injective (mfderiv (𝓡 4) I b.toFun q) := by
  obtain ⟨U, -, hcU, -, -, hbo, -⟩ := b.exists_open'
  obtain ⟨A, hA, -⟩ := hbo q (hcU (mem_ball q))
  exact fun x y hxy => A.injective (((hA x).trans hxy).trans (hA y).symm)

section Surface

variable [T2Space W]

/-- Two positive bases of a surface at one point differ by a positive determinant. -/
theorem exists_combination (S : Surface I W) {x : W} {a v a' v' : TangentSpace I x}
    (h : ((⟨x, a⟩ : TangentBundle I W), (⟨x, v⟩ : TangentBundle I W)) ∈ S.frames)
    (h' : ((⟨x, a'⟩ : TangentBundle I W), (⟨x, v'⟩ : TangentBundle I W)) ∈ S.frames) :
    ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧ a' = α • a + β • v ∧ v' = γ • a + δ • v := by
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, -, hι, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at h h'
  obtain ⟨s, e, he, hs⟩ := h
  obtain ⟨s', e', he', hs'⟩ := h'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
  obtain ⟨h1', h2'⟩ := Prod.ext_iff.1 hs'
  obtain rfl : x = ι s := congrArg Bundle.TotalSpace.proj h1
  obtain rfl : s = s' := hι (congrArg Bundle.TotalSpace.proj h1')
  have e1 : a = mfderiv (𝓡∂ 2) I ι s (e 0) := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h1).2
  have e2 : v = mfderiv (𝓡∂ 2) I ι s (e 1) := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h2).2
  have e1' := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h1').2
  have e2' := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h2').2
  have hsum : ∀ j, mfderiv (𝓡∂ 2) I ι s (e' j) =
      e.repr (e' j) 0 • mfderiv (𝓡∂ 2) I ι s (e 0) +
        e.repr (e' j) 1 • mfderiv (𝓡∂ 2) I ι s (e 1) := fun j => by
    conv_lhs => rw [← e.sum_repr (e' j), Fin.sum_univ_two, map_add, map_smul, map_smul]
  refine ⟨e.repr (e' 0) 0, e.repr (e' 0) 1, e.repr (e' 1) 0, e.repr (e' 1) 1, ?_,
    e1'.trans ((hsum 0).trans ?_), e2'.trans ((hsum 1).trans ?_)⟩
  · have hdet := (e.orientation_eq_iff_det_pos e').1 (he.trans he'.symm)
    rw [Basis.det_apply, Matrix.det_fin_two] at hdet
    simp only [Basis.toMatrix_apply] at hdet
    linarith
  · rw [← e1, ← e2]
  · rw [← e1, ← e2]

variable {S : Surface I W} {b : Ball o} {K : SphereLink}

/-- **The link is where the surface crosses.**  A tangent vector of the sphere which, after the
image of an outward vector, completes a positive basis of the surface has the direction of the link
along which the surface crosses the sphere. -/
theorem mem_tangents (h : S.Crosses b K) {w : TangentBundle (𝓡 3) S3} {a : E4}
    (ha : 0 < inner ℝ a (w.proj : E4))
    (hw : ((⟨b.toFun w.proj, mfderiv (𝓡 4) I b.toFun w.proj a⟩ : TangentBundle I W),
      tangentMap (𝓡 3) I b.sphereMap w) ∈ S.frames) : w ∈ K.tangents := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmem : b.sphereMap w.proj ∈ b.sphereMap '' K.carrier :=
    h.1 ▸ ⟨(S.proj_mem_carrier_of_mem_frames hw).2, mem_range_self _⟩
  obtain ⟨q, ⟨v, hv, rfl⟩, hq⟩ := hmem
  obtain ⟨p, w⟩ := w
  obtain ⟨q, v⟩ := v
  obtain rfl : q = p := injective_sphereMap b hq
  obtain ⟨a', ha', hv'⟩ := h.2.1 _ hv
  -- both bases read in `ℝ⁴`
  let D : E4 →L[ℝ] E := mfderiv (𝓡 4) I b.toFun q
  have hD : Injective D := injective_mfderiv b q
  let ν : TangentSpace (𝓡 3) q → E4 := fun u => mvfderiv (𝓡 3) (Subtype.val : S3 → E4) q u
  have hν : ∀ u, (mfderiv (𝓡 3) I b.sphereMap q u : E) = D (ν u) := fun u =>
    congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] E => L u)
      (mfderiv_comp q (b.mdifferentiableAt_toFun (mem_ball q))
        ((contMDiff_coe_sphere (m := ∞) q).mdifferentiableAt (by simp)))
  have hνq : ∀ u, inner ℝ (ν u) (q : E4) = 0 := fun u => by
    rw [real_inner_comm]
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    rw [← range_mvfderiv_subtypeVal (n := 3) q]
    exact ⟨u, rfl⟩
  obtain ⟨α, β, γ, δ, hdet, e1, e2⟩ := exists_combination S hv' hw
  have e1' : a = α • a' + β • ν v := hD <| by
    rw [map_add, map_smul, map_smul, ← hν]
    exact e1
  have e2' : ν w = γ • a' + δ • ν v := hD <| by
    rw [map_add, map_smul, map_smul, ← hν, ← hν]
    exact e2
  have hγ : γ = 0 := by
    have h1 := congrArg (fun z => inner ℝ z (q : E4)) e2'
    simp only [inner_add_left, real_inner_smul_left, hνq, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right ha'.ne'
  have hα : 0 < α := by
    have h1 := congrArg (fun z => inner ℝ z (q : E4)) e1'
    simp only [inner_add_left, real_inner_smul_left, hνq, mul_zero, add_zero] at h1
    exact (pos_iff_pos_of_mul_pos (h1 ▸ ha)).2 ha'
  have hδ : 0 < δ := by
    rw [hγ, mul_zero, sub_zero] at hdet
    exact (pos_iff_pos_of_mul_pos hdet).1 hα
  have hwv : w = δ • v := by
    refine injective_mvfderiv_subtypeVal_sphere q ?_
    rw [map_smul]
    rw [hγ, zero_smul, zero_add] at e2'
    exact e2'
  obtain ⟨n, C, μ, -, -, -, -, htan, -⟩ := K.exists_parametrization'
  rw [htan] at hv ⊢
  obtain ⟨i, t, c, hc, e⟩ := hv
  cases e
  exact ⟨i, t, δ * c, mul_pos hδ hc, by rw [hwv, smul_smul]⟩

/-- **The framing is that of the surface.**  A tangent vector of the sphere that goes to a framing
vector of the surface is a framing vector of the link along which the surface crosses the
sphere. -/
theorem mem_framing (h : S.Crosses b K) {w : TangentBundle (𝓡 3) S3}
    (hw : tangentMap (𝓡 3) I b.sphereMap w ∈ S.normal) : w ∈ K.framing := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hmem : b.sphereMap w.proj ∈ b.sphereMap '' K.carrier :=
    h.1 ▸ ⟨S.proj_mem_carrier_of_mem_normal hw, mem_range_self _⟩
  obtain ⟨q, hq, hqw⟩ := hmem
  obtain ⟨v, hv, rfl⟩ := K.exists_mem_framing hq
  have hv' := h.2.2 (mem_image_of_mem _ hv)
  obtain ⟨p, w⟩ := w
  obtain ⟨q, v⟩ := v
  obtain rfl : q = p := injective_sphereMap b hqw
  obtain ⟨X, _, _, _, _, _, oX, ι, μ, -, hι, -, -, hμ, -, -, -, -, hn⟩ := S.exists_parametrization'
  rw [hn] at hw hv'
  obtain ⟨s, hs⟩ := hv'
  obtain ⟨t, ht⟩ := hw
  obtain rfl : s = t := hι ((hμ s).symm.trans ((congrArg Bundle.TotalSpace.proj hs).trans
    ((congrArg Bundle.TotalSpace.proj ht).symm.trans (hμ t))))
  have hvw : (mfderiv (𝓡 3) I b.sphereMap q v : E) = mfderiv (𝓡 3) I b.sphereMap q w :=
    eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hs.symm.trans ht)).2
  have hcomp := mfderiv_comp q (b.mdifferentiableAt_toFun (mem_ball q))
    ((contMDiff_coe_sphere (n := 3) (m := ∞) q).mdifferentiableAt (by simp))
  have hD : Injective (mfderiv (𝓡 3) I b.sphereMap q) := by
    refine (Eq.symm hcomp ▸ ?_ : Injective (mfderiv (𝓡 3) I (b.toFun ∘ Subtype.val) q))
    exact (injective_mfderiv b q).comp (injective_mvfderiv_subtypeVal_sphere q)
  rwa [← hD hvw]

end Surface

/-- A manifold that holds a ball is finite-dimensional. -/
theorem finiteDimensional (b : Ball o) : FiniteDimensional ℝ E := by
  obtain ⟨U, -, hcU, -, -, hbo, -⟩ := b.exists_open'
  obtain ⟨A, -, -⟩ := hbo 0 (hcU (mem_closedBall_self zero_le_one))
  let A' : E4 ≃ₗ[ℝ] E := A
  exact A'.finiteDimensional

/-- The points of the sphere of a ball are its points off its interior. -/
theorem range_sphereMap (b : Ball o) : range b.sphereMap = b.image \ interior b.image := by
  have := finiteDimensional b
  obtain ⟨U, hU, hcU, hb, hinj, -, -⟩ := b.exists_open'
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨mem_image_of_mem _ (mem_ball p), fun hx => ?_⟩
    have hpU : (p : E4) ∈ U := hcU (mem_ball p)
    have h1 : ∀ᶠ y in 𝓝 (p : E4), y ∈ U ∧ b.toFun y ∈ b.image :=
      (hU.eventually_mem hpU).and ((hb.continuousOn.continuousAt (hU.mem_nhds hpU)).eventually
        (mem_interior_iff_mem_nhds.1 hx))
    have h2 : Tendsto (fun t : ℝ => t • (p : E4)) (𝓝[>] 1) (𝓝 (p : E4)) := by
      have : Continuous fun t : ℝ => t • (p : E4) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨htU, q, hq, hqt⟩, ht⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have ht' : (1 : ℝ) < t := ht
    have h3 := hinj (hcU hq) htU hqt
    rw [h3, mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at hq
    linarith
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    refine ⟨⟨q, ?_⟩, rfl⟩
    by_contra hne
    refine hx (interior_maximal (image_mono ball_subset_closedBall) b.isOpen_image_ball
      (mem_image_of_mem _ ?_))
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq) fun h => hne (mem_sphere_zero_iff_norm.2 h)

/-- **The change of coordinates** between two parametrisations of one ball. -/
theorem exists_transition (b b' : Ball o) (h : b'.image = b.image) :
    ∃ T : E4 → E4, MapsTo T (closedBall 0 1) (closedBall 0 1) ∧
      (∀ p ∈ closedBall (0 : E4) 1, b'.toFun ∘ T =ᶠ[𝓝 p] b.toFun) ∧
      (∀ p : S3, T p ∈ sphere (0 : E4) 1) ∧
      (∀ p ∈ closedBall (0 : E4) 1, ContDiffAt ℝ ∞ T p) ∧
      ∀ p ∈ closedBall (0 : E4) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) T p := by
  have := finiteDimensional b
  obtain ⟨U', V', f, -, hcU', hV', hVU', hf, -, hfb, -, -, hfo, -, -⟩ := b'.exists_inverse
  obtain ⟨U, hU, hcU, hb, -, hbo, -⟩ := b.exists_open'
  have hV : ∀ p ∈ closedBall (0 : E4) 1, b.toFun p ∈ V' := fun p hp => by
    obtain ⟨q, hq, e⟩ := h.superset (mem_image_of_mem b.toFun hp)
    exact hVU' ▸ ⟨q, hcU' hq, e⟩
  have hbs : ∀ p ∈ closedBall (0 : E4) 1, ContMDiffAt (𝓡 4) I ∞ b.toFun p := fun p hp =>
    hb.contMDiffAt (hU.mem_nhds (hcU hp))
  have hfs : ∀ p ∈ closedBall (0 : E4) 1, ContMDiffAt I (𝓡 4) ∞ f (b.toFun p) := fun p hp =>
    hf.contMDiffAt (hV'.mem_nhds (hV p hp))
  refine ⟨f ∘ b.toFun, fun p hp => ?_, fun p hp => ?_, fun p => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨q, hq, e⟩ := h.superset (mem_image_of_mem b.toFun hp)
    rw [comp_apply, ← e, hfb q (hcU' hq)]
    exact hq
  · filter_upwards [(hbs p hp).continuousAt.preimage_mem_nhds (hV'.mem_nhds (hV p hp))] with y hy
    obtain ⟨q, hq, e⟩ := hVU'.subset hy
    rw [comp_apply, comp_apply, ← e, hfb q hq]
  · obtain ⟨q, e⟩ : b.sphereMap p ∈ range b'.sphereMap := by
      rw [range_sphereMap b', h, ← range_sphereMap b]
      exact mem_range_self p
    have e' : b'.toFun q = b.toFun p := e
    rw [comp_apply, ← e', hfb q (hcU' (mem_ball q))]
    exact q.2
  · exact ((hfs p hp).comp p (hbs p hp)).contDiffAt
  · exact (hfo _ (hV p hp)).comp (hbo p (hcU hp)) ((hfs p hp).mdifferentiableAt (by simp))
      ((hbs p hp).mdifferentiableAt (by simp))

/-- **The change of parametrisation.**  Two parametrisations of one ball differ on the sphere by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph (b b' : Ball o) (h : b'.image = b.image) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ p, b'.sphereMap (g p) = b.sphereMap p := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have key : ∀ b b' : Ball o, b'.image = b.image → ∃ g : S3 → S3, ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
      ∀ p, b'.sphereMap (g p) = b.sphereMap p := by
    intro b b' h
    obtain ⟨T, hball, hTb, hTs, hT, ho⟩ := exists_transition b b' h
    have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p : S3 => (⟨T p, hTs p⟩ : S3) :=
      ContMDiff.codRestrict_sphere (f := fun p : S3 => T p) (fun p =>
        (hT p (mem_ball p)).contMDiffAt.comp p (contMDiff_coe_sphere p)) hTs
    exact ⟨_, hg, fun p => preservesAt_sphere_of_mapsTo
      ((hT p (mem_ball p)).differentiableAt (by simp)) hball (ho p (mem_ball p))
      ((hg p).mdifferentiableAt (by simp)) fun _ => rfl,
      fun p => (hTb p (mem_ball p)).eq_of_nhds⟩
  obtain ⟨g, hg, hgo, hgb⟩ := key b b' h
  obtain ⟨k, hk, -, hkb⟩ := key b' b h.symm
  exact ⟨{ toFun := g, invFun := k, left_inv := fun p => injective_sphereMap b (by rw [hkb, hgb])
           right_inv := fun p => injective_sphereMap b' (by rw [hgb, hkb]), contMDiff_toFun := hg
           contMDiff_invFun := hk }, hgo, hgb⟩

/-- **Links correspond.**  If a surface crosses the sphere of one ball, read in two
parametrisations, along two links, the change of parametrisation carries one link to the other. -/
theorem isMappedTo [T2Space W] {S : Surface I W} {b b' : Ball o} {K K' : SphereLink}
    (hK : S.Crosses b K) (hK' : S.Crosses b' K') (h : b'.image = b.image)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg : ∀ p, b'.sphereMap (g p) = b.sphereMap p) :
    K.IsMappedTo g K' := by
  have key : ∀ {b b' : Ball o} {K K' : SphereLink}, S.Crosses b K → S.Crosses b' K' →
      b'.image = b.image → ∀ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (∀ p, b'.sphereMap (g p) = b.sphereMap p) →
      (∀ v ∈ K.tangents, tangentMap (𝓡 3) (𝓡 3) g v ∈ K'.tangents) ∧
        ∀ v ∈ K.framing, tangentMap (𝓡 3) (𝓡 3) g v ∈ K'.framing := by
    intro b b' K K' hK hK' h g hg
    have hcomp : ∀ v, tangentMap (𝓡 3) I b'.sphereMap (tangentMap (𝓡 3) (𝓡 3) g v) =
        tangentMap (𝓡 3) I b.sphereMap v := fun v => by
      rw [← tangentMap_comp_at v (b'.mdifferentiableAt_sphereMap _)
        ((g.contMDiff _).mdifferentiableAt (by simp)), show b'.sphereMap ∘ g = b.sphereMap from
          funext hg]
    refine ⟨fun v hv => ?_, fun v hv => mem_framing hK' (hcomp v ▸ hK.2.2 (mem_image_of_mem _ hv))⟩
    obtain ⟨T, hball, hTb, hTs, hT, ho⟩ := exists_transition b b' h
    obtain ⟨a, ha, hav⟩ := hK.2.1 v hv
    have hp := mem_ball v.proj
    have hTd := (hT _ hp).differentiableAt (by simp)
    have hgT : T v.proj = g v.proj := congrArg Subtype.val (injective_sphereMap b'
      (show b'.sphereMap ⟨T v.proj, hTs v.proj⟩ = b'.sphereMap (g v.proj) from
        ((hTb _ hp).eq_of_nhds).trans (hg v.proj).symm))
    have hsurj : Surjective (fderiv ℝ T v.proj) := by
      obtain ⟨A, hA, -⟩ := ho _ hp
      intro z
      obtain ⟨y, hy⟩ := A.surjective z
      exact ⟨y, by rw [← mfderiv_eq_fderiv]; exact (hA y).symm.trans hy⟩
    refine mem_tangents hK' (a := fderiv ℝ T v.proj a) ?_ ?_
    · have h1 := inner_fderiv_pos_of_mapsTo hTd hsurj hball (norm_eq_of_mem_sphere v.proj)
        (mem_sphere_zero_iff_norm.1 (hTs v.proj)) ha
      rwa [hgT] at h1
    · rw [hcomp]
      have h1 : (⟨(g v.proj : S3), fderiv ℝ T v.proj a⟩ : TangentBundle (𝓡 4) E4) =
          tangentMap (𝓡 4) (𝓡 4) T ⟨v.proj, a⟩ :=
        Bundle.TotalSpace.ext hgT.symm (heq_of_eq (by rw [← mfderiv_eq_fderiv]; rfl))
      have h2 : tangentMap (𝓡 4) I b'.toFun (tangentMap (𝓡 4) (𝓡 4) T ⟨v.proj, a⟩) =
          tangentMap (𝓡 4) I b.toFun ⟨v.proj, a⟩ := by
        rw [← tangentMap_comp_at (⟨v.proj, a⟩ : TangentBundle (𝓡 4) E4)
          (b'.mdifferentiableAt_toFun (hball hp)) hTd.mdifferentiableAt]
        exact Bundle.TotalSpace.ext (hTb _ hp).eq_of_nhds
          (heq_of_eq (congrArg (fun L : E4 →L[ℝ] E => L a) (hTb _ hp).mfderiv_eq))
      rw [← h1] at h2
      exact (congrArg (fun z => (z, tangentMap (𝓡 3) I b.sphereMap v) ∈ S.frames) h2).mpr hav
  obtain ⟨h1, h2⟩ := key hK hK' h g hg
  obtain ⟨h3, h4⟩ := key hK' hK h.symm g.symm fun p => by rw [← hg, g.apply_symm_apply]
  have hgg : ∀ v, tangentMap (𝓡 3) (𝓡 3) g (tangentMap (𝓡 3) (𝓡 3) g.symm v) = v := fun v =>
    tangentMap_symm_tangentMap g.symm v
  exact ⟨Subset.antisymm (image_subset_iff.2 h1) fun v hv => ⟨_, h3 v hv, hgg v⟩,
    Subset.antisymm (image_subset_iff.2 h2) fun v hv => ⟨_, h4 v hv, hgg v⟩⟩

/-- **Only the bare balls count.**  Two fillings with the same surface and the same balls, however
these are numbered and parametrised, are carried to one another by the identity. -/
theorem exists_isCarriedTo_id [T2Space W] {bd : OrientedFramedLink I W} {ι ι' : Type}
    [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink} (F : Filling o bd L)
    (F' : Filling o bd L') (hS : F'.surface = F.surface)
    (hB : (range fun j => (F'.ball j).image) = range fun i => (F.ball i).image) :
    ∃ (e : ι ≃ ι') (g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      IsCarriedTo _root_.id e g F.ball L F.surface F'.ball L' F'.surface := by
  have hinj : ∀ {ι : Type} [Finite ι] {L : ι → SphereLink} (F : Filling o bd L),
      Injective fun i => (F.ball i).image := fun F i j h => by
    by_contra hij
    have h1 : Disjoint (F.ball i).image (F.ball j).image := F.disjoint' hij
    rw [← show (F.ball i).image = (F.ball j).image from h, disjoint_self] at h1
    exact ((nonempty_closedBall.2 zero_le_one).image _ : (F.ball i).image.Nonempty).ne_empty h1
  choose e he using fun i => (hB.symm ▸ mem_range_self i :
    (F.ball i).image ∈ range fun j => (F'.ball j).image)
  choose e' he' using fun j => (hB ▸ mem_range_self j :
    (F'.ball j).image ∈ range fun i => (F.ball i).image)
  choose g hgo hg using fun i => exists_diffeomorph (F.ball i) (F'.ball (e i)) (he i)
  refine ⟨⟨e, e', fun i => hinj F ((he' (e i)).trans (he i)),
    fun j => hinj F' ((he (e' j)).trans (he' j))⟩, g, ?_, ?_, ?_, fun i => ?_,
    fun i p => (hg i p).symm, hgo, fun i => isMappedTo (F.crosses' i) (hS ▸ F'.crosses' (e i)) (he i) (hg i)⟩
  · rw [image_id, hS]
  · rw [tangentMap_id, Prod.map_id, image_id, hS]
  · rw [tangentMap_id, image_id, hS]
  · rw [image_id]
    exact (he i).symm

end FurtherNotions.LasagnaBalls

end
