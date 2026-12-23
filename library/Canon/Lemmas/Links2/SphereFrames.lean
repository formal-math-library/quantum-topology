/-
The oriented frame bundle of the sphere and the frames of the sphere as tuples of vectors.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Manifold.FrameBundle
import Canon.Published2.SphereFrames

/-!
# Frames of the sphere

The differential of the inclusion `ι` of the unit sphere into `ℝⁿ⁺¹` sends a positively oriented
frame of the tangent space at `x` to vectors orthogonal to `x`.

## Main definitions and results

* `Published2.SphereFrames.ofFrame`: the map that sends a frame `(v₁, …, vₙ)` at `x` to the tuple
  `(x, dι v₁, …, dι vₙ)`.
* `Published2.SphereFrames.isHomeomorph_ofFrame`: this map is a homeomorphism.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace Published2.SphereFrames

variable {n : ℕ}

/-- The tuple `(x, dι v₁, …, dι vₙ)` for a frame `(v₁, …, vₙ)` of the tangent space at the point `x`
of the unit sphere, with `dι` the differential of the inclusion of the sphere into `ℝⁿ⁺¹`. -/
def ofFrame (p : Manifold.OrientedFrameBundle (Manifold.sphereOrientation n)) : sphereFrames n :=
  ⟨Fin.cons (p.1.1 : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
    mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) p.1.1 (p.vec (finCongr finrank_euclideanSpace_fin.symm j)), by
    obtain ⟨b, hb, hp⟩ := p.2
    have h (i) : p.vec i = b i := congrArg (fun v : TangentBundle (𝓡 n) _ => v.2) (hp i)
    simp only [h]
    exact ⟨norm_eq_of_mem_sphere p.1.1, fun i => HigherTangle.inner_mvfderiv_coe_sphere _ _,
      (Manifold.basis_orientation_eq_sphereOrientation_iff n _ b).1 hb⟩⟩

/-- The map `ofFrame` is continuous. -/
theorem continuous_ofFrame : Continuous (ofFrame (n := n)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  · have h := HigherTangle.continuous_mvfderiv_apply (I := 𝓡 n)
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (m := ∞) (n := n))
    refine (h.comp ((continuous_apply (finCongr finrank_euclideanSpace_fin.symm j)).comp
      (continuous_snd.comp continuous_subtype_val))).congr fun p => ?_
    obtain ⟨b, -, hp⟩ := p.2
    exact congrArg (fun x => mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ
      (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
        (show EuclideanSpace ℝ (Fin n) from p.vec (finCongr finrank_euclideanSpace_fin.symm j)))
      (congrArg (fun v : TangentBundle (𝓡 n) _ => v.1) (hp _))

/-- The tangent vector at the point `x` of the sphere that the differential of the inclusion sends
to `u`, for `u` orthogonal to `x`. -/
def tangentVector (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : TangentSpace (𝓡 n) x :=
  ((HigherTangle.sphereStableEquiv x).symm u).1

/-- The differential of the inclusion sends the tangent vector given by `u` to `u`. -/
theorem mvfderiv_tangentVector (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1))) u = 0) :
    mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) x (tangentVector x u) = u := by
  have h1 := (HigherTangle.sphereStableEquiv x).apply_symm_apply u
  rw [HigherTangle.sphereStableEquiv_apply,
    ← Prod.mk.eta (p := (HigherTangle.sphereStableEquiv x).symm u),
    HigherTangle.sphereStableMap_apply] at h1
  have h2 := congrArg (inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))) h1
  rw [inner_add_right, HigherTangle.inner_mvfderiv_coe_sphere, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, hu] at h2
  have h3 : ((HigherTangle.sphereStableEquiv x).symm u).2 = 0 := by simpa using h2
  rw [h3, zero_smul, add_zero] at h1
  exact h1

/-- The tangent vectors of a frame of the sphere form a positively oriented frame. -/
theorem isOrientedFrame (v : sphereFrames n) :
    Manifold.IsOrientedFrame (Manifold.sphereOrientation n)
      (⟨v.1 0, mem_sphere_zero_iff_norm.2 v.2.1⟩, fun i =>
        ⟨⟨v.1 0, mem_sphere_zero_iff_norm.2 v.2.1⟩, tangentVector _
          (v.1 (finCongr finrank_euclideanSpace_fin i).succ)⟩) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  set x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨v.1 0, mem_sphere_zero_iff_norm.2 v.2.1⟩
  let w (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) : TangentSpace (𝓡 n) x :=
    tangentVector x (v.1 (finCongr finrank_euclideanSpace_fin i).succ)
  have hw (i) : mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) x (w i) = v.1 (finCongr finrank_euclideanSpace_fin i).succ :=
    mvfderiv_tangentVector x (v.2.2.1 _)
  have hv : LinearIndependent ℝ v.1 :=
    ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).2
      (isUnit_iff_ne_zero.2 v.2.2.2.ne')).1
  have hli : LinearIndependent ℝ w := by
    refine LinearIndependent.of_comp (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ
      (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap ?_
    have h1 : (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ
        (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x).toLinearMap ∘ w =
          v.1 ∘ fun i => (finCongr finrank_euclideanSpace_fin i).succ := funext hw
    rw [h1]
    exact hv.comp _ ((Fin.succ_injective n).comp (finCongr finrank_euclideanSpace_fin).injective)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  have hb (i) : b i = w i := Basis.mk_apply _ _ i
  refine ⟨b, (Manifold.basis_orientation_eq_sphereOrientation_iff n x b).2 ?_, fun i =>
    congrArg (fun u : TangentSpace (𝓡 n) x => (⟨x, u⟩ : TangentBundle (𝓡 n) _)) (hb i).symm⟩
  refine v.2.2.2.trans_eq (congrArg _ (funext fun j => ?_))
  refine Fin.cases rfl (fun i => ?_) j
  rw [Fin.cons_succ, hb, hw]
  rfl

/-- The map `ofFrame` is a homeomorphism. -/
theorem isHomeomorph_ofFrame : IsHomeomorph (ofFrame (n := n)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hx : Continuous fun v : sphereFrames n => (⟨v.1 0, mem_sphere_zero_iff_norm.2 v.2.1⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
  refine isHomeomorph_iff_exists_inverse.2 ⟨continuous_ofFrame, fun v => ⟨_, isOrientedFrame v⟩,
    fun p => Manifold.OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i => ?_,
    fun v => Subtype.ext (funext fun i => ?_), ?_⟩
  · exact injective_mvfderiv_subtypeVal_sphere p.1.1
      (mvfderiv_tangentVector _ (HigherTangle.inner_mvfderiv_coe_sphere _ _))
  · refine Fin.cases rfl (fun j => ?_) i
    exact mvfderiv_tangentVector _ (v.2.2.1 _)
  · refine Continuous.subtype_mk (hx.prodMk (continuous_pi fun i => ?_)) _
    exact (continuous_fst.comp (HigherTangle.continuous_symm_of_continuous
      HigherTangle.sphereStableEquiv (HigherTangle.continuous_sphereStableEquiv (n := n)))).comp
        (hx.prodMk ((continuous_apply (finCongr finrank_euclideanSpace_fin i).succ).comp
          continuous_subtype_val))

end Published2.SphereFrames
