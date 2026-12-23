/-
Tubes and orientation: the cone over a tube in the 3-sphere, whose local degree is the sign of
the frame determinant, and tubes carried along a diffeomorphism of the ambient manifold.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeUniqueIsotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Lemmas.Knot.TubeCone.Basic

/-!
# The cone over a tube in the 3-sphere

A tube `T` of a link in the 3-sphere gives, for each component, the map
`v ↦ v₀ • T i (v₁, v₂ + i v₃)` of `ℝ⁴` to itself: the parametrization of the solid torus,
extended radially to the cone over the sphere.  Its Jacobian determinant at `v` is `v₀³` times
the frame determinant of the tube at `(v₁, v₂ + i v₃)`, the determinant of the position vector
followed by the three derivatives of the parametrization.  The frame determinant of a tube never
vanishes.  Hence, on the half-space `v₀ > 0`, the cone map has local degree one exactly where
the frame determinant is positive, and the tube preserves the standard orientation of the
3-sphere exactly when its cone maps have local degree one.

## Main results

* `Knot.Tube.frameDet_ne_zero`: the frame determinant of a tube in the 3-sphere does not vanish.
* `Knot.Tube.isOrientationPreservingAt_cone_iff`: the cone map has local degree one at a point
  with `v₀ > 0` exactly when the frame determinant is positive there.
* `Knot.Tube.preservesOrientation_sphere_iff_cone`: a tube preserves the orientation of the
  3-sphere exactly when its cone maps have local degree one.

## Tubes and diffeomorphisms of the ambient manifold

A diffeomorphism `Φ` of 3-manifolds carries a tube `T` of a link `L` to a tube of the image link
(`Knot.Tube.mapDiffeo`).  The image tube is zero-framed exactly when `T` is
(`Knot.Tube.isZeroFramed_mapDiffeo_iff`), because `Φ` restricts to a homeomorphism of the
complements of the components, and it preserves orientation when `T` and `Φ` do
(`Knot.Tube.PreservesOrientation.mapDiffeo`).  The diffeomorphisms of a smooth family that starts
at the identity preserve every orientation
(`Manifold.Orientation.preserves_of_diffeomorph_family`); these are the diffeomorphisms given by
the isotopy extension theorem (`Knot.Tube.exists_mapDiffeo_of_isotopic_sphere`).

## The preferred tube

Two tubes of a link differ, for the knots they carry, by a twist and possibly a reflection of
the discs (`Knot.Tube.exists_twist_isotopicOff`).  When both tubes preserve the orientation of
the ambient manifold there is no reflection (`Knot.Tube.coreDet_pos_of_preservesOrientation`),
and in the 3-sphere there is no twist when both have null-homologous parallels: such tubes carry
isotopic knots from every closed curve of the solid torus
(`Knot.Tube.isotopic_of_parallelHomology_eq_one_of_preservesOrientation`).
-/

open scoped Manifold ContDiff Topology
open Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The derivative of a tube in the 3-sphere, read in `ℝ⁴`, is orthogonal to the position
vector. -/
theorem inner_coe_fderiv_coe (T : Tube L) (i : Fin n) (x v : ℝ × ℂ) :
    inner ℝ (T i x : EuclideanSpace ℝ (Fin 4))
      (fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x v) = 0 := by
  have hd : DifferentiableAt ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x :=
    ((T.contDiff_coe i).differentiable (by simp)) x
  have h1 : (fun p => inner ℝ (T i p : EuclideanSpace ℝ (Fin 4))
      (T i p : EuclideanSpace ℝ (Fin 4))) = fun _ => (1 : ℝ) := by
    funext p
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have h2 := fderiv_inner_apply ℝ hd hd v
  rw [h1, fderiv_const_apply, real_inner_comm] at h2
  simp only [zero_apply] at h2
  rw [real_inner_comm]
  linarith

/-- The frame determinant of a tube in the 3-sphere does not vanish: the position vector and the
three derivatives of the parametrization are linearly independent. -/
theorem frameDet_ne_zero (T : Tube L) (i : Fin n) (x : ℝ × ℂ) :
    frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x ≠ 0 := by
  intro hdet
  unfold frameDet at hdet
  rw [← Matrix.exists_vecMul_eq_zero_iff] at hdet
  obtain ⟨c, hc, hcM⟩ := hdet
  set D := fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x with hD
  have hsum : c 0 • (T i x : EuclideanSpace ℝ (Fin 4)) +
      D (c 1, (c 2 : ℂ) + (c 3 : ℂ) * Complex.I) = 0 := by
    have hv : ((c 1, (c 2 : ℂ) + (c 3 : ℂ) * Complex.I) : ℝ × ℂ) =
        c 1 • ((1, 0) : ℝ × ℂ) + c 2 • ((0, 1) : ℝ × ℂ) + c 3 • ((0, Complex.I) : ℝ × ℂ) := by
      refine Prod.ext ?_ ?_
      · simp
      · apply Complex.ext <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    ext j
    have hj := congrFun hcM j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply] at hj
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    simpa [add_assoc] using hj
  have h0 : c 0 = 0 := by
    have h := congrArg (fun u => inner ℝ (T i x : EuclideanSpace ℝ (Fin 4)) u) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at h
    rw [T.inner_coe_fderiv_coe i x, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h
    simpa using h
  rw [h0, zero_smul, zero_add] at hsum
  have hv0 : ((c 1, (c 2 : ℂ) + (c 3 : ℂ) * Complex.I) : ℝ × ℂ) = 0 :=
    T.fderiv_coe_injective i x (hsum.trans (map_zero D).symm)
  have h1 : c 1 = 0 := congrArg Prod.fst hv0
  have h23 : (c 2 : ℂ) + (c 3 : ℂ) * Complex.I = 0 := congrArg Prod.snd hv0
  have h2 : c 2 = 0 := by simpa using congrArg Complex.re h23
  have h3 : c 3 = 0 := by simpa using congrArg Complex.im h23
  apply hc
  funext j
  fin_cases j <;> simp [h0, h1, h2, h3]

/-- The linear map `v ↦ (v₁, v₂ + i v₃)` of `ℝ⁴` onto `ℝ × ℂ`. -/
def coneProj : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (1 : Fin 4)).prod
    ((EuclideanSpace.proj (2 : Fin 4)).smulRight (1 : ℂ) +
      (EuclideanSpace.proj (3 : Fin 4)).smulRight Complex.I)

/-- The value of the linear map `v ↦ (v₁, v₂ + i v₃)`. -/
theorem coneProj_apply (v : EuclideanSpace ℝ (Fin 4)) : coneProj v = (v 1, ⟨v 2, v 3⟩) := by
  refine Prod.ext rfl ?_
  apply Complex.ext <;> simp [coneProj]

/-- The cone map of the `i`-th component of a tube in the 3-sphere: the map
`v ↦ v₀ • T i (v₁, v₂ + i v₃)` of `ℝ⁴` to itself. -/
def cone (T : Tube L) (i : Fin n) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  v 0 • (T i (v 1, ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4))

/-- The cone map of a tube, written with the linear map `v ↦ (v₁, v₂ + i v₃)`. -/
theorem cone_eq (T : Tube L) (i : Fin n) :
    T.cone i = fun v => v 0 • (T i (coneProj v) : EuclideanSpace ℝ (Fin 4)) := by
  funext v
  rw [coneProj_apply]
  rfl

/-- The cone map of a tube is continuous. -/
theorem continuous_cone (T : Tube L) (i : Fin n) : Continuous (T.cone i) := by
  rw [cone_eq]
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 4) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 4)).continuous
  exact h1.smul ((T.contDiff_coe i).continuous.comp coneProj.continuous)

/-- The Jacobian matrix of the cone map of a tube at `u`: its columns are the position vector
and `u₀` times the three derivatives of the parametrization. -/
def coneJacobian (T : Tube L) (i : Fin n) (u : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of fun (a b : Fin 4) =>
    (![(T i (coneProj u) : EuclideanSpace ℝ (Fin 4)),
      fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (coneProj u) (1, 0),
      fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (coneProj u) (0, 1),
      fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (coneProj u) (0, Complex.I)] a)
        b).transpose * Matrix.diagonal ![1, u 0, u 0, u 0]

/-- The Jacobian determinant of the cone map at `u` is `u₀³` times the frame determinant. -/
theorem det_coneJacobian (T : Tube L) (i : Fin n) (u : EuclideanSpace ℝ (Fin 4)) :
    (T.coneJacobian i u).det =
      u 0 ^ 3 * frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (coneProj u) := by
  unfold coneJacobian frameDet
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  ring

/-- The coordinates of the cone map are differentiable, with the rows of the Jacobian matrix as
derivatives. -/
theorem hasFDerivAt_cone_apply (T : Tube L) (i : Fin n) (u : EuclideanSpace ℝ (Fin 4))
    (j : Fin 4) :
    HasFDerivAt (fun v => T.cone i v j)
      (∑ k, T.coneJacobian i u j k • EuclideanSpace.proj (𝕜 := ℝ) k) u := by
  set f := fun p => (T i p : EuclideanSpace ℝ (Fin 4)) with hf
  set D := fderiv ℝ f (coneProj u) with hD
  have hfd : HasFDerivAt f D (coneProj u) :=
    ((T.contDiff_coe i).differentiable (by simp) (coneProj u)).hasFDerivAt
  have hcomp : HasFDerivAt (fun v => f (coneProj v)) (D.comp coneProj) u :=
    hfd.comp u coneProj.hasFDerivAt
  have hj : HasFDerivAt (fun v => f (coneProj v) j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (D.comp coneProj)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp u hcomp
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have hmul := h0.mul hj
  have hfun : (fun v => T.cone i v j) = fun v => v 0 * f (coneProj v) j := by
    funext v
    rw [cone_eq]
    rfl
  rw [hfun]
  refine HasFDerivAt.congr_fderiv hmul ?_
  ext h
  have hdec : coneProj h = h 1 • ((1, 0) : ℝ × ℂ) + h 2 • ((0, 1) : ℝ × ℂ) +
      h 3 • ((0, Complex.I) : ℝ × ℂ) := by
    rw [coneProj_apply]
    refine Prod.ext ?_ ?_
    · simp
    · apply Complex.ext <;> simp
  have hDh : D (coneProj h) = h 1 • D (1, 0) + h 2 • D (0, 1) + h 3 • D (0, Complex.I) := by
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul]
  have hJ : ∀ k, T.coneJacobian i u j k =
      (![f (coneProj u), D (1, 0), D (0, 1), D (0, Complex.I)] k) j * (![1, u 0, u 0, u 0] k) := by
    intro k
    simp only [coneJacobian, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
    rfl
  have hp : ∀ (k : Fin 4) (w : EuclideanSpace ℝ (Fin 4)),
      EuclideanSpace.proj (𝕜 := ℝ) k w = w k := fun _ _ => rfl
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Fin.sum_univ_four, hJ, hDh, hp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

/-- **The local degree of the cone map.**  At a point `u` with `u₀ > 0`, the cone map of a tube
in the 3-sphere preserves orientation, in the sense of local degree one, exactly when the frame
determinant of the tube at `(u₁, u₂ + i u₃)` is positive. -/
theorem isOrientationPreservingAt_cone_iff (T : Tube L) (i : Fin n)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : 0 < u 0) :
    IsOrientationPreservingAt (T.cone i) u ↔
      0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (u 1, ⟨u 2, u 3⟩) := by
  rw [← coneProj_apply]
  have hu3 : 0 < u 0 ^ 3 := pow_pos hu 3
  constructor
  · intro h
    by_contra hneg
    have hlt : frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (coneProj u) < 0 :=
      lt_of_le_of_ne (not_lt.1 hneg) (T.frameDet_ne_zero i _)
    exact EuclideanSpace.not_isOrientationPreservingAt_of_hasFDerivAt_apply
      (T.hasFDerivAt_cone_apply i u)
      (by rw [det_coneJacobian]; exact mul_neg_of_pos_of_neg hu3 hlt) h
  · intro h
    exact EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
      (T.hasFDerivAt_cone_apply i u)
      (Filter.Eventually.of_forall fun y => (T.continuous_cone i).continuousAt)
      (by rw [det_coneJacobian]; exact mul_pos hu3 h)

/-- **Orientation of tubes through the local degree.**  A tube of a link in the 3-sphere
preserves the standard orientation exactly when its cone maps `v ↦ v₀ • T i (v₁, v₂ + i v₃)`
preserve orientation, in the sense of local degree one, at every point with `v₀ > 0` and
`v₂² + v₃² < 1`. -/
theorem preservesOrientation_sphere_iff_cone (T : Tube L) :
    T.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      ∀ (i : Fin n) (u : EuclideanSpace ℝ (Fin 4)), 0 < u 0 → u 2 ^ 2 + u 3 ^ 2 < 1 →
        IsOrientationPreservingAt (T.cone i) u := by
  constructor
  · intro h i u hu _
    rw [T.isOrientationPreservingAt_cone_iff i hu]
    exact (preservesOrientation_sphere_iff T).1 h i _
  · intro h
    rw [preservesOrientation_sphere_iff_forall_exists]
    intro i
    have hu : (0 : ℝ) < (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 := by simp
    have h1 := (T.isOrientationPreservingAt_cone_iff i hu).1 (h i _ hu (by simp))
    exact ⟨_, h1⟩

end Knot.Tube

/-! ### Tubes carried along a diffeomorphism -/

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parametrizations of the image of a tube under a diffeomorphism. -/
@[simp] theorem mapDiffeo_apply [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (i : Fin n) (p : ℝ × ℂ) :
    T.mapDiffeo Φ i p = Φ (T i p) := rfl

/-- A diffeomorphism of the ambient manifolds restricts to a homeomorphism between the
complement of a component of a link and the complement of its image. -/
def complHomeomorph [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (L : Link (𝓡 3) M n) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (i : Fin n) :
    ↥(Set.range (L i))ᶜ ≃ₜ ↥(Set.range (L.mapDiffeo Φ i))ᶜ :=
  Φ.toHomeomorph.subtype fun x => by
    change x ∉ Set.range (L i) ↔ Φ x ∉ Set.range fun t => Φ (L i t)
    refine not_congr ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Φ ht⟩, fun ⟨t, ht⟩ => ⟨t, Φ.injective ht⟩⟩

/-- The homeomorphism of complements induced by a diffeomorphism is the diffeomorphism on the
points. -/
@[simp] theorem coe_complHomeomorph [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (L : Link (𝓡 3) M n) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (i : Fin n)
    (x : ↥(Set.range (L i))ᶜ) : (complHomeomorph L Φ i x : M') = Φ x := rfl

/-- The parallel of the image of a tube under a diffeomorphism is null-homologous in the
complement of the image component exactly when the parallel of the tube is null-homologous in
the complement of the component. -/
theorem parallelHomology_mapDiffeo_eq_one_iff [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M')
    (i : Fin n) : (T.mapDiffeo Φ).parallelHomology i = 1 ↔ T.parallelHomology i = 1 := by
  let h := complHomeomorph L Φ i
  let e : FundamentalGroup ↥(Set.range (L i))ᶜ (T.framingBase i) ≃*
      FundamentalGroup ↥(Set.range (L.mapDiffeo Φ i))ᶜ (h (T.framingBase i)) :=
    MulEquiv.ofBijective (FundamentalGroup.map
        (h : C(↥(Set.range (L i))ᶜ, ↥(Set.range (L.mapDiffeo Φ i))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  have key : Abelianization.of
        (e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))) = 1 ↔
      Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i))) = 1 := by
    rw [← abelianizationCongr_of, map_eq_one_iff _ (MulEquiv.injective _)]
  exact key

/-- The image of a tube under a diffeomorphism of the ambient manifolds is zero-framed exactly
when the tube is. -/
theorem isZeroFramed_mapDiffeo_iff [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    (T.mapDiffeo Φ).IsZeroFramed ↔ T.IsZeroFramed :=
  forall_congr' fun i => T.parallelHomology_mapDiffeo_eq_one_iff Φ i

end Tube

end Knot

/-! ### The preferred tube of a component -/

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

end Tube

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Uniqueness of the preferred tube of a knot in the 3-sphere.**  Two tubes of a link of the
3-sphere that preserve orientation and whose parallels on the component `i` are null-homologous
in the complement of that component carry isotopic knots from every closed curve of the solid
torus. -/
theorem isotopic_of_parallelHomology_eq_one_of_preservesOrientation (A B : Tube L) (i : Fin n)
    (hA : A.parallelHomology i = 1) (hB : B.parallelHomology i = 1)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hoA : A.PreservesOrientation o) (hoB : B.PreservesOrientation o) {c : ℝ → ℝ × ℂ}
    (hc : ContDiff ℝ ∞ c) {D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hD : ∀ t, D 0 t = B i (c t)) (hD' : ∀ t, D' 0 t = A i (c t)) : D.IsotopicB D' := by
  obtain ⟨S, G, k, ε, -, hG, hAG, hε, hfr, key⟩ := A.exists_twist_isotopicOff B i
  have hk : k = 0 := by
    have h1 : (A.twist fun _ => k).HasFraming i (-k + k) := by
      unfold HasFraming
      rw [neg_add_cancel, zpow_zero]
      exact (hfr (fun _ => k) rfl).1 hB
    have h2 : A.HasFraming i (-k) := (A.hasFraming_twist_iff (fun _ => k) i (-k)).1 h1
    have h3 : A.HasFraming i 0 := by
      unfold HasFraming
      rw [zpow_zero]
      exact hA
    exact neg_eq_zero.1 (h2.unique_sphere h3)
  have hε' : ε = true := hε.2 fun t => coreDet_pos_of_preservesOrientation hoA hoB i hG hAG t
  subst hk hε'
  obtain ⟨D'', hD'', h⟩ := key c hc D hD
  have e : D'' = D' := by
    refine Link.ext fun j t => ?_
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hD'', hD']
    simp
  rw [← e]
  exact h.isotopic

/-- A tube of a link of the 3-sphere can be carried along an isotopy of the link: if `K` and `K'`
are isotopic, a diffeomorphism `Φ` of the sphere carries a given tube of `K` to a tube of `K'`,
with null-homologous parallels on the same components, and every link is isotopic to its image
under `Φ`. -/
theorem exists_mapDiffeo_of_isotopic_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsotopicB K')
    (T : Tube K) :
    ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (T' : Tube K'),
      (∀ i p, T' i p = Φ (T i p)) ∧ (∀ i, T'.parallelHomology i = 1 ↔ T.parallelHomology i = 1) ∧
      ∀ (m : ℕ) (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        D.IsotopicB (D.mapDiffeo Φ) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  exact ⟨ψ 1, T.mapDiffeo (ψ 1), fun i p => rfl,
    fun i => T.parallelHomology_mapDiffeo_eq_one_iff (ψ 1) i,
    fun m D => Link.isotopic_of_smoothAmbientIsotopic
      ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩⟩

end Tube

end Knot
