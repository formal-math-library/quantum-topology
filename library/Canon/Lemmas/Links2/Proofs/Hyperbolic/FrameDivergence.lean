import Canon.Hyperbolic.HalfSpaceModel
import Canon.Lemmas.Riemannian.HorosphericalFrame
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.MatsushimaMurakami
import Canon.Riemannian.FrameFormulas

/-!
# The divergence in the frame of the upper half-space

The proof of the rigidity of hyperbolic structures writes the divergence of a vector field of the
upper half-space in its orthonormal frame `t ∂₀, t ∂₁, t ∂₂`.  The official divergence is that of an
oriented Riemannian three-manifold with an orthonormal frame.  In horospherical coordinates, which
are an isometry of the upper half-space onto such a manifold, the two agree.

## Main results

* `Published2.Links.FrameDivergence.hyperbolicMetric_horo`: the coordinates are an isometry.
* `Published2.Links.FrameDivergence.div_pushField`: the official divergence of a vector field in
  these coordinates is `Canon.EquivariantForm.frameDivergence`.
-/

open Riemannian Canon.EquivariantForm
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FrameDivergence

/-- The horospherical coordinates `(-log t, x, y)` of the point `(x, y, t)` of the upper
half-space. -/
def horo (v : Space) : Space := !₂[-Real.log (v 2), v 0, v 1]

/-- The point of the upper half-space with given horospherical coordinates. -/
def horoSymm (w : Space) : Space := !₂[w 1, w 2, Real.exp (-w 0)]

/-- The point with given coordinates lies in the upper half-space. -/
theorem horoSymm_mem (w : Space) : horoSymm w ∈ upperHalf :=
  Real.exp_pos _

/-- Horospherical coordinates determine the point. -/
theorem horoSymm_horo {v : Space} (hv : v ∈ upperHalf) : horoSymm (horo v) = v := by
  ext i
  fin_cases i <;> simp [horo, horoSymm, Real.exp_log (show 0 < v 2 from hv)]

/-- All triples are horospherical coordinates. -/
theorem horo_horoSymm (w : Space) : horo (horoSymm w) = w := by
  ext i
  fin_cases i <;> simp [horo, horoSymm]

/-- The differential of a map given by its three components. -/
theorem fderiv_triple {f g h : Space → ℝ} {f' g' h' : Space →L[ℝ] ℝ} {v : Space}
    (hf : HasFDerivAt f f' v) (hg : HasFDerivAt g g' v) (hh : HasFDerivAt h h' v) :
    DifferentiableAt ℝ (fun w => (!₂[f w, g w, h w] : Space)) v ∧
      ∀ u, fderiv ℝ (fun w => (!₂[f w, g w, h w] : Space)) v u = !₂[f' u, g' u, h' u] := by
  have hd : DifferentiableAt ℝ (fun w => (!₂[f w, g w, h w] : Space)) v :=
    differentiableAt_euclidean.2 fun i => by
      fin_cases i
      exacts [hf.differentiableAt, hg.differentiableAt, hh.differentiableAt]
  refine ⟨hd, fun u => ?_⟩
  have h := fun i => (coord i).hasFDerivAt.comp v hd.hasFDerivAt
  ext i
  fin_cases i
  exacts [DFunLike.congr_fun ((h 0).unique hf) u, DFunLike.congr_fun ((h 1).unique hg) u,
    DFunLike.congr_fun ((h 2).unique hh) u]

/-- The differential of the horospherical coordinates. -/
theorem fderiv_horo {v : Space} (hv : v ∈ upperHalf) (u : Space) :
    fderiv ℝ horo v u = !₂[-(u 2 / v 2), u 0, u 1] := by
  refine ((fderiv_triple ((coord 2).hasFDerivAt.log (ne_of_gt hv)).neg (coord 0).hasFDerivAt
    (coord 1).hasFDerivAt).2 u).trans ?_
  simp [div_eq_inv_mul]

/-- The horospherical coordinates carry the official metric of the upper half-space to the official
hyperbolic metric in these coordinates. -/
theorem hyperbolicMetric_horo {v : Space} (hv : v ∈ upperHalf) (u w : Space) :
    hyperbolicMetric.inner (horo v) (fderiv ℝ horo v u) (fderiv ℝ horo v w) =
      Hyperbolic.HalfSpaceModel.metric (n := 2) ⟨v, hv⟩ u w := by
  have h0 : (0 : ℝ) < v 2 := hv
  refine (warpedMetric_apply Real.exp Real.exp _ _ _).trans ?_
  rw [fderiv_horo hv, fderiv_horo hv]
  have h1 : Hyperbolic.HalfSpaceModel.metric (n := 2) ⟨v, hv⟩ u w =
      (v 2 ^ 2)⁻¹ * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) := by
    change (v 2 ^ 2)⁻¹ * inner ℝ u w = _
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  rw [h1]
  simp [horo, Real.exp_neg, Real.exp_log h0]
  field_simp
  ring

/-- Hyperbolic space in horospherical coordinates, with its Levi-Civita connection and the frame of
the unit vector fields along the coordinates. -/
def hyperbolicFrame : LeviCivitaFrame hyperbolicMetric (Manifold.Orientation.euclidean 3) :=
  Subtype.mk (horoConn, horoFrame)
    ⟨⟨horoConn_torsion, horoConn_metric⟩, contMDiff_horoFrame, horoFrame_orthonormal,
      horoFrame_positive⟩

/-- The official divergence in horospherical coordinates, from the components of the field. -/
theorem div_eq {Z : Space → Space} {x : Space} (hZ : DifferentiableAt ℝ Z x) :
    hyperbolicFrame.div (fun y => (Z y : TangentSpace (𝓡 3) y)) x =
      fderiv ℝ Z x (EuclideanSpace.single 0 1) 0 + fderiv ℝ Z x (EuclideanSpace.single 1 1) 1 +
        fderiv ℝ Z x (EuclideanSpace.single 2 1) 2 + 2 * Z x 0 := by
  have hg : ∀ u v : Space, hyperbolicMetric.inner x u v =
      u 0 * v 0 + Real.exp (x 0) ^ 2 * (u 1 * v 1) + Real.exp (x 0) ^ 2 * (u 2 * v 2) :=
    fun u v => warpedMetric_apply Real.exp Real.exp x u v
  have hc : ∀ u : Space, horoConn (fun y => (Z y : TangentSpace (𝓡 3) y)) x u =
      (fderiv ℝ Z x u + horoGamma x u (Z x) : Space) :=
    fun u => christoffelConn_apply horoGamma _ x u
  have hf : ∀ i, hyperbolicFrame.vec i x = (![1, Real.exp (-x 0), Real.exp (-x 0)] i •
      EuclideanSpace.single i (1 : ℝ) : Space) := fun i => by fin_cases i <;> rfl
  have key : ∀ i : Fin 3, hyperbolicMetric.inner x (hyperbolicFrame.conn
      (fun y => (Z y : TangentSpace (𝓡 3) y)) x (hyperbolicFrame.vec i x))
      (hyperbolicFrame.vec i x) =
      fderiv ℝ Z x (EuclideanSpace.single i 1) i + ![0, Z x 0, Z x 0] i := by
    intro i
    have hex : Real.exp (x 0) ^ 2 * (Real.exp (-x 0) * Real.exp (-x 0)) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      simp
    rw [hf]
    refine (congrArg (fun w => hyperbolicMetric.inner x w _) (hc _)).trans ((hg _ _).trans ?_)
    rw [map_smul, horoGamma_apply]
    generalize Real.exp (x 0) ^ 2 = r at hex
    generalize Real.exp (-x 0) = s at hex
    fin_cases i
    · simp
    · simp
      linear_combination (fderiv ℝ Z x (EuclideanSpace.single 1 1) 1 + Z x 0) * hex
    · simp
      linear_combination (fderiv ℝ Z x (EuclideanSpace.single 2 1) 2 + Z x 0) * hex
  refine (if_pos (mdifferentiableAt_section_iff.2 hZ)).trans
    ((Finset.sum_congr rfl fun i _ => key i).trans ?_)
  simp [Fin.sum_univ_three]
  ring

/-- The vector field with the components `X` in the frame `t ∂₀, t ∂₁, t ∂₂` of the upper
half-space, carried to horospherical coordinates. -/
def pushField (X : Space → Fin 3 → ℝ) (x : Space) : Space :=
  fderiv ℝ horo (horoSymm x) (horoSymm x 2 • WithLp.toLp 2 (X (horoSymm x)))

/-- The components of a vector field in horospherical coordinates. -/
theorem pushField_eq (X : Space → Fin 3 → ℝ) :
    pushField X = fun x => (!₂[-X (horoSymm x) 2, Real.exp (-x 0) * X (horoSymm x) 0,
      Real.exp (-x 0) * X (horoSymm x) 1] : Space) := by
  funext x
  refine (fderiv_horo (horoSymm_mem x) _).trans ?_
  have h0 : horoSymm x 2 = Real.exp (-x 0) := rfl
  simp [h0]

/-- **Divergence.**  For a vector field of the upper half-space with the components `X` in its
orthonormal frame, differentiable at `v`, the official divergence on hyperbolic space is
`frameDivergence`. -/
theorem div_pushField {X : Space → Fin 3 → ℝ} {v : Space} (hv : v ∈ upperHalf)
    (hX : ∀ a, DifferentiableAt ℝ (fun w => X w a) v) :
    hyperbolicFrame.div (fun y => (pushField X y : TangentSpace (𝓡 3) y)) (horo v) =
      frameDivergence X v := by
  have hx : horoSymm (horo v) = v := horoSymm_horo hv
  generalize horo v = x at hx
  have he : Real.exp (-x 0) = v 2 := congrArg (fun w : Space => w 2) hx
  have hexp : HasFDerivAt (fun w : Space => Real.exp (-w 0)) (v 2 • -coord 0) x := by
    have h : HasFDerivAt (fun w : Space => -w 0) (-coord 0) x := (coord 0).hasFDerivAt.neg
    exact he ▸ h.exp
  obtain ⟨hψ, hψ'⟩ := fderiv_triple ((coord 1).hasFDerivAt (x := x)) ((coord 2).hasFDerivAt) hexp
  have hXψ : ∀ a, HasFDerivAt (fun w => X (horoSymm w) a)
      ((fderiv ℝ (fun w => X w a) v).comp (fderiv ℝ horoSymm x)) x := fun a =>
    HasFDerivAt.comp (g := fun w => X w a) x (hx.symm ▸ (hX a).hasFDerivAt) hψ.hasFDerivAt
  have h2 : HasFDerivAt (fun w => -X (horoSymm w) 2) _ x := (hXψ 2).neg
  have h3 : ∀ a, HasFDerivAt (fun w => Real.exp (-w 0) * X (horoSymm w) a) _ x := fun a =>
    hexp.mul (hXψ a)
  obtain ⟨hY, hY'⟩ := fderiv_triple h2 (h3 0) (h3 1)
  rw [← pushField_eq] at hY hY'
  have hs : ∀ u : Space, fderiv ℝ horoSymm x u = !₂[u 1, u 2, -(v 2 * u 0)] := fun u =>
    (hψ' u).trans (by simp)
  have hs0 : fderiv ℝ horoSymm x (EuclideanSpace.single 0 1) =
      -(v 2 • EuclideanSpace.single 2 (1 : ℝ)) := by
    rw [hs]; ext i; fin_cases i <;> simp
  have hs1 : fderiv ℝ horoSymm x (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [hs]; ext i; fin_cases i <;> simp
  have hs2 : fderiv ℝ horoSymm x (EuclideanSpace.single 2 1) = EuclideanSpace.single 1 (1 : ℝ) := by
    rw [hs]; ext i; fin_cases i <;> simp
  rw [div_eq hY, hY', hY', hY', pushField_eq]
  simp [hs0, hs1, hs2, hx, he, frameDivergence, Canon.frameDeriv, Fin.sum_univ_three]
  ring

end Published2.Links.FrameDivergence
