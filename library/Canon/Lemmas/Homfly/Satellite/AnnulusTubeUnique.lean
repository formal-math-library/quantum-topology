/-
The satellites of a torus knot do not depend on the tube.
-/
import Canon.Homfly.TorusKnotTube
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.Satellite.TubeUnique

/-!
# Tubes around torus knots: independence and composition

Two tubes around one torus knot are tubular families of one framed link, made of the core of the
first tube and its image of the vertical field, so they give equal maps of skeins of the annulus
and of three-space.

## Main results

* `Homfly.Annulus.IsTorusKnotTube.pushMap_eq`: the maps of two tubes are equal.
* `Homfly.IsEmbeddingFamily.of_subset`: a family into a surface is a family into a larger one.
* `Homfly.ClosedSkein.pushMap_id_pushMap`: the map into the larger surface factors through the
  inclusion.
-/

noncomputable section

namespace Homfly

open Set Function Manifold Annulus
open Braid.ClosedBraid (cyl cyl_eq_cyl contDiff_cyl cyl_add_int_mul_two_pi)
open scoped ContDiff

variable {F F' F'' : Set ℂ} {k : ℕ}

/-- A family of embeddings into a surface is one into every larger surface. -/
theorem IsEmbeddingFamily.of_subset {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (h : thickening F' ⊆ thickening F'') :
    IsEmbeddingFamily (fun _ => F) F'' E :=
  ⟨hE.contDiffOn, hE.preservesAt, hE.eq_imp, fun i _ hp => h (hE.mapsTo i hp)⟩

/-- Pushing by a map and then by the inclusion is pushing by the map. -/
theorem ClosedSkein.pushMap_id_pushMap {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' fun _ : Fin 1 => E)
    (hI : IsEmbeddingFamily (fun _ => F') F'' fun _ : Fin 1 => id)
    (hE' : IsEmbeddingFamily (fun _ => F) F'' fun _ : Fin 1 => E) {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    (a : ClosedSkein F x v z) :
    pushMap hI x v z (fun _ => pushMap hE x v z fun _ => a) = pushMap hE' x v z fun _ => a := by
  let P := (MultilinearMap.ofSubsingleton R (ClosedSkein F x v z) _ (0 : Fin 1)).symm
    (pushMap hE x v z)
  let I := (MultilinearMap.ofSubsingleton R (ClosedSkein F' x v z) _ (0 : Fin 1)).symm
    (pushMap hI x v z)
  let P' := (MultilinearMap.ofSubsingleton R (ClosedSkein F x v z) _ (0 : Fin 1)).symm
    (pushMap hE' x v z)
  show I (P a) = P' a
  induction a using ClosedSkein.induction_mk with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r D =>
    simp only [map_smul]
    refine congrArg (r • ·) ?_
    show pushMap hI x v z (fun _ => pushMap hE x v z fun _ => mk x v z D) =
      pushMap hE' x v z fun _ => mk x v z D
    rw [pushMap_mk hE x v z fun _ => D, pushMap_mk hI x v z fun _ => hE.push fun _ => D,
      pushMap_mk hE' x v z fun _ => D]
    refine congrArg (fun q => proj F'' x v z (Finsupp.single q 1))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    refine (hI.points_pushUnion fun _ => (hE.push fun _ => D).2).trans
      (Eq.trans ?_ (hE'.points_pushUnion fun _ => D.2).symm)
    refine iUnion_congr fun _ => ?_
    rw [show pushPoints (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id by
      funext q; simp [pushPoints], image_id]
    exact (hE.points_pushUnion fun _ => D.2).trans (iUnion_const _)

namespace Annulus

variable {m : ℕ} {n : ℤ} {E E' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Two tubes around one torus knot give one map** of skeins of the annulus. -/
theorem IsTorusKnotTube.pushMap_eq (h : IsTorusKnotTube m n E) (h' : IsTorusKnotTube m n E')
    (hE : IsEmbeddingFamily (fun _ => region) F fun _ : Fin 1 => E)
    (hE' : IsEmbeddingFamily (fun _ => region) F fun _ : Fin 1 => E') {R : Type*} [CommRing R] (x v : Rˣ)
    (z : R) : ClosedSkein.pushMap hE x v z = ClosedSkein.pushMap hE' x v z := by
  have hcyl : ContDiff ℝ ∞ fun t => cyl (3 / 2, 0) t := contDiff_cyl contDiff_const contDiff_id
  have hper : Periodic (fun t => cyl ((3 / 2 : ℝ), (0 : ℝ)) t) (2 * Real.pi) := fun t => by
    simpa using cyl_add_int_mul_two_pi ((3 / 2 : ℝ), (0 : ℝ)) t 1
  have hcd : ∀ t, deriv (fun t => cyl ((3 / 2 : ℝ), (0 : ℝ)) t) t =
      !₂[-(3 / 2 * Real.sin t), 3 / 2 * Real.cos t, 0] := fun t => by
    refine (hasDerivAt_of_coord fun l => ?_).deriv
    fin_cases l <;> simp [cyl]
    exacts [by simpa using (Real.hasDerivAt_cos t).const_mul (3 / 2 : ℝ),
      (Real.hasDerivAt_sin t).const_mul _, hasDerivAt_const _ _]
  have hd : ∀ t, deriv (fun s => E (cyl (3 / 2, 0) s)) t =
      fderiv ℝ E (cyl (3 / 2, 0) t) (deriv (fun s => cyl (3 / 2, 0) s) t) := fun t =>
    h.1.deriv_comp 0 (hcyl.differentiable (by simp) t) (mem_thickening_core t)
  let L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun _ t => E (cyl (3 / 2, 0) t)
      contMDiff' := fun _ => (h.1.contDiff_comp 0 hcyl mem_thickening_core).contMDiff
      periodic' := fun _ => hper.comp E
      injective' := fun i j s t e => by
        obtain ⟨-, e'⟩ := h.1.eq_imp 0 0 _ (mem_thickening_core s) _ (mem_thickening_core t) e
        exact ⟨Subsingleton.elim i j, (cyl_eq_cyl (by norm_num) (by norm_num) e').2⟩
      mfderiv_ne_zero' := fun _ t e => by
        have e1 : deriv (fun s => E (cyl (3 / 2, 0) s)) t = 0 := by
          rw [mfderiv_eq_fderiv] at e
          rw [← fderiv_apply_one_eq_deriv, e]
          rfl
        rw [hd, ← map_zero (fderiv ℝ E (cyl (3 / 2, 0) t))] at e1
        have e2 := h.1.fderiv_injective 0 (mem_thickening_core t) e1
        rw [hcd] at e2
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e2
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e2
        simp at h0 h1
        nlinarith [Real.sin_sq_add_cos_sq t]
      framing := fun _ t => fderiv ℝ E (cyl (3 / 2, 0) t) vertical
      contDiff_framing' := fun _ =>
        h.1.contDiff_fderiv_comp 0 hcyl contDiff_const mem_thickening_core
      periodic_framing' := fun _ => hper.comp fun p => fderiv ℝ E p vertical
      not_tangent' := fun _ t c e => by
        rw [hd, ← map_smul] at e
        have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
          (h.1.fderiv_injective 0 (mem_thickening_core t) e)
        rw [hcd] at e2
        simp [vertical] at e2 }
  have hsub : thickening region ⊆ thickening univ := fun p _ => by simp [thickening]
  have h1 : IsTubularFamily L fun _ => E :=
    ⟨h.1.of_subset hsub, fun _ t => ⟨rfl, 1, 0, one_pos, by simp [L]⟩⟩
  have h2 : IsTubularFamily L fun _ => E' := by
    refine ⟨h'.1.of_subset hsub, fun _ t => ?_⟩
    obtain ⟨hc, e, b, he, hv⟩ := h.2 t
    obtain ⟨hc', e', b', he', hv'⟩ := h'.2 t
    have hfun : (fun s => E (cyl (3 / 2, 0) s)) = fun u : ℝ => torusPoint (m * u) (n * u) :=
      funext fun s => (h.2 s).1
    refine ⟨hc'.trans hc.symm, e' / e, b' - e' / e * b, div_pos he' he, ?_⟩
    show fderiv ℝ E' _ vertical = (e' / e) • fderiv ℝ E _ vertical +
      (b' - e' / e * b) • deriv (fun s => E (cyl (3 / 2, 0) s)) t
    rw [hfun, hv, hv', smul_add, smul_smul, smul_smul, sub_smul,
      div_mul_cancel₀ e' he.ne']
    abel
  exact h1.pushMap_eq_of_isEmbeddingFamily h2 hE hE' x v z

end Annulus

end Homfly
