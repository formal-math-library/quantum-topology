import Canon.Lemmas.Checks.Plumbing.Uniqueness
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwoStars
import Canon.Lemmas.SurgeredRibbon.Surgery.TubeSupport

/-!
# Surgery on a star makes a circle a trefoil

A star of three circles, framed `-1`, `-2` and `-3`, hangs on a great circle of the 3-sphere: its
centre is a meridian of the great circle, its two leaves are meridians of the centre.  The surgery
on the star is the 3-sphere, and the great circle becomes the torus knot of type `(2, 3)`.

## Main results

* `GukovManolescu.TrefoilSum.exists_isSurgeryMap_torusKnot`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Knot.SphereTube Plumbing Plumbing.TorusModel Manifold3 Manifold3.UnknotSurgery
open Disproofs.GukovManolescu (starWeight twinParent)

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- The leaf of the model, straightened, runs along the diagonal of the middle torus. -/
theorem straighten_leaf (t : ℝ) : TorusModel.straighten (baseLink 1 t) =
    tubeMap 0 (t, Complex.exp ((0 : ℝ) + (t : ℂ) * Complex.I)) := by
  set p : ℝ × ℂ := (0, 3 * Complex.exp (t * Complex.I)) with hp
  have hr := inv_pos.2 (rho_pos p)
  have h3 : wS (tubeMap 0 p) = ((3 * (rho p)⁻¹ : ℝ) : ℂ) * Complex.exp (t * Complex.I) := by
    rw [wS_tubeMap]; simp [hp]; ring
  have hw : wS (tubeMap 0 p) ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (by exact_mod_cast (mul_pos three_pos hr).ne') (Complex.exp_ne_zero _)
  have hph : phase (wS (tubeMap 0 p)) = Complex.exp (t * Complex.I) := by
    rw [h3, phase_real_mul (mul_pos three_pos hr)]
    simp [phase, Complex.norm_exp_ofReal_mul_I]
  have hz : zS (tubeMap 0 p) = ((rho p)⁻¹ : ℝ) := by rw [zS_tubeMap]; simp [hp]
  rw [baseLink_one, TorusModel.straighten]
  refine eq_tubeMap_of_coords (r := Real.cos tiltAngle * (rho p)⁻¹ * (5 / 2))
    (mul_pos (mul_pos cos_tiltAngle_pos hr) (by norm_num)) ?_ ?_
  · rw [zS_tilt, zS_unknotTwist hw, wS_unknotTwist hw, hph, hz, h3]
    push_cast
    ring
  · rw [wS_tilt, zS_unknotTwist hw, wS_unknotTwist hw, hph, hz, h3, Complex.ofReal_zero, zero_add]
    push_cast
    ring

/-- The surgery map of the model carries the leaf to the torus knot, parameter by parameter. -/
theorem baseMap_leaf (t : ℝ) :
    baseMap 2 3 1 1 (baseLink 1 t) = torusKnot 2 3 (by decide) 0 t := by
  rw [baseMap, straighten_leaf, angleMap_exp, torusKnot_apply_eq_tube]
  refine congrArg (tubeMap 0) (Prod.ext ?_ (congrArg Complex.exp ?_))
  · push_cast
    ring
  · push_cast
    ring

/-- The star with its circle: `0` is joined to the centre `1`, and `1` to the leaves `2`, `3`. -/
def starGraph : SimpleGraph (Fin 4) where
  Adj x y := (y.val ≠ 0 ∧ twinParent y = x.val) ∨ (x.val ≠ 0 ∧ twinParent x = y.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

/-- The star with its circle is a star. -/
theorem starGraph_adj_iff : ∀ x y, starGraph.Adj x y ↔ x ≠ y ∧ (x = 1 ∨ y = 1) := by
  change ∀ x y : Fin 4,
    ((y.val ≠ 0 ∧ twinParent y = x.val) ∨ (x.val ≠ 0 ∧ twinParent x = y.val)) ↔ _
  decide

/-- A star that hangs on a great circle can be moved onto the model, the great circle onto the
leaf. -/
theorem exists_diffeomorph_baseLink {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4}
    (h : IsMeridianTree L twinParent) (h0 : ∀ t, L 0 t = greatCircle 0 t) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        ∀ i t, Φ (L i t) = baseLink (Equiv.swap 0 1 i) t := by
  have hG : starGraph.IsTree := isTree_of_parent _ twinParent (by decide) fun _ _ => Iff.rfl
  have hL : IsChainedLink starGraph L :=
    h.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i hi => ⟨⟨twinParent i, (h i hi).1.trans i.isLt⟩, rfl⟩)
      (fun i hi t => by rw [← h0, show i = 0 from Fin.ext hi]; rfl)
      (Equiv.refl _) (fun _ _ => rfl) hG fun i j hi hj => Or.inl ⟨hi, hj.symm⟩
  have hB : IsChainedLink starGraph (baseLink.sublink (Equiv.swap 0 1).toEmbedding) :=
    isMeridianTree_baseLink.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i hi => ⟨0, rfl⟩)
      (fun i hi t => by
        rw [show i = 0 from Fin.ext hi]
        exact baseLink_zero t)
      (Equiv.swap 0 1) (fun i t => by
        change baseLink (Equiv.swap 0 1 (Equiv.swap 0 1 i)) t = _
        rw [Equiv.swap_apply_self]
        rfl) hG fun i j hi hj => by
        obtain rfl : j = 0 := Fin.ext hj
        rw [starGraph_adj_iff]
        revert i
        decide
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := (Checks.Plumbing.isotopicB_of_eq_one hL hB (fun x y hxy => by
      rw [Disproofs.GukovManolescu.sphereLinkingNumber_of_ne h hxy.ne]
      rw [starGraph_adj_iff] at hxy
      revert x y
      decide) fun x y hxy => by
      rw [Link.sphereLinkingNumber_sublink, Equiv.coe_toEmbedding,
        Disproofs.GukovManolescu.sphereLinkingNumber_of_ne isMeridianTree_baseLink fun e =>
          hxy.ne ((Equiv.swap 0 1).injective e)]
      rw [starGraph_adj_iff] at hxy
      revert x y
      decide).exists_diffeomorph_family_sphere
  exact ⟨ψ 1, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1, hψ1⟩

/-- The model of the surgery on the star, framed by integers. -/
theorem exists_modelTube : ∃ B : Tube baseLink,
    (∀ i, (B.corePair (skipOne 2 i)).sphereLinkingNumber 0 1 = starWeight i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) (B.sublink (skipOne 2)) 0 1
        (Manifold.sphereOrientation 3) (baseMap 2 3 1 1) := by
  have h0 := isStage_base (a := 2) (b := 3) (α := 1) (β := 1) (by norm_num)
  obtain ⟨T, h1⟩ := ((h0.neg_coefficient 2 (by simp)).neg_coefficient 3 (by simp)).exists_twist 2
    (by simp) (by simp [baseQ])
  obtain ⟨B, h2⟩ := h1.exists_twist 3 (by simp) (by simp [baseQ])
  refine ⟨B, fun i => (h2.framing _ (skipOne_ne_one 2 i)).trans ?_, cast ?_ h2.surgery⟩
  · fin_cases i <;> simp [skipOne_val, baseW, baseP, starWeight]
  · congr 1
    · funext i
      fin_cases i <;> simp [skipOne_val, baseP]
    · funext i
      fin_cases i <;> simp [skipOne_val, baseQ]

/-- **The surgery on a star makes its circle a trefoil.** -/
theorem exists_isSurgeryMap_torusKnot
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 4}
    (h : IsMeridianTree L twinParent) (h0 : ∀ t, L 0 t = greatCircle 0 t) {T : Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i : Fin 3, (T.corePair i.succ).sphereLinkingNumber 0 1 = starWeight i) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succEmb 3)) 0 1
        (Manifold.sphereOrientation 3) g ∧ ∀ t, g (L 0 t) = torusKnot 2 3 (by decide) 0 t := by
  obtain ⟨B, hBw, hB⟩ := exists_modelTube
  obtain ⟨Φ, hΦ, hL⟩ := exists_diffeomorph_baseLink h h0
  have hs : ∀ i : Fin 3, Equiv.swap 0 1 i.succ = skipOne 2 i := by decide
  have hL1 : ∀ t, Φ (L 0 t) = baseLink 1 t := hL 0
  let A : Tube (baseLink.sublink (skipOne 2)) :=
    ((T.sublink (Fin.succEmb 3)).mapDiffeo Φ).copy _ fun i t =>
      (congrArg (fun a => baseLink a t) (hs i)).symm.trans (hL i.succ t).symm
  have hAT : ∀ i p, A i p = Φ (T i.succ p) := fun _ _ => rfl
  obtain ⟨g, hg, he⟩ := Tube.exists_isSurgeryMap_eqOn A (B.sublink (skipOne 2))
    (Tube.PreservesOrientation.mapDiffeo (T := T.sublink (Fin.succEmb 3)) (fun i => hT _) hΦ)
    (fun i => (Export.SphereGluing.sphereLinkingNumber_corePair_of_eq Φ hΦ (hAT i)).trans
      ((hw i).trans (hBw i).symm)) hB
  refine ⟨g ∘ Φ, Export.SphereGluing.isSurgeryMap_comp_of_eqOn hg (fun i => hT _) Φ hΦ
    fun i t w _ => rfl, fun t => ?_⟩
  rw [← baseMap_leaf, Function.comp_apply, hL1]
  refine he _ (fun i p e => ?_) fun i p e => ?_
  · rw [hAT, ← hL1, ← T.core] at e
    exact Fin.succ_ne_zero i (T.injective (Φ.injective e)).1
  · rw [← B.core] at e
    exact skipOne_ne_one 2 i (congrArg Fin.val (B.injective e).1)

end GukovManolescu.TrefoilSum

end
