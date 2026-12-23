import Canon.Lemmas.Links2.Proofs.Kirby.FramedLinkMoves
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Published2.CylinderTwist.Link

/-!
# Full twists in the vertical cylinder

The proofs twist the strands of a link of `ℝ³` in the vertical cylinder of radius one and height two
about the origin.  This is the official twist in a solid cylinder, for one linear embedding of the
cylinder and one profile.

## Main results

* `Published2.Links.CylinderTwist.twist_eq_fullTwist`: the twists of space.
* `Published2.Links.CylinderTwist.twistedLink_eq`: the twisted links.
* `Published2.Links.CylinderTwist.fullTwisted_eq`: the twisted framed links.
* `Published2.Links.CylinderTwist.exists_isFennRourkeBlowDown_fullTwisted`: surgery on a component
  with framing `±1`.
-/

open Metric Set Published2.CylinderTwist
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CylinderTwist

/-- The vertical cylinder of radius one between the heights `-1` and `1`, as the image of the
standard one. -/
def cylinder :
    (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.re, p.1.im, 2 * p.2 - 1]
  invFun q := (⟨q 0, q 1⟩, (q 2 + 1) / 2)
  left_inv p := by simp
  right_inv q := by
    ext i
    fin_cases i <;> simp
    ring
  contMDiff_toFun := by
    have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [hre, him, (contDiff_const.mul contDiff_snd).sub contDiff_const]
  contMDiff_invFun := by
    have h (i : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine ContDiff.contMDiff (ContDiff.prodMk ?_ (((h 2).add contDiff_const).div_const 2))
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((h 0).prodMk (h 1))

/-- It is a smooth embedding of `ℂ × ℝ` as an open subset. -/
theorem isCylinder_cylinder : IsCylinder 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder :=
  ⟨cylinder.isLocalDiffeomorph, cylinder.injective⟩

/-- The profile of the proofs. -/
theorem isProfile_smoothTransition : IsProfile Real.smoothTransition :=
  ⟨Real.smoothTransition.contDiff, fun _ h => Real.smoothTransition.zero_of_nonpos h,
    fun _ h => Real.smoothTransition.one_of_one_le h⟩

/-- The distance of a point of space from the axis of the cylinder. -/
theorem normSq_symm (q : EuclideanSpace ℝ (Fin 3)) :
    ‖(cylinder.symm q).1‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
  rfl

/-- The wall of the cylinder. -/
theorem image_wall_eq : cylinder '' (sphere 0 1 ×ˢ Icc 0 1) = Canon.twistWall := by
  refine (cylinder.toEquiv.image_eq_preimage_symm _).trans (Set.ext fun q => ?_)
  change _ ∈ sphere 0 1 ∧ (0 ≤ (q 2 + 1) / 2 ∧ (q 2 + 1) / 2 ≤ 1) ↔
    q 0 ^ 2 + q 1 ^ 2 = 1 ∧ |q 2| ≤ 1
  rw [← normSq_symm, mem_sphere_zero_iff_norm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    abs_le]
  refine and_congr Iff.rfl ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]

/-- The map of space with which the official twist in the vertical cylinder is defined is the full
twist of the proofs. -/
theorem twistMap_eq_fullTwist (k : ℤ) :
    twistMap isCylinder_cylinder.isOpenEmbedding Real.smoothTransition k = Canon.fullTwist k := by
  funext q
  obtain ⟨p, hq⟩ := cylinder.surjective q
  obtain rfl : cylinder p = q := hq
  have hp : ‖p.1‖ ^ 2 = cylinder p 0 ^ 2 + cylinder p 1 ^ 2 := by
    rw [← normSq_symm, cylinder.symm_apply_apply]
  have h1 : ‖p.1‖ < 1 ↔ cylinder p 0 ^ 2 + cylinder p 1 ^ 2 < 1 := by
    rw [← hp, sq_lt_one_iff₀ (norm_nonneg _)]
  by_cases h : ‖p.1‖ < 1
  · rw [twistMap_apply _ h, Canon.fullTwist, if_pos (h1.1 h)]
    have ht : (cylinder p 2 + 1) / 2 = p.2 := by
      change (2 * p.2 - 1 + 1) / 2 = p.2
      ring
    have he (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ ∧ (Circle.exp θ : ℂ).im = Real.sin θ := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact ⟨rfl, rfl⟩
    rw [ht, mul_assoc (2 * Real.pi)]
    ext i
    fin_cases i
    · change ((Circle.exp _ : ℂ) * p.1).re = _
      rw [Complex.mul_re, (he _).1, (he _).2]
      rfl
    · change ((Circle.exp _ : ℂ) * p.1).im = _
      rw [Complex.mul_im, (he _).1, (he _).2, add_comm]
      rfl
    · rfl
  · rw [Canon.fullTwist, if_neg fun h' => h (h1.2 h'), twistMap_of_notMem]
    rintro ⟨p', ⟨hp', -⟩, h'⟩
    exact h (cylinder.injective h' ▸ mem_ball_zero_iff.1 hp')

/-- **Full twists.**  The official twist in the vertical cylinder, a homeomorphism of the complement
of the wall, is the one of the proofs. -/
theorem twist_eq_fullTwist (k : ℤ) (q : ↥(cylinder '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ) :
    (twist isCylinder_cylinder.isOpenEmbedding isProfile_smoothTransition k q :
      EuclideanSpace ℝ (Fin 3)) = Canon.fullTwist k q :=
  congrFun (twistMap_eq_fullTwist k) q

/-- **Twisted links.**  For every link of `ℝ³` that misses the wall, in any numbering of its
components, the twisted link of the proofs is the official one. -/
theorem twistedLink_eq (L : Canon.Link) (k : ℤ) (hw : ∀ i t, L.curve i t ∉ Canon.twistWall) {n : ℕ}
    (e : Fin n ≃ Fin L.numComponents) :
    Knot.Link.ofPeriodOne (L.fullTwisted k hw) e =
      twistedLink isCylinder_cylinder isProfile_smoothTransition k (Knot.Link.ofPeriodOne L e)
        (fun i t => image_wall_eq ▸ hw (e i) ((2 * Real.pi)⁻¹ * t)) :=
  Knot.Link.ext fun _ _ => (congrFun (twistMap_eq_fullTwist k) _).symm

/-- **Twisted framed links.**  The proofs twist the components of a framed link of `ℝ³` other than
one: the official twist carries these components along, and its derivative their normal fields. -/
theorem fullTwisted_eq (A : Canon.SpatialFramedLink) (k : ℤ) {n : ℕ}
    (e : Option (Fin n) ≃ Fin A.numComponents)
    (hw : ∀ i t, A.curve (e (some i)) t ∉ Canon.twistWall) (i : Fin n) (t : ℝ) :
    (A.fullTwisted k n e hw).curve i t =
        twist isCylinder_cylinder.isOpenEmbedding isProfile_smoothTransition k
          ⟨A.curve (e (some i)) t, image_wall_eq ▸ hw i t⟩ ∧
      (A.fullTwisted k n e hw).framing i t =
        fderiv ℝ (twistMap isCylinder_cylinder.isOpenEmbedding Real.smoothTransition k)
          (A.curve (e (some i)) t) (A.framing (e (some i)) t) := by
  rw [twist_eq_fullTwist, twistMap_eq_fullTwist]
  exact ⟨rfl, rfl⟩

/-- **Blow-downs.**  The proofs delete a component of a framed link of `ℝ³` and give `-ε` full
twists to the others.  If the deleted component is the unit circle about the axis of the cylinder
with framing `ε = ±1`, this is officially the surgery on an unknotted component, up to isotopy. -/
theorem exists_isFennRourkeBlowDown_fullTwisted {A : Canon.SpatialFramedLink} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) {n : ℕ} (e : Option (Fin n) ≃ Fin A.numComponents)
    (hw : ∀ i t, A.curve (e (some i)) t ∉ Canon.twistWall)
    (hK : range (A.curve (e none)) = Canon.horizontalUnitCircle)
    (hf : A.framingNumber (e none) = ε) :
    ∃ (l m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (SpatialFramedLink.sphereLink A).IsotopicB L ∧ _root_.Kirby.IsFennRourkeBlowDown L L' ∧
        L'.IsotopicB (SpatialFramedLink.sphereLink (A.fullTwisted (-ε) n e hw)) := by
  have h (F : Canon.SpatialFramedLink) : F.IsIsotopicUnoriented F :=
    (Canon.SpatialFramedLink.isIsotopic_refl F).isIsotopicUnoriented
  have hA : A.IsUnitCircleSurgery (A.fullTwisted (-ε) n e hw) :=
    ⟨e, ε, hε, hK, hf, fun i t => ⟨hw i t, rfl, rfl⟩⟩
  exact KirbyMoves.isUnknotSurgery_iff.1 ⟨A, _, h A, hA, h _⟩

end Published2.Links.CylinderTwist
