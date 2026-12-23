/-
Linear symmetries of Schubert's normal form.
-/
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.TwoBridgeCover.ExactTorusMap
import Canon.Lemmas.TwoBridgeCover.SlopeArcs

/-!
# Linear symmetries of Schubert's normal form

A unimodular matrix acts on the pillowcase, and the action extends to the 3-sphere, so that the
points above and beneath the pillowcase are carried to one another.  The shear by two leaves the
bridges alone and changes the slope of the arcs beneath them; the translation by half a period runs
the bridges backwards.

## Main results

* `Knot.PillowLink.exists_homeomorph_linear`
* `Knot.PillowLink.InPosition.of_modEq`: the oriented link of the slope `(q, p)` depends on `q`
  modulo `2p` only.
* `Knot.PillowLink.InPosition.reverse`: the link may be run backwards.
-/

open Real Set Metric Function Knot.TwoBridgeCover
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

/-- A unimodular matrix acts on the pillowcase by a homeomorphism of the sphere that preserves the
orientation, above and beneath the equator. -/
theorem exists_homeomorph_linear {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation H ∧
        ∀ (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ε x y : ℝ), ε ^ 2 = 1 →
          z.1 = pillowPoint ε x y → (H z).1 = pillowPoint ε (a * x + b * y) (c * x + d * y) := by
  obtain ⟨E, hE, hEi⟩ := exists_isExactTorusMap h
  obtain ⟨φ, hφb, hφ⟩ := exists_rayChange (ρ := fun q => pillowDepth (E.symm q)) (ρ' := pillowDepth)
    (continuous_pillowDepth.comp E.symm.continuous) continuous_pillowDepth
    (fun q => pillowDepth_pos _) pillowDepth_pos (fun q => pillowDepth_le_one _) pillowDepth_le_one
    fun q => by
      have hT : IsTorusMap E a b c d := ⟨h, 1, 1, one_pow 2, one_pow 2, hE.2⟩
      rw [pillowDepth_eq_one_iff, pillowDepth_eq_one_iff]
      exact ⟨fun h => by simpa using hT.mapsTo_corners h, fun h => hT.symm.mapsTo_corners h⟩
  have hψ : ∀ z, φ (Homeomorph.SphereCone.coneHomeomorph E (innerPillow z)) =
      innerPillow (torusFun a b c d 1 1 z) := fun z => by
    have hpos := pillowDepth_pos (pillow z)
    have hn : ‖pillowDepth (pillow z) • (pillow z).1‖ = pillowDepth (pillow z) := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (pillow z).2, mul_one, Real.norm_of_nonneg hpos.le]
    have h0 : pillowDepth (pillow z) • (pillow z).1 ≠ 0 :=
      smul_ne_zero hpos.ne' (ne_zero_of_mem_unit_sphere _)
    refine Subtype.ext ((hφ (E (pillow z)) _ ?_).trans ?_)
    · rw [E.symm_apply_apply, Homeomorph.SphereCone.coneHomeomorph_apply, coe_innerPillow,
        Homeomorph.SphereCone.cone_of_ne_zero _ h0, hn]
      congr 3
      refine Subtype.ext ?_
      change ‖pillowDepth (pillow z) • (pillow z).1‖⁻¹ • _ = _
      rw [hn, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    · rw [hE.2, coe_innerPillow]
  have hb : ∀ q, ((Homeomorph.SphereCone.coneHomeomorph E).trans φ) (toBall q) = toBall (E q) :=
    fun q => by
      have h : Homeomorph.SphereCone.coneHomeomorph E (toBall q) = toBall (E q) :=
        Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one E (mem_sphere_zero_iff_norm.1 q.2))
      rw [Homeomorph.trans_apply, h, hφb]
  obtain ⟨H, hH, hup, hlo⟩ := exists_isotopicB_refl_glue _ _ hb hb hEi
  refine ⟨H, isOrientationPreserving_of_isotopicB_refl hH isOpen_univ fun _ => rfl,
    fun z ε x y hε hz => ?_⟩
  have he : ∀ (m n : ℤ) (s t : ℝ), Circle.exp (π * s) ^ m * Circle.exp (π * t) ^ n =
      Circle.exp (π * (m * s + n * t)) := fun m n s t => by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    ring
  have hM : torusFun a b c d 1 1 (Circle.exp (π * x), Circle.exp (π * y)) =
      (Circle.exp (π * (a * x + b * y)), Circle.exp (π * (c * x + d * y))) := by
    simp only [torusFun, one_mul, he]
  have hz' : z = hemisphere ε hε (innerPillow (Circle.exp (π * x), Circle.exp (π * y))) :=
    Subtype.ext (hz.trans (coe_hemisphere_innerPillow hε x y).symm)
  have key : H z = hemisphere ε hε (innerPillow (torusFun a b c d 1 1
      (Circle.exp (π * x), Circle.exp (π * y)))) := by
    rw [hz']
    rcases sq_eq_one_iff.1 hε with rfl | rfl
    · rw [hup, Homeomorph.trans_apply, hψ]
    · rw [hlo, Homeomorph.trans_apply, hψ]
  rw [key, hM, coe_hemisphere_innerPillow hε]
  rfl

/-- Every point of the pillowcase is a point of the sphere. -/
theorem exists_coe_eq_pillowPoint {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ) :
    ∃ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, z.1 = pillowPoint ε x y :=
  ⟨_, coe_hemisphere_innerPillow hε x y⟩

/-- A shear by an even number carries the four arcs of Schubert's normal form to those for a number
`q` that is congruent modulo `2p`, and it leaves the bridges alone. -/
theorem image_arcs_shear {p : ℕ} {q k : ℤ}
    {H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : ∀ (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ε x y : ℝ), ε ^ 2 = 1 →
      z.1 = pillowPoint ε x y → (H z).1 = pillowPoint ε (x + 2 * k * y) y) :
    H '' arcs p q = arcs p (q + k * (2 * p)) ∧
      ∀ t, ∀ b ∈ ({0, 1} : Set ℝ), ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        z.1 = pillowPoint 1 t b → (H z).1 = pillowPoint 1 t b := by
  have hb' : ∀ b ∈ ({0, 1} : Set ℝ), ∃ m : ℤ, (m : ℝ) = b := by
    rintro b (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  have hup : ∀ t, ∀ b ∈ ({0, 1} : Set ℝ), ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      z.1 = pillowPoint 1 t b → (H z).1 = pillowPoint 1 t b := fun t b hb z hz => by
    obtain ⟨m, rfl⟩ := hb' b hb
    rw [hH z 1 t m (one_pow 2) hz]
    refine (pillowPoint_congr 1 (a := k * m) (b := 0) (.inl ⟨?_, by simp⟩)).symm
    push_cast
    ring
  have hlo : ∀ t, ∀ b ∈ ({0, 1} : Set ℝ), ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      z.1 = pillowPoint (-1) (q * t) (p * t + b) →
        (H z).1 = pillowPoint (-1) ((q + k * (2 * p) : ℤ) * t) (p * t + b) := fun t b hb z hz => by
    obtain ⟨m, rfl⟩ := hb' b hb
    rw [hH z (-1) _ _ neg_one_sq hz]
    refine (pillowPoint_congr (-1) (a := k * m) (b := 0) (.inl ⟨?_, by simp⟩)).symm
    push_cast
    ring
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, hup⟩
  · rintro ⟨z, ⟨t, ht, b, hb, h | h⟩, rfl⟩
    · exact ⟨t, ht, b, hb, .inl (hup t b hb z h)⟩
    · exact ⟨t, ht, b, hb, .inr (hlo t b hb z h)⟩
  · rintro ⟨t, ht, b, hb, h | h⟩
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint (one_pow 2) t b
      exact ⟨w, ⟨t, ht, b, hb, .inl hw⟩, Subtype.ext ((hup t b hb w hw).trans h.symm)⟩
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint neg_one_sq (q * t) (p * t + b)
      exact ⟨w, ⟨t, ht, b, hb, .inr hw⟩, Subtype.ext ((hlo t b hb w hw).trans h.symm)⟩

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {p : ℕ} {q : ℤ}

/-- The oriented link in Schubert's normal form depends on `q` modulo `2p` only. -/
theorem InPosition.of_modEq {q' : ℤ} (h : q' ≡ q [ZMOD 2 * p])
    (hK : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) :
    InPosition (arcs p q') (fun b t => pillowPoint 1 t b) K := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h.symm
  obtain ⟨H, hHo, hH⟩ := exists_homeomorph_linear (a := 1) (b := 2 * k) (c := 0) (d := 1) (by ring)
  obtain ⟨hA, hup⟩ := image_arcs_shear (p := p) (q := q) (k := k) (H := H) fun z ε x y hε hz => by
    rw [hH z ε x y hε hz]
    congr 1 <;> push_cast <;> ring
  obtain ⟨g, hg, hgA, hgβ⟩ := hK
  refine ⟨g.trans H, Sphere.IsOrientationPreserving.comp isOpen_univ hHo hg, ?_, fun b hb => ?_⟩
  · rw [show ⇑(g.trans H) = H ∘ g from rfl, image_comp, hgA, hA]
    congr 1
    linear_combination -hk
  · obtain ⟨i, θ, h⟩ := hgβ b hb
    exact ⟨i, θ, fun t ht => hup t b hb _ (h t ht)⟩

/-! ### The reversed link -/

/-- The half turn of four-space that exchanges the ends of both bridges. -/
def endTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[-v 0, v 1, v 2, -v 3]
  invFun v := !₂[-v 0, v 1, v 2, -v 3]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]

/-- The half turn has determinant one. -/
theorem det_endTurn : LinearMap.det (endTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (endTurn.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [endTurn]
  rw [this]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The half turn translates the pillowcase by half a period. -/
theorem endTurn_pillowPoint (ε x y : ℝ) :
    endTurn (pillowPoint ε x y) = pillowPoint ε (1 - x) (-y) := by
  have h : cos (π * (1 - x)) = -cos (π * x) ∧ sin (π * (1 - x)) = sin (π * x) := by
    rw [mul_sub, mul_one, cos_pi_sub, sin_pi_sub]
    exact ⟨rfl, rfl⟩
  ext i
  fin_cases i <;> simp [endTurn, pillowPoint, h, cos_neg, sin_neg]

/-- The link in Schubert's normal form may be run backwards. -/
theorem InPosition.reverse (hq : Odd q)
    (hK : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) :
    InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K.reverse := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨g, hg, hgA, hgβ⟩ := hK
  let R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Manifold.sphereDiffeomorph (n := 3) endTurn).toHomeomorph
  have hRo : PreservesSphereOrientation R :=
    Sphere.isOrientationPreserving_of_det_eq_one endTurn det_endTurn fun _ => rfl
  have hRR : ∀ z, R (R z) = z := fun z => Subtype.ext (endTurn.left_inv z.1)
  have hup : ∀ t, ∀ b ∈ ({0, 1} : Set ℝ),
      endTurn (pillowPoint 1 t b) = pillowPoint 1 (1 - t) b := by
    rintro t b (rfl | rfl)
    · rw [endTurn_pillowPoint, neg_zero]
    · rw [endTurn_pillowPoint]
      exact pillowPoint_congr 1 (a := 0) (b := 1) (.inl ⟨by simp, by norm_num⟩)
  have hsub : ∀ z ∈ arcs p q, R z ∈ arcs p q := by
    rintro z ⟨t, ht, b, hb, h | h⟩
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, b, hb,
        .inl ((congrArg endTurn h).trans (hup t b hb))⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℝ) = b := by
        rcases hb with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
      obtain ⟨r, rfl⟩ := hq
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ((p + m) % 2 : ℤ), ?_,
        .inr ((congrArg endTurn h).trans ((endTurn_pillowPoint _ _ _).trans (pillowPoint_congr (-1)
          (a := r) (b := (p + m) / 2 + (p + m) % 2) (.inl ⟨?_, ?_⟩))))⟩
      · rcases Int.emod_two_eq_zero_or_one (p + m) with h | h <;> simp [h]
      · push_cast
        ring
      · have h2 : ((p + m : ℤ) : ℝ) = 2 * ((p + m) / 2 : ℤ) + ((p + m) % 2 : ℤ) := by
          exact_mod_cast (Int.mul_ediv_add_emod (p + m) 2).symm
        push_cast at h2 ⊢
        linear_combination h2
  refine ⟨g.trans R, Sphere.IsOrientationPreserving.comp isOpen_univ hRo hg, ?_, fun b hb => ?_⟩
  · rw [show K.reverse.carrier = K.carrier from Link.carrier_reorient K _,
      show ⇑(g.trans R) = R ∘ g from rfl, image_comp, hgA]
    exact Subset.antisymm (image_subset_iff.2 hsub) fun z hz => ⟨R z, hsub z hz, hRR z⟩
  · obtain ⟨i, θ, h⟩ := hgβ b hb
    refine ⟨i, StrictMono.orderIsoOfSurjective (fun t => -θ (1 - t))
      (fun s t hst => neg_lt_neg (θ.strictMono (by linarith)))
      (fun s => ⟨1 - θ.symm (-s), by simp⟩), fun t ht => ?_⟩
    have e := h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    show endTurn (g (K i (-(-θ (1 - t))))).1 = _
    rw [neg_neg, e, hup _ b hb, sub_sub_cancel]

end Knot.PillowLink
