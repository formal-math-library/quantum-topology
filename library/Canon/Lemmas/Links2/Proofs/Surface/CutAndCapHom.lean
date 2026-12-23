/-
Capping the diffeomorphisms that are the identity near a curve.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Lemmas.Links2.Proofs.Surface.CutAndCap
import Canon.Lemmas.Links2.Subsurface.Capping
import Canon.Published2.Subsurface.Extension

/-!
# Capping the diffeomorphisms that are the identity near a curve

The proofs cut a closed oriented surface along a simple closed curve, cap the two sides by discs,
and carry the diffeomorphisms that are the identity near the curve to the new surface.  When a thin
open strip about the curve is removed, what is left of the old surface is a part of the new one,
with two discs as its complement: this is a capping in the official sense.  A diffeomorphism that
fixes the closed strip restricts to what is left, and the official extension of the restriction by
the identity is the diffeomorphism of the proofs.

## Main results

* `Published2.Links.CutAndCap.isCapping`
* `Published2.Links.CutAndCap.capHom_eq`
* `Published2.Links.CutAndCap.exists_capHom_eq`
-/

open Function Metric Set Topology Canon Published2.Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  (c : γ.CutAndCap)

/-- What is left of the surface when an open strip about the curve is removed. -/
def remainder (δ : ℝ) : Set S.carrier :=
  (c.band '' {q | |q.2| < δ})ᶜ

/-- The rest of the surface in the capped surface. -/
def inclusion (δ : ℝ) (x : remainder c δ) : c.surface.carrier :=
  c.toFun x

/-- The two caps. -/
def cap (b : Bool) : EuclideanSpace ℝ (Fin 2) → c.surface.carrier :=
  bif b then c.disc₁ else c.disc₂

/-- The two discs in the capped surface that take the place of the strip. -/
def disc (δ : ℝ) (b : Bool) (z : ℂ) : c.surface.carrier :=
  cap c b (δ • Complex.orthonormalBasisOneI.repr z)

variable {c} {δ : ℝ}

/-- The points of the band off the curve go to the caps. -/
theorem exists_cap_eq {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    ∃ b v, ‖v‖ = |q.2| ∧ cap c b v = c.toFun (c.band q) := by
  rcases hq.lt_or_gt with h | h
  · exact ⟨false, _, by simp [norm_turnPolar], (c.toFun_band_neg q h).symm⟩
  · exact ⟨true, _, norm_turnPolar q, (c.toFun_band_pos q h).symm⟩

/-- The points of the caps off the centres come from the band. -/
theorem exists_band_eq (b : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ q : ℝ × ℝ, |q.2| = ‖v‖ ∧ q.2 ≠ 0 ∧ c.toFun (c.band q) = cap c b v := by
  have hn := norm_pos_iff.2 hv
  cases b
  · refine ⟨((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), -‖v‖), by simp,
      by simpa using hv, ?_⟩
    rw [c.toFun_band_neg _ (by simpa using hv), neg_neg, turnPolar_arg]
    rfl
  · refine ⟨((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), ‖v‖), by simp,
      by simpa using hv, ?_⟩
    rw [c.toFun_band_pos _ hn, turnPolar_arg]
    rfl

/-- The curve lies in every strip. -/
theorem remainder_subset (hδ : 0 < δ) : remainder c δ ⊆ γ.rangeᶜ := by
  rintro _ hx ⟨t, rfl⟩
  exact hx ⟨(t, 0), by simpa using hδ, c.band_core t⟩

/-- The centres of the caps. -/
theorem cap_zero_mem (b : Bool) : cap c b 0 ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) := by
  cases b
  · exact .inr rfl
  · exact .inl rfl

/-- The caps are embedded. -/
theorem isOpenEmbedding_cap (b : Bool) : IsOpenEmbedding (cap c b) := by
  cases b
  · exact .of_continuous_injective_isOpenMap c.isLocalDiffeomorph_disc₂.contMDiff.continuous
      c.injective_disc₂ c.isLocalDiffeomorph_disc₂.isOpenMap
  · exact .of_continuous_injective_isOpenMap c.isLocalDiffeomorph_disc₁.contMDiff.continuous
      c.injective_disc₁ c.isLocalDiffeomorph_disc₁.isOpenMap

/-- The caps are disjoint. -/
theorem disjoint_cap {b b' : Bool} (h : b ≠ b') :
    Disjoint (range (cap c b)) (range (cap c b')) := by
  cases b <;> cases b'
  · exact absurd rfl h
  · exact c.disjoint_discs.symm
  · exact c.disjoint_discs
  · exact absurd rfl h

/-- The open discs are the points of the caps near the centres. -/
theorem image_disc_ball (hδ : 0 < δ) (b : Bool) : disc c δ b '' ball 0 1 = cap c b '' ball 0 δ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ.le, LinearIsometryEquiv.norm_map]
    exact mul_lt_of_lt_one_right hδ hz
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Complex.orthonormalBasisOneI.repr.symm (δ⁻¹ • v), ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hv ⊢
      rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        inv_mul_lt_iff₀ hδ, mul_one]
      exact hv
    · rw [disc, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hδ.ne']

/-- **The capped surface.**  What is left of the surface when an open strip about the curve is
removed, with the two discs, is officially a capping of two boundary circles. -/
theorem isCapping (hδ : 0 < δ) : IsCapping (inclusion c δ) (disc c δ) where
  isClosedEmbedding := by
    have hcl : IsClosed (remainder c δ) := by
      refine (c.isAnnularBand_band.isLocalDiffeomorph.isOpenMap _ ?_).isClosed_compl
      exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have := isCompact_iff_compactSpace.1 hcl.isCompact
    refine Continuous.isClosedEmbedding ?_ fun x y h => Subtype.ext ?_
    · exact c.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val fun x =>
        remainder_subset hδ x.2
    · exact c.leftInvOn.injOn (remainder_subset hδ x.2) (remainder_subset hδ y.2) h
  isOpenEmbedding b := (isOpenEmbedding_cap b).comp
    ((Homeomorph.smulOfNeZero δ hδ.ne').isOpenEmbedding.comp
      Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding)
  disjoint b b' h := (disjoint_cap h).mono (image_subset_iff.2 fun _ _ => mem_range_self _)
    (image_subset_iff.2 fun _ _ => mem_range_self _)
  locallyFinite := locallyFinite_of_finite _
  range_eq := by
    simp only [image_disc_ball hδ]
    ext y
    rw [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨x, rfl⟩ b ⟨v, hv, h⟩
      have hx := remainder_subset hδ x.2
      rcases eq_or_ne v 0 with rfl | hv0
      · exact c.mapsTo_toFun hx ((congrArg (· ∈ _) h).mp (cap_zero_mem b))
      · obtain ⟨q, hq, hq0, hqv⟩ := exists_band_eq (c := c) b hv0
        refine x.2 ⟨q, ?_, ?_⟩
        · simpa [hq] using hv
        · exact c.leftInvOn.injOn (band_mem_compl_range c hq0) hx (hqv.trans h)
    · intro hy
      have hy0 : y ∉ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) := by
        rintro (rfl | rfl)
        · exact hy true ⟨0, mem_ball_self hδ, rfl⟩
        · exact hy false ⟨0, mem_ball_self hδ, rfl⟩
      refine ⟨⟨c.invFun y, ?_⟩, c.rightInvOn hy0⟩
      rintro ⟨q, hq, h⟩
      have hq0 : q.2 ≠ 0 := fun h0 => c.mapsTo_invFun hy0 (h ▸ ⟨q.1, by
        rw [← c.band_core, ← h0]⟩)
      obtain ⟨b, v, hv, hbv⟩ := exists_cap_eq (c := c) hq0
      refine hy b ⟨v, ?_, ?_⟩
      · simpa [hv] using hq
      · rw [hbv, h, c.rightInvOn hy0]

variable (f : γ.germStabilizer)
  (hf : ∀ q : ℝ × ℝ, |q.2| ≤ δ → (f.1 : S.carrier ≃ₜ S.carrier) (c.band q) = c.band q)

include hf in
/-- A diffeomorphism that fixes the closed strip carries what is left to itself. -/
theorem mem_remainder_iff (x : S.carrier) :
    x ∈ remainder c δ ↔ (f.1 : S.carrier ≃ₜ S.carrier) x ∈ remainder c δ := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (hf q (le_of_lt hq)).symm⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, (f.1 : S.carrier ≃ₜ S.carrier).injective ((hf q (le_of_lt hq)).trans h)⟩

/-- The restriction of a diffeomorphism that fixes the closed strip to what is left; it fixes the
two capped circles, its frontier in the capped surface. -/
def restrict (hδ : 0 < δ) :
    Homeomorph.fixing (inclusion c δ ⁻¹' frontier (range (inclusion c δ))) :=
  ⟨(f.1 : S.carrier ≃ₜ S.carrier).subtype (mem_remainder_iff f hf), fun x hx => Subtype.ext <| by
    rw [(isCapping hδ).preimage_frontier] at hx
    obtain ⟨b, z, hz, h⟩ := mem_iUnion.1 hx
    have hv : ‖δ • Complex.orthonormalBasisOneI.repr z‖ = δ := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, LinearIsometryEquiv.norm_map,
        mem_sphere_zero_iff_norm.1 hz, mul_one]
    obtain ⟨q, hq, hq0, hqv⟩ := exists_band_eq (c := c) b (norm_pos_iff.1 (hv.symm ▸ hδ))
    have hxq : c.band q = x := c.leftInvOn.injOn (band_mem_compl_range c hq0)
      (remainder_subset hδ x.2) (hqv.trans h)
    change (f.1 : S.carrier ≃ₜ S.carrier) x = x
    rw [← hxq, hf q (hq.trans hv).le]⟩

/-- **Capping a diffeomorphism.**  Let `f` be a diffeomorphism that is the identity near the curve,
and fix a strip about the curve that `f` fixes.  The diffeomorphism of the capped surface that the
proofs attach to `f` is the official extension by the identity of the restriction of `f` to what is
left outside the strip. -/
theorem capHom_eq (hδ : 0 < δ) :
    (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) =
      Subsurface.extendHomeomorph (isCapping hδ).isClosedEmbedding (restrict f hf hδ) := by
  refine Homeomorph.ext fun y => ?_
  by_cases hy : y ∈ range (inclusion c δ)
  · obtain ⟨x, rfl⟩ := hy
    refine (c.capHom_apply_toFun f (remainder_subset hδ x.2)).trans ?_
    exact ((isCapping hδ).isClosedEmbedding.injective.extend_apply
      (inclusion c δ ∘ (restrict f hf hδ).1) id x).symm
  · refine Eq.trans ?_ (extend_apply' _ _ _ hy).symm
    rw [(isCapping hδ).range_eq, notMem_compl_iff, mem_iUnion] at hy
    obtain ⟨b, hb⟩ := hy
    obtain ⟨v, hv, rfl⟩ := image_disc_ball hδ b ▸ hb
    rcases eq_or_ne v 0 with rfl | hv0
    · exact c.capHom_apply_of_mem f (cap_zero_mem b)
    · obtain ⟨q, hq, hq0, hqv⟩ := exists_band_eq (c := c) b hv0
      rw [← hqv, c.capHom_apply_toFun f (band_mem_compl_range c hq0), hf q]
      · rfl
      · exact hq.trans_le (mem_ball_zero_iff.1 hv).le

/-- **Every diffeomorphism that is the identity near the curve** fixes a strip about the curve, so
that the official extension by the identity gives its value in the proofs. -/
theorem exists_capHom_eq (c : γ.CutAndCap) (f : γ.germStabilizer) :
    ∃ (δ : ℝ) (hδ : 0 < δ)
      (hf : ∀ q : ℝ × ℝ, |q.2| ≤ δ → (f.1 : S.carrier ≃ₜ S.carrier) (c.band q) = c.band q),
      (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) =
        Subsurface.extendHomeomorph (isCapping hδ).isClosedEmbedding (restrict f hf hδ) := by
  obtain ⟨δ, hδ, hf⟩ := SimpleClosedCurve.exists_strip_fixed f.2 c.isAnnularBand_band c.band_core
  exact ⟨δ, hδ, hf, capHom_eq f hf hδ⟩

end Published2.Links.CutAndCap
