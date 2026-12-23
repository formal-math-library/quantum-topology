/-
Skeins of the collar of the first handlebody of a splitting act by gluing cylinders.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Inside
import Canon.Lemmas.FurtherNotions.QuantumAction.CylinderGluing
import Canon.Lemmas.Skein.StackIsotopy
import Canon.Lemmas.WRT.HeegaardCollar
import Canon.Lemmas.WRT.SkeinOperator

/-!
# The action of the collar by gluing cylinders

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  The skeins of `F × ℝ` act on
those of the first handlebody through the collar of its boundary.  The closed first handlebody `H`
is also the gluing of `H` and the cylinder over its boundary, which fills a part of the collar, and
the action adds a framed link of `F × ℝ` in this cylinder.

## Main results

* `FurtherNotions.QuantumAction.exists_isGluing_collarAction`: the action of a framed link.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.ColouredCylinder

noncomputable section

namespace FurtherNotions.QuantumAction

/-- The depths at which the cylinder fills the outgoing collar below the height `δ` are, with the
opposite sign, heights of the collar of the first handlebody. -/
theorem exists_lowerCollar_eq_neg {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      ∀ t, lowerCollar (h t) = -SmoothReparam.shrink δ (1 - β (Real.sigmoid t)) := by
  have hs : ContDiff ℝ ∞ fun t => SmoothReparam.shrink δ (1 - β (Real.sigmoid t)) :=
    (SmoothReparam.contDiff_shrink δ).comp
      (contDiff_const.sub (hβ.contDiff.comp (contDiff_sigmoid.of_le le_top)))
  obtain ⟨h, hh, hd, hk⟩ := exists_sigmoid_eq
    (h := fun t => 1 - SmoothReparam.shrink δ (1 - β (Real.sigmoid t))) (contDiff_const.sub hs)
    (fun t => by
      have hσ := (differentiable_sigmoid t).hasDerivAt
      have hβd := (hβ.contDiff.differentiable (by simp) (Real.sigmoid t)).hasDerivAt
      have hsd := ((SmoothReparam.contDiff_shrink δ).differentiable (by simp)
        (1 - β (Real.sigmoid t))).hasDerivAt
      refine lt_of_lt_of_eq (neg_pos.2 (mul_neg_of_pos_of_neg (SmoothReparam.deriv_shrink_pos hδ _)
        (neg_neg_of_pos (mul_pos (hβ.deriv_pos _) (deriv_sigmoid_pos t)))))
        ((hsd.comp t ((hβd.comp t hσ).const_sub 1)).const_sub 1).deriv.symm)
    fun t => ⟨sub_pos.2 ((SmoothReparam.shrink_lt hδ _).trans_le hδ1),
      sub_lt_self _ ((SmoothReparam.shrink_zero hδ).symm.trans_lt
        (SmoothReparam.strictMono_shrink hδ (sub_pos.2 (hβ.lt_one (sigmoid_mem_Ioo t).2))))⟩
  refine ⟨h, hh, hd, fun t => ?_⟩
  have h1 : 1 + Real.exp (h t) ≠ 0 := by positivity
  have h2 : lowerCollar (h t) = Real.sigmoid (h t) - 1 := by
    have h3 : 1 + Real.exp (-h t) ≠ 0 := by positivity
    rw [lowerCollar, Real.sigmoid_def, eq_sub_iff_add_eq, div_add_one h1, inv_eq_one_div,
      div_eq_div_iff h1 h3, Real.exp_neg]
    field_simp
    ring
  rw [h2, hk]
  ring

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F}

/-- The product of an orientation-preserving diffeomorphism of surfaces and the line. -/
theorem preserves_prodMap_id {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
    (he : oF.Preserves S.orientation e) : (thickenedOrientation oF).Preserves
      (thickenedOrientation S.orientation) (Prod.map e (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap he (Manifold.Orientation.Preserves.id _)
    (e.contMDiff.mdifferentiable (by simp)) mdifferentiable_id

variable {g : ℕ} (s : HeegaardSplitting oF g)
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier}
  {ε : ℝ} (hε : 0 < ε)
  {H : ExtendedBordismB E S} {ι : s.lower → H.toBordismB.carrier}
  (hι : IsInside s.lowerOrientation H.toBordismB ι)
  (hcol : ∀ (x : F) (t : ℝ) (ht : t < 0), -ε < t →
    ι ⟨s.bicollar (x, t), s.mem_lower x t ht⟩ =
      H.toBordismB.outCollar (Manifold.halfLineMk (-t), e x))

include hι hε hcol in
/-- **Framed links of the collar act by gluing cylinders.**  Let `H` be the first handlebody as a
3-manifold with boundary `S`, its collar being the two-sided collar of the splitting.  A framed link
`K` of `F × ℝ` sends the class of a framed link `L'` of the first handlebody to that of a link `W`:
with `L` isotopic to `L'`, the link `W` is the union of `L` and `K` in a gluing of `H` and the
cylinder over its boundary. -/
theorem exists_isGluing_collarAction (A : ℂˣ) (K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (L' : FramedLink (𝓡 3) s.lower) :
    ∃ (L W : FramedLink (𝓡 3) s.lower) (j₁ : H.toBordismB.carrier → H.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → H.toBordismB.carrier),
      H.IsGluing (cylinder S) H j₁ j₂ ∧
      ι '' (W : Set s.lower) = j₁ '' (ι '' (L : Set s.lower)) ∪
        j₂ '' (squeeze S.surface '' (Prod.map e id '' (K : Set (F × ℝ)))) ∧
      SkeinModule.mk s.lowerOrientation ℂ A L' = SkeinModule.mk s.lowerOrientation ℂ A L ∧
      BHMVSpace.collarAction s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A K)
        (SkeinModule.mk s.lowerOrientation ℂ A L') = SkeinModule.mk s.lowerOrientation ℂ A W := by
  have := s.compactSpace
  have : T2Space F := T2Space.of_injective_continuous e.injective e.continuous
  obtain ⟨L, hiso, hoff⟩ :=
    s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L'
  have hLL' := SkeinModule.mk_eq_of_isotopic s.lowerOrientation ℂ A hiso
  -- the cylinder in the outgoing collar
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  obtain ⟨σ, β, hβ, hg⟩ := exists_isGluing_cylinder_outCollar H hδ0
  obtain ⟨h, hh, hhd, hhk⟩ := exists_lowerCollar_eq_neg hδ0 (min_le_right _ _) hβ
  have hcolh : ∀ q : F × ℝ, ι (s.collar (Prod.map id h q)) = H.toBordismB.outCollar
      (Manifold.halfLineMk (SmoothReparam.shrink δ (1 - β (Real.sigmoid q.2))), e q.1) :=
    fun q => by
      rw [← neg_neg (SmoothReparam.shrink δ _), ← hhk, ← hcol q.1 _ (lowerCollar_neg _)
        ((neg_lt_neg ((SmoothReparam.shrink_lt hδ0 _).trans_le (min_le_left _ _))).trans_eq
          (hhk _).symm)]
      exact congrArg ι (Subtype.ext (s.coe_collar _))
  have hK' := FramedLink.coe_map (Height.contMDiff_prodMap_id (IF := J) hh)
    (injective_id.prodMap (Height.injective_of_deriv_pos hhd))
    (thickenedOrientation_preserves_prodMap_id oF (hh.differentiable (by simp)) hhd) K
  set K' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := K.map (Prod.map id h)
  have hKK' : SkeinModule.mk (thickenedOrientation oF) ℂ A K =
      SkeinModule.mk (thickenedOrientation oF) ℂ A K' :=
    SkeinModule.mk_eq_of_isotopic _ _ _ (FramedLink.bandIsotopic_heightChange (L := K)
      (S := K) contDiff_id Height.deriv_id_pos hh hhd (by simp) hK').isotopic
  obtain ⟨W, hW⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    K' hoff
  refine ⟨L, W, _, _, hg, ?_, hLL', ?_⟩
  · have hfix : Manifold.collarTwist (Manifold.shrunkCollar H.toBordismB.outCollar δ) σ ''
        (ι '' (L : Set s.lower)) = ι '' (L : Set s.lower) := by
      refine (image_congr ?_).trans (image_id _)
      rintro _ ⟨y, hy, rfl⟩
      refine Manifold.collarTwist_of_notMem_range ?_ _
      rintro ⟨q, hq⟩
      obtain ⟨⟨t, z⟩, ht, hz⟩ := Manifold.shrunkCollar_mem_image H.toBordismB.outCollar hδ0 q
      rw [hq] at hz
      have ht0 : 0 < Manifold.halfLineCoord t :=
        (Manifold.halfLineCoord_nonneg t).lt_of_ne fun h0 =>
          (isInteriorPoint_iff_notMem_outCollar H.toBordismB _).1 (hι.isInteriorPoint y)
            ⟨(t, z), h0.symm, hz⟩
      obtain ⟨r, hr⟩ := exists_lowerCollar_eq (t := -Manifold.halfLineCoord t)
        (neg_lt_neg (lt_of_lt_of_le ht (min_le_right _ _))) (neg_neg_of_pos ht0)
      refine Set.disjoint_left.1 hoff ⟨(e.symm z, r), hι.injective ?_⟩ hy
      have h1 := hcol (e.symm z) (-Manifold.halfLineCoord t) (neg_neg_of_pos ht0)
        (neg_lt_neg (lt_of_lt_of_le ht (min_le_left _ _)))
      rw [neg_neg, Manifold.halfLineMk_coord, e.apply_symm_apply, hz] at h1
      rw [← h1]
      exact congrArg ι (Subtype.ext ((s.coe_collar _).trans (congrArg (fun t =>
        s.bicollar (e.symm z, t)) hr)))
    have himg : ι '' (s.collar '' (K' : Set (F × ℝ))) = (fun w : (BordismB.cylinder
        S.surface).carrier => H.toBordismB.outCollar (Manifold.halfLineMap (SmoothReparam.shrink δ)
          (Manifold.halfLineMk (1 - β (cylinderDiffeomorph S.surface w).1)),
            (cylinderDiffeomorph S.surface w).2)) ''
          (squeeze S.surface '' (Prod.map e id '' (K : Set (F × ℝ)))) := by
      rw [hK', image_image, image_image, image_image, image_image]
      refine image_congr fun q _ => ?_
      have h : cylinderDiffeomorph S.surface (squeeze S.surface (Prod.map e id q)) =
          (projIcc 0 1 zero_le_one (Real.sigmoid q.2), e q.1) :=
        (cylinderDiffeomorph S.surface).apply_symm_apply _
      rw [hcolh, h, projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _)),
        Manifold.halfLineMap, Manifold.halfLineCoord_mk_of_nonneg
          (sub_nonneg.2 (hβ.le_one (sigmoid_mem_Ioo _).2.le))]
    rw [hfix, hW, image_union, union_comm]
    exact congrArg _ himg
  · rw [hLL', hKK']
    exact s.isCollarAction_collarAction ℂ A K' L W hoff hW

end FurtherNotions.QuantumAction
