/-
Cylinders over links are units for gluing.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramedCollar
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShorterCollars

/-!
# Units for gluing of link cobordisms

A link cobordism is glued from itself and the cylinder over the link of an end.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_isGluing_cylinder_left`: the cylinder at the incoming end.
* `FurtherTheorems.LinksInSpheres.exists_isGluing_cylinder_right`: the cylinder at the outgoing end.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M N : ClosedOrientedManifold 3} (W : BordismB M N)

/-- The carrier of a surface that is the union of two images. -/
theorem carrier_eq_union {A B V : Type*} {F : Set V} {F₁ : Set A} {F₂ : Set B} {j₁ : A → V}
    {j₂ : B → V} (h : range j₁ ∪ range j₂ = univ) (h₁ : ∀ w, j₁ w ∈ F ↔ w ∈ F₁)
    (h₂ : ∀ w, j₂ w ∈ F ↔ w ∈ F₂) : F = j₁ '' F₁ ∪ j₂ '' F₂ := by
  ext x
  constructor
  · intro hx
    rcases h.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨w, (h₁ w).1 hx, rfl⟩
    · exact Or.inr ⟨w, (h₂ w).1 hx, rfl⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (h₁ w).2 hw
    · exact (h₂ w).2 hw

/-- A surface that is a product over `K` in the in-collar is glued from the cylinder over `K` and
itself. -/
theorem exists_isGluing_cylinder_left_of_collar (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    {K : OrientedFramedLink (𝓡 3) M.carrier}
    {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier}
    (hP : IsProductSurface (cylinderDiffeomorph M) K P)
    (hPN : IsFraming P (productFraming (cylinderDiffeomorph M) K))
    {F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier} (h : IsProductInCollar K W.inCollar 1 F) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      BordismB.IsGluing (cylinder M) W W j₁ j₂ ∧
      F.carrier = j₁ '' P.carrier ∪ j₂ '' F.carrier ∧
      F.frames = mapFrames j₁ P ∪ mapFrames j₂ F ∧
      ∀ A, IsFraming F A → IsFramedInCollar K W.inCollar A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' productFraming (cylinderDiffeomorph M) K ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' A := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hd, h0, h1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  have hg := isGluing_cylinder_left W (cylinder M) (cylinderDiffeomorph M) (fun _ => rfl)
    (fun _ => rfl) hβ Φ hmono (fun t ht => by rw [h0 t ht, one_mul])
    (fun t ht => by rw [h1 t ht, one_mul, add_zero])
  have hc : F.carrier = (W.inCollar ∘ fun w => (halfLineMk (β (cylinderDiffeomorph M w).1),
      (cylinderDiffeomorph M w).2)) '' P.carrier ∪ collarTwist W.inCollar Φ '' F.carrier :=
    carrier_eq_union hg.range_union (fun w => (h.1 _).trans (hP.1 w).symm)
      (collarTwist_mem_iff h W.injective_inCollar Φ)
  have hΦ : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => by
    have := hmono.monotone ht
    rw [h0 0 zero_le_one] at this
    linarith
  have hΦ' : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [h1 t ht, one_mul, add_zero]
  have hd' := W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp)
  refine ⟨_, _, hg, hc, frames_eq_union hc ?_ ?_, fun A hF hA => ?_⟩
  · exact sendsFrames_cylinder (cylinderDiffeomorph M) ν hP h (by norm_num) hd' hβ.contDiff
      (fun t ht => hβ.nonneg ht.1) fun t => by rw [one_mul]; exact hβ.deriv_pos t
  · exact sendsFrames_collarTwist h W.isLocalDiffeomorph_inCollar W.injective_inCollar
      Φ.contMDiff.contDiff hΦ hd hΦ'
  · exact framing_eq_union hc hF hPN hF (mapsTo_framing_toCollar _ hA hd' hβ.contDiff fun t ht =>
      hβ.nonneg ht.1) (mapsTo_framing_collarTwist hF h hA W.isLocalDiffeomorph_inCollar
        W.injective_inCollar Φ.contMDiff.contDiff hΦ hΦ')

/-- The maps that glue a cylinder to the outgoing end of a bordism. -/
theorem isGluing_cylinder_right {σ β : ℝ → ℝ} (hσ : IsCollarShift σ) (hβ : IsCylinderReparam β) :
    BordismB.IsGluing W (cylinder N) W (collarTwist W.outCollar σ)
      (cylinderToOutCollar W (cylinder N) (cylinderDiffeomorph N) β) := by
  have hin : ∀ p, cylinderDiffeomorph N ((cylinder N).inCollar p) = cylinderInCollar N.carrier p :=
    fun _ => rfl
  have hout : ∀ p, cylinderDiffeomorph N ((cylinder N).outCollar p) =
      cylinderOutCollar N.carrier p := fun _ => rfl
  have hseam : ∀ w : (cylinder N).carrier, w ∉ (cylinder N).inCollar '' {p | p.1.1 0 = 0} →
      0 < ((cylinderDiffeomorph N w).1 : ℝ) := fun w hw =>
    (cylinderDiffeomorph N w).1.2.1.lt_of_ne fun h =>
      hw ((mem_inCollar_image_iff_of_cylinder _ _ hin w).2 h.symm)
  exact IsGluing.mk (continuous_collarTwist_outCollar W hσ)
    (continuous_cylinderToOutCollar W _ _ hβ) (injective_collarTwist_outCollar W hσ)
    (injective_cylinderToOutCollar W _ _ hβ) (range_union_cylinder_right W _ _ hσ hβ)
    (collarTwist_eq_cylinderToOutCollar_iff W _ _ hσ hβ hin)
    (fun w hw => isLocalDiffeomorphAt_collarTwist_outCollar W hσ hw)
    (fun w hw => preservesAt_collarTwist_outCollar W hσ hw)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar W _ _ hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar W _ _ hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right W _ _ hσ hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) σ⟩
    ⟨1 / 14, by norm_num, fun p hp =>
      cylinderToOutCollar_outCollar W _ _ hβ hout p (le_of_lt hp)⟩

/-- A surface that is a product over `K` in the out-collar is glued from itself and the cylinder
over `K`. -/
theorem exists_isGluing_cylinder_right_of_collar (ν : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    {K : OrientedFramedLink (𝓡 3) N.carrier}
    {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder N).carrier}
    (hP : IsProductSurface (cylinderDiffeomorph N) K P)
    (hPN : IsFraming P (productFraming (cylinderDiffeomorph N) K))
    {F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier} (h : IsProductInCollar K W.outCollar (-1) F) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      BordismB.IsGluing W (cylinder N) W j₁ j₂ ∧
      F.carrier = j₁ '' F.carrier ∪ j₂ '' P.carrier ∧
      F.frames = mapFrames j₁ F ∪ mapFrames j₂ P ∧
      ∀ A, IsFraming F A → IsFramedInCollar K W.outCollar A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' A ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' productFraming (cylinderDiffeomorph N) K := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have hg := isGluing_cylinder_right W hσ hβ
  have hc := carrier_eq_union hg.range_union (collarTwist_mem_iff h W.injective_outCollar σ)
    (fun w => (h.1 _).trans (hP.1 w).symm)
  have hd' := W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp)
  have hγ : ContDiff ℝ ∞ fun t => 1 - β t := contDiff_const.sub hβ.contDiff
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - β t := fun t ht => sub_nonneg.2 (hβ.le_one ht.2)
  refine ⟨_, _, hg, hc, frames_eq_union hc ?_ ?_, fun A hF hA => ?_⟩
  · exact sendsFrames_collarTwist h W.isLocalDiffeomorph_outCollar W.injective_outCollar
      hσ.contDiff (fun t ht => hσ.nonneg ht) hσ.deriv_pos (R := 3) hσ.eq_self
  · exact sendsFrames_cylinder (cylinderDiffeomorph N) ν hP h (by norm_num) hd' hγ h0 fun t => by
      rw [deriv_const_sub, neg_one_mul, neg_neg]
      exact hβ.deriv_pos t
  · exact framing_eq_union hc hF hF hPN (mapsTo_framing_collarTwist hF h hA
      W.isLocalDiffeomorph_outCollar W.injective_outCollar hσ.contDiff
        (fun t ht => hσ.nonneg ht) (R := 3) hσ.eq_self) (mapsTo_framing_toCollar _ hA hd' hγ h0)

/-- A surface and its framing that are products near an end are products in one shorter collar. -/
theorem exists_shrunkCollar {S V : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [IsManifold (𝓡 3) ∞ S] [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) V] [IsManifold (𝓡∂ (3 + 1)) ∞ V] [T2Space V]
    {K : OrientedFramedLink (𝓡 3) S} {c : EuclideanHalfSpace 1 × S → V} {s : ℝ}
    {F : OrientedSurface (𝓡∂ (3 + 1)) V} (h : IsProductNearEnd K c s F)
    {A : Set (TangentBundle (𝓡∂ (3 + 1)) V)} (hA : IsFramedNearEnd K c A)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c) :
    ∃ δ : ℝ, 0 < δ ∧ IsProductInCollar K (shrunkCollar c δ) s F ∧
      IsFramedInCollar K (shrunkCollar c δ) A := by
  obtain ⟨δ, hδ, h⟩ := h.exists_shrunkCollar hc
  obtain ⟨δ', hδ', h'⟩ := hA.exists_shrunkCollar hc
  exact ⟨min δ δ', lt_min hδ hδ', h _ (lt_min hδ hδ') (min_le_left _ _),
    h' _ (lt_min hδ hδ') (min_le_right _ _)⟩

/-- A surface that is a product over `K` in a short collar of the incoming end is glued from the
cylinder over `K` and itself. -/
theorem exists_isGluing_cylinder_left (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    {K : OrientedFramedLink (𝓡 3) M.carrier}
    {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier}
    (hP : IsProductSurface (cylinderDiffeomorph M) K P)
    (hPN : IsFraming P (productFraming (cylinderDiffeomorph M) K))
    {F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier} {δ : ℝ} (hδ : 0 < δ)
    (h : IsProductInCollar K (shrunkCollar W.inCollar δ) 1 F) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      BordismB.IsGluing (cylinder M) W W j₁ j₂ ∧
      F.carrier = j₁ '' P.carrier ∪ j₂ '' F.carrier ∧
      F.frames = mapFrames j₁ P ∪ mapFrames j₂ F ∧
      ∀ A, IsFraming F A → IsFramedInCollar K (shrunkCollar W.inCollar δ) A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' productFraming (cylinderDiffeomorph M) K ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' A := by
  obtain ⟨j₁, j₂, hj, hc⟩ :=
    exists_isGluing_cylinder_left_of_collar (W.shrinkInCollar hδ) ν hP hPN h
  exact ⟨j₁, j₂, isGluing_of_shrinkInCollar hδ hj, hc⟩

/-- A surface that is a product over `K` in a short collar of the outgoing end is glued from itself
and the cylinder over `K`. -/
theorem exists_isGluing_cylinder_right (ν : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    {K : OrientedFramedLink (𝓡 3) N.carrier}
    {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder N).carrier}
    (hP : IsProductSurface (cylinderDiffeomorph N) K P)
    (hPN : IsFraming P (productFraming (cylinderDiffeomorph N) K))
    {F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier} {δ : ℝ} (hδ : 0 < δ)
    (h : IsProductInCollar K (shrunkCollar W.outCollar δ) (-1) F) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      BordismB.IsGluing W (cylinder N) W j₁ j₂ ∧
      F.carrier = j₁ '' F.carrier ∪ j₂ '' P.carrier ∧
      F.frames = mapFrames j₁ F ∪ mapFrames j₂ P ∧
      ∀ A, IsFraming F A → IsFramedInCollar K (shrunkCollar W.outCollar δ) A →
        A = tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' A ∪
          tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' productFraming (cylinderDiffeomorph N) K := by
  obtain ⟨j₁, j₂, hj, hc⟩ :=
    exists_isGluing_cylinder_right_of_collar (W.shrinkOutCollar hδ) ν hP hPN h
  exact ⟨j₁, j₂, isGluing_of_shrinkOutCollar hδ hj, hc⟩

end FurtherTheorems.LinksInSpheres

end
