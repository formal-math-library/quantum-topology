/-
Gluing of oriented surfaces in glued bordisms.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.NearEnd
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SendsFrames
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ShorterCollars

/-!
# Gluing of surfaces

Two oriented surfaces that are products over one link in the collars of the common end make one
oriented surface in the glued 4-manifold.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_gluedSurface`: the glued surface.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Seam

variable {S V W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (3 + 1)) V]

/-- The direction of the line and a direction in the 3-sphere, in a bicollar. -/
def seamFrame (β : ℝ × S → V) (s : ℝ) (v : TangentBundle (𝓡 3) S) :
    TangentBundle (𝓡∂ (3 + 1)) V × TangentBundle (𝓡∂ (3 + 1)) V :=
  (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β
      ⟨(s, v.proj), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))⟩,
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β ⟨(s, v.proj), ((0 : ℝ), v.2)⟩)

/-- The frame of a collar that is a part of a bicollar. -/
theorem map_collarFrame {c : EuclideanHalfSpace 1 × S → W} {j : W → V} {β : ℝ × S → V} {σ : ℝ}
    (hσ : σ * σ = 1) (hj : MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j)
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    (hβ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β)
    (h : j ∘ c = β ∘ fun p => (σ * halfLineCoord p.1, p.2)) {t : EuclideanHalfSpace 1} {s : ℝ}
    (hs : σ * halfLineCoord t = s) (v : TangentBundle (𝓡 3) S) :
    Prod.map (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j) (tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j)
      (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), (EuclideanSpace.single (0 : Fin 1) σ, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) = seamFrame β s v := by
  subst hs
  have key : ∀ u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (t, v.proj),
      tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j
        (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c ⟨(t, v.proj), u⟩) =
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β
        ⟨(σ * halfLineCoord t, v.proj), (σ * u.1 0, u.2)⟩ := fun u => by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ)
        (fun q : EuclideanHalfSpace 1 × S => σ * halfLineCoord q.1) (t, v.proj) _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) (halfLineCoord t)).const_mul σ).hasMFDerivAt.comp (t, v.proj)
        (HasMFDerivAt.comp (t, v.proj) (hasMFDerivAt_halfLineCoord t) (hasMFDerivAt_fst _))
    have h2 := h1.prodMk (hasMFDerivAt_snd (t, v.proj))
    rw [← tangentMap_comp_at _ (hj _) (hc _), h, tangentMap_comp_at _ (hβ _) h2.mdifferentiableAt]
    congr 1
    refine congrArg (Bundle.TotalSpace.mk (σ * halfLineCoord t, v.proj)) ?_
    exact DFunLike.congr_fun h2.mfderiv u
  refine Prod.ext ((key _).trans ?_) ((key _).trans ?_)
  · simp [seamFrame, hσ]
  · simp [seamFrame]

end Seam

/-- Two surfaces with a common positive basis at a point have the same positive bases there. -/
theorem mem_frames_iff_of_common {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] {S S' : OrientedSurface I W} {p q : TangentBundle I W × TangentBundle I W}
    (h : q ∈ S.frames) (h' : q ∈ S'.frames) (hp : p.1.proj = q.1.proj) :
    p ∈ S.frames ↔ p ∈ S'.frames := by
  obtain ⟨⟨x, u⟩, ⟨y, v⟩⟩ := q
  obtain ⟨⟨z, u'⟩, ⟨t, v'⟩⟩ := p
  obtain rfl : x = y := (proj_of_mem_frames h).2
  obtain rfl : z = x := hp
  constructor
  · intro hz
    obtain rfl : z = t := (proj_of_mem_frames hz).2
    exact (mem_frames_iff h').2 ((mem_frames_iff h).1 hz)
  · intro hz
    obtain rfl : z = t := (proj_of_mem_frames hz).2
    exact (mem_frames_iff h).2 ((mem_frames_iff h').1 hz)

/-- A surface is compact. -/
theorem isCompact_carrier {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] (S : OrientedSurface I W) : IsCompact S.carrier := by
  obtain ⟨T, _, _, _, _, _, o, i, hi, -, -, hc, -, -⟩ := S.exists_parametrization'
  rw [hc]
  exact isCompact_range hi.continuous

variable {L M N : ClosedOrientedManifold 3} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {W : BordismB L N} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- Two surfaces that are products over one link in the collars of the common end make one surface
in the glued 4-manifold. -/
theorem exists_gluedSurface_of_collar (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    (eW : W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1))
    {K : OrientedFramedLink (𝓡 3) M.carrier} {F₁ : OrientedSurface (𝓡∂ (3 + 1)) W₁.carrier}
    {F₂ : OrientedSurface (𝓡∂ (3 + 1)) W₂.carrier}
    (b₁ : F₁.boundary = F₁.carrier ∩ (𝓡∂ (3 + 1)).boundary W₁.carrier)
    (b₂ : F₂.boundary = F₂.carrier ∩ (𝓡∂ (3 + 1)).boundary W₂.carrier)
    (c₁ : IsProductInCollar K W₁.outCollar (-1) F₁) (c₂ : IsProductInCollar K W₂.inCollar 1 F₂) :
    ∃ F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier, F.carrier = j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier ∧
      F.boundary = F.carrier ∩ (𝓡∂ (3 + 1)).boundary W.carrier ∧
      F.frames = mapFrames j₁ F₁ ∪ mapFrames j₂ F₂ := by
  have hβ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (bicollar W₁ W₂ j₁ j₂) :=
    h.contMDiff_bicollar.mdifferentiable (by simp)
  have hj₁ := h.contMDiff_left.mdifferentiable (by simp)
  have hj₂ := h.contMDiff_right.mdifferentiable (by simp)
  set β := bicollar W₁ W₂ j₁ j₂ with hβdef
  let G₁ := F₁.mapImmersion j₁ h.contMDiff_left h.injective_left h.injective_mfderiv_left
  let G₂ := F₂.mapImmersion j₂ h.contMDiff_right h.injective_right h.injective_mfderiv_right
  have hf₁ : ∀ s ≤ 0, ∀ v ∈ K.tangents, seamFrame β s v ∈ G₁.frames := fun s hs v hv =>
    ⟨_, c₁.2 (halfLineMk (-s)) v hv, map_collarFrame (by norm_num) hj₁
      (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) hβ
      (BordismB.IsGluing.comp_outCollar_eq.trans (by simp only [neg_one_mul]; rfl))
      (by rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs), neg_one_mul, neg_neg]) v⟩
  have hf₂ : ∀ s, 0 ≤ s → ∀ v ∈ K.tangents, seamFrame β s v ∈ G₂.frames := fun s hs v hv =>
    ⟨_, c₂.2 (halfLineMk s) v hv, map_collarFrame (by norm_num) hj₂
      (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp)) hβ
      (h.comp_inCollar_eq.trans (by simp only [one_mul]; rfl))
      (by rw [halfLineCoord_mk_of_nonneg hs, one_mul]) v⟩
  -- the product surface at the seam
  let e := cylinderDiffeomorph M
  obtain ⟨P, hPc, hPb, hPf⟩ := exists_productSurface e ν K
  let b : (cylinder M).carrier → ℝ × M.carrier := fun w => (2 * height e w - 1, foot e w)
  have hb : ∀ w, HasMFDerivAt (𝓡∂ (3 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) b w
      ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp (mvfderiv (𝓡∂ (3 + 1)) (height e) w)).prod
        (mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot e) w)) := fun w =>
    (HasMFDerivAt.comp w (((hasFDerivAt_id (height e w)).const_mul 2).sub_const 1).hasMFDerivAt
      ((contMDiff_height e w).mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
        ((contMDiff_foot e w).mdifferentiableAt (by simp)).hasMFDerivAt
  have hbs : ContMDiff (𝓡∂ (3 + 1)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ b :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
      (contMDiff_height e)).prodMk (contMDiff_foot e)
  have hbi : Injective b := fun w w' h => e.injective (Prod.ext (Subtype.ext (by
    exact mul_left_cancel₀ two_ne_zero (sub_left_injective (Prod.ext_iff.1 h).1)))
      (Prod.ext_iff.1 h).2)
  let G₀ := P.mapImmersion (β ∘ b) (h.contMDiff_bicollar.comp hbs) (h.injective_bicollar.comp hbi)
    fun w u v huv => by
      rw [mfderiv_comp w (hβ _) (hb w).mdifferentiableAt] at huv
      have h1 := ((h.isLocalDiffeomorph_bicollar (b w)).mfderivToContinuousLinearEquiv
        (by simp)).injective huv
      rw [(hb w).mfderiv] at h1
      exact tangent_ext e ν (mul_left_cancel₀ two_ne_zero (congrArg Prod.fst h1))
        (congrArg Prod.snd h1)
  have hf₀ : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v ∈ K.tangents, seamFrame β s v ∈ G₀.frames := by
    rintro s hs ⟨x, ξ⟩ hv
    obtain ⟨w, hw, hw'⟩ : ∃ w, 2 * height e w - 1 = s ∧ foot e w = x :=
      ⟨e.symm (⟨(s + 1) / 2, by linarith [hs.1], by linarith [hs.2]⟩, x), by
        rw [height, e.apply_symm_apply]
        ring, by rw [foot, e.apply_symm_apply]⟩
    subst hw'
    obtain ⟨u, hu, hu'⟩ := exists_tangent e ν w (1 / 2) 0
    obtain ⟨v, hv₀, hv'⟩ := exists_tangent e ν w 0 ξ
    refine ⟨_, hPf w u v hu' (hu ▸ by norm_num) hv₀ (hv' ▸ hv), ?_⟩
    have key : ∀ z : TangentSpace (𝓡∂ (3 + 1)) w,
        tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) (β ∘ b) ⟨w, z⟩ =
          tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β ⟨(s, foot e w),
            (2 * mvfderiv (𝓡∂ (3 + 1)) (height e) w z, mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot e) w z)⟩ :=
      fun z => by
        rw [tangentMap_comp_at _ (hβ _) (hb w).mdifferentiableAt]
        subst hw
        exact congrArg (fun L => tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) β ⟨b w, L z⟩)
          (hb w).mfderiv
    refine Prod.ext ((key u).trans ?_) ((key v).trans ?_)
    · rw [hu, hu', mul_one_div_cancel two_ne_zero]
      rfl
    · rw [hv₀, hv', mul_zero]
      rfl
  have hK : ∀ y ∈ K.carrier, ∃ v ∈ K.tangents, v.proj = y := fun y hy => hy
  have hc₁ : ∀ s ≤ 0, ∀ y, β (s, y) ∈ j₁ '' F₁.carrier ↔ y ∈ K.carrier := fun s hs y => by
    rw [show β (s, y) = j₁ (W₁.outCollar (halfLineMk (-s), y)) from
      BordismB.IsGluing.bicollar_of_nonpos hs y, h.injective_left.mem_set_image]
    exact c₁.1 _
  have hc₂ : ∀ s, 0 ≤ s → ∀ y, β (s, y) ∈ j₂ '' F₂.carrier ↔ y ∈ K.carrier := fun s hs y => by
    rw [show β (s, y) = j₂ (W₂.inCollar (halfLineMk s, y)) from h.bicollar_of_nonneg hs y,
      h.injective_right.mem_set_image]
    exact c₂.1 _
  have hP₁ : ∀ p ∈ G₁.frames, p.1.proj ∈ range j₁ := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hP₂ : ∀ p ∈ G₂.frames, p.1.proj ∈ range j₂ := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hFβ : ∀ s y, β (s, y) ∈ j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier ↔ y ∈ K.carrier := by
    intro s y
    constructor
    · rintro (h' | h')
      · exact (hc₁ s ((h.bicollar_mem_range_left_iff (s, y)).1 (image_subset_range _ _ h')) y).1 h'
      · exact (hc₂ s ((h.bicollar_mem_range_right_iff (s, y)).1 (image_subset_range _ _ h')) y).1 h'
    · intro hy
      rcases le_total s 0 with h0 | h0
      · exact Or.inl ((hc₁ s h0 y).2 hy)
      · exact Or.inr ((hc₂ s h0 y).2 hy)
  have hGβ : ∀ s y, s ∈ Ioo (-1 : ℝ) 1 → (β (s, y) ∈ G₀.carrier ↔ y ∈ K.carrier) := by
    intro s y hs
    constructor
    · rintro ⟨w, hw, hwe⟩
      obtain rfl : foot e w = y := congrArg Prod.snd (h.injective_bicollar hwe)
      exact (hPc w).1 hw
    · intro hy
      obtain ⟨v, hv, rfl⟩ := hK y hy
      exact (proj_of_mem_frames (hf₀ s ⟨hs.1.le, hs.2.le⟩ v hv)).1
  have hs₁ : ∀ w, j₁ w ∉ range j₂ → w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w hw hw' => by
    obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff W₁ w).1 hw'
    exact hw ⟨_, ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  have hs₂ : ∀ w, j₂ w ∉ range j₁ → w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w hw hw' => by
    obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff W₂ w).1 hw'
    exact hw ⟨_, (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩
  obtain ⟨F, h1, h2, h3⟩ := exists_surface_of_locally (isSpaceEmbedding_shellMap eW)
    (F := j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier)
    (C := (j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier) ∩ (𝓡∂ (3 + 1)).boundary W.carrier)
    (P := mapFrames j₁ F₁ ∪ mapFrames j₂ F₂)
    (((isCompact_carrier F₁).image h.continuous_left).union
      ((isCompact_carrier F₂).image h.continuous_right)) inter_subset_left
    (by
      rintro p (hp | hp)
      · exact ⟨Or.inl (proj_of_mem_frames (S := G₁) hp).1, (proj_of_mem_frames (S := G₁) hp).2⟩
      · exact ⟨Or.inr (proj_of_mem_frames (S := G₂) hp).1, (proj_of_mem_frames (S := G₂) hp).2⟩)
    (fun x hx => by
      by_cases hx₂ : x ∈ range j₂
      swap
      · refine ⟨G₁, (range j₂)ᶜ, (isCompact_range h.continuous_right).isClosed.isOpen_compl, hx₂,
          ?_, ?_, fun p hp => ⟨Or.inl, fun h' => h'.resolve_right fun h' => hp (hP₂ p h')⟩⟩
        · ext y
          constructor
          · rintro ⟨hy, hO⟩
            exact ⟨Or.inl hy, hO⟩
          · rintro ⟨hy | ⟨w, -, rfl⟩, hO⟩
            · exact ⟨hy, hO⟩
            · exact absurd (mem_range_self w) hO
        · ext y
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hO⟩
            rw [b₁] at hw
            exact ⟨⟨Or.inl ⟨w, hw.1, rfl⟩, (h.left_mem_boundary_iff w).2 ⟨hw.2, hs₁ w hO⟩⟩, hO⟩
          · rintro ⟨⟨⟨w, hw, rfl⟩ | ⟨w, -, rfl⟩, hb⟩, hO⟩
            · exact ⟨⟨w, b₁ ▸ ⟨hw, ((h.left_mem_boundary_iff w).1 hb).1⟩, rfl⟩, hO⟩
            · exact absurd (mem_range_self w) hO
      by_cases hx₁ : x ∈ range j₁
      swap
      · refine ⟨G₂, (range j₁)ᶜ, (isCompact_range h.continuous_left).isClosed.isOpen_compl, hx₁,
          ?_, ?_, fun p hp => ⟨Or.inr, fun h' => h'.resolve_left fun h' => hp (hP₁ p h')⟩⟩
        · ext y
          constructor
          · rintro ⟨hy, hO⟩
            exact ⟨Or.inr hy, hO⟩
          · rintro ⟨⟨w, -, rfl⟩ | hy, hO⟩
            · exact absurd (mem_range_self w) hO
            · exact ⟨hy, hO⟩
        · ext y
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hO⟩
            rw [b₂] at hw
            exact ⟨⟨Or.inr ⟨w, hw.1, rfl⟩, (h.right_mem_boundary_iff w).2 ⟨hw.2, hs₂ w hO⟩⟩, hO⟩
          · rintro ⟨⟨⟨w, -, rfl⟩ | ⟨w, hw, rfl⟩, hb⟩, hO⟩
            · exact absurd (mem_range_self w) hO
            · exact ⟨⟨w, b₂ ▸ ⟨hw, ((h.right_mem_boundary_iff w).1 hb).1⟩, rfl⟩, hO⟩
      obtain ⟨w₁, rfl⟩ := hx₁
      obtain ⟨w₂, hw₂⟩ := hx₂
      obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 hw₂.symm
      refine ⟨G₀, β '' (Ioo (-1) 1 ×ˢ univ), h.isLocalDiffeomorph_bicollar.isOpenMap _
        (isOpen_Ioo.prod isOpen_univ), ⟨(0, y), ⟨by norm_num, mem_univ _⟩, ?_⟩, ?_, ?_, ?_⟩
      · exact (BordismB.IsGluing.bicollar_of_nonpos le_rfl y).trans (by rw [neg_zero])
      · ext z
        constructor
        · rintro ⟨hz, ⟨⟨s, y⟩, hs, rfl⟩⟩
          exact ⟨(hFβ s y).2 ((hGβ s y hs.1).1 hz), mem_image_of_mem _ hs⟩
        · rintro ⟨hz, ⟨⟨s, y⟩, hs, rfl⟩⟩
          exact ⟨(hGβ s y hs.1).2 ((hFβ s y).1 hz), mem_image_of_mem _ hs⟩
      · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
        · rintro _ ⟨⟨w, hw, rfl⟩, ⟨p, hp, hpe⟩⟩
          obtain rfl := h.injective_bicollar hpe
          rw [hPb] at hw
          rcases (mem_boundary_iff_height e w).1 hw.2 with h' | h'
          · exact hp.1.1.ne (by simp [b, h'])
          · exact hp.1.2.ne (by simp [b, h']; norm_num)
        · rintro _ ⟨⟨-, hb⟩, ⟨p, hp, rfl⟩⟩
          exact ((𝓡∂ (3 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (((h.isLocalDiffeomorph_bicollar p).isInteriorPoint_iff (by simp)).1
              (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod (𝓡 3)))) hb
      · rintro p ⟨⟨s, y⟩, hs, hpe⟩
        constructor
        · intro hp
          obtain ⟨v, hv, rfl⟩ := hK y ((hGβ s y hs.1).1 (hpe ▸ (proj_of_mem_frames hp).1))
          rcases le_total s 0 with h0 | h0
          · exact Or.inl ((mem_frames_iff_of_common (hf₀ s ⟨hs.1.1.le, hs.1.2.le⟩ v hv)
              (hf₁ s h0 v hv) hpe.symm).1 hp)
          · exact Or.inr ((mem_frames_iff_of_common (hf₀ s ⟨hs.1.1.le, hs.1.2.le⟩ v hv)
              (hf₂ s h0 v hv) hpe.symm).1 hp)
        · rintro (hp | hp)
          · have h0 : s ≤ 0 := (h.bicollar_mem_range_left_iff (s, y)).1
              (mem_of_eq_of_mem hpe (hP₁ p hp))
            obtain ⟨v, hv, rfl⟩ := hK y ((hc₁ s h0 y).1
              (hpe ▸ (proj_of_mem_frames (S := G₁) hp).1))
            exact (mem_frames_iff_of_common (hf₀ s ⟨hs.1.1.le, hs.1.2.le⟩ v hv)
              (hf₁ s h0 v hv) hpe.symm).2 hp
          · have h0 : 0 ≤ s := (h.bicollar_mem_range_right_iff (s, y)).1
              (mem_of_eq_of_mem hpe (hP₂ p hp))
            obtain ⟨v, hv, rfl⟩ := hK y ((hc₂ s h0 y).1
              (hpe ▸ (proj_of_mem_frames (S := G₂) hp).1))
            exact (mem_frames_iff_of_common (hf₀ s ⟨hs.1.1.le, hs.1.2.le⟩ v hv)
              (hf₂ s h0 v hv) hpe.symm).2 hp)
  exact ⟨F, h1, by rw [h2, h1], h3⟩

/-- Two surfaces that are products over one link near the common end make one surface in the glued
4-manifold. -/
theorem exists_gluedSurface (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    (ν : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1)
    (eW : W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1))
    {K : OrientedFramedLink (𝓡 3) M.carrier} {F₁ : OrientedSurface (𝓡∂ (3 + 1)) W₁.carrier}
    {F₂ : OrientedSurface (𝓡∂ (3 + 1)) W₂.carrier}
    (b₁ : F₁.boundary = F₁.carrier ∩ (𝓡∂ (3 + 1)).boundary W₁.carrier)
    (b₂ : F₂.boundary = F₂.carrier ∩ (𝓡∂ (3 + 1)).boundary W₂.carrier)
    (c₁ : IsProductNearEnd K W₁.outCollar (-1) F₁) (c₂ : IsProductNearEnd K W₂.inCollar 1 F₂) :
    ∃ F : OrientedSurface (𝓡∂ (3 + 1)) W.carrier, F.carrier = j₁ '' F₁.carrier ∪ j₂ '' F₂.carrier ∧
      F.boundary = F.carrier ∩ (𝓡∂ (3 + 1)).boundary W.carrier ∧
      F.frames = mapFrames j₁ F₁ ∪ mapFrames j₂ F₂ := by
  obtain ⟨δ, hδ, c₁⟩ := c₁.exists_shrunkCollar
    (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  obtain ⟨δ', hδ', c₂⟩ := c₂.exists_shrunkCollar
    (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
  exact exists_gluedSurface_of_collar ((isGluing_shrink_iff hδ hδ').2 h) ν eW b₁ b₂
    (c₁ δ hδ le_rfl) (c₂ δ' hδ' le_rfl)

end FurtherTheorems.LinksInSpheres

end
