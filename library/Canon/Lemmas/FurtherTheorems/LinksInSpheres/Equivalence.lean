/-
Diffeomorphic link cobordisms in thickened 3-spheres, and gluings of such ones.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingCongr
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Diffeomorphic link cobordisms and their gluings

Link cobordisms are compared by the diffeomorphisms that are the identity near the two ends.  Two
gluings of diffeomorphic pairs of link cobordisms are diffeomorphic, and gluing is associative.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.OrientedCobordism.IsDiffeomorphism`: diffeomorphisms relative to the
  ends.
* `FurtherTheorems.LinksInSpheres.Cobordism.DiffeomorphicRel`: diffeomorphic relative to the ends, with
  the framings.
* `FurtherTheorems.LinksInSpheres.Cobordism.IsGluing.diffeomorphicRel`: gluings of diffeomorphic
  cobordisms are diffeomorphic.
* `FurtherTheorems.LinksInSpheres.Cobordism.IsGluing.assoc`: associativity.
-/

open scoped Manifold ContDiff
open BordismB FoamCat Set Function

noncomputable section

namespace FurtherTheorems.LinksInSpheres

section Maps

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [TopologicalSpace B]
  [ChartedSpace H' B] [IsManifold I' ∞ B] [TopologicalSpace C] [ChartedSpace H'' C]

omit [IsManifold I' ∞ B] in
/-- Bases carried by a map and then by another are carried by the composite. -/
theorem image_mapFrames {g : B → C} {f : A → B} (hg : MDifferentiable I' I'' g)
    (hf : MDifferentiable I I' f) (F : OrientedSurface I A) :
    Prod.map (tangentMap I' I'' g) (tangentMap I' I'' g) '' mapFrames f F =
      (mapFrames (g ∘ f) F : Set (TangentBundle I'' C × TangentBundle I'' C)) := by
  rw [mapFrames, mapFrames, ← image_comp, tangentMap_comp hg hf, Prod.map_comp_map]

/-- Bases are not changed by the identity. -/
theorem mapFrames_id (F : OrientedSurface I A) :
    (mapFrames id F : Set (TangentBundle I A × TangentBundle I A)) = F.frames := by
  rw [mapFrames, tangentMap_id, Prod.map_id, image_id]

omit [IsManifold I ∞ A] [IsManifold I' ∞ B] in
/-- Vectors carried by a map and then by another are carried by the composite. -/
theorem image_image_tangentMap {g : B → C} {f : A → B} (hg : MDifferentiable I' I'' g)
    (hf : MDifferentiable I I' f) (N : Set (TangentBundle I A)) :
    tangentMap I' I'' g '' (tangentMap I I' f '' N) = tangentMap I I'' (g ∘ f) '' N := by
  rw [← image_comp, tangentMap_comp hg hf]

end Maps

section BordismMaps

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {V : BordismB M P} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}

/-- The map from the first bordism into a gluing is smooth. -/
theorem contMDiff_left (h : BordismB.IsGluing W₁ W₂ V j₁ j₂) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ :=
  h.forget.contMDiff_left

/-- The map from the second bordism into a gluing is smooth. -/
theorem contMDiff_right (h : BordismB.IsGluing W₁ W₂ V j₁ j₂) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ :=
  h.forget.contMDiff_right

end BordismMaps

variable {X Y Z U : LinkInSphere}

namespace OrientedCobordism

/-- The diffeomorphism `ψ` leads from `C` to `C'` relative to the ends: it preserves the
orientations, respects the collars near both ends, and carries the surface of `C` to that of `C'`,
with its orientation. -/
def IsDiffeomorphism (C C' : OrientedCobordism X Y)
    (ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier) : Prop :=
  C.space.orientation.Preserves C'.space.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X.sphere.carrier, p.1.1 0 < ε →
      ψ (C.space.inCollar p) = C'.space.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.sphere.carrier, p.1.1 0 < ε →
      ψ (C.space.outCollar p) = C'.space.outCollar p) ∧
    ψ '' C.surface.carrier = C'.surface.carrier ∧ mapFrames ψ C.surface = C'.surface.frames

/-- The identity leads from a cobordism to itself. -/
theorem isDiffeomorphism_refl (C : OrientedCobordism X Y) :
    C.IsDiffeomorphism C (Diffeomorph.refl _ _ _) :=
  ⟨Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩,
    image_id _, mapFrames_id _⟩

/-- The inverse of a diffeomorphism leads back. -/
theorem IsDiffeomorphism.symm {C C' : OrientedCobordism X Y}
    {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
    (h : C.IsDiffeomorphism C' ψ) : C'.IsDiffeomorphism C ψ.symm := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, hc, hf⟩ := h
  have e : ψ.symm ∘ ψ = id := funext ψ.symm_apply_apply
  refine ⟨ho.diffeomorph_symm, ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, fun p hp => ?_⟩, ?_, ?_⟩
  · rw [← hin p hp, ψ.symm_apply_apply]
  · rw [← hout p hp, ψ.symm_apply_apply]
  · rw [← hc, ← image_comp, e, image_id]
  · rw [mapFrames, ← hf, image_mapFrames (ψ.symm.mdifferentiable (by simp))
      (ψ.mdifferentiable (by simp)), e, mapFrames_id]

/-- Diffeomorphisms can be composed. -/
theorem IsDiffeomorphism.trans {C C' C'' : OrientedCobordism X Y}
    {ψ : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C'.space.carrier}
    {ψ' : C'.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C''.space.carrier}
    (h : C.IsDiffeomorphism C' ψ) (h' : C'.IsDiffeomorphism C'' ψ') :
    C.IsDiffeomorphism C'' (ψ.trans ψ') := by
  obtain ⟨ho, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, hc, hf⟩ := h
  obtain ⟨ho', ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩, hc', hf'⟩ := h'
  refine ⟨ho.diffeomorph_trans ho', ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩, ?_, ?_⟩
  · show ψ' (ψ (C.space.inCollar p)) = _
    rw [hin p (lt_of_lt_of_le hp (min_le_left _ _)),
      hin' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · show ψ' (ψ (C.space.outCollar p)) = _
    rw [hout p (lt_of_lt_of_le hp (min_le_left _ _)),
      hout' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · rw [Diffeomorph.coe_trans, image_comp, hc, hc']
  · rw [Diffeomorph.coe_trans, ← image_mapFrames (ψ'.mdifferentiable (by simp))
      (ψ.mdifferentiable (by simp)), hf, ← hf', mapFrames]

/-- Diffeomorphisms of two cobordisms give one of their gluings. -/
theorem IsGluingBy.exists_isDiffeomorphism {C₁ C₁' : OrientedCobordism X Y}
    {C₂ C₂' : OrientedCobordism Y Z} {C C' : OrientedCobordism X Z}
    {j₁ : C₁.space.carrier → C.space.carrier} {j₂ : C₂.space.carrier → C.space.carrier}
    {k₁ : C₁'.space.carrier → C'.space.carrier} {k₂ : C₂'.space.carrier → C'.space.carrier}
    (h : C₁.IsGluingBy C₂ C j₁ j₂) (h' : C₁'.IsGluingBy C₂' C' k₁ k₂)
    {φ₁ : C₁.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C₁'.space.carrier}
    {φ₂ : C₂.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), 𝓡∂ (3 + 1)⟯ C₂'.space.carrier}
    (e₁ : C₁.IsDiffeomorphism C₁' φ₁) (e₂ : C₂.IsDiffeomorphism C₂' φ₂) :
    ∃ ψ, C.IsDiffeomorphism C' ψ ∧ ψ ∘ j₁ = k₁ ∘ φ₁ ∧ ψ ∘ j₂ = k₂ ∘ φ₂ := by
  obtain ⟨hj, hc, hf⟩ := h
  obtain ⟨hk, hc', hf'⟩ := h'
  obtain ⟨ho₁, hin₁, hout₁, hc₁, hf₁⟩ := e₁
  obtain ⟨ho₂, hin₂, hout₂, hc₂, hf₂⟩ := e₂
  have hs := hj.of_equiv_source φ₁ ho₁ hin₁ hout₁ φ₂ ho₂ hin₂ hout₂
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hs.exists_comparison hk
  have hloc := hs.isLocalDiffeomorph_comparison hk hψ₁ hψ₂
  have hbij := hs.bijective_comparison hk hψ₁ hψ₂
  have hd : MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ψ := hloc.contMDiff.mdifferentiable (by simp)
  have dj₁ := (contMDiff_left hj).mdifferentiable (n := ∞) (by simp)
  have dj₂ := (contMDiff_right hj).mdifferentiable (n := ∞) (by simp)
  have dk₁ := (contMDiff_left hk).mdifferentiable (n := ∞) (by simp)
  have dk₂ := (contMDiff_right hk).mdifferentiable (n := ∞) (by simp)
  have e₁ : ψ ∘ j₁ = k₁ ∘ φ₁ := funext fun w => by
    rw [comp_apply, comp_apply, ← hψ₁, comp_apply, φ₁.symm_apply_apply]
  have e₂ : ψ ∘ j₂ = k₂ ∘ φ₂ := funext fun w => by
    rw [comp_apply, comp_apply, ← hψ₂, comp_apply, φ₂.symm_apply_apply]
  refine ⟨hloc.diffeomorphOfBijective hbij, ⟨hs.preserves_comparison hk hψ₁ hψ₂, ?_, ?_, ?_, ?_⟩,
    e₁, e₂⟩
  · obtain ⟨ε, hε, hc⟩ := hs.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hk.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (C.space.inCollar p) = C'.space.inCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := hs.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hk.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (C.space.outCollar p) = C'.space.outCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · change ψ '' C.surface.carrier = C'.surface.carrier
    rw [hc, hc', image_union, ← image_comp, ← image_comp, e₁, e₂, image_comp, image_comp, hc₁, hc₂]
  · change mapFrames ψ C.surface = C'.surface.frames
    rw [mapFrames, hf, hf', image_union, image_mapFrames hd dj₁, image_mapFrames hd dj₂, e₁, e₂,
      ← image_mapFrames dk₁ (φ₁.mdifferentiable (by simp)),
      ← image_mapFrames dk₂ (φ₂.mdifferentiable (by simp)), hf₁, hf₂, mapFrames, mapFrames]

/-- Gluing is associative. -/
theorem IsGluingBy.exists_assoc {C₁ : OrientedCobordism X Y} {C₂ : OrientedCobordism Y Z}
    {C₃ : OrientedCobordism Z U} {C₁₂ : OrientedCobordism X Z} {C₂₃ : OrientedCobordism Y U}
    {C : OrientedCobordism X U} {i₁ : C₁.space.carrier → C₁₂.space.carrier}
    {i₂ : C₂.space.carrier → C₁₂.space.carrier} {l₂ : C₂.space.carrier → C₂₃.space.carrier}
    {l₃ : C₃.space.carrier → C₂₃.space.carrier} {k₁₂ : C₁₂.space.carrier → C.space.carrier}
    {k₃ : C₃.space.carrier → C.space.carrier} (h₁₂ : C₁.IsGluingBy C₂ C₁₂ i₁ i₂)
    (h₂₃ : C₂.IsGluingBy C₃ C₂₃ l₂ l₃) (h : C₁₂.IsGluingBy C₃ C k₁₂ k₃) :
    ∃ k₂₃, C₁.IsGluingBy C₂₃ C (k₁₂ ∘ i₁) k₂₃ ∧ k₂₃ ∘ l₂ = k₁₂ ∘ i₂ ∧ k₂₃ ∘ l₃ = k₃ := by
  obtain ⟨hi, hc, hf⟩ := h₁₂
  obtain ⟨hl, hc', hf'⟩ := h₂₃
  obtain ⟨hk, hc'', hf''⟩ := h
  have ha := hi.assoc hl hk
  have hd₂ := (contMDiff_right ha).mdifferentiable (n := ∞) (by simp)
  have di₁ := (contMDiff_left hi).mdifferentiable (n := ∞) (by simp)
  have di₂ := (contMDiff_right hi).mdifferentiable (n := ∞) (by simp)
  have dl₂ := (contMDiff_left hl).mdifferentiable (n := ∞) (by simp)
  have dl₃ := (contMDiff_right hl).mdifferentiable (n := ∞) (by simp)
  have dk₁₂ := (contMDiff_left hk).mdifferentiable (n := ∞) (by simp)
  have e₂ : hl.desc (k₁₂ ∘ i₂) k₃ ∘ l₂ = k₁₂ ∘ i₂ :=
    funext fun w => BordismB.IsGluing.assocMap_left hi hl hk w
  have e₃ : hl.desc (k₁₂ ∘ i₂) k₃ ∘ l₃ = k₃ :=
    funext fun w => BordismB.IsGluing.assocMap_right hi hl hk w
  refine ⟨_, ⟨ha, ?_, ?_⟩, e₂, e₃⟩
  · rw [hc'', hc, hc', image_union, image_union, ← image_comp, ← image_comp, ← image_comp,
      ← image_comp, e₂, e₃, union_assoc]
  · have e : mapFrames (hl.desc (k₁₂ ∘ i₂) k₃) C₂₃.surface =
        (mapFrames (k₁₂ ∘ i₂) C₂.surface ∪ mapFrames k₃ C₃.surface : Set (TangentBundle
          (𝓡∂ (3 + 1)) C.space.carrier × TangentBundle (𝓡∂ (3 + 1)) C.space.carrier)) := by
      rw [mapFrames, hf', image_union, image_mapFrames hd₂ dl₂, image_mapFrames hd₂ dl₃, e₂, e₃]
    have e' : mapFrames k₁₂ C₁₂.surface =
        (mapFrames (k₁₂ ∘ i₁) C₁.surface ∪ mapFrames (k₁₂ ∘ i₂) C₂.surface : Set (TangentBundle
          (𝓡∂ (3 + 1)) C.space.carrier × TangentBundle (𝓡∂ (3 + 1)) C.space.carrier)) := by
      rw [mapFrames, hf, image_union, image_mapFrames dk₁₂ di₁, image_mapFrames dk₁₂ di₂]
    rw [hf'', e, e', union_assoc]

end OrientedCobordism

namespace Cobordism

/-- The cobordisms `C` and `C'` from `X` to `Y` are diffeomorphic relative to the ends: an
orientation-preserving diffeomorphism of their 4-manifolds, which respects the collars near both
ends, carries the surface of `C` to that of `C'`, with its orientation and its framing. -/
def DiffeomorphicRel (C C' : Cobordism X Y) : Prop :=
  ∃ ψ, C.IsDiffeomorphism C'.toOrientedCobordism ψ ∧
    tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ψ '' C.framing = C'.framing

/-- A cobordism is diffeomorphic to itself. -/
theorem DiffeomorphicRel.refl (C : Cobordism X Y) : C.DiffeomorphicRel C :=
  ⟨_, C.isDiffeomorphism_refl, by rw [Diffeomorph.coe_refl, tangentMap_id, image_id]⟩

/-- Diffeomorphy of cobordisms is symmetric. -/
theorem DiffeomorphicRel.symm {C C' : Cobordism X Y} (h : C.DiffeomorphicRel C') :
    C'.DiffeomorphicRel C := by
  obtain ⟨ψ, h, hn⟩ := h
  refine ⟨_, h.symm, ?_⟩
  rw [← hn, image_image_tangentMap (ψ.symm.mdifferentiable (by simp))
    (ψ.mdifferentiable (by simp)), show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply,
    tangentMap_id, image_id]

/-- Diffeomorphy of cobordisms is transitive. -/
theorem DiffeomorphicRel.trans {C C' C'' : Cobordism X Y} (h : C.DiffeomorphicRel C')
    (h' : C'.DiffeomorphicRel C'') : C.DiffeomorphicRel C'' := by
  obtain ⟨ψ, h, hn⟩ := h
  obtain ⟨ψ', h', hn'⟩ := h'
  refine ⟨_, h.trans h', ?_⟩
  rw [Diffeomorph.coe_trans, ← image_image_tangentMap (ψ'.mdifferentiable (by simp))
    (ψ.mdifferentiable (by simp)), hn, hn']

/-- Gluings of diffeomorphic pairs of cobordisms are diffeomorphic. -/
theorem IsGluing.diffeomorphicRel {C₁ C₁' : Cobordism X Y} {C₂ C₂' : Cobordism Y Z}
    {C C' : Cobordism X Z} (h : IsGluing C₁ C₂ C) (h' : IsGluing C₁' C₂' C')
    (e₁ : C₁.DiffeomorphicRel C₁') (e₂ : C₂.DiffeomorphicRel C₂') : C.DiffeomorphicRel C' := by
  obtain ⟨j₁, j₂, h, hn⟩ := h
  obtain ⟨k₁, k₂, h', hn'⟩ := h'
  obtain ⟨φ₁, e₁, hn₁⟩ := e₁
  obtain ⟨φ₂, e₂, hn₂⟩ := e₂
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := h.exists_isDiffeomorphism h' e₁ e₂
  have hd := ψ.mdifferentiable (by simp)
  refine ⟨ψ, hψ, ?_⟩
  rw [hn, hn', ← hn₁, ← hn₂, image_union,
    image_image_tangentMap hd ((contMDiff_left h.1).mdifferentiable (n := ∞) (by simp)),
    image_image_tangentMap hd ((contMDiff_right h.1).mdifferentiable (n := ∞) (by simp)),
    image_image_tangentMap ((contMDiff_left h'.1).mdifferentiable (n := ∞) (by simp))
      (φ₁.mdifferentiable (by simp)),
    image_image_tangentMap ((contMDiff_right h'.1).mdifferentiable (n := ∞) (by simp))
      (φ₂.mdifferentiable (by simp)), hψ₁, hψ₂]

/-- Gluing is associative. -/
theorem IsGluing.assoc {C₁ : Cobordism X Y} {C₂ : Cobordism Y Z} {C₃ : Cobordism Z U}
    {C₁₂ : Cobordism X Z} {C₂₃ : Cobordism Y U} {C : Cobordism X U} (h₁₂ : IsGluing C₁ C₂ C₁₂)
    (h₂₃ : IsGluing C₂ C₃ C₂₃) (h : IsGluing C₁₂ C₃ C) : IsGluing C₁ C₂₃ C := by
  obtain ⟨i₁, i₂, h₁₂, hn⟩ := h₁₂
  obtain ⟨l₂, l₃, h₂₃, hn'⟩ := h₂₃
  obtain ⟨k₁₂, k₃, h, hn''⟩ := h
  obtain ⟨k₂₃, ha, e₂, e₃⟩ := h₁₂.exists_assoc h₂₃ h
  have hd₂ := (contMDiff_right ha.1).mdifferentiable (n := ∞) (by simp)
  have dk₁₂ := (contMDiff_left h.1).mdifferentiable (n := ∞) (by simp)
  refine ⟨_, _, ha, ?_⟩
  rw [hn'', hn, hn', image_union, image_union,
    image_image_tangentMap dk₁₂ ((contMDiff_left h₁₂.1).mdifferentiable (n := ∞) (by simp)),
    image_image_tangentMap dk₁₂ ((contMDiff_right h₁₂.1).mdifferentiable (n := ∞) (by simp)),
    image_image_tangentMap hd₂ ((contMDiff_left h₂₃.1).mdifferentiable (n := ∞) (by simp)),
    image_image_tangentMap hd₂ ((contMDiff_right h₂₃.1).mdifferentiable (n := ∞) (by simp)), e₂, e₃,
    union_assoc]

end Cobordism

end FurtherTheorems.LinksInSpheres

end
