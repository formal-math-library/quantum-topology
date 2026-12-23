/-
Seifert surfaces, the genus and fibredness of a knot are invariant under diffeomorphisms of the
ambient manifold, and depend only on the image of the knot.
-/
import Canon.Knot.Fibred
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Surface.DiscType

/-!
# Invariance of Seifert surfaces, genus and fibredness

* The local conditions `Knot.IsSurfaceAt` and `Knot.IsSurfaceWithEdgeAt` are carried along by a
  diffeomorphism of the ambient manifolds (`Knot.IsSurfaceAt.image`,
  `Knot.IsSurfaceWithEdgeAt.image`).
* A diffeomorphism `ψ` that carries the image of the knot `K` onto the image of the knot `K'`
  carries the Seifert surfaces of `K` to those of `K'`
  (`Knot.IsSeifertSurface.image`), so the two knots have the same genus
  (`Knot.genus_eq_of_diffeomorph`, `Knot.genus_mapDiffeo`); one is fibred if and only if the other
  is (`Knot.isFibred_iff_of_diffeomorph`, `Knot.isFibred_mapDiffeo_iff`), and fibre surfaces go to
  fibre surfaces (`Knot.IsFibreSurface.image`).
* All these notions depend on the knot only through its image (`Knot.isSeifertSurface_congr`,
  `Knot.genus_congr`, `Knot.isFibred_congr`, `Knot.isFibreSurface_congr`); in particular they do
  not see the orientation of the knot (`Knot.genus_reverse`, `Knot.isFibred_reverse_iff`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-! ### Complements -/

section Compl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism between the complement of a set and the complement of its image under a
homeomorphism. -/
def complHomeomorph (ψ : X ≃ₜ Y) {C : Set X} {C' : Set Y} (h : C' = ψ '' C) :
    ↥(Cᶜ) ≃ₜ ↥(C'ᶜ) :=
  ψ.subtype fun x => by
    rw [h]
    simp [ψ.injective.mem_set_image]

/-- The homeomorphism of complements acts as the homeomorphism of the ambient spaces. -/
@[simp] theorem coe_complHomeomorph (ψ : X ≃ₜ Y) {C : Set X} {C' : Set Y} (h : C' = ψ '' C)
    (x : ↥(Cᶜ)) : (complHomeomorph ψ h x : Y) = ψ x := rfl

/-- The inverse of the homeomorphism of complements acts as the inverse of the homeomorphism of
the ambient spaces. -/
@[simp] theorem coe_complHomeomorph_symm (ψ : X ≃ₜ Y) {C : Set X} {C' : Set Y}
    (h : C' = ψ '' C) (y : ↥(C'ᶜ)) : ((complHomeomorph ψ h).symm y : X) = ψ.symm y := rfl

/-- For a map `p` on the complement of `C`, transported to the complement of the image `C'` of
`C` under a homeomorphism `ψ`, the preimage of a set, seen in the ambient space, is the image
under `ψ` of the preimage of this set under `p`. -/
theorem image_val_preimage_comp_complHomeomorph_symm {B : Type*} (ψ : X ≃ₜ Y) {C : Set X}
    {C' : Set Y} (h : C' = ψ '' C) (p : ↥(Cᶜ) → B) (s : Set B) :
    Subtype.val '' ((p ∘ (complHomeomorph ψ h).symm) ⁻¹' s) =
      ψ '' (Subtype.val '' (p ⁻¹' s)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ψ.symm y, ⟨(complHomeomorph ψ h).symm y, hy, rfl⟩, ψ.apply_symm_apply y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨complHomeomorph ψ h y, ?_, rfl⟩
    change p ((complHomeomorph ψ h).symm (complHomeomorph ψ h y)) ∈ s
    rw [Homeomorph.symm_apply_apply]
    exact hy

end Compl

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

/-! ### Dependence on the image of the knot only -/

/-- Whether a set is a Seifert surface of a knot depends only on the image of the knot. -/
theorem isSeifertSurface_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) {F : Set M} :
    IsSeifertSurface K F ↔ IsSeifertSurface K' F := by
  unfold IsSeifertSurface
  rw [h]

/-- The genus of a knot depends only on the image of the knot. -/
theorem genus_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) :
    genus K = genus K' := by
  unfold genus
  simp only [isSeifertSurface_congr h]

/-- A Seifert surface of a knot is a Seifert surface of the knot with the opposite
orientation. -/
theorem isSeifertSurface_reverse_iff {K : Link (𝓡 3) M 1} {F : Set M} :
    IsSeifertSurface K.reverse F ↔ IsSeifertSurface K F :=
  isSeifertSurface_congr (Link.carrier_reverse K)

/-- Reversing the orientation of a knot does not change its genus. -/
theorem genus_reverse (K : Link (𝓡 3) M 1) : genus K.reverse = genus K :=
  genus_congr (Link.carrier_reverse K)

/-! ### Transport of the local conditions by a diffeomorphism -/

section Local

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] {k : WithTop ℕ∞}

/-- A diffeomorphism carries a set that is a smooth surface near `p` to a set that is a smooth
surface near the image of `p`. -/
theorem IsSurfaceAt.image (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {F : Set M} {p : M}
    (h : IsSurfaceAt F p) : IsSurfaceAt (ψ '' F) (ψ p) :=
  Manifold.exists_chart_image_eq_of_diffeomorph ψ hk rfl rfl h

/-- A diffeomorphism carries a set that is, near `p`, a smooth surface with boundary curve `C` to
a set that is, near the image of `p`, a smooth surface with boundary curve the image of `C`. -/
theorem IsSurfaceWithEdgeAt.image (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) : IsSurfaceWithEdgeAt (ψ '' F) (ψ '' C) (ψ p) :=
  Manifold.exists_chart_image_eq_and_of_diffeomorph ψ hk rfl rfl rfl h

/-- A diffeomorphism `ψ` that carries the image of the knot `K` onto the image of the knot `K'`
carries every Seifert surface of `K` to a Seifert surface of `K'`. -/
theorem IsSeifertSurface.image (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) {F : Set M}
    (h : IsSeifertSurface K F) : IsSeifertSurface K' (ψ '' F) := by
  obtain ⟨⟨g, h1⟩, h2, h3⟩ := h
  refine ⟨⟨g, h1.of_homeomorph (ψ.toHomeomorph.image F)⟩, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    refine (h2 x ⟨hx, fun hxK => hx' ?_⟩).image ψ hk
    rw [hK]
    exact Set.mem_image_of_mem _ hxK
  · rw [hK]
    rintro _ ⟨x, hx, rfl⟩
    exact (h3 x hx).image ψ hk

/-- For a diffeomorphism `ψ` that carries the image of the knot `K` onto the image of the knot
`K'`, a set is a Seifert surface of `K` exactly when its image is a Seifert surface of `K'`. -/
theorem isSeifertSurface_image_iff (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) {F : Set M} :
    IsSeifertSurface K' (ψ '' F) ↔ IsSeifertSurface K F := by
  refine ⟨fun h => ?_, fun h => h.image ψ hk hK⟩
  have hK' : K.carrier = ψ.symm '' K'.carrier := by
    rw [hK, Set.image_image]
    simp
  have h' := h.image ψ.symm hk hK'
  rwa [Set.image_image, show (fun x => ψ.symm (ψ x)) = id from funext fun x => by simp,
    Set.image_id] at h'

/-- Two knots whose images correspond under a diffeomorphism of the ambient manifolds have the
same genus. -/
theorem genus_eq_of_diffeomorph (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) : genus K' = genus K := by
  unfold genus
  congr 1
  ext g
  constructor
  · rintro ⟨F, hF, hg⟩
    refine ⟨ψ.symm '' F, ?_, hg.of_homeomorph (ψ.symm.toHomeomorph.image F)⟩
    rw [← isSeifertSurface_image_iff ψ hk hK, Set.image_image]
    simpa using hF
  · rintro ⟨F, hF, hg⟩
    exact ⟨ψ '' F, hF.image ψ hk hK, hg.of_homeomorph (ψ.toHomeomorph.image F)⟩

/-- The image of a knot under a diffeomorphism of the ambient manifolds has the same genus as the
knot. -/
theorem genus_mapDiffeo [T2Space M'] (K : Link (𝓡 3) M 1) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    genus (K.mapDiffeo Φ) = genus K :=
  genus_eq_of_diffeomorph Φ le_rfl (Link.carrier_mapDiffeo K Φ)

end Local

/-! ### Fibrations -/

/-- A fibration of the complement of the knot `K` by Seifert surfaces is carried, by a
homeomorphism `ψ` of the ambient spaces that maps the image of `K` onto the image of `K'` and
Seifert surfaces of `K` to Seifert surfaces of `K'`, to a fibration of the complement of `K'`. -/
theorem IsFibration.of_homeomorph (ψ : M ≃ₜ M') {K : Link (𝓡 3) M 1} {K' : Link (𝓡 3) M' 1}
    (hK : K'.carrier = ψ '' K.carrier)
    (hS : ∀ F : Set M, IsSeifertSurface K F → IsSeifertSurface K' (ψ '' F))
    {p : ↥(K.carrierᶜ) → Circle} (h : IsFibration K p) :
    IsFibration K' (p ∘ (complHomeomorph ψ hK).symm) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨t, ht⟩ := h.1 z
    have hz : z ∈ (t.compHomeomorph (complHomeomorph ψ hK).symm).baseSet := ht
    exact ⟨(t.compHomeomorph (complHomeomorph ψ hK).symm).transFiberHomeomorph
      ((t.compHomeomorph (complHomeomorph ψ hK).symm).preimageSingletonHomeomorph hz).symm, hz⟩
  · have h' := hS _ (h.2 z)
    rwa [ψ.image_closure, ← image_val_preimage_comp_complHomeomorph_symm ψ hK] at h'

/-- A fibre surface of the knot `K` is carried, by a homeomorphism `ψ` of the ambient spaces that
maps the image of `K` onto the image of `K'` and Seifert surfaces of `K` to Seifert surfaces of
`K'`, to a fibre surface of `K'`. -/
theorem IsFibreSurface.of_homeomorph (ψ : M ≃ₜ M') {K : Link (𝓡 3) M 1} {K' : Link (𝓡 3) M' 1}
    (hK : K'.carrier = ψ '' K.carrier)
    (hS : ∀ F : Set M, IsSeifertSurface K F → IsSeifertSurface K' (ψ '' F))
    {F : Set M} (h : IsFibreSurface K F) : IsFibreSurface K' (ψ '' F) := by
  obtain ⟨h1, p, hp, z, hz⟩ := h
  refine ⟨?_, p ∘ (complHomeomorph ψ hK).symm, hp.of_homeomorph ψ hK hS, z, ?_⟩
  · rw [hK]
    exact Set.image_mono h1
  · rw [image_val_preimage_comp_complHomeomorph_symm ψ hK, hz, hK, Set.image_sdiff ψ.injective]

/-- Whether a knot is fibred depends only on the image of the knot. -/
theorem isFibred_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) :
    IsFibred K ↔ IsFibred K' := by
  have key : ∀ {K K' : Link (𝓡 3) M 1}, K.carrier = K'.carrier → IsFibred K → IsFibred K' := by
    rintro K K' h ⟨p, hp⟩
    have hK : K'.carrier = Homeomorph.refl M '' K.carrier := by simp [h]
    exact ⟨_, hp.of_homeomorph (Homeomorph.refl M) hK fun F hF => by
      simpa using (isSeifertSurface_congr h).1 hF⟩
  exact ⟨key h, key h.symm⟩

/-- Whether a set is a fibre surface of a knot depends only on the image of the knot. -/
theorem isFibreSurface_congr {K K' : Link (𝓡 3) M 1} (h : K.carrier = K'.carrier) {F : Set M} :
    IsFibreSurface K F ↔ IsFibreSurface K' F := by
  have key : ∀ {K K' : Link (𝓡 3) M 1}, K.carrier = K'.carrier → IsFibreSurface K F →
      IsFibreSurface K' F := by
    intro K K' h hF
    have hK : K'.carrier = Homeomorph.refl M '' K.carrier := by simp [h]
    have h' := hF.of_homeomorph (Homeomorph.refl M) hK fun F hF => by
      simpa using (isSeifertSurface_congr h).1 hF
    simpa using h'
  exact ⟨key h, key h.symm⟩

/-- A knot is fibred if and only if the knot with the opposite orientation is. -/
theorem isFibred_reverse_iff {K : Link (𝓡 3) M 1} : IsFibred K.reverse ↔ IsFibred K :=
  isFibred_congr (Link.carrier_reverse K)

/-- A fibre surface of a knot is a fibre surface of the knot with the opposite orientation. -/
theorem isFibreSurface_reverse_iff {K : Link (𝓡 3) M 1} {F : Set M} :
    IsFibreSurface K.reverse F ↔ IsFibreSurface K F :=
  isFibreSurface_congr (Link.carrier_reverse K)

section Diffeomorph

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] {k : WithTop ℕ∞}

/-- A diffeomorphism `ψ` that carries the image of the knot `K` onto the image of the knot `K'`
carries every fibration of the complement of `K` by Seifert surfaces to such a fibration of the
complement of `K'`. -/
theorem IsFibration.image (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) {p : ↥(K.carrierᶜ) → Circle}
    (h : IsFibration K p) :
    IsFibration K' (p ∘ (complHomeomorph ψ.toHomeomorph hK).symm) :=
  h.of_homeomorph ψ.toHomeomorph hK fun _ hF => hF.image ψ hk hK

/-- Of two knots whose images correspond under a diffeomorphism of the ambient manifolds, one is
fibred if and only if the other is. -/
theorem isFibred_iff_of_diffeomorph (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k)
    {K : Link (𝓡 3) M 1} {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) :
    IsFibred K' ↔ IsFibred K := by
  have hK' : K.carrier = ψ.symm '' K'.carrier := by
    rw [hK, Set.image_image]
    simp
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, hp.image ψ.symm hk hK'⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, hp.image ψ hk hK⟩

/-- The image of a knot under a diffeomorphism of the ambient manifolds is fibred if and only if
the knot is. -/
theorem isFibred_mapDiffeo_iff [T2Space M'] (K : Link (𝓡 3) M 1) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    IsFibred (K.mapDiffeo Φ) ↔ IsFibred K :=
  isFibred_iff_of_diffeomorph Φ le_rfl (Link.carrier_mapDiffeo K Φ)

/-- A diffeomorphism `ψ` that carries the image of the knot `K` onto the image of the knot `K'`
carries every fibre surface of `K` to a fibre surface of `K'`. -/
theorem IsFibreSurface.image (ψ : M ≃ₘ^k⟮𝓡 3, 𝓡 3⟯ M') (hk : ∞ ≤ k) {K : Link (𝓡 3) M 1}
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = ψ '' K.carrier) {F : Set M}
    (h : IsFibreSurface K F) : IsFibreSurface K' (ψ '' F) :=
  h.of_homeomorph ψ.toHomeomorph hK fun _ hF => hF.image ψ hk hK

end Diffeomorph

end Knot
