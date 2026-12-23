/-
Lemmas only: triples of families with a homogeneous image, and related last families.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.RelatedFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.SubordinateClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.RelatedImages

/-!
# Triples with a homogeneous image

Whether the triangle maps of three families of circles have a homogeneous image does not depend on
the other families of an admissible multi-diagram, nor on the last family up to isotopies and
handleslides.

## Main results

* `FurtherProofs.OpenBook.hasHomogeneousTriple_face_iff`: faces of a multi-diagram.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

/-- **The windings along a pair in subordinate position** split off. -/
theorem isPureIn_of_hasSubordinatePosition {E : PointedDiagram} (hk : E.k = 1) (m : Fin E.k)
    (hs : HasSubordinatePosition E.lower E.upper (E.w m) 1) :
    IsPureIn (windingSpan (range (range ∘ E.lower)) ⊔ windingSpan (range (range ∘ E.upper))) := by
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have hdg : E.genus = E.d := by
    have := E.d_add_one
    omega
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := hs
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hL
  have hone := hone l (Finset.mem_singleton_self l)
  have hb' := isDiagramFamily_lower E
  have hb : MOV.IsSystem {E.w m} E.lower := range_w_eq_singleton hk E.w m ▸
    (isDiagramFamily_iff_isSystem hk).1 hb'
  have hc : MOV.IsSystem {E.w m} E.upper := range_w_eq_singleton hk E.w m ▸
    (isDiagramFamily_iff_isSystem hk).1 (isDiagramFamily_upper E)
  have hu := isSystem_update hb hc hdis hone fun u v e => E.transverse _ _ u v e
  have hu' : IsDiagramFamily E (update E.lower l (E.upper (σ l))) :=
    (isDiagramFamily_iff_isSystem hk).2 (range_w_eq_singleton hk E.w m ▸ hu)
  have he := areEquivalentFamilies_update (hdg ▸ E.isOfType) hb hc hu fun i hi => by
    obtain ⟨-, F, hF, h0, h1, hr, -⟩ := htwo i (by simpa using hi)
    exact ⟨F, hF, h0, h1, hr⟩
  have hex : IsDualExchange (update E.lower l (E.upper (σ l))) E.lower
      (update E.lower l (E.upper (σ l))) := {
    disjoint := fun i j hij => by
      rcases eq_or_ne j l with rfl | hj
      · rw [update_self]
        exact hdis i _ (σ.injective.ne hij.symm)
      · rw [update_of_ne hj]
        exact hb.disjoint hij
    exchange := fun i => by
      rcases eq_or_ne i l with rfl | hi
      · refine .inr ⟨fun δ hδ => ?_, fun s t h => ?_, ncard_eq_one.1 ?_⟩
        · exact degree_mem_windingSpan (hδ ▸ (hu.isSmoothEmbedding i).isEmbedding) ⟨i, hδ ▸ rfl⟩
        · rw [update_self] at h ⊢
          exact FloerTheory.AbsoluteGrading.crossingSign_ne_zero_iff.2 (E.transverse _ _ s t h)
        · rwa [update_self]
      · left
        rw [update_of_ne hi] }
  have := (hex.hasExchangeSpan (hdg ▸ E.isOfType) (isAttachingFamily_of_isDiagramFamily hk hu' m)
    (isAttachingFamily_of_isDiagramFamily hk hb' m)
    (isAttachingFamily_of_isDiagramFamily hk hu' m)).pure
  rwa [FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies he] at this

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N N' : ℕ} {D : MultiDiagram N} {m : Fin D.k}

section Face

variable {e : Fin N' → Fin N} (he : Injective e) (hN : 2 ≤ N') {a b c : Fin N'} {n : ℕ}
  {S : Set (D.Generator (e a) (e b))}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The property of a map of three families of a face. -/
theorem hasHomogeneousImage_face_iff {hab : a ≠ b} {hac : a ≠ c} {P R : D.PathOn}
    {φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator (e a) (e c))) × Flavour.hat.levels →₀ ZMod 2)} :
    HasHomogeneousImage (D := D.face e he hN) hab hac m n (S := S) P R φ ↔
      HasHomogeneousImage (he.ne hab) (he.ne hac) m n P R φ :=
  ⟨fun ⟨x, v, hx, h⟩ => ⟨x, v, ⟨hx.1, hx.2, hx.3⟩, h⟩,
    fun ⟨x, v, hx, h⟩ => ⟨x, v, ⟨hx.1, hx.2, hx.3⟩, h⟩⟩

/-- **Three families of a face** have a homogeneous image exactly when they have one in the
multi-diagram. -/
theorem hasHomogeneousTriple_face_iff (hk : D.k = 1) (hD : D.IsAdmissible)
    (hS : ∀ hab : e a ≠ e b, IsClassClosed (D.pair (e a) (e b) hab) S) :
    HasHomogeneousTriple (D.face e he hN) m a b c n S ↔
      HasHomogeneousTriple D m (e a) (e b) (e c) n S := by
  constructor
  · rintro ⟨hab, hbc, hac, Δ₀, P₀, R₀, φ₀, hP₀, hR₀, hφ₀, h₀⟩
    obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
    obtain ⟨P, hP⟩ := exists_regularPath Δ (he.ne hab)
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ (he.ne hbc)
    obtain ⟨R, hR⟩ := exists_regularPath Δ (he.ne hac)
    have H := isProductSetting_of_isAdmissible hk hD m (he.ne hab) (he.ne hbc) (he.ne hac)
      (hS (he.ne hab)) (f := .hat) fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
    obtain ⟨Q₀, θ₀, -, hQ₀, hθ₀, -⟩ := id hφ₀
    obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common (D := D.face e he hN) (Δ' := Δ.face e he hN) hk
      H.snd hQ₀ ((isRegularPath_face he hN hbc).2 hQ) ⟨θ₀, hθ₀⟩
    obtain ⟨K, hK⟩ := exists_trianglePaths hP hQ hR
    have hφ := isUpperMap_rightProduct (m := m) (f := .hat) (S₁ := S)
      (S₃ := (univ : Set (D.Generator (e a) (e c)))) (he.ne hab) (he.ne hbc) hK
      (by rwa [trianglePaths_snd _ _ _ (he.ne hab)]) (by rwa [trianglePaths_snd _ _ _ (he.ne hab)])
    rw [trianglePaths_fst _ _ _ (he.ne hbc), trianglePaths_top] at hφ
    exact ⟨he.ne hab, he.ne hbc, he.ne hac, Δ, P, R, _, hP, hR, hφ,
      (hasHomogeneousImage_face_iff he hN).1 (h₀.of_isUpperMap (D := D.face e he hN) hk
        (isAdmissible_face hD he hN) (hS (he.ne hab)) hP₀ hR₀ ((isRegularPath_face he hN hab).2 hP)
        ((isRegularPath_face he hN hac).2 hR) hφ₀ (hφ.face (hab := hab) he hN))⟩
  · rintro ⟨hab, hbc, hac, Δ, P, R, φ, hP, hR, hφ, h⟩
    exact ⟨ne_of_apply_ne e hab, ne_of_apply_ne e hbc, ne_of_apply_ne e hac, Δ.face e he hN, P, R,
      φ, (isRegularPath_face he hN (ne_of_apply_ne e hab)).2 hP,
      (isRegularPath_face he hN (ne_of_apply_ne e hac)).2 hR,
      hφ.face (hab := ne_of_apply_ne e hab) he hN, (hasHomogeneousImage_face_iff he hN).2 h⟩

end Face

/-- **Related last families.**  For two admissible triples of families on one surface that differ in
related last families, one has a homogeneous image when the other has one. -/
theorem HasHomogeneousTriple.of_areEquivalentFamilies {E : PointedDiagram} {m : Fin E.k}
    (hk : E.k = 1) {c c' : Fin 3 → CircleFamily E} (h : AreFamilies E c) (h' : AreFamilies E c')
    (hA : h.multi.IsAdmissible) (hA' : h'.multi.IsAdmissible) (h0 : c 0 = c' 0) (h1 : c 1 = c' 1)
    (h2 : AreEquivalentFamilies (E.w m) (c 2) (c' 2))
    (hs : IsPureIn (windingSpan (range (range ∘ c 1)) ⊔ windingSpan (range (range ∘ c 2))))
    {T : Set (SymmetricProductSpace E.Surface E.d)}
    (hT : IsClassClosed (h.multi.pair 0 1 (by decide)) (Subtype.val ⁻¹' T))
    (hT' : IsClassClosed (h'.multi.pair 0 1 (by decide)) (Subtype.val ⁻¹' T)) {n : ℕ}
    (H : HasHomogeneousTriple h.multi m 0 1 2 n (Subtype.val ⁻¹' T)) :
    HasHomogeneousTriple h'.multi m 0 1 2 n (Subtype.val ⁻¹' T) := by
  have hF : ∀ i, IsAttachingFamily (Sum.elim c c' i) (E.w m) := by
    rintro (i | i)
    exacts [isAttachingFamily_of_isDiagramFamily hk (h.isDiagramFamily i) m,
      isAttachingFamily_of_isDiagramFamily hk (h'.isDiagramFamily i) m]
  obtain ⟨t, ht, et⟩ := exists_isReference hk m hF (hF (.inl 2))
  obtain ⟨g, hg⟩ := exists_areFamilies_cons hk h hA ht fun i => ⟨.inl i, rfl⟩
  obtain ⟨g', hg'⟩ := exists_areFamilies_cons hk h' hA' ht fun i => ⟨.inr i, rfl⟩
  have he : Injective (![1, 2, 0] : Fin 3 → Fin 4) := by decide
  have H₁ : HasHomogeneousTriple g.multi m 1 2 3 n (Subtype.val ⁻¹' T) :=
    (hasHomogeneousTriple_face_iff (D := g.multi) (Fin.succ_injective 3) (by norm_num) (a := 0)
      (b := 1) (c := 2) hk hg fun _ => hT).1 H
  have et : AreEquivalentFamilies (E.w m) (c 2) t := et
  have hs₁ := hs
  have hs₂ := hs
  rw [FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies et] at hs₁
  rw [FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h2, h1] at hs₂
  have H₂ := H₁.change_last (o := 0) hk hg (fun _ => hT) (by decide) (by decide) (by decide) et
    (hasOneTorsionClass_of_isPureIn (D := g.multi) (a := 2) (b := 0) hk m (by decide) hs₁)
  have H₃ : ∃ r : AreFamilies E ((Fin.cons t c : Fin 4 → CircleFamily E) ∘ ![1, 2, 0]),
      HasHomogeneousTriple r.multi m 0 1 2 n (Subtype.val ⁻¹' T) :=
    ⟨g.comp he (by norm_num), (hasHomogeneousTriple_face_iff (D := g.multi) he (by norm_num)
      (a := 0) (b := 1) (c := 2) hk hg fun _ => hT).2 H₂⟩
  have hc : (Fin.cons t c : Fin 4 → CircleFamily E) ∘ ![1, 2, 0] =
      (Fin.cons t c' : Fin 4 → CircleFamily E) ∘ ![1, 2, 0] := by
    funext i
    fin_cases i
    exacts [h0, h1, rfl]
  rw [hc] at H₃
  obtain ⟨r, H₃⟩ := H₃
  have H₄ : HasHomogeneousTriple g'.multi m 1 2 0 n (Subtype.val ⁻¹' T) :=
    (hasHomogeneousTriple_face_iff (D := g'.multi) he (by norm_num) (a := 0) (b := 1) (c := 2) hk
      hg' fun _ => hT').1 H₃
  have H₅ := H₄.change_last (o := 3) hk hg' (fun _ => hT') (by decide) (by decide) (by decide)
    ((areEquivalentFamilies_curve_symm (D := g.multi) (m := m) (a := 3) (b := 0) et).trans h2)
    (hasOneTorsionClass_of_isPureIn (D := g'.multi) (a := 2) (b := 3) hk m (by decide) hs₂)
  exact (hasHomogeneousTriple_face_iff (D := g'.multi) (Fin.succ_injective 3) (by norm_num) (a := 0)
    (b := 1) (c := 2) hk hg' fun _ => hT').2 H₅

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
