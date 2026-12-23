/-
Letters in the tubes of a ring as copies of a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.RingLetters
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterPoints
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MiddlePart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Reflection

/-!
# Letters in a ring are copies of a surface

A ring consists of two halves and two tubes between them, and both tubes lie in a neck around a
surface.  Letters in the tubes are fibres of the neck, so they may be replaced by parallel copies of
the surface.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.number_map_of_hasLetters`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {l : Fin 3} {K : SurfaceNeck} {X : TwistedSpace}
  {k : K.piece → X.toPiece}
  {Φ : ℝ × (circleProductRoots α l).Cover → K.piece.relabel (endRelabel l)}
  {Y : Piece (Fin 2 → ℤˣ) pairTwist} {w : ℝ × Sheets ℤˣ (circleProductRoots α l).Cover → Y}
  {G : Y → (X.relabel (endRelabel l)).toPiece}

/-- The slices of one of the two tubes are reflected. -/
private theorem exists_reflection (α : Fin 2 → C(R, Circle)) (l : Fin 3) (s : ℤˣ) :
    ∃ e : (circleProductRoots α l).Cover → (circleProductRoots α l).Cover,
      (∀ y, Sheets.proj (copyDiffeomorph (coverReflection α l) (-1) (Sheets.mk s y)) = e y) ∧
      (∀ y, e (e y) = y) ∧
      ∀ y, ((circleProductRoots α l).proj (e y)).1 =
        ((circleProductRoots α l).proj y).1 ^ (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨id, fun y => ?_, fun _ => rfl, fun y => (zpow_one _).symm⟩
    exact congrArg Sheets.proj (copyDiffeomorph_mk_neg (coverReflection α l) (-1) y)
  · refine ⟨coverFlip α l, fun y => ?_, coverFlip_coverFlip α l, fun y => (zpow_neg_one _).symm⟩
    exact congrArg Sheets.proj (copyDiffeomorph_mk (coverReflection α l) (-1) y)

/-- **Letters in the tubes of a ring** are fibres of the neck `k`, so that their number is that of
copies of the surface. -/
theorem SurfaceNeck.number_map_of_hasLetters (hX : X.IsConnected) (hk : Piece.IsPart k)
    (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ) (hΦs : Surjective Φ) {κ : ℝ} (hκ : 0 < κ)
    (hΦp : ∀ p, K.plane (Φ p) = endSense l * neckRadius (endSense l * κ * p.1) *
      endDirection l ((circleProductRoots α l).proj p.2).1)
    (hG : Piece.IsPart G) {θ : ℤˣ → ℝ → ℝ}
    (hθ : ∀ s, ContDiff ℝ ∞ (θ s) ∧ ∀ t, 0 < ((s : ℤ) : ℝ) * deriv (θ s) t)
    (hGw : ∀ t y, |t| < 2 → G (w (t, y)) = k (Φ (θ (Sheets.index y) t,
      Sheets.proj (copyDiffeomorph (coverReflection α l) (-1) y))))
    {b : ℝ} (hb : b < 0) {m : ℤˣ → ℕ} {p : List (Place Y)}
    (hp : HasLetters (fun s z => w (z.1, Sheets.mk s z.2))
      (fun _ z => neckRadius (b * z.1) * ((circleProductRoots α l).proj z.2).1 + 1) m p) :
    number (X.relabel (endRelabel l)) (p.map (Place.map hG)) =
      number X (K.places hk (∑ s, m s)) := by
  have hΨ := (hk.relabel (endRelabel l)).isCylinderMap_comp hΦ isOpen_univ
  have hc := (K.isPlaneMap.map hk).relabel (endRelabel l)
  set c := Function.extend k (fun x => conj (K.plane x)) 0
  have hck : ∀ x, c (k x) = conj (K.plane x) := hk.injective.extend_apply _ _
  have hr : range (k ∘ Φ) = k '' univ := (hΦs.range_comp k).trans image_univ.symm
  obtain ⟨hps, P, hP, hL⟩ := hp
  have h1 : ∀ q ∈ p.map (Place.map hG), ∃ z : ℂ, ‖z‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ∧
      q.IsPoint (X := (X.relabel (endRelabel l)).toPiece) c (k '' univ) z := fun q hq => by
    obtain ⟨q, hqp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, rfl⟩ : ∃ a, P a = q := by
      have h1 : q ∈ (p : Multiset (Place Y)) := hqp
      rw [hP] at h1
      simpa using h1
    obtain ⟨s, r, hr0, hs, hreg, hfun⟩ := hL a
    obtain ⟨e, he, hee, hep⟩ := exists_reflection α l a.1
    have hGw' : ∀ (t : ℝ) y, |t - s| < r →
        G (w (t, Sheets.mk a.1 y)) = k (Φ (θ a.1 t, e y)) := fun t y ht => by
      rw [hGw t _ (by linarith [abs_sub_abs_le_abs_sub t s]), he]
      rfl
    have key := hΨ.exists_isPoint (Y := (X.relabel (endRelabel l)).toPiece) (c := c)
      (p := (P a).map hG) hκ (fun q => (hck _).trans (congrArg conj (hΦp q))) (hθ a.1).1
      (hθ a.1).2 (a := s) hr0 hb ?_ fun z hz => ?_
    · obtain ⟨z, hz, h⟩ := key
      exact ⟨z, hz, h.zeros_eq.trans (congrArg (fun V => {x | x ∈ V ∧ c x = z}) hr), h.exists_eq⟩
    · show G '' (P a).region = _
      rw [hreg, image_image]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z.1, e z.2), hz, (hGw' _ _ hz).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(z.1, e z.2), hz, (hGw' _ _ hz).trans
          (congrArg (fun y => k (Φ (θ a.1 z.1, y))) (hee z.2))⟩
    · have h2 := hGw' z.1 (e z.2) hz
      rw [hee] at h2
      show Function.extend G (P a).toFun 0 (k (Φ (θ a.1 z.1, z.2))) = _
      rw [← h2, hG.injective.extend_apply]
      exact (hfun (z.1, e z.2) hz).trans
        (congrArg (fun u : Circle => (neckRadius (b * ((z.1 - s) / r)) * u + 1 : ℂ)) (hep z.2))
  have h2 : ∀ q ∈ (K.places hk (∑ s, m s)).map (Place.relabel (endRelabel l)), ∃ z : ℂ,
      ‖z‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) ∧
      q.IsPoint (X := (X.relabel (endRelabel l)).toPiece) c (k '' univ) z := fun q hq => by
    obtain ⟨q, hqp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨r, hr, h⟩ := exists_isPoint_of_mem_places hk (V := k '' univ) (κ := id)
      (fun x => ⟨⟨x, trivial, rfl⟩, hck x⟩)
      (injOn_id _) (fun r _ => ⟨ContinuousLinearMap.id ℝ ℂ, hasStrictFDerivAt_id _, by simp⟩)
      (fun x y hy _ => image_subset_range _ _ hy) hqp
    refine ⟨(-r : ℝ), ?_, h.zeros_eq, h.exists_eq⟩
    rwa [Complex.norm_real, norm_neg, Real.norm_of_nonneg ((Real.exp_pos _).trans hr.1).le]
  have h3 : IsPreconnected {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1} := by
    have h3 := (isPreconnected_annulus (X := Unit) (-1) 1).image _ continuous_fst.continuousOn
    convert h3 using 1
    ext z
    simp
  have h4 : (p.map (Place.map hG)).length =
      ((K.places hk (∑ s, m s)).map (Place.relabel (endRelabel l))).length := by
    have h4 := congrArg Multiset.card hP
    simp only [Multiset.coe_card, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_sigma, Fintype.card_fin] at h4
    rw [List.length_map, List.length_map, h4, places, Slab.length_places, List.length_replicate]
  rw [← number_relabel (endRelabel l) hX (isSeparated_places hk _)]
  refine isInvariant_number.eq_of_forall₂_isPoint_of_isPreconnected (hX.relabel (endRelabel l)) hc
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm
      continuous_const)) h3 (List.forall₂_iff_zip.2 ⟨h4, fun {q q'} hq => ?_⟩) ?_
      ((isSeparated_places hk _).relabel (endRelabel l))
  · obtain ⟨z, hz, h⟩ := h1 q (List.of_mem_zip hq).1
    obtain ⟨z', hz', h'⟩ := h2 q' (List.of_mem_zip hq).2
    exact ⟨z, hz, z', hz', h, h'⟩
  · refine (IsSeparated.of_isImage hG ?_).1 hps
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q _ => Place.isImage_map hG q)

end FurtherProofs.PropertyP
