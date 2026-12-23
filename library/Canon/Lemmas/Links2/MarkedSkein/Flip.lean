/-
Framed links of a thickened surface that is turned upside down.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.MarkedEmpty

/-!
# Turning a thickened surface upside down

The map `(x, t) ↦ (x, -t)` of `F × ℝ` carries framed links to framed links
(`Published2.MarkedSkein.flipLink`) and isotopic ones to isotopic ones, and it is its own inverse.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein

variable {F : Type*}

/-- The thickened surface turned upside down. -/
def flip (p : F × ℝ) : F × ℝ := (p.1, -p.2)

/-- Turning the thickened surface upside down twice changes nothing. -/
theorem flip_flip (p : F × ℝ) : flip (flip p) = p := Prod.ext rfl (neg_neg p.2)

/-- Bands turned upside down cover the points turned upside down. -/
theorem image_flip_bandSet {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) :
    flip '' bandSet b = bandSet fun i p => flip (b i p) := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]

/-- Turning the thickened surface upside down is smooth. -/
theorem contMDiff_flip :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (flip : F × ℝ → F × ℝ) :=
  contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)

/-- A family of bands stays one when it is turned upside down. -/
theorem isBandFamily_flip {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => flip (b i p) := by
  have hf := contMDiff_flip (I := I) (F := F)
  have hd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (flip : F × ℝ → F × ℝ) :=
    hf.mdifferentiable (by simp)
  refine hb.comp_of_injOn hf (Function.LeftInverse.injective flip_flip).injOn
    (fun x _ => injective_mfderiv_of_leftInverse (hd _) (hd _) flip_flip) ?_
  rintro _ ⟨i, s, t, ht, rfl⟩
  exact isInteriorPoint_of_rightInverse hd hd flip_flip flip_flip (hb.2.2.2.2 i s t ht)

variable [IsManifold I ∞ F] [T2Space F]

/-- A framed link turned upside down. -/
def flipLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  ⟨flip '' K, by
    obtain ⟨n, b, hb, h⟩ := K.exists_bands
    exact ⟨n, _, isBandFamily_flip hb, (congrArg (flip '' ·) h).trans (image_flip_bandSet b)⟩⟩

/-- Turning a link upside down twice gives it back. -/
theorem flipLink_flipLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    flipLink (flipLink K) = K :=
  FramedLink.ext ((Set.image_image _ _ _).trans ((Set.image_congr fun p _ => flip_flip p).trans
    (Set.image_id' _)))

/-- Isotopic links stay isotopic when they are turned upside down. -/
theorem isotopicB_flipLink {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : K.IsotopicB K') : (flipLink K).IsotopicB (flipLink K') := by
  induction h with
  | rel K K' h =>
    obtain ⟨n, b, hb, hf, h0, h1⟩ := h
    exact .rel _ _ ⟨n, fun u i p => flip (b u i p), fun i => contMDiff_flip.comp (hb i),
      fun u hu => isBandFamily_flip (hf u hu),
      (congrArg (flip '' ·) h0).trans (image_flip_bandSet _),
      (congrArg (flip '' ·) h1).trans (image_flip_bandSet _)⟩
  | refl K => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Published2.MarkedSkein
