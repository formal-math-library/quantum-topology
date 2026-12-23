/-
Motions of the plane are isotopies of foams.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity
import Canon.Lemmas.FoamCategories.SpaceFoam.Motion
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy

/-!
# Foams seen through motions of the plane are isotopic

By Smale's theorem every motion of the plane which moves nothing outside a square is the end of a
smooth family of such motions.  So a left-directed foam and the same foam seen through a motion of
the plane are isotopic.

## Main results

* `FoamCat.SpaceFoam.IsPlaneMotion.exists_family`: the family of motions.
* `FoamCat.SpaceFoam.IsIsotopy.comp`: isotopies seen through families of motions.
* `FoamCat.SpaceFoam.IsPlaneMotion.exists_isIsotopy`: foams seen through motions are isotopic.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {N : ℕ} {F : SpaceFoam ι} {φ : ℂ ≃ₜ ℂ}

/-- A compact set in the open square `|re| < 1`, `|im| < 1` lies in a smaller square. -/
theorem exists_abs_lt_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ z ∈ K, |z.re| < 1 ∧ |z.im| < 1) : ∃ r < 1, ∀ z ∈ K, |z.re| < r ∧ |z.im| < r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, by simp⟩
  · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun z : ℂ => max |z.re| |z.im|) (by fun_prop)
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (h w hw).1 (h w hw).2)
    exact ⟨r, hr1, fun z hz => max_lt_iff.1 ((hmax hz).trans_lt hr)⟩

/-- A smooth family of motions of the plane. -/
structure IsMotionFamily (Φ : ℝ → ℂ ≃ₜ ℂ) : Prop where
  isPlaneMotion : ∀ s, IsPlaneMotion (Φ s)
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ q.1 q.2
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × ℂ => (Φ q.1).symm q.2

/-- **Motions of the plane are joined to the identity.** -/
theorem IsPlaneMotion.exists_family (h : IsPlaneMotion φ) :
    ∃ Φ : ℝ → ℂ ≃ₜ ℂ, IsMotionFamily Φ ∧ Φ 0 = Homeomorph.refl ℂ ∧ Φ 1 = φ := by
  obtain ⟨r, hr, hfix⟩ := h.exists_fixed
  have hC : IsCompact (Icc (-r) r ×ℂ Icc (-r) r) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨K, K', hK, hK', hinv, h0, h1, C, hCc, hCs, hKC⟩ :=
    BordismPresentation.isotopicToIdIn_between (g := fun _ => -1) (T := fun _ => 1) one_pos
      contDiffOn_const contDiffOn_const (fun _ _ => by norm_num) hC (fun z hz => by
        obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩)
      h.isOrientedDiffeo.contDiff h.isOrientedDiffeo.contDiff_symm φ.symm_apply_apply
      φ.apply_symm_apply fun z hz => hfix z (by
        by_contra hn
        rw [not_or, not_le, not_le, _root_.abs_lt, _root_.abs_lt] at hn
        exact hz (Complex.mem_reProdIm.2 ⟨⟨hn.1.1.le, hn.1.2.le⟩, hn.2.1.le, hn.2.2.le⟩))
  have key : ∀ s : ℝ, ∃ ψ : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo ψ ∧ ∀ z, ψ z = K (s, z) := by
    intro s
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℂ => (s * q.1, q.2) :=
      (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
    obtain ⟨ψ, hψ, hψK⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy (hK.comp hs)
      (hK'.comp hs) (fun t z => hinv (s * t) z) fun z => by simpa using h0 z
    exact ⟨ψ, hψ, fun z => by simpa using hψK z⟩
  choose Φ hΦ hΦK using key
  have hsymm : ∀ s z, (Φ s).symm z = K' (s, z) := fun s z => by
    rw [(Φ s).symm_apply_eq, hΦK, (hinv s z).2]
  obtain ⟨ρ, hρ, hρC⟩ := exists_abs_lt_of_isCompact hCc fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hCs hz
    exact ⟨_root_.abs_lt.2 h1, _root_.abs_lt.2 ⟨h2, h3⟩⟩
  refine ⟨Φ, ⟨fun s => ⟨hΦ s, ρ, hρ, fun z hz => ?_⟩, by simpa only [hΦK] using hK,
    by simpa only [hsymm] using hK'⟩, ?_, ?_⟩
  · rw [hΦK]
    refine hKC s z fun hzC => ?_
    obtain ⟨h1, h2⟩ := hρC z hzC
    exact hz.elim h1.not_ge h2.not_ge
  · exact Homeomorph.ext fun z => (hΦK 0 z).trans (h0 z)
  · exact Homeomorph.ext fun z => (hΦK 1 z).trans (h1 z)

/-- **An isotopy seen through a family of motions** is an isotopy. -/
theorem IsIsotopy.comp {H : ℝ → SpaceFoam ι} (hH : IsIsotopy κ N H) {Φ : ℝ → ℂ ≃ₜ ℂ}
    (hΦ : IsMotionFamily Φ) : IsIsotopy κ N fun s => (H s).comp (Φ s) where
  isLeftDirected s := (hH.isLeftDirected s).comp (hΦ.isPlaneMotion s)
  gap k := (hH.gap k).comp (contDiff_fst.prodMk hΦ.contDiff)
  dot i := hΦ.contDiff_symm.comp (contDiff_id.prodMk (hH.dot i))
  fixed s k z hz := by
    have hfix : ∀ s, Φ s z = z := fun s => by
      obtain ⟨r, hr, hfix⟩ := (hΦ.isPlaneMotion s).exists_fixed
      exact hfix z (hz.imp hr.le.trans hr.le.trans)
    change (H s).gap k (Φ s z) = (H 0).gap k (Φ 0 z)
    rw [hfix, hfix, hH.fixed s k z hz]

/-- A foam that does not move. -/
theorem IsLeftDirected.isIsotopy (hF : F.IsLeftDirected κ N) : IsIsotopy κ N fun _ => F :=
  ⟨fun _ => hF, fun k => (hF.smooth k).comp contDiff_snd, fun _ => contDiff_const,
    fun _ _ _ _ => rfl⟩

/-- **A foam seen through a motion of the plane** is isotopic to the given foam. -/
theorem IsPlaneMotion.exists_isIsotopy (h : IsPlaneMotion φ) (hF : F.IsLeftDirected κ N) :
    ∃ H, IsIsotopy κ N H ∧ H 0 = F ∧ H 1 = F.comp φ := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h.exists_family
  exact ⟨_, hF.isIsotopy.comp hΦ, by rw [h0]; rfl, by rw [h1]⟩

end FoamCat.SpaceFoam
