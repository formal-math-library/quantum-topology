/-
The discs of the two bands as strip surfaces over one knot.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.BandUnlink
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MovieCaps
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Flatten
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.StripPosition
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.StripSurface

/-!
# Band discs are strip surfaces

A disc described by a band move on a frame of the knot of Hayden and Sundberg is, up to a
homeomorphism of the ball, a strip surface with the straight band and a split cap.  On the sphere
this homeomorphism is the same for both bands.

## Main results

* `FurtherProofs.HaydenSundberg.exists_strip_of_isBandDisc`.
-/

open Metric Set Function Topology Diagram Knot Knot.HaydenSundberg
open scoped Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The result of the saddle of a band has two components. -/
private theorem n_eq_two {i : Fin 2} (G : Frame (bandCode i)) : G.n = 2 := by
  obtain ⟨-, e, -⟩ := exists_isotopicB_roundCircles i G
  simpa using Fintype.card_congr e

variable {F F' F₀ : Frame knotCode} {i : Fin 2} {G G' : Frame (bandCode i)}

/-- A cobordism with the points of one to the empty link ends at a frame without components. -/
private theorem n_eq_zero {Z : Frame emptyCode} {S : LinkCobordism F.link Z.link}
    {L : Link 𝓘(ℝ, E3) E3 0} {C : LinkCobordism F.link L} (h : C.carrier = S.carrier) :
    Z.n = 0 := by
  by_contra hn
  have h1 : stereoInv (Z.link ⟨0, Nat.pos_of_ne_zero hn⟩ 0) ∈ stereoInv '' L.carrier := by
    rw [← mem_shell_one C, h, mem_shell_one]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨_, 0, rfl⟩)
  obtain ⟨x, hx, -⟩ := h1
  obtain ⟨j, -⟩ := mem_iUnion.1 hx
  exact j.elim0

/-- **Saddles.**  A saddle that can be flattened gives, with a cap, a strip surface. -/
private theorem exists_carries_of_isFlattening {E : LinkCobordism F.link G.link} {b : ℝ × ℝ → E3}
    {Ψ : E3 × ℝ ≃ₜ E3 × ℝ} {ψ : E3 ≃ₜ E3} {K : Set E3}
    (h : IsFlattening E.carrier F.link.carrier b Ψ ψ K) {T : Set B4}
    (hT : IsCollared (stereoInv '' G.link.carrier) T) :
    ∃ (γ : S3 ≃ₜ S3) (T' : Set B4), Carries γ T T' ∧
      IsCollared (stereoInv '' (F.link.carrier \ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪
        b '' Icc (-1) 1 ×ˢ {-1, 1})) T' ∧
      Carries (Homeomorph.refl S3) (attach (shell E.carrier) T)
        (attach ((stereoInv '' F.link.carrier) ×ˢ univ)
          (spherePoint '' (stereoInv '' (b '' Icc (-1) 1 ×ˢ Icc (-1) 1)) ∪ T')) := by
  obtain ⟨Ψ', γ, h0, h1, hγ, -, hΨ⟩ := exists_shellMap h.isCompact h.far h.early h.late
  obtain ⟨T', hT'⟩ := exists_carries γ T
  have hL : γ '' (stereoInv '' G.link.carrier) = stereoInv '' (F.link.carrier \
      b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪ b '' Icc (-1) 1 ×ˢ {-1, 1}) := by
    rw [show F.link.carrier \ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪ b '' Icc (-1) 1 ×ˢ {-1, 1} =
      ψ '' G.link.carrier from ?_, image_image, image_image]
    · exact image_congr fun x _ => hγ x
    ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    rw [ψ.injective.mem_set_image, ← stereoInv_injective.mem_set_image (s := G.link.carrier),
      ← mem_shell_one E, stereoInv_mem_shell, ← Ψ.injective.mem_set_image, h.image,
      h.late x 1 le_rfl]
    show _ ↔ (1 : ℝ) ≤ 1 / 2 ∧ _ ∨ (1 : ℝ) = 1 / 2 ∧ _ ∨ (1 / 2 : ℝ) ≤ 1 ∧ _
    norm_num
  have hc := hT.of_carries hT'
  rw [hL] at hc
  have h2 := hT'.attach Ψ' (β := Homeomorph.refl S3) (A := shell E.carrier)
    (A' := shell (stripTrace F.link.carrier b)) h0 h1 fun p => h.image ▸ hΨ E.carrier p
  exact ⟨γ, T', hT', hc, (h2.trans (carries_attach_stripTrace hc)).congr fun _ => rfl⟩

/-- **Band discs are strip surfaces.**  One homeomorphism `β` of the sphere serves for all discs
that the two band moves describe on the frame `F`: it extends to a homeomorphism of the ball that
carries the disc to a strip surface over the knot of `F₀` with the straight band and a split cap. -/
theorem exists_strip_of_isBandDisc (hF₀ : HasSquareFace F₀) (F : Frame knotCode) :
    ∃ β : S3 ≃ₜ S3, ∀ (i : Fin 2) (D : Set E4), IsBandDisc i F D →
      ∃ A T : Set B4, Subtype.val '' A = D ∧ IsSplitCap (Subtype.val '' T) ∧
        IsStripSurgery (Subtype.val '' (stereoInv '' F₀.link.carrier))
          (Subtype.val '' (stereoInv '' straightBand i)) (Subtype.val '' T ∩ sphere 0 1) ∧
        Carries β A (attach ((stereoInv '' F₀.link.carrier) ×ˢ univ)
          (spherePoint '' (stereoInv '' straightBand i) ∪ T)) := by
  obtain ⟨β, -, hpos⟩ := exists_sphere_strip_position hF₀ F
  refine ⟨β, ?_⟩
  rintro i D ⟨Z, J, m, S, L₀, C, hm, hS, hC, rfl⟩
  obtain ⟨J₁, J₂, G, S₁, S₂, h₁, h₂, hiso⟩ := exists_of_represents_comp m hS
  obtain ⟨-, F', G', I, E, I', hI, hE, hI', hiso'⟩ :=
    (Movie.represents_single (bandStep i) F J₁ G S₁).1 h₁
  obtain ⟨e, h, τ, γ, hE⟩ := isSaddleStep_iff.1 hE
  obtain ⟨b, Ψ, ψ, K, u, hflat, hb, hbi, hu, hu0, hbp⟩ := exists_flatten_saddle hE
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΘ1⟩ := hpos i F' I G' E e h τ γ b u hI hE hb.continuousOn hbi.injOn
    (fun p hp => ⟨(hbp p hp).1, (hbp p hp).2.1⟩) hflat.mem_iff hu hu0 fun p hp => (hbp p hp).2.2
  -- the cap
  have hcap := isSplitCap_of_isCappingMovie hm h₂ hI' (n_eq_two G') (n_eq_zero hC)
  obtain ⟨δ, T, hT, hTL, hsaddle⟩ := exists_carries_of_isFlattening hflat
    (isCollared_shell I' (attach (shell S₂.carrier) ∅))
  obtain ⟨T', hT'⟩ := exists_carries (Θ 1) T
  have hF' : {x | (x, ((1 : unitInterval) : ℝ)) ∈ I.carrier} = F'.link.carrier := by
    ext x
    refine stereoInv_mem_shell.symm.trans ((mem_shell_one I).trans ?_)
    exact stereoInv_injective.mem_set_image
  have hK : Θ 1 '' (stereoInv '' F'.link.carrier) = stereoInv '' F₀.link.carrier := hF' ▸ hΘt 1
  have hD : Carries β (attach (shell C.carrier) ∅)
      (attach ((stereoInv '' F₀.link.carrier) ×ˢ univ)
        (spherePoint '' (stereoInv '' straightBand i) ∪ T')) := by
    rw [hC]
    have h1 := ((carries_of_isotopicB hiso ∅).trans (carries_stack _ _ _)).trans
      ((carries_of_isotopicB hiso' _).trans ((carries_stack _ _ _).trans (carries_stack _ _ _)))
    have h2 := (hT'.union (stereoInv '' (b '' Icc (-1) 1 ×ˢ Icc (-1) 1))).attach_collar hΘ
      (A := shell I.carrier) (fun t u => by
        rw [← hΘt t, (Θ t).injective.mem_set_image]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ => ⟨x, hx, h⟩⟩) hK
    rw [hΘ1] at h2
    exact ((h1.trans (hsaddle.attach_right _)).trans h2).congr fun u => by rw [← hΘ0]; rfl
  refine ⟨_, T', (ballSurface_eq C).symm, isSplitCap_of_carries hT' (isSplitCap_of_carries hT hcap),
    ⟨fun p => (Θ 1 (stereoInv (b p)) : E4), ?_, ?_, ?_, fun p hp => ?_, ?_⟩, hD⟩
  · exact (continuous_subtype_val.comp ((Θ 1).continuous.comp
      (continuous_stereoInv.comp hb))).continuousOn
  · exact fun p _ q _ h => hbi (stereoInv_injective ((Θ 1).injective (Subtype.ext h)))
  · rw [← hΘ1]
    simp only [image_image]
  · rw [Subtype.val_injective.mem_set_image, ← hK, (Θ 1).injective.mem_set_image,
      stereoInv_injective.mem_set_image, hflat.mem_iff p hp]
  · rw [(hTL.of_carries hT').inter_sphere, image_union, image_union, image_union,
      image_sdiff stereoInv_injective, image_sdiff (Θ 1).injective, hK, hΘ1,
      image_sdiff Subtype.val_injective]
    simp only [image_image]

end FurtherProofs.HaydenSundberg
