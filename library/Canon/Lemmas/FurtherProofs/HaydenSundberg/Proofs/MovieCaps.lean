/-
What capping movies present, in the shell of the four-ball.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DyingCircle
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MoviePieces
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Cobordism
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Family

/-!
# The caps of capping movies

A capping movie that ends with the empty link presents a cone if the first link has one component,
and a split cap if it has two.

## Main results

* `FurtherProofs.HaydenSundberg.isSplitCap_of_isCappingMovie`.
-/

open Set Metric Function Topology Knot Knot.HaydenSundberg
open scoped Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {β : S3 ≃ₜ S3} {K K' : Set S3} {T T' : Set B4} {n : ℕ}

/-- Cones go to cones. -/
private theorem carries_radialCone (β : S3 ≃ₜ S3) (K : Set S3) :
    Carries β (radialCone K) (radialCone (β '' K)) := by
  obtain ⟨R, hR⟩ := exists_rayMap (β.prodCongr (Homeomorph.refl _)) fun _ => Iff.rfl
  refine ⟨R, fun u => ?_, fun x => ?_⟩
  · rw [← rayPoint_one, hR, ← rayPoint_one]
    rfl
  · obtain ⟨⟨u, s⟩, rfl⟩ := surjective_rayPoint x
    rw [hR, rayPoint_mem_radialCone, rayPoint_mem_radialCone]
    exact or_congr β.injective.mem_set_image.symm (and_congr_right' image_nonempty.symm)

/-- The set `T` is a **cap** of the link `K` of `n` components, if there are at most two. -/
private structure IsCap (n : ℕ) (K : Set S3) (T : Set B4) : Prop where
  collared : IsCollared K T
  cone : n ≤ 1 → Carries (Homeomorph.refl S3) T (radialCone K)
  split : n = 2 → IsSplitCap (Subtype.val '' T)

private theorem IsCap.of_carries (h : IsCap n K T) (hT : Carries β T T') (hK : β '' K = K') :
    IsCap n K' T' := by
  subst hK
  exact ⟨h.1.of_carries hT, fun hn => ((hT.symm.trans (h.2 hn)).trans
    (carries_radialCone β K)).congr β.apply_symm_apply, fun hn => isSplitCap_of_carries hT (h.3 hn)⟩

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- The trace of an isotopy keeps caps. -/
private theorem isCap_of_isTrace
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e)
    (hT : IsCap G.n (stereoInv '' G.link.carrier) T) :
    IsCap F.n (stereoInv '' F.link.carrier) (attach (shell E.carrier) T) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘE⟩ := exists_isFamily_of_isTrace h
  obtain ⟨T', hT'⟩ := exists_carries (Θ 1).symm T
  have hK : (Θ 1).symm '' (stereoInv '' G.link.carrier) = stereoInv '' F.link.carrier := by
    ext u
    rw [hΘE 1, Icc.coe_one, mem_shell_one]
    exact ⟨fun ⟨v, hv, h⟩ => by rwa [← h, (Θ 1).apply_symm_apply],
      fun h => ⟨_, h, (Θ 1).symm_apply_apply u⟩⟩
  have h1 := hT.of_carries hT' hK
  rw [show G.n = F.n by simpa using (Fintype.card_congr e).symm] at h1
  refine h1.of_carries (h1.collared.carries.symm.trans
    (Carries.attach_family hΘ (A' := shell E.carrier) (fun t u => ?_) hT'.symm))
    ((image_congr fun u _ => hΘ0 u).trans (image_id _))
  rw [← hΘE, mem_prod, and_iff_left (mem_univ _)]

/-- A cone has the set in which it meets the sphere as base. -/
private theorem eq_of_carries_radialCone (h : IsCollared K T)
    (h' : Carries (Homeomorph.refl S3) T (radialCone K')) : K' = K := by
  obtain ⟨H, hH, hT⟩ := h'
  ext u
  have h1 := hT (spherePoint u)
  rw [h.spherePoint_mem, hH, ← rayPoint_one, rayPoint_mem_radialCone] at h1
  exact (or_iff_left fun h => one_ne_zero h.1).symm.trans h1.symm

/-- A death keeps caps. -/
private theorem isCap_of_isDeathStep {s : MovieStep X Y} (hs : IsDeathStep F G E s)
    (hT : IsCap G.n (stereoInv '' G.link.carrier) T) :
    IsCap F.n (stereoInv '' F.link.carrier) (attach (shell E.carrier) T) := by
  have hn := n_eq_of_isDeathStep hs
  obtain ⟨β, hβ, h⟩ := exists_carries_of_isDeathStep hs
  have hc := isCollared_shell E T
  refine ⟨hc, fun h1 => ?_, fun h2 => ?_⟩
  · have : IsEmpty (Fin G.n) := ⟨fun i => absurd i.2 (by omega)⟩
    have h0 : G.link.carrier = ∅ := iUnion_of_empty _
    have h3 := ((hT.cone (by omega)).attach_right (shell E.carrier)).trans h
    rw [h0, image_empty, image_empty, radialCone, empty_prod, image_empty, empty_union] at h3
    have h4 := ((h3.trans carries_radialCone_lowerDisc.symm).trans
      (carries_radialCone β.symm _)).congr (γ := Homeomorph.refl S3) β.symm_apply_apply
    exact eq_of_carries_radialCone hc h4 ▸ h4
  · let i : Fin G.n := ⟨0, by omega⟩
    have h0 : G.link.carrier = range (G.link i) :=
      (iUnion_subset fun j => by rw [show j = i from Fin.ext (by omega)]).antisymm
        (subset_iUnion (fun j => range (G.link j)) i)
    have h1 : IsConnected (β '' (stereoInv '' G.link.carrier)) :=
      h0 ▸ ((G.link.isConnected_range i).image _ continuous_stereoInv.continuousOn).image _
        β.continuous.continuousOn
    exact isSplitCap_of_carries (((hT.cone (by omega)).attach_right (shell E.carrier)).trans h).symm
      (isSplitCap_radialCone_union (β.isClosedMap _ (G.link.isCompact_carrier.image
        continuous_stereoInv).isClosed) h1 hβ)

/-- **The caps of capping movies.** -/
private theorem isCap_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)} (h : m.Represents F J G E)
    (hT : IsCap G.n (stereoInv '' G.link.carrier) T) :
    IsCap F.n (stereoInv '' F.link.carrier) (attach (shell E.carrier) T) := by
  refine induction_of_isCappingMovie (P := fun F G E => ∀ T : Set B4,
    IsCap G.n (stereoInv '' G.link.carrier) T →
      IsCap F.n (stereoInv '' F.link.carrier) (attach (shell E.carrier) T)) (fun F T hT => ?_)
    (fun {X Y F G E s} hs hE T hT => ?_) (fun hS hS' T hT => ?_) (fun h hS' T hT => ?_) hm h T hT
  · rw [shell_cylinder]
    exact hT.of_carries hT.collared.carries.symm (image_id _)
  · rcases hs with hs | hs | hs <;> rw [MovieStep.IsRealizedBy, hs] at hE
    · obtain ⟨Φ, e, hΦ, -⟩ := hE
      exact isCap_of_isTrace hΦ hT
    · obtain ⟨Φ, e, _, _, _, _, hΦ, -⟩ := hE
      exact isCap_of_isTrace hΦ hT
    · exact isCap_of_isDeathStep hE hT
  · exact (hS _ (hS' T hT)).of_carries (carries_stack _ _ T).symm (image_id _)
  · exact (hS' T hT).of_carries (carries_of_isotopicB h T).symm (image_id _)

/-- **Split caps.**  A planar isotopy of a link of two components followed by what a capping movie
presents is a split cap, if nothing remains. -/
theorem isSplitCap_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Frame W)} (h : m.Represents F J G E)
    {F' : Frame X} {I : LinkCobordism F'.link F.link} (hI : IsPlanarIsotopy F' F I) (hF : F'.n = 2)
    (hG : G.n = 0) :
    IsSplitCap (Subtype.val '' attach (shell I.carrier) (attach (shell E.carrier) ∅)) := by
  have : IsEmpty (Fin G.n) := ⟨fun i => absurd i.2 (by omega)⟩
  have h0 : stereoInv '' G.link.carrier = ∅ := image_eq_empty.2 (iUnion_of_empty _)
  have h1 : radialCone ∅ = ∅ := by rw [radialCone, empty_prod, image_empty]
  obtain ⟨Φ, e, hΦ, -⟩ := hI
  refine (isCap_of_isTrace hΦ (isCap_of_isCappingMovie hm h
    ⟨⟨∅, ?_⟩, fun _ => ?_, fun h => by omega⟩)).split hF
  · rw [h0, empty_prod, attach]
    simpa using Carries.refl ∅
  · rw [h0, h1]
    exact .refl ∅

end FurtherProofs.HaydenSundberg
