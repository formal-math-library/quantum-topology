import Canon.Lemmas.Links2.Proofs.Braid.BoxChart
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.TubeIntersection.Sheets

/-!
# Links that meet a box in a braid

The proofs say with `Canon.BraidWord.SeesBraid` that an embedded box meets a link exactly in the
braid of a word. In the standard box of braids this says that the inverse image of the link is the
geometric braid of the word.

## Main results

* `Published2.Links.Braid.exists_diffeomorph_seesBraid_iff`
* `Published2.Links.Braid.preimage_box_zero_ne`: without strands the boxes do not match.
-/

open scoped ContDiff Manifold
open Set Function Real

namespace Published2.Links.Braid

open _root_.Braid (strandPerm braidBox)
open Canon.BraidWord (SeesBraid box)

variable {n c : ℕ}

/-- **Links that meet a box in a braid.** Let `w` be a word on at least one strand. Up to a
diffeomorphism `Ψ` of space that matches the standard boxes, curves `g i` meet the image of the box
in the braid of `w` in the sense of `Canon.BraidWord.SeesBraid` exactly when `w` is pure, the curves
are the components of a link, run through in time one, and the standard box is embedded smoothly so
that the inverse image of this link in it is the geometric braid of `w`. -/
theorem exists_diffeomorph_seesBraid_iff (hn : n ≠ 0) (w : List (Fin (n - 1) × Bool)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' box n = braidBox n ∧
      ∀ (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (g : Fin c → ℝ → EuclideanSpace ℝ (Fin 3)),
        SeesBraid e w g ↔ strandPerm w = 1 ∧
          ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c,
            (∀ i t, g i t = L i (2 * π * t)) ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ Ψ) ∧
              Injective (e ∘ Ψ) ∧
                e ∘ Ψ ⁻¹' L.carrier ∩ braidBox n = _root_.Braid.geometricBraid w := by
  have key : ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' box n = braidBox n ∧ (strandPerm w = 1 →
        Ψ ⁻¹' Canon.BraidWord.geometricBraid w = _root_.Braid.geometricBraid w) := by
    by_cases hw : strandPerm w = 1
    · exact (exists_diffeomorph_geometricBraid hn hw).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact (exists_diffeomorph_geometricBraid (w := []) hn rfl).imp fun _ h =>
        ⟨h.1, fun h => absurd h hw⟩
  obtain ⟨Ψ, hbox, hbraid⟩ := key
  have hpure : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1 ↔ strandPerm w = 1 := by
    rw [← _root_.Braid.track_perm_eq_strandPerm]
    exact inv_eq_one.symm
  have hinter : ∀ {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (K), Injective e →
      strandPerm w = 1 → (K ∩ e '' box n = e '' Canon.BraidWord.geometricBraid w ↔
        e ∘ Ψ ⁻¹' K ∩ braidBox n = _root_.Braid.geometricBraid w) := fun {e} K he hw => by
    rw [← hbox, ← hbraid hw, preimage_comp, ← preimage_inter,
      ((preimage_injective (f := Ψ)).2 Ψ.surjective).eq_iff, ← image_preimage_inter,
      he.image_injective.eq_iff]
  refine ⟨Ψ, hbox, fun e g => ⟨fun h => ?_, ?_⟩⟩
  · have hw := hpure.1 h.isPure
    let M : Canon.Link := ⟨c, g, h.contDiff, h.periodic, h.deriv_ne_zero, h.injective⟩
    have hL : ∀ i t, g i t = Knot.Link.ofPeriodOne M (Equiv.refl _) i (2 * π * t) := fun i t => by
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity)]
      rfl
    refine ⟨hw, Knot.Link.ofPeriodOne M (Equiv.refl _), hL, ?_, ?_, ?_⟩
    · refine (Ψ.isLocalDiffeomorph_comp_diffeomorph_iff).2 fun x => ?_
      exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (.of_forall fun y => h.contDiff_map.contDiffAt)
        (h.contDiff_map.differentiable (by simp) x).hasFDerivAt
        ⟨h.fderiv_injective x, LinearMap.surjective_of_injective (h.fderiv_injective x)⟩
    · exact h.isOpenEmbedding.injective.comp Ψ.injective
    · refine (hinter _ h.isOpenEmbedding.injective hw).1 (.trans ?_ h.inter_box)
      rw [← Knot.Link.image_toPeriodOne]
      exact congrArg (· ∩ e '' box n)
        (iUnion_congr fun i => congrArg range (funext fun t => (hL i t).symm))
  · rintro ⟨hw, L, hL, hd, hi, h⟩
    obtain rfl : g = L.toPeriodOne.curve := funext fun i => funext (hL i)
    have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e :=
      Ψ.isLocalDiffeomorph_comp_diffeomorph_iff.1 hd
    have hi : Injective e := (Injective.of_comp_iff' e Ψ.bijective).1 hi
    exact {
      isOpenEmbedding := .of_continuous_injective_isOpenMap he.contMDiff.continuous hi he.isOpenMap
      contDiff_map := he.contMDiff.contDiff
      fderiv_injective := fun x => by
        rw [← mfderiv_eq_fderiv]
        exact (he.bijective_mfderiv x).injective
      isPure := hpure.2 hw
      contDiff := L.toPeriodOne.smooth
      periodic := L.toPeriodOne.periodic
      deriv_ne_zero := L.toPeriodOne.deriv_ne_zero
      injective := L.toPeriodOne.eq_imp
      inter_box := (congrArg (· ∩ e '' box n) L.image_toPeriodOne).trans
        ((hinter _ hi hw).2 h) }

/-- Without strands the boxes are different: the official one is then a rectangle, and no
homeomorphism of space matches it with the one of the proofs. -/
theorem preimage_box_zero_ne (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    Ψ ⁻¹' box 0 ≠ braidBox 0 := by
  intro h
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, p i ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hUb : U ⊆ box 0 := fun p hp => ⟨⟨(hp 0).1.le, by simpa using (hp 0).2.le⟩,
    ⟨by linarith [(hp 1).1], (hp 1).2.le⟩, (hp 2).1.le, (hp 2).2.le⟩
  have hp : !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2] ∈ U := fun i => by fin_cases i <;> norm_num
  have h1 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) '' (Ψ ⁻¹' U) = {-1 / 2} := by
    refine ((Ψ.surjective.nonempty_preimage.2 ⟨_, hp⟩).image _).subset_singleton_iff.1 ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp' := h.subset (hUb hp)
    have h2 : p 0 ≤ ((0 : ℕ) : ℝ) - 1 / 2 := hp'.2.1
    push_cast at h2
    exact le_antisymm (show p 0 ≤ -1 / 2 by linarith) hp'.1
  refine not_isOpen_singleton (-1 / 2 : ℝ) (h1 ▸ ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).isOpenMap
    (fun x => ⟨EuclideanSpace.single 0 x, by simp⟩) _ (hU.preimage Ψ.continuous)

end Published2.Links.Braid
