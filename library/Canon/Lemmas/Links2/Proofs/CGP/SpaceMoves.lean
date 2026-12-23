/-
Moves of space with two parameters are families of ambient isotopies.
-/
import Canon.Bridge.Proofs.CGP.Exists.Moves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Published2.AmbientIsotopy.Family
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Moves of space with two parameters

In the proofs a move is a smooth family of injective immersions of space that depends on a stage and
a time and is the identity at the stages up to `0`.  The moves whose maps are onto are the smooth
families of ambient isotopies of space that rest at the stages up to `0`: the time is the parameter
of the family and the stage is the time of the isotopies.  There are moves whose maps are not onto.

## Main results

* `Published2.Links.SpaceMoves.isMove_and_surjective_iff`
* `Published2.Links.SpaceMoves.exists_isMove_not_surjective`
-/

noncomputable section

open Function RibbonGraphB.Exists
open scoped Manifold ContDiff

namespace Published2.Links.SpaceMoves

variable {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The map of all stages, times and points of a move, as a diffeomorphism if all maps are onto. -/
theorem exists_diffeomorph (hG : IsMove G) (hs : ∀ τ s, Surjective (G τ s)) :
    ∃ Φ : ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ),
        𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ((ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      ∀ p, Φ p = (p.1, G p.1.1 p.1.2 p.2) := by
  let g : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun p => (p.1, G p.1.1 p.1.2 p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ g :=
    contMDiff_fst.prodMk (hG.contDiff.contMDiff.comp
      ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)))
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ g := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hg q)
      (Manifold.bijective_mfderiv_of_injective ((Manifold.injective_mfderiv_iff_of_fst_eq
        (hg.mdifferentiable (by simp) p) fun _ => rfl).2 (by
          rw [mfderiv_eq_fderiv]
          exact hG.immersion p.1.1 p.1.2 p.2)))
  exact ⟨hd.diffeomorphOfBijective ⟨fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (hG.injective _ _ (h2.trans (by rw [h1]))), fun q => by
    obtain ⟨x, hx⟩ := hs q.1.1 q.1.2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩⟩, fun _ => rfl⟩

/-- **Moves of space.**  The moves of space whose maps are all onto are the smooth families of
ambient isotopies of space, with the time of the move as parameter, that rest at the stages up to
`0`. -/
theorem isMove_and_surjective_iff : (IsMove G ∧ ∀ τ s, Surjective (G τ s)) ↔
    ∃ F : AmbientIsotopyFamily 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ),
      (∀ s τ x, (F.member s).stage τ x = G τ s x) ∧
        ∀ s, ∀ τ ≤ 0, ∀ x, (F.member s).stage τ x = x := by
  constructor
  · rintro ⟨hG, hs⟩
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph hG hs
    have hΦ' (q) : (Φ.symm q).1 = q.1 := by
      have h := congrArg Prod.fst (hΦ (Φ.symm q))
      rwa [Φ.apply_symm_apply, eq_comm] at h
    have hreg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞
        fun p : ℝ × (ℝ × (ℝ × ℝ × ℝ)) => ((p.1, p.2.1), p.2.2) :=
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    let total : AmbientIsotopy (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (ℝ × (ℝ × ℝ × ℝ)) :=
      { track :=
          { toFun := fun p => (p.1, p.2.1, (Φ ((p.1, p.2.1), p.2.2)).2)
            invFun := fun p => (p.1, p.2.1, (Φ.symm ((p.1, p.2.1), p.2.2)).2)
            left_inv := fun p => by
              have h : ((p.1, p.2.1), (Φ ((p.1, p.2.1), p.2.2)).2) = Φ ((p.1, p.2.1), p.2.2) :=
                Prod.ext (by rw [hΦ]) rfl
              simp only [h, Φ.symm_apply_apply]
            right_inv := fun p => by
              have h : ((p.1, p.2.1), (Φ.symm ((p.1, p.2.1), p.2.2)).2) =
                  Φ.symm ((p.1, p.2.1), p.2.2) := Prod.ext (hΦ' ((p.1, p.2.1), p.2.2)).symm rfl
              simp only [h, Φ.apply_symm_apply]
            contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
              (contMDiff_snd.comp (Φ.contMDiff.comp hreg)))
            contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
              (contMDiff_snd.comp (Φ.symm.contMDiff.comp hreg))) }
        fst_track := fun _ => rfl
        track_zero := fun x => Prod.ext rfl (Prod.ext rfl (by
          change (Φ ((0, x.1), x.2)).2 = x.2
          rw [hΦ]
          exact hG.eq_id 0 le_rfl _ _)) }
    have hF (s τ x) : (Φ ((τ, s), x)).2 = G τ s x := by rw [hΦ]
    exact ⟨⟨total, fun _ _ => rfl⟩, hF, fun s τ hτ x => (hF s τ x).trans (hG.eq_id τ hτ s x)⟩
  · rintro ⟨F, hF, h0⟩
    have h (τ s : ℝ) : G τ s = (F.member s).stage τ := funext fun x => (hF s τ x).symm
    refine ⟨⟨?_, fun τ hτ s x => by rw [h, h0 s τ hτ], fun τ s => ?_, fun τ s x => ?_⟩,
      fun τ s => ?_⟩
    · have hF' : ContMDiff 𝓘(ℝ, ℝ × ℝ × (ℝ × ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => (F.total.track (p.1, p.2.1, p.2.2)).2.2 :=
        contMDiff_snd.comp (contMDiff_snd.comp (F.total.track.contMDiff.comp
          (contDiff_fst.contMDiff.prodMk ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
            (contDiff_snd.comp contDiff_snd).contMDiff))))
      have e : (fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => G p.1 p.2.1 p.2.2) =
          fun p => (F.total.track (p.1, p.2.1, p.2.2)).2.2 := funext fun p => (hF _ _ _).symm
      rw [e]
      exact contMDiff_iff_contDiff.1 hF'
    · rw [h]
      exact ((F.member s).stage τ).injective
    · rw [h, ← mfderiv_eq_fderiv]
      exact (((F.member s).stage τ).mfderivToContinuousLinearEquiv (by simp) x).injective
    · rw [h]
      exact ((F.member s).stage τ).surjective

/-- There is a move of space that shrinks the first coordinate to a bounded interval, so its last
map is not onto. -/
theorem exists_isMove_not_surjective : ∃ G, IsMove G ∧ ¬ Surjective (G 1 0) := by
  let f (τ t : ℝ) : ℝ := (1 - Real.smoothTransition τ) * t + Real.smoothTransition τ * Real.arctan t
  have hf (τ t : ℝ) : HasDerivAt (f τ) ((1 - Real.smoothTransition τ) * 1 +
      Real.smoothTransition τ * (1 / (1 + t ^ 2))) t :=
    ((hasDerivAt_id t).const_mul _).add ((Real.hasDerivAt_arctan t).const_mul _)
  have hpos (τ t : ℝ) : 0 < (1 - Real.smoothTransition τ) * 1 +
      Real.smoothTransition τ * (1 / (1 + t ^ 2)) := by
    have h0 := Real.smoothTransition.nonneg τ
    have h1 := Real.smoothTransition.le_one τ
    have h2 : 0 < 1 / (1 + t ^ 2) := by positivity
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h h2]
  have hinj (τ : ℝ) : Injective (f τ) := (strictMono_of_hasDerivAt_pos (hf τ) (hpos τ)).injective
  refine ⟨fun τ _ x => (f τ x.1, x.2), ⟨?_, fun τ hτ s x => ?_, fun τ s x y h => ?_,
    fun τ s x => ?_⟩, fun h => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    exact (((contDiff_const.sub h1).mul h2).add (h1.mul (Real.contDiff_arctan.comp h2))).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  · simp [f, Real.smoothTransition.zero_of_nonpos hτ]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (hinj τ h1) h2
  · change Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ => ((f τ ∘ Prod.fst) x, x.2)) x)
    rw [(((hf τ x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv]
    intro v w h
    exact Prod.ext (mul_right_cancel₀ (hpos τ x.1).ne' (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)
  · obtain ⟨x, hx⟩ := h (2, 0)
    have h1 : Real.arctan x.1 = 2 := by
      simpa [f, Real.smoothTransition.one_of_one_le le_rfl] using congrArg Prod.fst hx
    have := Real.arctan_lt_pi_div_two x.1
    have := Real.pi_le_four
    linarith

end Published2.Links.SpaceMoves
