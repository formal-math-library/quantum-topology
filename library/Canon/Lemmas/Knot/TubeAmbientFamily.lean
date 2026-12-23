/-
Tubes of isotopic links of space with the same framing numbers are isotopic.
-/
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Isotopies between tubes in space

Two tubes of one link of `ℝ³` differ by a twist, possibly a reflection of the discs, and the end
of a compactly supported isotopy of space (`Knot.Tube.exists_supportedFamily_twist`).  The linking
number of a component with its parallel sees the twist and does not see the reflection.  So two
tubes of isotopic links with the same linking numbers of components and parallels are carried one
to the other, on their solid tori, by such an isotopy, after the discs of some components of the
first are reflected (`Knot.Tube.exists_supportedFamily_of_linkingNumber_eq`).

## Main results

* `Manifold.isSupportedFamily_of_diffeomorph_family`: a family of diffeomorphisms that rest off a
  compact set is a supported family.
* `Knot.Tube.exists_supportedFamily_twist`: tubes of one link.
* `Knot.Tube.exists_supportedFamily_of_linkingNumber_eq`: framed tubes of isotopic links.
-/

open scoped Manifold ContDiff
open Set Metric Function

noncomputable section

namespace Manifold

/-- A smooth family of diffeomorphisms of a finite-dimensional space that starts at the identity
and fixes the points outside one compact set is a supported family: its inverses depend smoothly
on the time and the point. -/
theorem isSupportedFamily_of_diffeomorph_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × E => Φ p.1 p.2)
    (h0 : Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞) {C : Set E} (hC : IsCompact C)
    (hfix : ∀ s, ∀ x ∉ C, Φ s x = x) :
    IsSupportedFamily univ fun s x => Φ s x := by
  have h := Knot.Link.contMDiff_prod_self_iff_contDiff.1 hΦ
  exact ⟨h, fun x => congrArg (fun f : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E => f x) h0,
    ⟨fun s x => (Φ s).symm x, Knot.contDiff_symm_family Φ h,
      fun s x => ⟨(Φ s).symm_apply_apply x, (Φ s).apply_symm_apply x⟩⟩,
    C, hC, subset_univ _, hfix⟩

end Manifold

namespace Knot.Tube

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' : Link (𝓡 3) E3 n}

/-- Isotopy extension in a tube of a link of space, as a supported family. -/
theorem exists_supportedFamily_of_isCoreFamily (T : Tube L)
    {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsCoreFamily (Γ i)) :
    ∃ Θ : ℝ → E3 → E3, Manifold.IsSupportedFamily univ Θ ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Θ 1 (T i (Γ i 0 p)) = T i (Γ i 1 p) := by
  obtain ⟨Φ, R, hsm, h0, h1, hR⟩ := T.exists_diffeomorph_family_of_isCoreFamily hΓ
  exact ⟨_, Manifold.isSupportedFamily_of_diffeomorph_family Φ hsm h0
    (isCompact_iUnion fun i => T.isCompact_image_closedBall i (R i)) hR, h1⟩

/-- **Two tubes of a link of space** differ by a twist, possibly a reflection of the discs, and
the end of a compactly supported isotopy of space. -/
theorem exists_supportedFamily_twist (A B : Tube L) :
    ∃ (k : Fin n → ℤ) (ε : Fin n → Bool) (Θ : ℝ → E3 → E3),
      Manifold.IsSupportedFamily univ Θ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Θ 1 (A i (t, Complex.exp (k i * t * Complex.I) *
          (if ε i then w else (starRingEnd ℂ) w))) = B i (t, w) := by
  choose S G k ε Γ₃ Γ₄ hS _ hAG _ hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Θ₄, hΘ₄, e₄⟩ := A.exists_supportedFamily_of_isCoreFamily hΓ₄
  obtain ⟨Θ₃, hΘ₃, e₃⟩ := A.exists_supportedFamily_of_isCoreFamily hΓ₃
  obtain ⟨Θ₁, hΘ₁, e₁⟩ := B.exists_supportedFamily_of_isCoreFamily fun i =>
    isCoreFamily_radialShrink (hS i)
  obtain ⟨Θ₄', hΘ₄', i₄⟩ := hΘ₄.exists_inverse
  obtain ⟨Θ₁', hΘ₁', i₁⟩ := hΘ₁.exists_inverse
  refine ⟨k, ε, _, hΘ₁'.comp (hΘ₃.comp hΘ₄'), fun i t w hw => ?_⟩
  have f4 := e₄ i (t, w) hw
  rw [h4, h43] at f4
  have f1 := e₁ i (t, w) hw
  simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
    Real.smoothTransition.one, mul_one] at f1
  show Θ₁' 1 (Θ₃ 1 (Θ₄' 1 _)) = _
  rw [← f4, (i₄ 1 _).1, e₃ i (t, w) hw, h3G, hAG, ← f1, (i₁ 1 _).1]

/-- The end of a supported family carries a link to an isotopic one. -/
theorem isotopicB_of_supportedFamily {m : ℕ} {P Q : Link (𝓡 3) E3 m} {Θ : ℝ → E3 → E3}
    (hΘ : Manifold.IsSupportedFamily univ Θ) (h : ∀ j t, Θ 1 (P j t) = Q j t) :
    P.IsotopicB Q := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let ψ : ℝ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 := fun s =>
    { toFun := Θ s
      invFun := Θ' s
      left_inv := fun x => (hinv s x).1
      right_inv := fun x => (hinv s x).2
      contMDiff_toFun := (hΘ.contDiff s).contMDiff
      contMDiff_invFun := (hΘ'.contDiff s).contMDiff }
  exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ,
    Link.contMDiff_prod_self_iff_contDiff.2 hΘ.1, Diffeomorph.ext hΘ.2.1,
    funext fun p => h p.1 p.2⟩

/-- Twisting a tube of a link of space changes the linking number of a component with its
parallel, unless the twist is zero. -/
theorem eq_zero_of_linkingNumber_twist (A : Tube L) (k : Fin n → ℤ) (i : Fin n)
    (h : ((A.twist k).corePair i).linkingNumber 0 1 = (A.corePair i).linkingNumber 0 1) :
    k i = 0 := by
  have h1 : ((A.twist k).corePair i).toSphere = (A.toSphere.twist k).corePair i :=
    Link.ext fun _ _ => rfl
  have h2 : (A.corePair i).toSphere = A.toSphere.corePair i := Link.ext fun _ _ => rfl
  have hs := A.toSphere.sphereLinkingNumber_corePair_twist k i
  rw [← h1, ← h2, Link.sphereLinkingNumber_toSphere, Link.sphereLinkingNumber_toSphere] at hs
  obtain ⟨e, he, -, hm, -⟩ := A.toSphere.exists_sign_frameDet_sphereLinkingNumber i
  rw [hm] at hs
  rcases he with rfl | rfl <;> omega

/-- **Tubes of isotopic links with the same framing numbers are isotopic**, up to reflections of
the discs: a compactly supported isotopy of space carries the first, its discs reflected on some
components, to the second, as parametrized on the solid tori. -/
theorem exists_supportedFamily_of_linkingNumber_eq (h : L.IsotopicB L') (A : Tube L) (B : Tube L')
    (hlk : ∀ i, (A.corePair i).linkingNumber 0 1 = (B.corePair i).linkingNumber 0 1) :
    ∃ (ε : Fin n → Bool) (Θ : ℝ → E3 → E3), Manifold.IsSupportedFamily univ Θ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Θ 1 (A i (t, if ε i then w else (starRingEnd ℂ) w)) = B i (t, w) := by
  obtain ⟨ψ, hψ, hψ0, hψ1, C, hC, hψC⟩ := h.exists_diffeomorph_family
  let A' : Tube L' := (A.map (ψ 1) (ψ 1).contMDiff (ψ 1).injective fun x =>
    ((ψ 1).mfderivToContinuousLinearEquiv (by simp) x).injective).copy L' fun i t => (hψ1 i t).symm
  have hA' : ∀ i p, A' i p = ψ 1 (A i p) := fun _ _ => rfl
  have hΨ := Manifold.isSupportedFamily_of_diffeomorph_family ψ hψ hψ0 hC hψC
  obtain ⟨k, ε, Θ, hΘ, hΘ1⟩ := A'.exists_supportedFamily_twist B
  refine ⟨ε, _, hΘ.comp hΨ, fun i t w hw => ?_⟩
  have hk : k i = 0 := by
    refine A.eq_zero_of_linkingNumber_twist k i ?_
    refine ((isotopicB_of_supportedFamily (hΘ.comp hΨ) fun j t => ?_).linkingNumber_eq 0 1).trans
      (hlk i).symm
    show Θ 1 (ψ 1 (A.twist k i (t, ((j : ℕ) : ℂ)))) = B i (t, ((j : ℕ) : ℂ))
    have hj : ‖((j : ℕ) : ℂ)‖ ≤ 1 := by fin_cases j <;> simp
    rw [twist_apply, ← hA', ← hΘ1 i t _ hj]
    cases ε i <;> simp
  show Θ 1 (ψ 1 _) = _
  rw [← hA', ← hΘ1 i t w hw, hk]
  simp

end Knot.Tube

end
