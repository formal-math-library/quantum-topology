/-
Diffeomorphisms of the 3-sphere that keep an oriented link are isotopic, through such
diffeomorphisms, to ones that are the identity near the link.
-/
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NearKnot.TubeIsotopy

/-!
# Diffeomorphisms of a link, near the link

An orientation-preserving diffeomorphism of the 3-sphere that carries each component of a link onto
itself, in its direction, agrees near the link with the end of a smooth isotopy through
diffeomorphisms that keep the link.  First the motion of the points of the link is undone along
the components; then two tubes of the link with the same framing are joined by an isotopy.

## Main results

* `FurtherProofs.HaydenSundberg.exists_pairIsotopy_twist`: two tubes of one link differ by a
  twist, possibly a reflection of the discs, and the end of an isotopy that keeps the link.
* `FurtherProofs.HaydenSundberg.exists_pairIsotopy_of_sphereLinkingNumber_eq`: in the 3-sphere,
  two oriented tubes with the same framing are joined by such an isotopy.
* `FurtherProofs.HaydenSundberg.exists_pairIsotopy_eq_near`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- **Two tubes of one link** differ by a twist, possibly a reflection of the discs, and the end of
a smooth isotopy through diffeomorphisms that keep the link. -/
theorem exists_pairIsotopy_twist [T2Space M] [IsManifold (𝓡 3) ∞ M] [SigmaCompactSpace M]
    {L : Link (𝓡 3) M n} (A B : Tube L) :
    ∃ (S : Fin n → ℝ) (G : Fin n → ℝ × ℂ → ℝ × ℂ) (k : Fin n → ℤ) (ε : Fin n → Bool)
      (Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), (∀ i, IsCoreFamily (fun _ : ℝ => G i)) ∧
      (∀ i (p : ℝ × ℂ), A i (G i p) = B i (p.1, radialShrink (S i) p.2)) ∧
      (∀ i, ε i = true ↔ ∀ t, 0 < coreDet (G i) t) ∧ IsPairIsotopy L.carrier Φ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Φ 1 (A i (t, Complex.exp (k i * t * Complex.I) *
          (if ε i then w else (starRingEnd ℂ) w))) = B i (t, w) := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG hε hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Φ₄, hΦ₄, e₄⟩ := exists_isotopy_keeping A fun i => isKeepingFamily_of_isCoreFamily (hΓ₄ i)
  obtain ⟨Φ₃, hΦ₃, e₃⟩ := exists_isotopy_keeping A fun i => isKeepingFamily_of_isCoreFamily (hΓ₃ i)
  obtain ⟨Φ₁, hΦ₁, e₁⟩ := exists_isotopy_keeping B fun i =>
    isKeepingFamily_of_isCoreFamily (isCoreFamily_radialShrink (hS i))
  refine ⟨S, G, k, ε, _, hG, hAG, hε, hΦ₄.symm.trans (hΦ₃.trans hΦ₁.symm), fun i t w hw => ?_⟩
  show (Φ₁ 1).symm (Φ₃ 1 ((Φ₄ 1).symm _)) = _
  have f4 := e₄ i (t, w) hw
  rw [h4, h43] at f4
  have f1 := e₁ i (t, w) hw
  simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
    Real.smoothTransition.one, mul_one] at f1
  rw [← f4, (Φ₄ 1).symm_apply_apply, e₃ i (t, w) hw, h3G, hAG, ← f1, (Φ₁ 1).symm_apply_apply]

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Oriented tubes with the same framing** of a link in the 3-sphere are joined, as parametrized
on the solid tori, by a smooth isotopy through diffeomorphisms that keep the link. -/
theorem exists_pairIsotopy_of_sphereLinkingNumber_eq {L : Link (𝓡 3) S3 n} (A B : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1) :
    ∃ Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, IsPairIsotopy L.carrier Φ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ 1 (A i (t, w)) = B i (t, w) := by
  obtain ⟨S, G, k, ε, Φ, hG, hAG, hε, hΦ, hΦ1⟩ := exists_pairIsotopy_twist A B
  have hε' : ∀ i, ε i = true := fun i =>
    (hε i).2 fun t => Tube.coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t
  have h1 : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ 1 (A.twist k i (t, w)) = B i (t, w) := by
    intro i t w hw
    have h := hΦ1 i t w hw
    rw [hε' i] at h
    exact h
  have hA' : (A.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    Tube.twist_preserves k (hA i)
  have hk : ∀ i, k i = 0 := fun i => by
    have h2 := Tube.sphereLinkingNumber_corePair_eq_of_homeomorph hA' hB (Φ 1).toHomeomorph h1 i
    rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hA k i, h i] at h2
    linarith
  refine ⟨Φ, hΦ, fun i t w hw => ?_⟩
  have h2 := h1 i t w hw
  rw [Tube.twist_apply, hk i] at h2
  simpa using h2

/-- Running along the core of a solid torus. -/
theorem isKeepingFamily_slide {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    IsKeepingFamily fun u p => ((1 - Real.smoothTransition u) * p.1 +
      Real.smoothTransition u * φ p.1, p.2) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ∀ u t : ℝ, HasDerivAt (fun t => (1 - Real.smoothTransition u) * t +
      Real.smoothTransition u * φ t) ((1 - Real.smoothTransition u) +
        Real.smoothTransition u * deriv φ t) t := fun u t => by
    have h := ((hasDerivAt_id t).const_mul (1 - Real.smoothTransition u)).add
      (((hφ.differentiable (by simp)) t).hasDerivAt.const_mul (Real.smoothTransition u))
    rw [mul_one] at h
    exact h
  have hpos' : ∀ u t : ℝ, 0 < (1 - Real.smoothTransition u) + Real.smoothTransition u * deriv φ t :=
    fun u t => by
      rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
      · simp [← h]
      · linarith [Real.smoothTransition.le_one u, mul_pos h (hpos t)]
  have hmono : ∀ u : ℝ, StrictMono fun t => (1 - Real.smoothTransition u) * t +
      Real.smoothTransition u * φ t := fun u =>
    strictMono_of_deriv_pos fun t => by rw [(hd u t).deriv]; exact hpos' u t
  refine ⟨?_, fun u t w => ?_, fun _ _ => rfl, fun u p q h₂ h₁ => ?_, fun u p => ?_⟩
  · exact (((contDiff_const.sub (hst.comp contDiff_fst)).mul (contDiff_fst.comp contDiff_snd)).add
      ((hst.comp contDiff_fst).mul (hφ.comp (contDiff_fst.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)
  · refine Prod.ext ?_ rfl
    simp only [hper]
    ring
  · obtain ⟨k, hk⟩ := h₁
    refine ⟨h₂, k, ?_⟩
    have h := (hmono u).injective (a₁ := p.1) (a₂ := q.1 + k * (2 * Real.pi)) (by
      simp only [Link.add_int_mul_two_pi_of_add_two_pi hper]
      simp only at hk
      linarith)
    linarith
  · have h : HasFDerivAt (fun p : ℝ × ℂ => ((1 - Real.smoothTransition u) * p.1 +
        Real.smoothTransition u * φ p.1, p.2)) _ p :=
      ((hd u p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [h.fderiv]
    intro v w hvw
    have h1 := congrArg Prod.fst hvw
    have h2 := congrArg Prod.snd hvw
    refine Prod.ext ?_ h2
    simpa [(hpos' u p.1).ne'] using h1

/-- **A diffeomorphism that keeps an oriented link is isotopic to the identity near the link.**  Let
`f` be an orientation-preserving diffeomorphism of the 3-sphere that carries each component of a
link onto itself, in its direction.  There is a smooth isotopy, through diffeomorphisms that keep
the link, whose end agrees with `f` near the link. -/
theorem exists_pairIsotopy_eq_near (L : Link (𝓡 3) S3 n) (f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hf : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) f)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (hfL : ∀ i t, f (L i t) = L i (φ i t)) :
    ∃ Φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, IsPairIsotopy L.carrier Φ ∧
      ∀ᶠ x in 𝓝ˢ L.carrier, Φ 1 x = f x := by
  obtain ⟨A, -, hA, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isotopy_keeping A fun i =>
    isKeepingFamily_slide (hφ i) (hpos i) (hper i)
  have hΦL : ∀ i t, Φ 1 (L i t) = L i (φ i t) := fun i t => by
    have h := hΦ1 i (t, 0) (by simp)
    simpa [A.core] using h
  let g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := f.trans (Φ 1).symm
  have hg : ∀ i t, L i t = L.mapDiffeo g i t := fun i t => by
    show L i t = (Φ 1).symm (f (L i t))
    rw [hfL, ← hΦL, (Φ 1).symm_apply_apply]
  have hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g :=
    hf.diffeomorph_trans ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family Φ
      hΦ.contMDiff (Diffeomorph.ext hΦ.zero) 1).diffeomorph_symm
  let B : Tube L := (A.mapDiffeo g).copy L hg
  have hB : B.PreservesOrientation (Manifold.sphereOrientation 3) := hA.mapDiffeo hgo
  have hlk : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1 :=
    fun i => ((A.corePair i).sphereLinkingNumber_mapDiffeo g hgo 0 1).symm
  obtain ⟨Ψ, hΨ, hΨ1⟩ := exists_pairIsotopy_of_sphereLinkingNumber_eq A B hA hB hlk
  refine ⟨_, hΨ.trans hΦ, ?_⟩
  have hmem : A.openTube ∈ 𝓝ˢ L.carrier := A.isOpen_openTube.mem_nhdsSet.2 fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [← A.core, A.apply_mem_openTube_iff]
    simp
  filter_upwards [hmem] with x hx
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  show Φ 1 (Ψ 1 (A i (t, w))) = _
  rw [hΨ1 i t w (mem_ball_zero_iff.1 hw).le]
  exact (Φ 1).apply_symm_apply _

end FurtherProofs.HaydenSundberg
