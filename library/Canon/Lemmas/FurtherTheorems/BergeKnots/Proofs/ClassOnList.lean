/-
The class of the dual knot of a lens space surgery is on Berge's list.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.OrientedModel
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FurtherTheorems.BergeKnots.CoreClass
import Canon.Lemmas.FurtherTheorems.BergeKnots.TableOfList
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotCharacterisation.Proofs.LensLSpace
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.SurgeryClass
import Canon.Lemmas.FurtherProofs.TorsionIdentity.Proofs.Surgery

/-!
# The class of the dual knot

If the surgery of slope `n ≥ 2` on a knot of the sphere is a lens space, the class of the dual knot
is on Berge's list.  This is Greene's theorem.  A lens space is an L-space, so the Alexander
polynomial has the shape of `FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_shape`,
which puts the exponent of the dual knot on the list.

## Main results

* `exists_isBergeClass`: the class of the dual knot, for a positive slope.
-/

open Metric Set Manifold3 FloerLinks.Greene
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- A loop run through backwards has the opposite class. -/
theorem hasCoreClass_neg {p : ℕ} {q : ℤ} {γ : ℝ → LensSpace p q} {k : ℤ} (h : HasCoreClass γ k) :
    HasCoreClass (fun t => γ (-t)) (-k) := by
  obtain ⟨F, h0, h1, hF⟩ := h
  refine ⟨F.comp ⟨fun x => (x.1, -x.2), by fun_prop⟩, fun t => h0 _, fun t => (h1 _).trans ?_,
    fun s t => ?_⟩
  · push_cast
    simp
  · show F (s, -(t + 2 * π)) = F (s, -t)
    rw [← hF]
    congr 2
    ring

/-- The exchange of the two coordinates of the sphere multiplies the exponent by `q`. -/
theorem hasExponent_swap {X : Type*} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {p : ℕ}
    {q q' : ℤ} (hq : q * q' ≡ 1 [ZMOD p]) {γ : ℝ → X} {a : ℤ} (h : HasExponent f p q γ a) :
    HasExponent (f ∘ ComplexSphere.swap) p q' γ (q * a) := by
  obtain ⟨Γ, hΓ, h2⟩ := h
  refine ⟨⟨fun t => ComplexSphere.swap (Γ t), by fun_prop⟩, fun t ht => ?_, ?_⟩
  · exact (congrArg f (ComplexSphere.swap_swap _)).trans (hΓ t ht)
  · have e : Circle.exp (2 * π / p) ^ (q' * (q * a)) = Circle.exp (2 * π / p) ^ a :=
      ComplexSphere.zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p) (by
        rw [← mul_assoc, mul_comm q']
        simpa using hq.mul_right a)
    rw [e]
    refine (ComplexSphere.rot_eq_iff.2 ⟨?_, ?_⟩).symm
    · simp [h2]
    · simp [h2]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A knot of a lens space whose exponent `b` satisfies `q b² ≡ -1` and `q b ≡ ± c`, with `c` in the
table, has a class on Berge's list, after a change of its direction. -/
theorem exists_isBergeClass_of_hasExponent {C : Knot.Link (𝓡 3) M 1} {q b c : ℤ} (hn : 0 < n)
    (h : M ≃ₜ LensSpace n q) (hb : HasExponent (LensSpace.mk n q) n q (fun t => h (C 0 t)) b)
    (hq : (n : ℤ) ∣ q * b ^ 2 + 1) (hc : (n : ℤ) ∣ q * b - c ∨ (n : ℤ) ∣ q * b + c)
    (hpair : IsBergePair n c) :
    ∃ C' : Knot.Link (𝓡 3) M 1, C'.carrier = C.carrier ∧
      HasCoreClass (fun t => h (C' 0 t)) c ∧ IsBergeClass n q c := by
  have hcl : IsBergeClass n q c := by
    refine ⟨hpair, ?_⟩
    have h1 : (n : ℤ) ∣ (q * b - c) * (q * b + c) :=
      hc.elim (fun h => h.mul_right _) fun h => h.mul_left _
    have h2 := (hq.mul_left q).sub h1
    rwa [show q * (q * b ^ 2 + 1) - (q * b - c) * (q * b + c) = q + c ^ 2 by ring] at h2
  have hper : ∀ t, h (C 0 (t + 2 * π)) = h (C 0 t) := fun t => congrArg h (C.periodic 0 t)
  rcases hc with hc | hc
  · exact ⟨C, rfl, hasCoreClass_of_hasExponent hn hper hb (Int.modEq_iff_dvd.2 hc), hcl⟩
  · refine ⟨C.reverse, C.carrier_reverse, ?_, hcl⟩
    have := hasCoreClass_neg (hasCoreClass_of_hasExponent hn hper hb (c := -c)
      (Int.modEq_iff_dvd.2 (by rwa [sub_neg_eq_add])))
    rwa [neg_neg] at this

/-- **The class of the dual knot is on Berge's list**, if the slope is positive; the dual knot may
have to be reversed. -/
theorem exists_isBergeClass (hT : T.IsZeroFramed) (hn : 2 ≤ n)
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM g)
    {C : Knot.Link (𝓡 3) M 1} (hC : C.carrier = (g '' K.carrierᶜ)ᶜ) {r : ℤ}
    (hr : IsCoprime (n : ℤ) r) (e : M ≃ₜ LensSpace n r) :
    ∃ (C' : Knot.Link (𝓡 3) M 1) (q c : ℤ) (h : M ≃ₜ LensSpace n q),
      C'.carrier = C.carrier ∧ HasCoreClass (fun t => h (C' 0 t)) c ∧ IsBergeClass n q c := by
  have hn0 : 0 < n := by omega
  have : T2Space M := hg.1
  obtain ⟨q, hL⟩ := FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph (by omega) hr oM e
  obtain ⟨-, π₀, hπ, ho⟩ := id hL
  have hq : IsCoprime (n : ℤ) q := hπ.isCoprime hn0
  obtain ⟨a, ha⟩ := exists_hasExponent hπ.isQuotientMap hn0 hq hπ.eq_iff_exists_zpow
    (γ := C 0) (C.contMDiff 0).continuous (by simpa using C.periodic 0 0)
  -- Greene's theorem for the exponent
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  have hcore : (g '' (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))ᶜ =
      range (C 0) := by
    refine hC.symm.trans (Set.ext fun x => ?_)
    simp [Knot.Link.carrier]
  obtain ⟨hqa, η, m, hid⟩ := FurtherProofs.TorsionIdentity.exists_torsion_identity_of_hasExponent
    hn0 hπ ho ha hT hg hcore hΔ
  obtain ⟨ε, j, hev⟩ := FurtherProofs.TorsionIdentity.exists_eval_eq (Δ := Δ) (ε := 1) (i := 0)
    (by simp) hid
  obtain ⟨hval, halt, htop⟩ := (FloerAnalysis.Surgery.lSpace_conclusions_of_triangles
    (fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts) T (p := n) (by omega)
    ⟨hT, oM, by simpa only [Matrix.cons_fin_one] using hg.isOrientedDehnSurgery⟩
    (FurtherProofs.DInvariant.Knot.isLSpace_lensSpace_of_homeomorph hn0 hr e.symm)).2.2 Δ hΔ
  obtain ⟨⟨k, hk, hka⟩, -⟩ := FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_shape hT
    hn hg.isOrientedDehnSurgery hL (h := .refl M) (Manifold.Orientation.homeomorphPreserves_id _) hΔ
    hval halt htop hqa hev
  obtain ⟨c, hc, hpair⟩ := exists_isBergePair hn0 hk
  obtain ⟨x, hx⟩ := hc.dvd
  -- from a projection of the sphere to the lens space
  have key : ∀ {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {q₁ b : ℤ},
      IsLensSpaceProjection (𝓡 3) n q₁ f → HasExponent f n q₁ (C 0) b → (n : ℤ) ∣ q₁ * b ^ 2 + 1 →
        ((n : ℤ) ∣ q₁ * b - c ∨ (n : ℤ) ∣ q₁ * b + c) →
          ∃ (C' : Knot.Link (𝓡 3) M 1) (q c : ℤ) (h : M ≃ₜ LensSpace n q),
            C'.carrier = C.carrier ∧ HasCoreClass (fun t => h (C' 0 t)) c ∧ IsBergeClass n q c := by
    intro f q₁ b hf ⟨Γ, hΓ, h2⟩ hb1 hb2
    obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_lensSpace
    obtain ⟨C', h1, h3, h4⟩ := exists_isBergeClass_of_hasExponent hn0 φ.symm
      ⟨Γ, fun t ht => (φ.symm_apply_eq.2 ((hΓ t ht).symm.trans (hφ _).symm)).symm, h2⟩ hb1 hb2 hpair
    exact ⟨C', q₁, c, φ.symm, h1, h3, h4⟩
  obtain ⟨u, hu⟩ := hqa
  obtain ⟨s, q', hs⟩ := hq
  have hqq' : q * q' ≡ 1 [ZMOD n] := Int.modEq_iff_dvd.2 ⟨s, by linear_combination -hs⟩
  have hswap : (n : ℤ) ∣ q' * (q * a) ^ 2 + 1 :=
    ⟨u - s * q * a ^ 2, by linear_combination hu + q * a ^ 2 * hs⟩
  rcases hka with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
  · exact key (hπ.comp_swap hqq') (hasExponent_swap hqq' ha) hswap
      (.inl ⟨x - y - a * s, by linear_combination a * hs + hx - hy⟩)
  · exact key (hπ.comp_swap hqq') (hasExponent_swap hqq' ha) hswap
      (.inr ⟨y - x - a * s, by linear_combination a * hs - hx + hy⟩)
  · exact key hπ ha ⟨u, hu⟩
      (.inr ⟨k * u - q * a * y - x, by linear_combination k * hu - q * a * hy - hx⟩)
  · exact key hπ ha ⟨u, hu⟩
      (.inl ⟨q * a * y - k * u + x, by linear_combination -k * hu + q * a * hy + hx⟩)

end FurtherTheorems.BergeKnots
