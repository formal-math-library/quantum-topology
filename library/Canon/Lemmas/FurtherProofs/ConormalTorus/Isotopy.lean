/-
A Legendrian isotopy of conormal tori, as a homogeneous Hamiltonian isotopy of covectors.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.MicrolocalSheaf.KnotConormal
import Canon.Lemmas.MicrolocalSheaf.Legendrian.Isotopy
import Canon.FurtherProofs.ConormalTorus

/-!
# Isotopies of conormal tori and of covectors

A Legendrian isotopy between the unit conormal tori of two knots of three-space extends to a
homogeneous Hamiltonian isotopy of the non-zero covectors that carries the conormal bundle of one
knot to that of the other and is the identity over the complement of a compact set.

## Main results

* `FurtherProofs.ConormalTorus.LegendrianIsotopic.exists_isHomogeneousHamiltonianIsotopy`.
-/

open Module Set KnotContact
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.ConormalTorus

open MicrolocalSheaf

/-- The velocity of a curve in the torus of constant velocity in the angles. -/
theorem hasMFDerivAt_torusCurve (x a : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
      (fun t : ℝ => (Circle.exp (x.1 + t * a.1), Circle.exp (x.2 + t * a.2))) 0
      (((1 : ℝ →L[ℝ] ℝ).smulRight (a.1 • Manifold.circleExpVelocity x.1)).prod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a.2 • Manifold.circleExpVelocity x.2))) := by
  have key : ∀ y b : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (y + t * b)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b • Manifold.circleExpVelocity y)) := fun y b => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => y + t * b) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight b) := by
      have h2 : HasDerivAt (fun t : ℝ => y + t * b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
      exact h2.hasFDerivAt.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp ((fun t : ℝ => y + t * b) 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp y) := by
      rw [show (fun t : ℝ => y + t * b) 0 = y by simp]
      exact (Manifold.mdifferentiableAt_circleExp y).hasMFDerivAt
    refine (h3.comp 0 h1).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun c : ℝ => ?_
    refine (Manifold.mfderiv_circleExp_apply y (c * b)).trans ?_
    exact mul_smul c b _
  exact (key x.1 a.1).prodMk (key x.2 a.2)

/-- An isotopy of Legendrian tori, read in the angles, is a Legendrian family. -/
theorem isLegendrianFamily_torus {Φ : ℝ → Circle × Circle → Phase}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞
      fun p : ℝ × (Circle × Circle) => Φ p.1 p.2) (hL : ∀ t, IsLegendrianEmbedding (Φ t)) :
    IsLegendrianFamily fun s : ℝ × (ℝ × ℝ) => Φ s.1 (Circle.exp s.2.1, Circle.exp s.2.2) := by
  set ψ : ℝ × (ℝ × ℝ) → Phase := fun s => Φ s.1 (Circle.exp s.2.1, Circle.exp s.2.2) with hψ
  have hsm : ContDiff ℝ ∞ ψ := by
    rw [← contMDiff_iff_contDiff]
    have h1 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
        fun s : ℝ × (ℝ × ℝ) => (s.1, (Circle.exp s.2.1, Circle.exp s.2.2)) :=
      contDiff_fst.contMDiff.prodMk ((contMDiff_circleExp.comp contDiff_snd.fst.contMDiff).prodMk
        (contMDiff_circleExp.comp contDiff_snd.snd.contMDiff))
    exact hΦ.comp h1
  have hfd : ∀ s : ℝ × (ℝ × ℝ), ∀ a : ℝ × ℝ, fderiv ℝ ψ s (0, a) =
      mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (Φ s.1) (Circle.exp s.2.1, Circle.exp s.2.2)
        (a.1 • Manifold.circleExpVelocity s.2.1, a.2 • Manifold.circleExpVelocity s.2.2) := by
    intro s a
    have h1 : HasDerivAt (fun t : ℝ => Φ s.1 (Circle.exp (s.2.1 + t * a.1),
        Circle.exp (s.2.2 + t * a.2))) (fderiv ℝ ψ s (0, a)) 0 := by
      have e1 : HasDerivAt (fun t : ℝ => s + t • ((0 : ℝ), a)) (0, a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), a)).const_add s
      have e2 : HasFDerivAt ψ (fderiv ℝ ψ s) ((fun t : ℝ => s + t • ((0 : ℝ), a)) 0) := by
        rw [show (fun t : ℝ => s + t • ((0 : ℝ), a)) 0 = s by simp]
        exact (hsm.differentiable (by simp) s).hasFDerivAt
      refine (e2.comp_hasDerivAt 0 e1).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [hψ]
    have h2 := hasMFDerivAt_torusCurve s.2 a
    have h3 : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (Φ s.1)
        ((fun t : ℝ => (Circle.exp (s.2.1 + t * a.1), Circle.exp (s.2.2 + t * a.2))) 0)
        (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (Φ s.1) (Circle.exp s.2.1, Circle.exp s.2.2)) := by
      rw [show (fun t : ℝ => (Circle.exp (s.2.1 + t * a.1), Circle.exp (s.2.2 + t * a.2))) 0 =
        (Circle.exp s.2.1, Circle.exp s.2.2) by simp]
      exact ((hL s.1).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1.hasFDerivAt.hasMFDerivAt (h3.comp 0 h2))
      (1 : ℝ)
    exact (one_smul ℝ _).symm.trans (h4.trans (congrArg (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase)
      (Φ s.1) (Circle.exp s.2.1, Circle.exp s.2.2)) (Prod.ext (one_smul ℝ _) (one_smul ℝ _))))
  refine ⟨hsm, fun s => (hL s.1).2.1 _, fun s a => ?_, fun s a h0 => ?_, fun t a b hab s => ?_, ?_⟩
  · rw [hfd]
    exact (hL s.1).2.2.2.2 _ _
  · rw [hfd] at h0
    have h1 := (hL s.1).2.2.2.1 (Circle.exp s.2.1, Circle.exp s.2.2) (h0.trans (map_zero _).symm)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext ((smul_eq_zero.1 h2).resolve_right (Manifold.circleExpVelocity_ne_zero _))
      ((smul_eq_zero.1 h3).resolve_right (Manifold.circleExpVelocity_ne_zero _))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hL t).2.2.1 hab)
    replace h1 : Circle.exp a.1 = Circle.exp b.1 := h1
    replace h2 : Circle.exp a.2 = Circle.exp b.2 := h2
    simp only [hψ, Prod.fst_add, Prod.snd_add, add_zero, Circle.exp_add, Prod.fst_sub, Prod.snd_sub,
      Circle.exp_sub, h1, h2, div_self', mul_one]
  · have hp : ∀ x y : ℝ, Circle.exp (y + (x - toIcoMod Real.two_pi_pos 0 x)) = Circle.exp y :=
      fun x y => by
        rw [self_sub_toIcoMod]
        exact Circle.periodic_exp.zsmul _ y
    have hI : ∀ x : ℝ, toIcoMod Real.two_pi_pos 0 x ∈ Icc (0 : ℝ) (2 * Real.pi) := fun x =>
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x)
    refine ⟨_, (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod isCompact_Icc, fun a =>
      ⟨(toIcoMod Real.two_pi_pos 0 a.1, toIcoMod Real.two_pi_pos 0 a.2), ⟨hI a.1, hI a.2⟩,
        fun s => ?_⟩⟩
    simp only [hψ, Prod.fst_add, Prod.snd_add, add_zero, Prod.fst_sub, Prod.snd_sub, hp]

/-- The cone over the unit conormal torus of a knot is the conormal bundle without the zero
covectors. -/
theorem preimage_legendrianCone {Φ : ℝ → Circle × Circle → Phase} {t : ℝ} {K : SpaceKnot}
    (hK : range (Φ t) = unitConormal K) :
    cotangentCoord (.refl Space) ⁻¹'
        legendrianCone (fun s : ℝ × (ℝ × ℝ) => Φ s.1 (Circle.exp s.2.1, Circle.exp s.2.2)) t =
      knotConormal K ∩ puncturedCotangent 𝓘(ℝ, Space) := by
  ext q
  set v := cotangentCoord (.refl Space) q with hv
  have hin : ∀ b : Space, ⟪v.2, b⟫ = (q.2 : Space →L[ℝ] ℝ) b := fun b => by
    refine (inner_cotangentCoord_snd _ q b).trans (congrArg (covector q) ?_)
    simp [chartSymmDeriv]
  have h0 : v.2 ≠ 0 ↔ q ∈ puncturedCotangent 𝓘(ℝ, Space) := by
    refine not_congr ⟨fun h => ContinuousLinearMap.ext fun b : Space => (hin b).symm.trans
      ((congrArg (inner ℝ · b) h).trans (inner_zero_left b)), fun h => ext_inner_right ℝ fun b =>
        (hin b).trans ((DFunLike.congr_fun h b).trans (inner_zero_left b).symm)⟩
  have h1 : (∃ a : ℝ × ℝ, Φ t (Circle.exp a.1, Circle.exp a.2) = (v.1, direction v.2)) ↔
      (v.1, direction v.2) ∈ unitConormal K := by
    rw [← hK]
    refine ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨z, hz⟩ => ?_⟩
    exact ⟨(Complex.arg z.1, Complex.arg z.2), by simpa using hz⟩
  refine (and_congr_right fun hv0 => h1.trans ?_).trans
    (and_comm.trans (and_congr_right fun _ => h0))
  refine exists_congr fun s => ?_
  rw [norm_direction hv0, direction, real_inner_smul_left, hin, mul_eq_zero,
    or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 hv0)), eq_comm]
  exact and_congr_right fun _ => and_iff_right rfl

/-- **A Legendrian isotopy of conormal tori is a homogeneous Hamiltonian isotopy of covectors**,
which is the identity over the complement of a compact set. -/
theorem LegendrianIsotopic.exists_isHomogeneousHamiltonianIsotopy {K K' : SpaceKnot}
    (h : LegendrianIsotopic (unitConormal K) (unitConormal K')) :
    ∃ (Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, Space) Space →
        Manifold.CotangentBundle 𝓘(ℝ, Space) Space) (C : Set Space),
      IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, Space) univ Φ ∧ IsCompact C ∧
        K.carrier ⊆ C ∧ K'.carrier ⊆ C ∧
        (∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, Space), q.proj ∉ C → Φ t q = q) ∧
        Φ 1 '' (knotConormal K ∩ puncturedCotangent 𝓘(ℝ, Space)) =
          knotConormal K' ∩ puncturedCotangent 𝓘(ℝ, Space) := by
  obtain ⟨Ψ, hΨ, hL, h0, h1⟩ := h
  obtain ⟨Φ, C, hΦ, hC, hid, himg⟩ := (isLegendrianFamily_torus hΨ hL).exists_isotopy (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin])
  rw [preimage_legendrianCone h0, preimage_legendrianCone h1] at himg
  exact ⟨Φ, C ∪ (K.carrier ∪ K'.carrier), hΦ, hC.union (K.isCompact_carrier.union
    K'.isCompact_carrier), subset_union_left.trans subset_union_right,
    subset_union_right.trans subset_union_right, fun t q hq hqC =>
      hid t q hq fun h2 => hqC (subset_union_left h2), himg⟩

end FurtherProofs.ConormalTorus
