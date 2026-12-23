/-
A slide of a framed circle over a framed circle is one slide of tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.CoreFrame
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.DottedPart
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.FurtherTube
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleCores
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Relevel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideShifts
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SplitTubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.StripSlide
import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# Slides of framed circles over framed circles

In the surgery on the dots the circle slid over has a tube, and after surgery on it the component
which moves is carried across the new core.  The two sides of that strip crossing are, read in
space, the two links of the exchange with new parameters, so their diagrams are read on two nodes
which differ by one slide of tubes.

## Main results

* `HandleCalculus.exists_slide_of_exchange_framed`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold CircleReparam IsSurgeryExchange
  AreFramingsHomotopic toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Some change of parameter of the circle squeezes it at the middle, and some other one also
turns it by a quarter. -/
private theorem exists_squeezeReparam {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ g g' : CircleReparam, (∀ u, g.toFun u = Cerf.circleSqueeze η (2 * π * u) / (2 * π)) ∧
      ∀ u, g'.toFun u = g.toFun u + 1 / 4 := by
  have hs : ContDiff ℝ ∞ fun u : ℝ => Cerf.circleSqueeze η (2 * π * u) / (2 * π) :=
    (Cerf.contDiff_circleSqueeze.comp ((contDiff_const (c := η)).prodMk
      (contDiff_const.mul contDiff_id))).div_const _
  have hd : ∀ u, 0 < deriv (fun u => Cerf.circleSqueeze η (2 * π * u) / (2 * π)) u := fun u => by
    have hc : DifferentiableAt ℝ (Cerf.circleSqueeze η) (2 * π * u) :=
      ((Cerf.contDiff_circleSqueeze.comp ((contDiff_const (c := η)).prodMk contDiff_id)
        ).differentiable (by simp)) _
    have h1 : HasDerivAt (fun u => Cerf.circleSqueeze η (2 * π * u) / (2 * π))
        (deriv (Cerf.circleSqueeze η) (2 * π * u) * (2 * π * 1) / (2 * π)) u :=
      (hc.hasDerivAt.comp u ((hasDerivAt_id' u).const_mul (2 * π))).div_const _
    rw [h1.deriv]
    have := Cerf.deriv_circleSqueeze_pos hη hη1 (2 * π * u)
    positivity
  let g : CircleReparam :=
    { toFun := fun u => Cerf.circleSqueeze η (2 * π * u) / (2 * π)
      smooth := hs
      deriv_pos := hd
      map_add_one := fun u => by
        rw [mul_add, mul_one, Cerf.circleSqueeze_add, add_div, div_self two_pi_pos.ne'] }
  refine ⟨g, ⟨fun u => g.toFun u + 1 / 4, g.smooth.add contDiff_const, fun u => ?_,
    fun u => by rw [g.map_add_one]; ring⟩, fun u => rfl, fun u => rfl⟩
  rw [deriv_add_const]
  exact g.deriv_pos u

/-- Offsets of a squeezed loop are shifts of the loop. -/
private theorem exists_middleShift {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηr : η ≤ r)
    (hr : r ≤ 1 / 10) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hp : Periodic c (2 * π))
    (hb : ∀ s, |c s| ≤ r) (h0 : ∀ s, |s| ≤ π → 1 ≤ |s| → c s = 0) :
    ∃ D, IsMiddleShift r D ∧ D 0 = c 0 ∧ ∀ s, D (Cerf.circleSqueeze η s) = c s := by
  obtain ⟨g, -, hg, -⟩ := exists_squeezeReparam hη hη1
  set D : ℝ → ℝ := fun x => c (2 * π * g.symm.toFun (x / (2 * π)))
  have hDg : ∀ s, D (Cerf.circleSqueeze η s) = c s := fun s => by
    have h1 : g.toFun (s / (2 * π)) = Cerf.circleSqueeze η s / (2 * π) := by
      rw [hg, mul_div_cancel₀ _ two_pi_pos.ne']
    show c (2 * π * g.toOrderIso.symm (Cerf.circleSqueeze η s / (2 * π))) = c s
    rw [← h1, show g.toOrderIso.symm (g.toFun (s / (2 * π))) = s / (2 * π) from
      g.toOrderIso.symm_apply_apply _, mul_div_cancel₀ _ two_pi_pos.ne']
  refine ⟨D, ⟨hc.comp (contDiff_const.mul (g.symm.smooth.comp (contDiff_id.div_const _))),
    fun x => ?_, fun x => hb _, fun t ht htl => ?_⟩, ?_, hDg⟩
  · simp only [D]
    rw [add_div, div_self two_pi_pos.ne', g.symm.map_add_one, mul_add, mul_one, hp]
  · have hmono : StrictMono (Cerf.circleSqueeze η) :=
      strictMono_of_deriv_pos (Cerf.deriv_circleSqueeze_pos hη hη1)
    obtain ⟨s, n, hs, e⟩ := Cerf.exists_eq_add_int (2 * π * g.symm.toFun (t / (2 * π)))
    show c _ = 0
    rw [e, show c (s + n * (2 * π)) = c s from hp.int_mul n s]
    refine h0 s (abs_le.2 ⟨hs.1.le, hs.2⟩) (not_lt.1 fun hlt => ?_)
    have ht' : t = η * s + n * (2 * π) := by
      rw [← Cerf.circleSqueeze_eq η n hlt.le, ← e]
      have h2 : g.toFun (g.toOrderIso.symm (t / (2 * π))) = t / (2 * π) := g.toFun_symm _
      rw [hg, div_left_inj' two_pi_pos.ne'] at h2
      exact h2.symm
    have hηs : |η * s| < 1 / 10 := by
      rw [abs_mul, abs_of_pos hη]
      nlinarith [abs_nonneg s]
    obtain ⟨h3, h4⟩ := abs_lt.1 hηs
    have hn : n = 0 := by
      have h5 : (n : ℝ) < 1 := by nlinarith [ht.2, pi_gt_three]
      have h6 : -1 < (n : ℝ) := by nlinarith [ht.1, pi_gt_three]
      norm_cast at h5 h6
      omega
    rw [ht', hn] at htl
    simp only [Int.cast_zero, zero_mul, add_zero] at htl
    linarith
  · have h := hDg 0
    rwa [show Cerf.circleSqueeze η 0 = 0 by simpa using Cerf.circleSqueeze_int η 0] at h

/-- A strip crossing of the turned tube is one of the tube. -/
private theorem isStripCrossing_of_coreFrame {Z : ClosedOrientedManifold 3} {m : ℕ}
    {Q : ℝ × ℂ → Z.carrier} {R R' : Fin m → ℝ × ℂ → Z.carrier}
    (h : Cerf.IsStripCrossing (fun _ : Fin 1 => coreFrame Q) R R') :
    Cerf.IsStripCrossing (fun _ : Fin 1 => fun p => Q (p.1 / (2 * π), p.2)) R R' := by
  obtain ⟨i, a, θ, ε, c, σ, hε, hε1, hc, hσ, h⟩ := h
  set K : ℂ := ((10 / 9 * (4 / π) : ℝ) : ℂ) * Complex.I
  have hK : K ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero
  have e : Cerf.stripMap (fun p : ℝ × ℂ => Q (p.1 / (2 * π), p.2)) θ ε (K * c) σ =
      Cerf.stripMap (coreFrame Q) θ ε c σ := funext fun p => by
    simp only [Cerf.stripMap, coreFrame, K, mul_assoc]
  exact ⟨i, a, θ, ε, K * c, σ, hε, hε1, mul_ne_zero hK hc, hσ, by rw [e]; exact h⟩

/-- Tubes read across an exchange as squeezed maps have their framed cores read from space when
the maps have them. -/
private theorem tangentMap_eq_coreBand {Y Z : ClosedOrientedManifold 3} {m : ℕ}
    {P : ℝ × ℂ → Y.carrier} {Q : ℝ × ℂ → Z.carrier} {χ : Y.carrier → Z.carrier}
    (hx : IsSurgeryExchange Y.orientation Z.orientation (fun _ : Fin 1 => P) (fun _ => Q) χ)
    {f : E3 → Y.carrier} {x v : E3} (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (hfx : f x ∉ range fun u : ℝ => P (u, 0))
    {S : Fin m → ℝ × ℂ → Y.carrier} (hS : Cerf.IsTubes S) {y : Fin m} {t : ℝ}
    (hoff : S y (2 * π * t, 0) ∉ range fun u : ℝ => P (u, 0))
    {γ : ℝ × ℂ → Z.carrier} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ γ) {η ρ : ℝ}
    (hχS : ∀ p, χ (S y p) =
      γ (Cerf.circleSqueeze η p.1, Cerf.squeezeMix 0 ρ (Cerf.squeeze p.2)))
    (hread : tangentMap (𝓡 3) (𝓡 3) (χ ∘ f) (⟨x, v⟩ : TangentBundle (𝓡 3) E3) =
      ⟨γ (Cerf.circleSqueeze η (2 * π * t), 0), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) γ
        (Cerf.circleSqueeze η (2 * π * t), 0) ((0 : ℝ), (1 : ℂ))⟩) :
    tangentMap (𝓡 3) (𝓡 3) f (⟨x, ρ • v⟩ : TangentBundle (𝓡 3) E3) = coreBand S y t := by
  set s := 2 * π * t
  set u := Cerf.circleSqueeze η s
  have hC : ∀ z, (z ∉ range fun u : ℝ => P (u, 0)) →
      z ∉ Canon.tubeCores fun _ : Fin 1 => P := fun z hz => by
    simpa [Canon.tubeCores] using hz
  have hχd := hx.isLocalDiffeomorphAt _ (hC _ hoff)
  set Φ : ℝ × ℂ → ℝ × ℂ :=
    fun p => (Cerf.circleSqueeze η p.1, Cerf.squeezeMix 0 ρ (Cerf.squeeze p.2))
  have hsq : ∀ w : ℂ, ‖w‖ ≤ 1 → Cerf.squeezeMix 0 ρ (Cerf.squeeze w) = ρ • w := fun w hw => by
    rw [Cerf.squeeze_of_norm_le hw, Cerf.squeezeMix_zero, Cerf.squeeze_of_norm_le hw]
  have hΦ0 : Φ (s, 0) = (u, 0) := by
    simp only [Φ, hsq 0 (by simp), smul_zero]
    rfl
  have hcs : DifferentiableAt ℝ (Cerf.circleSqueeze η) s :=
    ((Cerf.contDiff_circleSqueeze.comp ((contDiff_const (c := η)).prodMk contDiff_id)
      ).differentiable (by simp)) _
  have hΦ : HasFDerivAt Φ ((deriv (Cerf.circleSqueeze η) s • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ρ • ContinuousLinearMap.snd ℝ ℝ ℂ)) (s, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => (Cerf.circleSqueeze η p.1, ρ • p.2))
        ((deriv (Cerf.circleSqueeze η) s • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ρ • ContinuousLinearMap.snd ℝ ℝ ℂ)) (s, 0) :=
      (HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℂ => p.1) (s, (0 : ℂ)) hcs.hasDerivAt
        hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.const_smul ρ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)] with p hp
    simp only [Φ, hsq p.2 (mem_closedBall_zero_iff.1 hp)]
  have hΦ' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Φ (s, (0 : ℂ))
      ((deriv (Cerf.circleSqueeze η) s • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (ρ • ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΦ.hasMFDerivAt
  obtain ⟨hp, hv⟩ := Bundle.TotalSpace.mk.inj hread
  have hv' : (mfderiv (𝓡 3) (𝓡 3) (χ ∘ f) x v : E3) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) γ (u, 0) ((0 : ℝ), (1 : ℂ)) := eq_of_heq hv
  have hpt : f x = S y (s, 0) := hx.injOn (hC _ hfx) (hC _ hoff) (by
    rw [hχS, show (χ (f x)) = γ (u, 0) from hp, ← hΦ0])
  have hcomp := (((hγ (Φ (s, 0))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, (0 : ℂ))
    hΦ').mfderiv
  have hS' := (hS.contMDiff y (s, 0)).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp (s, (0 : ℂ)) (hχd.mdifferentiableAt (by simp)) hS'
  rw [show χ ∘ S y = γ ∘ Φ from funext hχS, hcomp, hΦ0] at hleft
  have hf' : MDifferentiableAt (𝓡 3) (𝓡 3) χ (f x) := hpt ▸ hχd.mdifferentiableAt (by simp)
  rw [mfderiv_comp x hf' hf, hpt] at hv'
  refine Bundle.TotalSpace.ext hpt (heq_of_eq ?_)
  refine (hχd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  have e1 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) γ (u, 0)
      ((0 : ℝ), (ρ • 1 : ℂ)) : E3) = ρ • (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) γ (u, 0)
        ((0 : ℝ), (1 : ℂ)) : E3) := by
    rw [show (((0 : ℝ), (ρ • 1 : ℂ)) : ℝ × ℂ) = ρ • ((0 : ℝ), (1 : ℂ)) by simp]
    exact ContinuousLinearMap.map_smul _ ρ _
  have e2 : (mfderiv (𝓡 3) (𝓡 3) f x (ρ • v : E3) : E3) =
      ρ • (mfderiv (𝓡 3) (𝓡 3) f x v : E3) := ContinuousLinearMap.map_smul _ ρ _
  have e3 : (mfderiv (𝓡 3) (𝓡 3) χ (S y (s, 0))
      (ρ • (mfderiv (𝓡 3) (𝓡 3) f x v : E3) : E3) : E3) =
      ρ • (mfderiv (𝓡 3) (𝓡 3) χ (S y (s, 0)) (mfderiv (𝓡 3) (𝓡 3) f x v) : E3) :=
    ContinuousLinearMap.map_smul _ ρ _
  have e4 := DFunLike.congr_fun hleft ((0 : ℝ), (1 : ℂ))
  show (mfderiv (𝓡 3) (𝓡 3) χ (S y (s, 0)) (mfderiv (𝓡 3) (𝓡 3) f x (ρ • v : E3)) : E3) = _
  rw [e2, e3]
  refine Eq.trans ?_ e4
  refine ((congrArg (ρ • ·) hv').trans e1.symm).trans ?_
  exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) γ (u, 0))
    (Prod.ext (smul_zero (deriv (Cerf.circleSqueeze η) s)).symm rfl)

/-- A narrowed tube of coordinates of space has their field, scaled, as framed core. -/
private theorem tangentMap_eq_coreBand_frame {Y : ClosedOrientedManifold 3} {G : ℝ → ℂ → E3}
    (hG : Canon.IsFrameMap G) {f : E3 → Y.carrier} {m : ℕ}
    {S : Fin m → ℝ × ℂ → Y.carrier} {y : Fin m} {t r : ℝ}
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (frameTube G (t, 0)))
    (hsys : ContDiff ℝ ∞ (frameTube G))
    (hS : ∀ p, S y p = f (frameTube G (p.1 / (2 * π), Cerf.shrinkDisc r p.2))) :
    tangentMap (𝓡 3) (𝓡 3) f
      (⟨G t 0, (9 / 10 * r) • Canon.frameField G t⟩ : TangentBundle (𝓡 3) E3) =
        coreBand S y t := by
  set s := 2 * π * t
  set u : ℝ × ℂ → E3 := fun p => frameTube G (p.1 / (2 * π), Cerf.shrinkDisc r p.2)
  have hs : s / (2 * π) = t := mul_div_cancel_left₀ _ two_pi_pos.ne'
  have h0 : Cerf.shrinkDisc r 0 = 0 := by simp [Cerf.shrinkDisc]
  have hu : u (s, 0) = frameTube G (t, 0) := by simp only [u, hs, h0]
  have hG0 : frameTube G (t, 0) = G t 0 := by
    simp [frameTube, Cerf.squeeze, Cerf.squeezeMix]
  have hud : HasFDerivAt u ((fderiv ℝ (frameTube G) (t, 0)).comp
      (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ)))
      (s, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => (p.1 / (2 * π), Cerf.shrinkDisc r p.2))
        (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ))
        (s, 0) := by
      refine HasFDerivAt.prodMk ?_ ((HasFDerivAt.comp (g := Cerf.shrinkDisc r)
        (f := fun p : ℝ × ℂ => p.2) (s, (0 : ℂ)) (Cerf.hasFDerivAt_shrinkDisc_zero r)
          hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun v => by simp))
      simpa [div_eq_inv_mul] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℂ)))).const_mul (2 * π)⁻¹
    have h2 : HasFDerivAt (frameTube G) (fderiv ℝ (frameTube G) (t, 0))
        (((s, (0 : ℂ)) : ℝ × ℂ).1 / (2 * π), Cerf.shrinkDisc r ((s, (0 : ℂ)) : ℝ × ℂ).2) := by
      simp only [hs, h0]
      exact (hsys.differentiable (by simp) _).hasFDerivAt
    exact h2.comp (s, (0 : ℂ)) h1
  have hud' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) u (s, (0 : ℂ))
      ((fderiv ℝ (frameTube G) (t, 0)).comp
        (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (r • ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hud.hasMFDerivAt
  have hcomp := (HasMFDerivAt.comp (s, (0 : ℂ)) (hu ▸ hf).hasMFDerivAt hud').mfderiv
  have hSf : S y = f ∘ u := funext hS
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show f (G t 0) = S y (s, 0)
    rw [hSf, comp_apply, hu, hG0]
  · show mfderiv (𝓡 3) (𝓡 3) f (G t 0) _ =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S y) (s, 0) _
    rw [hSf, hcomp, hu, hG0]
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) f (G t 0)) ?_
    show (9 / 10 * r) • Canon.frameField G t =
      fderiv ℝ (frameTube G) (t, 0) ((2 * π)⁻¹ • (0 : ℝ), r • (1 : ℂ))
    rw [show (((2 * π)⁻¹ • (0 : ℝ), r • (1 : ℂ)) : ℝ × ℂ) = r • ((0 : ℝ), (1 : ℂ)) by simp,
      map_smul, fderiv_frameTube hG, smul_smul, mul_comm]

/-- A deformed field in place of a framing, scaled, gives the same framing numbers. -/
private theorem exists_axisField (L : SpatialFramedLink) (x₀ : Fin L.numComponents)
    {w : ℝ → E3} (h : AreFramingsHomotopic (L.curve x₀) (L.framing x₀) w) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (V : Fin L.numComponents → ℝ → E3) (hV : ∀ x, Canon.IsFraming (L.curve x) (V x)),
      (∀ x, (⟨L.toLink, V, hV⟩ : SpatialFramedLink).framingNumber x = L.framingNumber x) ∧
      (∀ x, x ≠ x₀ → V x = L.framing x) ∧ V x₀ = fun t => κ • w t := by
  obtain ⟨F, hF, hFf, hF0, hF1⟩ := h
  refine ⟨update L.framing x₀ fun t => κ • w t, fun x => ?_, fun (x : Fin L.numComponents) => ?_,
    fun x hx => update_of_ne hx _ _, update_self ..⟩
  · rcases eq_or_ne x x₀ with rfl | hx
    · rw [update_self, ← hF1]
      exact (hFf 1).smul_pos contDiff_const (fun _ => rfl) fun _ => hκ
    · rw [update_of_ne hx]
      exact L.isFraming x
  · refine SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ ?_
    rcases eq_or_ne x x₀ with rfl | hx
    · simp only [update_self]
      have hn := L.hasPushOffLinking_framingNumber x
      rw [← hF0] at hn
      rw [← hF1]
      exact (hn.of_family (Γ := fun _ => L.curve x) ((L.smooth x).comp contDiff_snd) hF
        (fun _ => L.periodic x) (fun _ s t e => (L.eq_imp x x s t e).2)
        (fun _ => L.deriv_ne_zero x) hFf).smul_pos hκ
    · simp only [update_of_ne hx]
      exact L.hasPushOffLinking_framingNumber x

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {σ : ℝ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'} {D D' : KirbyDiagram}
  {e : Fin D.numComponents ≃ Fin D'.numComponents} {k l : Fin D.numComponents}
  {q : Fin D.numComponents ≃ Fin W.numComponents}

open Classical in
/-- **A slide of a framed circle over a framed circle is one slide of tubes.** -/
theorem exists_slide_of_exchange_framed [T2Space M] (hN : N.IsRegular) (hD : IsReading N o D)
    (hD' : IsReading N' o' D') (hde : ∀ x, e x ∈ D'.dotted ↔ x ∈ D.dotted)
    (hk : k ∉ D.dotted) (hl : l ∉ D.dotted)
    (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E (q k) (q l) σ)
    (hm : HasModel D.link W q) (hm' : HasModel D'.link W' ((e.symm.trans q).trans E)) :
    ∃ N₁ N₂ X : Cerf.Node M, HaveSameHandles N N₁ ∧ N₁.IsRegular ∧ N₂.IsRegular ∧
      N₁.IsSlide N₂ ∧ X.IsRegular ∧ HaveSameHandles N₂ X ∧ IsReading X o D' := by
  -- the dots, and surgery on them
  obtain ⟨F, L, hFL, P, hP, hPs⟩ := exists_join_of_set W {x | q.symm x ∈ D.dotted}
  let P₁ : Fin (F.numComponents + L.numComponents) ≃ Fin W.numComponents := P
  let fR : Fin L.numComponents ↪ Fin W.numComponents :=
    (Fin.natAddEmb F.numComponents).trans P₁.toEmbedding
  have hdotP : ∀ x, q.symm x ∈ D.dotted ↔ (P₁.symm x).val < F.numComponents := fun x => by
    have h := hPs (P₁.symm x)
    rwa [show P (P₁.symm x) = x from P.apply_symm_apply x] at h
  have hfdot : ∀ y, q.symm (fR y) ∉ D.dotted := fun y h => by
    have h' := (hdotP _).1 h
    rw [show P₁.symm (fR y) = Fin.natAdd _ y from P₁.symm_apply_apply _] at h'
    simp at h'
  have hnat : ∀ x, q.symm x ∉ D.dotted → ∃ y, fR y = x := fun x hx => by
    obtain ⟨z, rfl⟩ := P₁.surjective x
    induction z using Fin.addCases with
    | left b => exact absurd ((hdotP _).2 (by rw [P₁.symm_apply_apply]; exact b.isLt)) hx
    | right y => exact ⟨y, rfl⟩
  obtain ⟨la, hla⟩ := hnat (q l) (by rwa [q.symm_apply_apply])
  obtain ⟨li, hli⟩ := hnat (q k) (by rwa [q.symm_apply_apply])
  have hF : ∀ b, W.curve (P₁ (Fin.castAdd _ b)) = F.curve b ∧
      W.framing (P₁ (Fin.castAdd _ b)) = F.framing b := fun b =>
    ⟨(hP _).1.symm.trans (SpatialFramedLink.join_curve_left hFL b),
      (hP _).2.symm.trans (SpatialFramedLink.join_framing_left hFL b)⟩
  have hdotF : ∀ b, q.symm (P₁ (Fin.castAdd _ b)) ∈ D.dotted := fun b =>
    (hdotP _).2 (by rw [P₁.symm_apply_apply]; exact b.isLt)
  obtain ⟨τF, -, -, hτF, -⟩ := F.exists_hasTubeFramings_along
  obtain ⟨Y, ψ, σF, g⟩ := hτF.1.exists_isSurgeryGluing
  -- surgery on the tube of the circle slid over
  obtain ⟨hPc, hPp, hPd, hPi⟩ := frameTube_spec hex.isFrameMap hex.embedded
  have hP0 : ∀ t, frameTube G (t, 0) = W.curve (q l) t := fun t => by
    rw [hex.axis]
    simp [frameTube, Cerf.squeeze, Cerf.squeezeMix]
  have hne : ∀ {x}, q.symm x ∈ D.dotted → x ≠ q k ∧ x ≠ q l := fun {x} hx =>
    ⟨fun h => hk (by simpa [h] using hx), fun h => hl (by simpa [h] using hx)⟩
  have hPmem : ∀ p, frameTube G p ∉ F.toLink.image := fun p hp => by
    obtain ⟨b, t, ht⟩ := mem_iUnion.1 hp
    exact hex.avoids _ (hne (hdotF b)).1 (hne (hdotF b)).2 t p.1 _
      ((norm_nine_tenths_squeeze_lt p.2).trans (by norm_num)) (((congrFun (hF b).1 t)).trans ht)
  obtain ⟨Z, Q, χ, hx, hloc, hinj, hoffQ⟩ :=
    exists_surgeryExchange_tube g hPc hPp hPd hPi hPmem
  -- the cores through the new core
  set T := coreFrame Q
  have hT : Cerf.IsTubes fun _ : Fin 1 => T := isTubes_coreFrame hx.target_tubes
  let e₀ := Fintype.equivFin {y : Fin L.numComponents // y ≠ la}
  let p : Fin (Fintype.card {y : Fin L.numComponents // y ≠ la}) ↪ Fin W.numComponents :=
    e₀.symm.toEmbedding.trans ((Embedding.subtype _).trans fR)
  have hil : li ≠ la := fun h => hex.ne (by rw [← hli, ← hla, h])
  set i₀ := e₀ ⟨li, hil⟩
  have hi₀ : p i₀ = q k := by simp [p, i₀, hli]
  have hrange : ∀ x ∈ range p, q.symm x ∉ D.dotted ∧ x ≠ q l := by
    rintro _ ⟨y, rfl⟩
    exact ⟨hfdot _, fun h => (e₀.symm y).2 (fR.injective (h.trans hla.symm))⟩
  have ha : q l ∉ range p := fun h => (hrange _ h).2 rfl
  set U : Set E3 := {x | ∀ j, j ∉ range p → x ∉ range (W.curve j)}
  have hU : ∀ x ∈ U, x ∉ F.toLink.image ∧ x ∉ range fun t => frameTube G (t, 0) := by
    refine fun x hx => ⟨fun h => ?_, fun ⟨t, ht⟩ => hx _ ha ⟨t, (hP0 t).symm.trans ht⟩⟩
    obtain ⟨b, t, ht⟩ := mem_iUnion.1 h
    exact hx _ (fun h' => (hrange _ h').1 (hdotF b)) ⟨t, (congrFun (hF b).1 t).trans ht⟩
  obtain ⟨Γ, d, r, hΓ⟩ := exists_middleCores hex p hi₀ (U := U) rfl
    (χ := χ ∘ ψ ∘ toSphereThree) (fun x hx => hloc x (hU x hx).1 (hU x hx).2)
    (hinj.mono fun x hx => by simpa [not_or] using hU x hx) hT
    (fun θ ⟨x, hx, h⟩ => hoffQ x (θ / (2 * π)) (hU x hx).1 (hU x hx).2
      (h.trans (by simp [T, coreFrame])))
    fun h z hz hz' => coreFrame_polar (fun t u r hr => hx.exchange 0 t u r hr) hz hz'
  have hΓ' : Cerf.IsCores Γ := by
    have h := hΓ.isCores 0 ⟨contDiff_const, fun _ => rfl, fun _ => by simp [hΓ.radius_pos.le],
      fun _ _ _ => rfl⟩
    rwa [show shiftGerm Γ i₀ 0 = Γ by funext y s; simp [shiftGerm]] at h
  obtain ⟨η, ρ, c, c', hη, hη1, hηr, hρ, ⟨hc, hc'⟩, ⟨hcp, hcp'⟩, hcb, hc0, hcn, hcn', hR, hR',
      hRo, hRo', hcross⟩ := Cerf.exists_isStripCrossing_of_straight hT hΓ' (a := 0) hΓ.sign
    hΓ.radius_pos (fun s w hs hw => hΓ.window s w (hs.trans hΓ.radius_le) hw)
    fun y _ s t h => hΓ.only y s t h
  obtain ⟨A, hA, hA0, hAc⟩ := exists_middleShift hη hη1 hηr hΓ.radius_le hc hcp
    (fun s => (hcb s).1) fun s h h' => (hc0 s h h').1
  obtain ⟨A', hA', hA0', hAc'⟩ := exists_middleShift hη hη1 hηr hΓ.radius_le hc' hcp'
    (fun s => (hcb s).2) fun s h h' => (hc0 s h h').2
  obtain ⟨harc, hband⟩ := hΓ.band A hA (by rw [hA0]; exact hcn.ne)
  obtain ⟨harc', hband'⟩ := hΓ.band A' hA' (by rw [hA0']; exact hcn'.ne')
  -- the two links with the parameters of the translates
  obtain ⟨g₀, g₁, hg₀, hg₁⟩ := exists_squeezeReparam hη hη1
  let h : Fin W.numComponents → CircleReparam :=
    fun x => if x ∈ range p then (if x = q k then g₁ else g₀) else .id
  let κ : Fin W.numComponents → ℝ := fun x => if x ∈ range p then ρ else 1
  have hκ : ∀ x, 0 < κ x := fun x => by simp only [κ]; split_ifs <;> [exact hρ; exact one_pos]
  let part : ∀ {γ : ℝ → ℂ}, IsArc γ → SpatialFramedLink := fun hγ =>
    ((arcLink hex hγ 1).reparameterised h κ hκ).selectComponents fR
  have hkeep : ∀ {γ : ℝ → ℂ} (hγ : IsArc γ) {x}, x ∉ range p → x ≠ q k →
      ((arcLink hex hγ 1).reparameterised h κ hκ).curve x = W.curve x ∧
      ((arcLink hex hγ 1).reparameterised h κ hκ).framing x = W.framing x := by
    intro γ hγ x hx hxk
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show arcCurve G W (q k) γ x ((h x).toFun t) = _
      simp only [h, if_neg hx, arcCurve, update_of_ne hxk, CircleReparam.id]
    · show κ x • arcFraming G W (q k) σ 1 γ x ((h x).toFun t) = _
      simp only [h, κ, if_neg hx, arcFraming, update_of_ne hxk, CircleReparam.id, one_smul]
  have hsign : ∀ B : ℝ → ℝ, (shiftArc B 0).re = -(4 / π) * B 0 := fun B => by
    simp [shiftArc, Cerf.bump_eq_one (show |(0 : ℝ)| ≤ 1 by simp)]
  have hkeepF : ∀ {γ : ℝ → ℂ} (hγ : IsArc γ) b,
      ((arcLink hex hγ 1).reparameterised h κ hκ).curve (P₁ (Fin.castAdd _ b)) = F.curve b ∧
      ((arcLink hex hγ 1).reparameterised h κ hκ).framing (P₁ (Fin.castAdd _ b)) = F.framing b :=
    fun hγ b => by
      obtain ⟨h1, h2⟩ := hkeep hγ (fun h' => (hrange _ h').1 (hdotF b)) (hne (hdotF b)).1
      exact ⟨h1.trans (hF b).1, h2.trans (hF b).2⟩
  obtain ⟨hFA, hmA'⟩ := exists_model_split (A := (arcLink hex harc 1).reparameterised h κ hκ)
    P₁ fR (fun _ => rfl) (hkeepF harc) hm
    ((isIsotopicVia_arcLink_near hex harc (by
      rw [hsign, hA0]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.2 (by positivity)) hcn) 1).trans
        ((arcLink hex harc 1).isIsotopicVia_reparameterised h κ hκ))
  have hmA : HasModel D.link (F.join (part harc) hFA) (q.trans P₁.symm) := hmA'
  obtain ⟨hFA', hmA₁'⟩ := exists_model_split (A := (arcLink hex harc' 1).reparameterised h κ hκ)
    P₁ fR (fun _ => rfl) (hkeepF harc') hm'
    ((isIsotopicVia_arcLink_far hex harc' (by
      rw [hsign, hA0']
      exact mul_neg_of_neg_of_pos (neg_lt_zero.2 (by positivity)) hcn') 1).trans
        ((arcLink hex harc' 1).isIsotopicVia_reparameterised h κ hκ))
  have hmA₁ : HasModel D'.link (F.join (part harc') hFA') ((e.symm.trans q).trans P₁.symm) := by
    have he : (((e.symm.trans q).trans E).trans (E.symm.trans (Equiv.refl _))).trans P₁.symm =
        (e.symm.trans q).trans P₁.symm :=
      Equiv.ext fun x => congrArg P₁.symm (E.symm_apply_apply _)
    exact Eq.mp (congrArg (HasModel D'.link _) he) hmA₁'
  have hdot : ∀ x, x ∈ D.dotted ↔ ((q.trans P₁.symm) x).val < F.numComponents := fun x =>
    (by rw [q.symm_apply_apply] : x ∈ D.dotted ↔ q.symm (q x) ∈ D.dotted).trans (hdotP _)
  have hdot' : ∀ x, x ∈ D'.dotted ↔
      (((e.symm.trans q).trans P₁.symm) x).val < F.numComponents := fun x => by
    rw [← e.apply_symm_apply x, hde, e.apply_symm_apply]
    exact hdot (e.symm x)
  -- the slide of tubes
  obtain ⟨j, eN, hj, hrel⟩ := hD.exists_relevel hN (KirbyDiagram.isIsotopic_refl D) hFA hmA
    hdot hτF g
  set k₀ := eN.symm la
  let e₁ := (eN.subtypeEquiv (p := fun y => y ≠ k₀) (q := fun y => y ≠ la) fun y =>
    eN.eq_symm_apply.not).trans e₀
  have hQ0 : ∀ t : ℝ, T (t, 0) = Q (t / (2 * π), 0) := fun t => by simp [T, coreFrame]
  obtain ⟨r', S, S', N₁, N₂, hr', -, hS, hS', hSk, hSl, hN₁, hreg₁, hreg₂, hslide, hN₂⟩ :=
    hj.exists_slide_of_stripCrossing hN hx e₁ hR hR'
      (fun y b p t h => hRo y b p t (h.trans (hQ0 t).symm))
      (fun y b p t h => hRo' y b p t (h.trans (hQ0 t).symm))
      (isStripCrossing_of_coreFrame hcross)
  -- both systems are read in space
  have hpla : ∀ {γ : ℝ → ℂ} (hγ : IsArc γ), (part hγ).curve la = W.curve (q l) ∧
      (part hγ).framing la = W.framing (q l) := fun hγ => by
    have h' := hkeep hγ ha hex.ne.symm
    exact ⟨(congrArg ((arcLink hex hγ 1).reparameterised h κ hκ).curve hla).trans h'.1,
      (congrArg ((arcLink hex hγ 1).reparameterised h κ hκ).framing hla).trans h'.2⟩
  have hκ' : 0 < 9 / 10 * r' := by positivity
  obtain ⟨V, hV, hnum, hVk, hVa⟩ := exists_axisField (part harc) la
    (w := Canon.frameField G)
    (by rw [(hpla harc).1, (hpla harc).2]; exact hex.axis_framing) hκ'
  obtain ⟨V', hV', hnum', hVk', hVa'⟩ := exists_axisField (part harc') la
    (w := Canon.frameField G)
    (by rw [(hpla harc').1, (hpla harc').2]; exact hex.axis_framing) hκ'
  have hread : ∀ {B c₀ : ℝ → ℝ} (hγ : IsArc (shiftArc B)), IsMiddleShift r B →
      (∀ s, B (Cerf.circleSqueeze η s) = c₀ s) → F.IsApart (part hγ) →
      (∀ y s, tangentMap (𝓡 3) (𝓡 3) (χ ∘ ψ ∘ toSphereThree)
        (⟨(arcLink hex hγ 1).curve (p y) (loopTime i₀ y s),
          (arcLink hex hγ 1).framing (p y) (loopTime i₀ y s)⟩ : TangentBundle (𝓡 3) E3) =
        ⟨shiftGerm Γ i₀ B y (s, 0), mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
          (shiftGerm Γ i₀ B y) (s, 0) ((0 : ℝ), (1 : ℂ))⟩) →
      ∀ {R : Fin N.count → ℝ × ℂ → Y.carrier}, Cerf.IsTubes R →
      (∀ p, R k₀ p = ψ (toSphereThree (frameTube G (p.1 / (2 * π), Cerf.shrinkDisc r' p.2)))) →
      (∀ y p, χ (R y.1 p) = Cerf.translateTubes Γ i₀ η ρ c₀ (e₁ y) (p.1, Cerf.squeeze p.2) ∧
        R y.1 p ∉ range fun u : ℝ => ψ (toSphereThree (frameTube G (u, 0)))) →
      ∀ {v : Fin L.numComponents → ℝ → E3},
      (∀ x, x ≠ la → v x = (part hγ).framing x) →
      (v la = fun t => (9 / 10 * r') • Canon.frameField G t) →
      ∀ y t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (⟨(part hγ).curve (eN y) t, v (eN y) t⟩ : TangentBundle (𝓡 3) E3) = coreBand R y t := by
    intro B c₀ hγ hB hBc hFp hbandB R hR hRk hRl v hv hva y t
    rcases eq_or_ne y k₀ with rfl | hy
    · rw [show eN k₀ = la from eN.apply_symm_apply la, (hpla hγ).1, hva, hex.axis]
      exact tangentMap_eq_coreBand_frame hex.isFrameMap
        ((isLocalDiffeomorphAt_gluing g (hPmem _)).mdifferentiableAt (by simp)) hPc hRk
    set x : Fin L.numComponents := eN y
    have hx' : x ≠ la := fun h' => hy (eN.injective (h'.trans (eN.apply_symm_apply la).symm))
    set z := e₁ ⟨y, hy⟩
    have hpz : p z = fR x := by simp [p, z, e₁, x]; rfl
    set u := Cerf.circleSqueeze η (2 * π * t)
    have htime : (h (fR x)).toFun t = loopTime i₀ z u := by
      rw [show h (fR x) = if fR x = q k then g₁ else g₀ from if_pos ⟨z, hpz⟩]
      rcases eq_or_ne z i₀ with hz | hz
      · rw [if_pos (hpz.symm.trans (by rw [hz, hi₀])), loopTime, if_pos hz, hg₁, hg₀, middleTime]
      · rw [if_neg fun h' => hz (p.injective ((hpz.trans h').trans hi₀.symm)), loopTime,
          if_neg hz, hg₀]
    have hcurve : (part hγ).curve x t = (arcLink hex hγ 1).curve (p z) (loopTime i₀ z u) := by
      rw [hpz, ← htime]
      rfl
    have hfield : v x t = ρ • (arcLink hex hγ 1).framing (p z) (loopTime i₀ z u) := by
      rw [hv x hx', hpz, ← htime]
      show κ (fR x) • _ = _
      rw [show κ (fR x) = ρ from if_pos ⟨z, hpz⟩]
      rfl
    have hmem : (part hγ).curve x t ∉ F.toLink.image := fun hm => by
      obtain ⟨b, s, hs⟩ := mem_iUnion.1 hm
      exact hFp b x s t hs
    have hmem' := hcurve ▸ hmem
    rw [hfield, hcurve]
    refine tangentMap_eq_coreBand hx (η := η)
      ((isLocalDiffeomorphAt_gluing g hmem').mdifferentiableAt (by simp)) ?_ hR
      (hRl ⟨y, hy⟩ _).2 ((hΓ.isCores B hB).contMDiff z) (fun p => ?_) (hbandB z u)
    · rintro ⟨s, hs⟩
      have h1 := injOn_gluing g (hPmem _) hmem' hs
      exact hx' ((part hγ).eq_imp _ _ s t (((congrFun (hpla hγ).1 s).trans (hP0 s).symm).trans
        (h1.trans hcurve.symm))).1.symm
    · rw [(hRl ⟨y, hy⟩ p).1]
      simp only [Cerf.translateTubes, Cerf.shrink, shiftGerm, hBc]
      rfl
  have hreadA := hread harc hA hAc hFA hband hS (fun p => (hSk p).1)
    (fun y p => ⟨(hSl y p).1, (hSl y p).2.2.1⟩) hVk hVa
  have hreadA' := hread harc' hA' hAc' hFA' hband' hS' (fun p => (hSk p).2)
    (fun y p => ⟨(hSl y p).2.1, (hSl y p).2.2.2⟩) hVk' hVa'
  have hsame := hrel S V hV hS hnum hreadA
  have hX := hN.withTube (hj.isTubeSystem hS')
  refine ⟨N₁, N₂, _, Relation.EqvGen.trans _ _ _ hsame hN₁, hreg₁, hreg₂, hslide, hX, hN₂, ?_⟩
  -- the reading after the slide
  set B : SpatialFramedLink := ⟨(part harc').toLink, V', hV'⟩
  have hFB : F.IsApart B := hFA'
  have hvia : (F.join (part harc') hFA').IsIsotopicVia (F.join B hFB) (Equiv.refl _) := by
    refine SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := F.join (part harc') hFA')
      (G := F.join B hFB) (Equiv.refl _) .refl (fun _ => .id) (fun x t => ?_) fun x => ?_
    · induction x using Fin.addCases with
      | left b => exact congrFun ((SpatialFramedLink.join_curve_left hFA' b).trans
          (SpatialFramedLink.join_curve_left hFB b).symm) t
      | right y => exact congrFun ((SpatialFramedLink.join_curve_right hFA' y).trans
          (SpatialFramedLink.join_curve_right hFB y).symm) t
    · induction x using Fin.addCases with
      | left b =>
        show (F.join B hFB).framingNumber (Fin.castAdd _ b) = _
        exact (SpatialFramedLink.framingNumber_join_left hFB b).trans
          (SpatialFramedLink.framingNumber_join_left hFA' b).symm
      | right y =>
        show (F.join B hFB).framingNumber (Fin.natAdd _ y) = _
        exact ((SpatialFramedLink.framingNumber_join_right hFB y).trans
          (hnum' y)).trans (SpatialFramedLink.framingNumber_join_right hFA' y).symm
  have hmB := hmA₁.isotopicVia (r := fun _ => false) ((isIsotopicVia_of_curve_eq
    (U := (F.join (part harc') hFA').reverseComponents fun _ => false)
    (U' := F.join (part harc') hFA') (Equiv.refl _) (fun _ => rfl) fun _ => rfl).trans hvia)
  have hzero := hD'.linkingMatrix_eq_zero hmB hdot'
  obtain ⟨b, hmB'⟩ := hmB
  refine ⟨Y, j, fun y t => coreBand S' y t, F, B, eN, hFB, b, _, hj.of_low_eq hN hX rfl rfl,
    fun y t => tangentMap_coreBand hS' hj.1 y t, ⟨?_, τF, ψ, σF, hτF, g, hreadA'⟩, hzero,
    hmB', hdot'⟩
  rw [disjoint_left]
  intro x hB hFx
  rw [image_toFramedLink] at hB hFx
  obtain ⟨y, t, rfl⟩ := mem_iUnion.1 hB
  obtain ⟨b, s, hs⟩ := mem_iUnion.1 hFx
  exact hFB b y s t hs

end HandleCalculus

end
