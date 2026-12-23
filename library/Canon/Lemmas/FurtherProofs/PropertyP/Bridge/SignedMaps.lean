/-
Coverings with two frames which differ by a function without a root.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NormalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ReplacedSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMatrixAt
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap

/-!
# Coverings with two frames

Two frames of one manifold may differ by the rotation by a power of a function without zeros.  Over
the covering given by the root of this function the rotation comes from unit quaternions, which
change their sign with the root.  So the coverings for the two frames are the same up to this sign.

## Main definitions

* `FurtherProofs.PropertyP.secondSign`: the change of the sign.

## Main results

* `FurtherProofs.PropertyP.Piece.CarriesUpToSign.symm`: inverse maps.
* `FurtherProofs.PropertyP.IsLabelling.exists_carriesUpToSign`: coverings with two frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace Module

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {ε : G →* ℤˣ} {f : X → Y}
  {g : Y → X} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]}

/-- The inverse of a map which respects the frames up to a sign. -/
theorem CarriesUpToSign.symm (h : CarriesUpToSign ε f s s') (hf : IsPart f) (hg : IsPart g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : CarriesUpToSign ε g s' s := by
  obtain ⟨u, v, γ, ⟨hu, hu1, huG⟩, ⟨hv, hv1, hvG⟩, ⟨hγ, hγ0, hγG, hγ1⟩, hf', hs⟩ := h
  have hgG := hg.map_smul
  refine ⟨fun y => star (u (g y)), fun y => star (v (g y)), fun p =>
    pairTurn (star (u (g p.2))) (star (v (g p.2))) * (γ (p.1, g p.2))⁻¹ *
      pairTurn (u (g p.2)) (v (g p.2)), ⟨?_, fun y => ?_, fun k y => ?_⟩,
        ⟨?_, fun y => ?_, fun k y => ?_⟩, ⟨fun i j p => ?_, fun p => ?_, fun k t y => ?_,
          fun y => ?_⟩, fun i y => ?_, fun y => ?_⟩
  · exact conjugation.contDiff.comp_contMDiff (hu.comp hg.contMDiff)
  · exact (norm_star _).trans (hu1 _)
  · simp only [hgG, huG, Quaternion.star_smul]
  · exact conjugation.contDiff.comp_contMDiff (hv.comp hg.contMDiff)
  · exact (norm_star _).trans (hv1 _)
  · simp only [hgG, hvG, Quaternion.star_smul]
  · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × Y => g p.2) p :=
      (hg.contMDiff.comp contMDiff_snd) p
    have h2 := (hu _).comp p h1
    have h3 := (hv _).comp p h1
    exact contMDiffAt_mul_apply (contMDiffAt_mul_apply (contMDiffAt_pairTurn
      (conjugation.contDiff.contDiffAt.comp_contMDiffAt h2)
      (conjugation.contDiff.contDiffAt.comp_contMDiffAt h3)) (contMDiffAt_inv_apply (fun i j =>
        (hγ i j).comp (contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd)) p) (hγ0 _)))
          (contMDiffAt_pairTurn h2 h3) i j
  · simp only [Matrix.det_mul, det_pairTurn, norm_star, hu1, hv1, one_pow, mul_one, one_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (hγ0 _)
  · simp only [hgG, huG, hvG, hγG, Quaternion.star_smul, pairTurn_sign_smul]
  · dsimp only
    rw [hγ1, inv_one, mul_one, pairTurn_star_mul (hu1 _) (hv1 _)]
  · have h1 := pairTurn_mul_star (hu1 (g y)) (hv1 (g y))
    have h2 : HasFrameMatrixAt X.frame Y.frame f _ (g y) :=
      ⟨hf.isLocalDiffeomorph _, fun i => hf' i (g y)⟩
    have h3 : HasFrameMatrixAt X.frame X.frame (g ∘ f) 1 (g y) := by
      rw [show g ∘ f = id from funext hgf]
      exact ⟨(Diffeomorph.refl (𝓡 4) X ∞).isLocalDiffeomorph _, fun i => by
        simp [Matrix.one_apply]⟩
    have h4 := (h2.of_comp (by
      rw [Matrix.det_mul, det_pairTurn, hu1, hv1]
      simpa using hγ0 _) h3).mfderiv_eq i
    rw [hfg, mul_one, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1] at h4
    simp only [mul_assoc, h1, mul_one]
    exact h4
  · have h1 := self_mul_star_of_norm_eq_one (hu1 (g y))
    have h2 := hs (g y)
    rw [hfg] at h2
    simp only [star_star, h2]
    rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

end Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e e' : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W}

/-- The sign of the second root to the power `m`. -/
def secondSign (m : ℕ) : (Fin 2 → ℤˣ) →* ℤˣ := (Pi.evalMonoidHom (fun _ => ℤˣ) 1) ^ m

/-- **Frames up to a sign.** -/
theorem IsLabelling.exists_carriesUpToSign (hA : IsLabelling I A U) (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (m : ℕ)
    {γ : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p => γ p i j) (hγ0 : ∀ p, 0 < (γ p).det)
    (hγ1 : ∀ w, γ (0, w) = 1) {a : W → ℍ[ℝ]} (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a)
    (ha1 : ∀ w, ‖a w‖ = 1)
    (hee' : ∀ i, ∀ w ∈ U, e i w = ∑ j, (γ (1, w) *
      (normalMatrix unitI ((A 1 w / ‖A 1 w‖) ^ m) * pairTurn (a w) (a w))) i j • e' j w)
    {s s' : W → ℍ[ℝ]} (hs : ∀ w ∈ U, s w =
      quaternionTurn (normalMatrix unitI ((A 1 w / ‖A 1 w‖) ^ m) * pairTurn (a w) (a w)) (s' w)) :
    ∃ f : hA.piece hE he → hA.piece hE he', Piece.IsPart f ∧ Function.Surjective f ∧
      (∀ x, hA.base hE he' (f x) = hA.base hE he x) ∧ Piece.CarriesUpToSign (secondSign m) f
        (fun x => s (hA.base hE he x)) fun x => s' (hA.base hE he' x) := by
  have hg : MapsTo id (U : Set W) U := fun _ hp => hp
  have hr : ∀ i, ∀ w ∈ U, A i (id w) = 1 ^ 2 * A i w := fun i w _ => by rw [one_pow, one_mul, id]
  have hid : ∀ i, ∀ w ∈ U, mfderiv I I id w (e i w) = ∑ j, (γ (1, w) *
      (normalMatrix unitI ((A 1 w / ‖A 1 w‖) ^ m) * pairTurn (a w) (a w))) i j • e' j (id w) :=
    fun i w hw => by
      rw [mfderiv_id]
      exact hee' i w hw
  let f := map hA hE he hA hE he' (r := fun _ _ => 1) hg hr
  have hfb (x) : hA.base hE he' (f x) = hA.base hE he x := IsLabelling.base_map hg hr x
  -- the root of the second label
  let σ (x : hA.piece hE he) : ℂ := (hA.root hE he 1 x / ‖hA.root hE he 1 x‖) ^ m
  have hσ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ σ := fun x => by
    have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (hA.root hE he 1) x :=
      contMDiffAt_of_sq_mul_eq (F := 1) (continuous_root 1).continuousAt
        (.of_forall fun x => (mul_one _).trans (root_sq 1 x)) (hA.ne_zero 1 _ (base_mem x))
          contMDiffAt_const (((hA.contMDiffOn 1).contMDiffAt (U.isOpen.mem_nhds
            (base_mem x))).comp x (contMDiff_base x))
    exact ((contDiffAt_div_norm (root_ne_zero 1 x)).pow m).comp_contMDiffAt h1
  have hσ1 (x) : ‖σ x‖ = 1 := by rw [norm_pow, norm_div_norm (root_ne_zero 1 x), one_pow]
  have hσA (x) : (A 1 (hA.base hE he x) / ‖A 1 (hA.base hE he x)‖) ^ m = σ x * σ x := by
    rw [← root_sq (hA := hA) (hE := hE) (he := he), norm_pow, Complex.ofReal_pow, ← div_pow, sq,
      mul_pow]
  have hσg (g : Fin 2 → ℤˣ) (x) : σ (g • x) = (secondSign m g : ℤ) * σ x := by
    have h1 : ‖((g 1 : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or (g 1) with h | h <;> simp [h]
    simp only [σ, root_smul, norm_mul, h1, one_mul, mul_div_assoc, mul_pow]
    simp [secondSign]
  let u (x : hA.piece hE he) : ℍ[ℝ] := unitQuaternion unitI (σ x) * a (hA.base hE he x)
  have hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u := contDiff_mul.comp_contMDiff
    ((contMDiff_unitQuaternion contMDiff_const hσ).prodMk_space (ha.comp contMDiff_base))
  have hu1 (x) : ‖u x‖ = 1 := by
    rw [norm_mul, norm_unitQuaternion unitI_mul_self (hσ1 x), ha1, one_mul]
  have hug (g : Fin 2 → ℤˣ) (x) : u (g • x) = ((secondSign m g : ℤ) : ℝ) • u x := by
    simp only [u, hσg, base_smul]
    rcases Int.units_eq_one_or (secondSign m g) with h | h <;>
      simp [h, unitQuaternion, ← neg_add_rev, add_comm]
  have hR (x) : normalMatrix unitI ((A 1 (hA.base hE he x) / ‖A 1 (hA.base hE he x)‖) ^ m) *
      pairTurn (a (hA.base hE he x)) (a (hA.base hE he x)) = pairTurn (u x) (u x) := by
    rw [hσA, normalMatrix_eq unitI_mul_self (hσ1 x), ← pairTurn_mul]
  refine ⟨f, ?_, ?_, hfb, u, u, fun p => γ (p.1, hA.base hE he p.2), ⟨hu, hu1, hug⟩, ⟨hu, hu1, hug⟩,
    ⟨fun i j => (hγ i j).comp (contMDiff_fst.prodMk (contMDiff_base.comp contMDiff_snd)),
      fun p => (hγ0 _).ne', fun g t x => congrArg (fun w => γ (t, w)) (base_smul g x), fun x =>
        hγ1 _⟩, fun i x => ?_, fun x => ?_⟩
  · refine IsLabelling.isPart_map hg hr contMDiffOn_id (fun _ => continuousOn_const) (injOn_id _)
      fun w hw => ⟨_, ?_, fun i => hid i w hw⟩
    obtain ⟨x, rfl⟩ := (range_base (hA := hA) (hE := hE) (he := he)).symm.subset hw
    rw [hR, Matrix.det_mul, det_pairTurn, hu1]
    simpa using hγ0 _
  · refine range_eq_univ.1 ((IsLabelling.range_map hg hr).trans (eq_univ_of_forall fun y => ?_))
    exact ⟨_, base_mem y, rfl⟩
  · have h1 := IsLabelling.mfderiv_map_frame (hA := hA) (hE := hE) (he := he) (hA' := hA)
      (hE' := hE) (he' := he') hg hr contMDiffOn_id (fun _ => continuousOn_const) hid i x
    rw [hR] at h1
    exact h1
  · have h1 := star_mul_self_of_norm_eq_one (hu1 x)
    change s' (hA.base hE he' (f x)) = star (u x) * s (hA.base hE he x) * u x
    rw [hs _ (base_mem x), hR, quaternionTurn_pairTurn (hu1 x) (hu1 x), hfb]
    generalize u x = b at h1
    rw [mul_assoc (star b), mul_assoc _ (star b), h1, mul_one, ← mul_assoc, h1, one_mul]

end FurtherProofs.PropertyP
