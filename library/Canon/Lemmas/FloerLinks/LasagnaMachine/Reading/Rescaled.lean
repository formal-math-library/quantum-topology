/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Rescaled).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Raise
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereCongr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Rescaled

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Rescaled`,
whose other lemmas are used as they are.

## Main definitions and results

* `Reading.sphereValue_eq_scaled`
* `Reading.sphereValue_scaledEnds`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace LevelScaling

open Lasagna.GlTwo.LevelScaling

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (Λ : LevelScaling Q)

end LevelScaling

namespace Reading

open Lasagna.GlTwo.Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  [DecidableEq ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  (Ψ : Reading P D) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (Λ : LevelScaling Q)
  {φ : Q → P} (hφ : ContDiff ℝ ∞ φ)

variable (hΛ : ∀ q i t,
  t < Ψ.toConed.toCapped.height i (φ q) + Ψ.toConed.toCapped.cap i (φ q) →
    Λ.spread (q, t) = Λ.factor q)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] {k : Type} [Field k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- **The scaled value is that of the reading.** -/
theorem sphereValue_scaledEnds (hτ : ∀ q, 0 < Λ.time (q, 1)) (q : Q) (hr : Function.Injective r)
    (e : ∑ i, d i = m) :
    CappedSystem.SphereEnds.sphereValue (Ψ.scaledEnds Λ hφ hΛ 1 hτ) B Bp q r e =
        CappedSystem.SphereEnds.sphereValue Ψ.ends B Bp (φ q) r e := by
  set M := Λ.homotopy q
  have hM : ∀ (u : ℝ) i t,
      t < Ψ.toConed.toCapped.height i (φ q) + Ψ.toConed.toCapped.cap i (φ q) →
        M.spread (u, t) = M.factor u := fun u i t ht => by
    show 1 + _ * (Λ.spread (q, t) - 1) = 1 + _ * (Λ.factor q - 1)
    rw [hΛ q i t ht]
  set E := Ψ.scaledEnds M (φ := fun _ => φ q) contDiff_const hM 1
    (fun u => Λ.time_homotopy_pos one_pos (hτ q) u)
  have hmove := CappedSystem.SphereEnds.sphereValue_invariant E B Bp (c := restProfile)
      contDiff_restProfile
    ⟨1 / 8, by norm_num, fun u hu => by
      rw [restProfile_of_le hu.le, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)],
    fun u hu => by
      rw [restProfile_of_ge (show (7 / 8 : ℝ) ≤ u by linarith),
        restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]⟩ hr e
  rw [restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] at hmove
  have hs0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hs1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  -- the start of the path is the reading
  have h₀ := Ψ.toConed.toCapped.agreeAt_rescale (hΛ := hM) (φ := fun _ : ℝ => φ q) contDiff_const
    (q := (0 : ℝ)) rfl (by simp [M, LevelScaling.homotopy, hs0])
    (by simp [M, LevelScaling.homotopy, hs0]) fun t => by simp [M, LevelScaling.homotopy, hs0]
  obtain ⟨a, ha⟩ := h₀.exists_heights
  have hv₀ : ∀ u, M.time (0, u) = u := fun u => by
    simp [M, LevelScaling.homotopy, LevelScaling.time, hs0]
  have hsim : ∀ (u : ℝ), similarity (M.origin 0).1 (M.spread (0, u))⁻¹
      (inv_pos.2 (M.spread_pos' _)) = Diffeomorph.refl (𝓡 3) S3 ∞ := fun u => by
    rw [← similarity_zero_one one_pos]
    refine similarity_congr ?_ ?_ <;> simp [M, LevelScaling.homotopy, hs0]
  have e₀ : CappedSystem.SphereEnds.sphereValue E B Bp 0 r e = CappedSystem.SphereEnds.sphereValue
      Ψ.ends B Bp (φ q) r e := by
    refine CappedSystem.SphereEnds.sphereValue_congr Ψ.ends E B Bp h₀ (fun i => (ha i).1) (fun i =>
        (ha i).2) (fun i => ?_)
      ?_ hr e
    · have : E.input i (0, a i) = Ψ.ends.input i (φ q, a i) := by
        show (similarity _ _ _).trans (Ψ.inputView i (φ q, M.time (0, a i))) = _
        rw [hsim, hv₀, Diffeomorph.refl_trans]
        rfl
      rw [this]
      exact .refl_level _ ((Ψ.toConed.toCapped.rescale _ M hM).sect_regular' i _ (ha i).2)
    · have : E.output 0 = Ψ.ends.output (φ q) := by
        show (similarity _ _ _).trans (mirrorConj (Ψ.output (φ q))) = _
        rw [hsim, Diffeomorph.refl_trans]
        rfl
      rw [this]
      exact .refl_level _ (E.isLevel' 0).isRegular
  -- its end is the scaled reading
  have h₁ := Ψ.toConed.toCapped.agreeAt_rescale_rescale (φ := fun _ : ℝ => φ q) contDiff_const
    (hΛ := hM) hφ (hΛ' := hΛ) (q := (1 : ℝ)) (q' := q) rfl
    (by simp [M, LevelScaling.homotopy, hs1]) (by simp [M, LevelScaling.homotopy, hs1])
    fun t => by simp [M, LevelScaling.homotopy, hs1]
  obtain ⟨a, ha⟩ := h₁.exists_heights
  have hv₁ : ∀ u, M.time (1, u) = Λ.time (q, u) := fun u => by
    simp [M, LevelScaling.homotopy, LevelScaling.time, hs1]
  have hsim₁ : ∀ (u : ℝ), similarity (M.origin 1).1 (M.spread (1, u))⁻¹
      (inv_pos.2 (M.spread_pos' _)) = similarity (Λ.origin q).1 (Λ.spread (q, u))⁻¹
        (inv_pos.2 (Λ.spread_pos' _)) := fun u => by
    refine similarity_congr ?_ ?_ <;> simp [M, LevelScaling.homotopy, hs1]
  rw [← e₀, ← hmove]
  refine CappedSystem.SphereEnds.sphereValue_congr E (Ψ.scaledEnds Λ hφ hΛ 1 hτ) B Bp h₁ (fun i =>
      (ha i).1)
    (fun i => (ha i).2) (fun i => ?_) ?_ hr e
  · have : E.input i (1, a i) = (Ψ.scaledEnds Λ hφ hΛ 1 hτ).input i (q, a i) := by
      show (similarity _ _ _).trans (Ψ.inputView i (φ q, M.time (1, a i))) = _
      rw [hsim₁, hv₁]
      rfl
    rw [this]
    exact .refl_level _ ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).sect_regular' i _ (ha i).2)
  · have : E.output 1 = (Ψ.scaledEnds Λ hφ hΛ 1 hτ).output q := by
      show (similarity _ _ _).trans (mirrorConj (Ψ.output (φ q))) = _
      rw [hsim₁, hv₁]
      rfl
    rw [this]
    exact .refl_level _ ((Ψ.scaledEnds Λ hφ hΛ 1 hτ).isLevel' q).isRegular

/-- **The value of a reading is the scaled value below any height of positive time**, up to `1`. -/
theorem sphereValue_eq_scaled (hτ : ∀ q, 0 < Λ.time (q, 1)) (q : Q) {a : ℝ}
    (ha : 0 < Λ.time (q, a)) (hle : a ≤ 1) {b : ι → ℝ}
    (hb : ∀ i, (q, b i) ∈ ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).sect i).dom)
    (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, B.space (mirrorRound (L i)) (d i)) :
    CappedSystem.SphereEnds.sphereValue Ψ.ends B Bp (φ q) r e v =
      B.transport _ (Ψ.preserves_scaledTop Λ φ (q, a)) _ (mirrorRound T)
        (Ψ.isImage_scaledTop Λ hφ hΛ ha
          ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).isLevelLink_link (Ψ.isLevel_scaled Λ hφ hΛ ha))) m
        ((B.chart _ m).symm (CappedSystem.value (Ψ.toConed.toCapped.rescale hφ Λ hΛ) Bp hb
          (Ψ.isLevel_scaled Λ hφ hΛ ha) r e
          fun i => (Ψ.scaledEnds Λ hφ hΛ 1 hτ).sectClass B (hb i) (d i) (v i))) := by
  set X := Ψ.toConed.toCapped.rescale hφ Λ hΛ
  set E := Ψ.scaledEnds Λ hφ hΛ 1 hτ
  have hlev : X.IsLevel ∅ (q, a) := Ψ.isLevel_scaled Λ hφ hΛ ha
  have hpath : ∀ u, 0 < Λ.time (CappedSystem.slabPath q a 1 u) := fun u => by
    rw [CappedSystem.slabPath_eq]
    rw [LevelScaling.lt_time_iff, mul_zero, add_zero] at ha ⊢
    simp only [CappedSystem.slabHeight]
    nlinarith [(restProfile_mem_Icc u).1]
  rw [← Reading.sphereValue_scaledEnds Ψ Λ hφ hΛ B Bp hτ q hr e,
      CappedSystem.SphereEnds.sphereValue_eq E B Bp hr e hb,
    ← CappedSystem.value_slab X Bp hb _ hle hlev (E.isLevel' q) hr e]
  exact B.transport_pathMap (W := X.family ∅) (X.isTransversal_slabPath hle hlev (E.isLevel' q))
    (φ := fun u => Ψ.scaledTop Λ φ (CappedSystem.slabPath q a 1 u))
    (Ψ.contMDiff_scaledTop_symm Λ hφ (γ := CappedSystem.slabPath q a 1)
      (CappedSystem.contDiff_slabPath q a 1))
    (K := mirrorRound T)
    (fun u => ⟨_, X.isLevelLink_link (Ψ.isLevel_scaled Λ hφ hΛ (hpath u)),
      Ψ.isImage_scaledTop Λ hφ hΛ (hpath u) (X.isLevelLink_link _)⟩)
    (L := X.link hlev) (M := X.link (E.isLevel' q))
    (by rw [CappedSystem.slabPath_zero]; exact X.isLevelLink_link hlev)
    (by rw [CappedSystem.slabPath_one]; exact X.isLevelLink_link (E.isLevel' q))
    (g₀ := Ψ.scaledTop Λ φ (q, a)) (g₁ := Ψ.scaledTop Λ φ (q, 1))
    (by rw [CappedSystem.slabPath_zero]) (by rw [CappedSystem.slabPath_one])
    (Ψ.preserves_scaledTop _ _ _) (Ψ.preserves_scaledTop _ _ _)
    (Ψ.isImage_scaledTop Λ hφ hΛ ha (X.isLevelLink_link hlev))
    (E.output_image' q _ (X.isLevelLink_link (E.isLevel' q))) m _

end Reading

end FloerLinks.LasagnaMachine

end
