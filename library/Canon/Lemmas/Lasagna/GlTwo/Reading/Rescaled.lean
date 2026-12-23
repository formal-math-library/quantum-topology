/-
The capped system of a reading under scalings.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Raise
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.RescaleLinks
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# Rescaled readings

A scaling moves the sections and the levels at positive times of the capped system of a reading,
which are still seen as the mirrored links of the diagram.  The value between these links is that
of the reading: the scaling is the end of a path of scalings from the identity.

## Main definitions and results

* `LevelScaling.homotopy`: scalings from the identity to a given one.
* `Reading.scaledInput`, `Reading.scaledTop`, `Reading.scaledEnds`: the views.
* `Reading.sphereValue_scaledEnds`: the value.
* `Reading.sphereValue_eq_scaled`: it is the value below any height of positive time.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna.GlTwo

namespace LevelScaling

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (Λ : LevelScaling Q)

/-- Scalings from the identity to the given one at a parameter. -/
def homotopy (q : Q) : LevelScaling ℝ where
  origin u := Real.smoothTransition u • Λ.origin q
  origin_contDiff' := Real.smoothTransition.contDiff.smul contDiff_const
  factor u := 1 + Real.smoothTransition u * (Λ.factor q - 1)
  factor_contDiff' := contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  factor_pos' u := simScale_pos (Λ.factor_pos' q) u
  spread z := 1 + Real.smoothTransition z.1 * (Λ.spread (q, z.2) - 1)
  spread_contDiff' := contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((Λ.spread_contDiff'.comp (contDiff_const.prodMk contDiff_snd)).sub contDiff_const))
  spread_pos' z := simScale_pos (Λ.spread_pos' _) z.1

theorem time_homotopy_pos {q : Q} {a : ℝ} (ha : 0 < a) (h : 0 < Λ.time (q, a)) (u : ℝ) :
    0 < (Λ.homotopy q).time (u, a) := by
  rw [lt_time_iff, mul_zero, add_zero] at h ⊢
  show Real.smoothTransition u * (Λ.origin q).2 < a
  rcases le_or_gt (Λ.origin q).2 0 with h' | h' <;>
    nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]

end LevelScaling

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]
  [DecidableEq ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  (Ψ : Reading P D) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (Λ : LevelScaling Q)
  {φ : Q → P} (hφ : ContDiff ℝ ∞ φ)

/-- How space sees an inner sphere in a scaled cap. -/
def scaledInput (φ : Q → P) (i : ι) (q : Q × ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (similarity (Λ.origin q.1).1 (Λ.spread (q.1, Λ.time q))⁻¹ (inv_pos.2 (Λ.spread_pos' _))).trans
    (Ψ.inputView i (φ q.1, Λ.time q))

/-- How space sees the outer sphere at a scaled level. -/
def scaledTop (φ : Q → P) (q : Q × ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (similarity (Λ.origin q.1).1 (Λ.spread (q.1, Λ.time q))⁻¹ (inv_pos.2 (Λ.spread_pos' _))).trans
    (mirrorConj (Ψ.output (φ q.1)))

omit [DecidableEq ι] in
theorem preserves_scaledTop (φ : Q → P) (q : Q × ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Ψ.scaledTop Λ φ q) :=
  (preserves_similarity _ _).diffeomorph_trans (preserves_mirrorConj (Ψ.output_preserves' _))

omit [DecidableEq ι] in
/-- The inverse views of the top move smoothly. -/
theorem contMDiff_scaledTop_symm (hφ : ContDiff ℝ ∞ φ) {γ : ℝ → Q × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun z : ℝ × S3 => (Ψ.scaledTop Λ φ (γ z.1)).symm z.2 := by
  have hq := contDiff_fst.comp hγ
  have hsim := contMDiff_similarity_family_symm (v := fun t => (Λ.origin (γ t).1).1)
    (s := fun t => (Λ.spread ((γ t).1, Λ.time (γ t)))⁻¹)
    ((contDiff_fst.comp Λ.origin_contDiff').comp hq)
    ((Λ.spread_contDiff'.comp (hq.prodMk (Λ.contDiff_time.comp hγ))).inv
      fun t => (Λ.spread_pos' _).ne')
    fun t => inv_pos.2 (Λ.spread_pos' _)
  have hconj := (contMDiff_mirrorConj (g := fun p => (Ψ.output p).symm)
    Ψ.output_symm_contMDiff').comp (f := fun z : ℝ × S3 => (φ (γ z.1).1, z.2))
    (((hφ.comp hq).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  exact (hsim.comp (contMDiff_fst.prodMk hconj)).congr fun z => rfl

variable (hΛ : ∀ q i t,
  t < Ψ.toConed.toCapped.height i (φ q) + Ψ.toConed.toCapped.cap i (φ q) →
    Λ.spread (q, t) = Λ.factor q)

/-- Heights of positive time are levels. -/
theorem isLevel_scaled {q : Q × ℝ} (h : 0 < Λ.time q) :
    (Ψ.toConed.toCapped.rescale hφ Λ hΛ).IsLevel ∅ q :=
  ⟨(Ψ.isLevel_empty (φ q.1) h).mem,
    Λ.isRegular_family hφ (Ψ.toConed.toCapped.isSurfaceOver' ∅)
      (Ψ.isLevel_empty (φ q.1) h).isRegular⟩

/-- They are seen as the mirrored outer link. -/
theorem isImage_scaledTop {q : Q × ℝ} (h : 0 < Λ.time q) {M : SpaceLink}
    (hM : ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).family ∅).IsLevelLink q M) :
    RoundLink.IsImage (Ψ.scaledTop Λ φ q) M.round (mirrorRound T) := by
  obtain ⟨N, hN, hi⟩ := Λ.exists_isImage_family hφ (Ψ.toConed.toCapped.isSurfaceOver' ∅)
    (Ψ.isLevel_empty (φ q.1) h).mem hM
  exact hi.comp (Ψ.isImage_output _ h hN)

/-- **The sections and a level of positive time, in the sphere.** -/
def scaledEnds (τ : ℝ) (hτ : ∀ q, 0 < Λ.time (q, τ)) :
    (Ψ.toConed.toCapped.rescale hφ Λ hΛ).SphereEnds τ (fun i => mirrorRound (L i))
      (mirrorRound T) where
  isLevel' q := Ψ.isLevel_scaled Λ hφ hΛ (hτ q)
  input := Ψ.scaledInput Λ φ
  input_preserves' i q hq :=
    (preserves_similarity _ _).diffeomorph_trans
      (Ψ.ends.input_preserves' i (φ q.1, Λ.time q) hq)
  input_smooth' i γ hγ hd := by
    have hq := contDiff_fst.comp hγ
    have hsim := contMDiff_similarity_family_symm (v := fun t => (Λ.origin (γ t).1).1)
      (s := fun t => (Λ.spread ((γ t).1, Λ.time (γ t)))⁻¹)
      ((contDiff_fst.comp Λ.origin_contDiff').comp hq)
      ((Λ.spread_contDiff'.comp (hq.prodMk (Λ.contDiff_time.comp hγ))).inv
        fun t => (Λ.spread_pos' _).ne')
      fun t => inv_pos.2 (Λ.spread_pos' _)
    have hin := Ψ.ends.input_smooth' i (fun t => (φ (γ t).1, Λ.time (γ t)))
      ((hφ.comp hq).prodMk (Λ.contDiff_time.comp hγ)) hd
    exact (hsim.comp (contMDiff_fst.prodMk hin)).congr fun z => rfl
  input_image' i q hq M hM := by
    obtain ⟨N, hN, hi⟩ := Λ.exists_isImage_family hφ (Ψ.toConed.toCapped.sect_isSurfaceOver i)
      (q := q) hq hM
    exact hi.comp (Ψ.ends.input_image' i _ hq N hN)
  output q := Ψ.scaledTop Λ φ (q, τ)
  output_preserves' q := Ψ.preserves_scaledTop Λ φ _
  output_smooth' c hc :=
    Ψ.contMDiff_scaledTop_symm Λ hφ (γ := fun t => (c t, τ)) (hc.prodMk contDiff_const)
  output_image' q _ hM := Ψ.isImage_scaledTop Λ hφ hΛ (hτ q) hM

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] {k : Type} [Field k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- **The scaled value is that of the reading.** -/
theorem sphereValue_scaledEnds (hτ : ∀ q, 0 < Λ.time (q, 1)) (q : Q) (hr : Function.Injective r)
    (e : ∑ i, d i = m) :
    (Ψ.scaledEnds Λ hφ hΛ 1 hτ).sphereValue B Bp q r e = Ψ.ends.sphereValue B Bp (φ q) r e := by
  set M := Λ.homotopy q
  have hM : ∀ (u : ℝ) i t,
      t < Ψ.toConed.toCapped.height i (φ q) + Ψ.toConed.toCapped.cap i (φ q) →
        M.spread (u, t) = M.factor u := fun u i t ht => by
    show 1 + _ * (Λ.spread (q, t) - 1) = 1 + _ * (Λ.factor q - 1)
    rw [hΛ q i t ht]
  set E := Ψ.scaledEnds M (φ := fun _ => φ q) contDiff_const hM 1
    (fun u => Λ.time_homotopy_pos one_pos (hτ q) u)
  have hmove := E.sphereValue_invariant B Bp (c := restProfile) contDiff_restProfile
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
  have e₀ : E.sphereValue B Bp 0 r e = Ψ.ends.sphereValue B Bp (φ q) r e := by
    refine Ψ.ends.sphereValue_congr E B Bp h₀ (fun i => (ha i).1) (fun i => (ha i).2) (fun i => ?_)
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
  refine E.sphereValue_congr (Ψ.scaledEnds Λ hφ hΛ 1 hτ) B Bp h₁ (fun i => (ha i).1)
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
    Ψ.ends.sphereValue B Bp (φ q) r e v =
      B.transport _ (Ψ.preserves_scaledTop Λ φ (q, a)) _ (mirrorRound T)
        (Ψ.isImage_scaledTop Λ hφ hΛ ha
          ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).isLevelLink_link (Ψ.isLevel_scaled Λ hφ hΛ ha))) m
        ((B.chart _ m).symm ((Ψ.toConed.toCapped.rescale hφ Λ hΛ).value Bp hb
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
  rw [← Ψ.sphereValue_scaledEnds Λ hφ hΛ B Bp hτ q hr e, E.sphereValue_eq B Bp hr e hb,
    ← X.value_slab Bp hb _ hle hlev (E.isLevel' q) hr e]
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

end Lasagna.GlTwo

end
