/-
Discs for a scaled target, and the discs of a limit as discs that are counted.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised

/-!
# Discs for scaled targets

The discs of a limit are discs for limits of scaled targets.  Where such a limit is a scaling of the
target of a kind of discs they are, after a scaling, discs of this kind.

## Main results

* `KnotContact.Compactness.TendstoTarget.scale`: limits of targets are kept by scalings.
* `KnotContact.Compactness.Target.HasScalings.tendsto`: scalings that tend to a scaled target.
* `KnotContact.Compactness.StarLimit.lowerPoint_lt`: the order of the punctures of the lower discs.
* `KnotContact.DiscKind.IsRealised.exists_disc_of_isSame`: discs for a scaled target are discs of
  the kind.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Compactness

/-- Smooth convergence is kept by linear changes of coordinates. -/
theorem TendstoSmoothlyOn.comp_equiv {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {D : Set E} {f : ℕ → E → F} {g : E → F}
    (h : TendstoSmoothlyOn univ D f g) (A : E' ≃L[ℝ] E) (B : F ≃L[ℝ] F') :
    TendstoSmoothlyOn univ (A ⁻¹' D) (fun n x => B (f n (A x))) fun x => B (g (A x)) := by
  intro k
  have key (f : E → F) (x : E') : iteratedFDerivWithin ℝ k (fun x => B (f (A x))) univ x =
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E') F F' B
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => (A : E' →L[ℝ] E))
          (iteratedFDerivWithin ℝ k f univ (A x))) := by
    have h1 := B.iteratedFDerivWithin_comp_left (f ∘ A) uniqueDiffOn_univ (mem_univ x) k
    have h2 := A.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (A x)) k
    rw [preimage_univ] at h2
    rw [h2] at h1
    exact h1
  have h1 := (h k).comp A (t := A ⁻¹' D ∩ univ) (fun x hx => ⟨hx.1, mem_univ _⟩)
    A.continuous.continuousOn
  have h2 := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E') F F'
    (B : F →L[ℝ] F')).comp (ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (F := F)
      fun _ : Fin k => (A : E' →L[ℝ] E))).uniformContinuous.comp_tendstoLocallyUniformlyOn h1
  refine (h2.congr fun n x _ => (key (f n) x).symm).congr_right fun x _ => (key g x).symm

/-- Limits of targets are kept by scalings. -/
theorem TendstoTarget.scale {T : ℕ → Target} {T' : Target} (h : TendstoTarget T T') {c : ℝ}
    (hc : c ≠ 0) : TendstoTarget (fun n => (T n).scale c) (T'.scale c) := by
  let A : Phase ≃L[ℝ] Phase := .equivOfInverse (fibreScaling c) (fibreScaling c⁻¹)
    (fun v => by simpa using Target.fibreScaling_inv_apply (inv_ne_zero hc) v)
    (Target.fibreScaling_inv_apply hc)
  have h0 : A ⁻¹' punctured = punctured := by
    ext x
    exact smul_ne_zero_iff_right hc
  have h1 := h.1.comp_equiv A (A.symm.arrowCongr A.symm)
  have h2 := h.2.comp_equiv A (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
  rw [h0] at h1 h2
  exact ⟨h1, h2⟩

/-- If the scalings of a target tend to a scaling of another one, so do the scales. -/
theorem TendstoTarget.scale_div {T T₁ T' : Target} {c : ℕ → ℝ}
    (h : TendstoTarget (fun n => T.scale (c n)) T') {r : ℝ} (hr : 0 < r)
    (hT' : T'.IsSame (T₁.scale r)) : TendstoTarget (fun n => T.scale (c n / r)) (T'.scale r⁻¹) ∧
      (T'.scale r⁻¹).IsSame T₁ := by
  constructor
  · simpa only [Target.scale_scale, div_eq_mul_inv] using h.scale (inv_ne_zero hr.ne')
  · simpa [Target.scale_scale, hr.ne', Target.scale_one] using hT'.scale (inv_ne_zero hr.ne')

/-- The scalings of a target keep it. -/
theorem Target.HasScalings.isSame_scale {T : Target} {G : Subgroup ℝˣ} (hG : T.HasScalings G)
    {s : ℝˣ} (hs : s ∈ G) : 0 < (s : ℝ) ∧ (T.scale (s : ℝ)⁻¹).IsSame T := by
  obtain ⟨rfl, h2⟩ | ⟨rfl, -⟩ := hG
  · exact ⟨hs, h2 _ (inv_pos.2 hs)⟩
  · rw [Subgroup.mem_bot] at hs
    rw [hs, Units.val_one, inv_one, Target.scale_one]
    exact ⟨one_pos, .refl T⟩

/-- If only scalings near the identity nearly keep a target, scalings that tend to a scaled target
tend to the right one. -/
theorem Target.HasScalings.tendsto {T T' : Target} (hT : T.HasScalings ⊥) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (h : TendstoTarget (fun n => T.scale (c n)) T') {r : ℝ} (hr : 0 < r)
    (hT' : T'.IsSame (T.scale r)) : Tendsto c atTop (𝓝 r) := by
  obtain ⟨h1, -⟩ | ⟨-, h1⟩ := hT
  · have h2 : Units.mk0 (2 : ℝ) two_ne_zero ∈ Units.posSubgroup ℝ := by simp
    rw [← h1, Subgroup.mem_bot, Units.ext_iff] at h2
    norm_num at h2
  · have h2 := (h1 _ _ (fun n => div_pos (hc n) hr) (h.scale_div hr hT').1
      (h.scale_div hr hT').2).mul_const r
    simpa [div_mul_cancel₀, hr.ne'] using h2

variable {ι : Type*} {T T' : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {c : ι}

/-- The punctures of a lower disc are in the order of those of the sequence. -/
theorem StarLimit.lowerPoint_lt {𝒯 : Set Target} {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ}
    {u : ℕ → ℂ → Phase} {e : Fin k → ι} (s : StarLimit 𝒯 L R V T a u c e)
    (ha : ∀ n, StrictMono (a n)) {i : Fin s.arity} (hi : i ∈ s.broken) {j j' : Fin k}
    (hj : s.source j = i) (hj' : s.source j' = i) (h : j < j') :
    s.lowerPoint j < s.lowerPoint j' := by
  have h1 := (s.tendstoStar.lower i hi).tendsto_point
  have h5 (h2 : s.lowerPoint j = s.lowerPoint j') : False := h.ne (congrArg Subtype.val
    ((s.isEndDisc_lower i hi).2.1 (a₁ := ⟨j, hj⟩) (a₂ := ⟨j', hj'⟩) h2))
  refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' (h1 ⟨j, hj⟩) (h1 ⟨j', hj'⟩) fun n => ?_) h5
  have h2 := (s.pos n).1
  have h3 := (s.tendstoStar.pos n i hi).1
  have h4 := (ha (s.index n) h).le
  dsimp only
  gcongr

end KnotContact.Compactness

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {k : ℕ}

/-- **Discs for a scaled target** are discs of the kind after a scaling. -/
theorem DiscKind.IsRealised.exists_disc_of_isSame {back : HalfMap → HalfMap}
    (h𝒟 : 𝒟.IsRealised back T L R V F κ x y) (h : IsSetting 𝒯 L R V) {T' : Target} (hT' : T' ∈ 𝒯)
    {r : ℝ} (hr : 0 < r) (hT : T'.IsSame (T.scale r)) {b : Fin k → ℝ} (hb : StrictMono b)
    {c : Fin k → Y} {w : ℂ → Phase} (hw : IsEndDisc T' L R V b (x a) (fun i => y (c i)) w) :
    ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        ∀ z : ℍ, back (𝒟.map D) z = scaleFibre r (w z) := by
  have h1 := hw.comp_affine h hT' one_pos 0 hr
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_add, sub_zero, div_one] at h1
  refine h𝒟.exists_disc hb (Target.IsSame.isEndDisc ?_ h1)
  simpa [Target.scale_scale, hr.ne', Target.scale_one] using hT.scale (inv_ne_zero hr.ne')

/-- Classes depend on the values on the closed half plane without the punctures. -/
theorem LinkCoordinates.HasClasses.congr {u u' : ℂ → Phase} {b : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}
    (h : S.HasClasses u b e c A) (hu : ∀ z ∈ upperHalf, (∀ i, z ≠ b i) → u z = u' z) :
    S.HasClasses u' b e c A := by
  obtain ⟨G, lift, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨G, lift, h1, fun z hz hb => hu z hz hb ▸ h2 z hz hb, h3, h4,
    fun t ht => ⟨(h5 t ht).1, ?_⟩, h6⟩
  rw [← hu t (by simp [upperHalf]) fun i hi => ht i (by exact_mod_cast hi)]
  exact (h5 t ht).2

end KnotContact
