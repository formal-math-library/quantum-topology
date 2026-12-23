/-
The setting of compactness of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Levels
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedSetting

/-!
# The setting of a cobordism

The two ends of a cobordism between data with nondegenerate chords are settings of compactness, the
upper one pulled back by the diffeomorphism.  A cylinder over a chord of one end is no translate of
one over a chord of the other end with the same action: the chords would have the same length.

## Main results

* `KnotContact.Cobordism.one_lt_ratio`: the ends are a true distance apart.
* `KnotContact.Compactness.exists_isSetting_of_ends`: the setting of targets with the two ends.
* `KnotContact.Compactness.exists_isSetting_cobordismTargets`: the setting of the cobordism.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The ends of a cobordism are disjoint also far away, where the diffeomorphism is the identity. -/
theorem _root_.KnotContact.Cobordism.one_lt_ratio (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) :
    1 < C.ratio := by
  obtain ⟨R, hR⟩ := C.far
  set e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  set q : Space := (|R| + 1) • e
  have hq : R < ‖q‖ := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self R]
  have h1 : (C.map : Space → Space) =ᶠ[𝓝 q] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hq)] with y hy
    exact (hR (y, e) he0 hy.le).1
  have h2 : (cotangentLift C.map (q, e)).2 = e := by
    have h3 : fderiv ℝ C.map q = ContinuousLinearMap.id ℝ Space := h1.fderiv_eq.trans fderiv_id
    have h4 : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Space) =
      ContinuousLinearMap.id ℝ Space := ContinuousLinearMap.adjoint_id
    simp [cotangentLift, h3, h4]
  have h3 := C.lift_lt (q, e) he.le
  rwa [h2, he] at h3

/-- The points of the cone over a knot and a point are bounded. -/
theorem exists_norm_fst_le (K : SpaceKnot) (p : Space) :
    ∃ R, ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R := by
  obtain ⟨R, hR⟩ := (((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isBounded).exists_norm_le
  refine ⟨max R ‖p‖, ?_⟩
  rintro x (⟨-, s, hs, -⟩ | ⟨hx, -⟩)
  · exact (hs ▸ hR _ (mem_range_self s)).trans (le_max_left _ _)
  · exact (congrArg norm hx).le.trans (le_max_right _ _)

/-- **The setting of a compact set of targets with the ends of a cobordism.** -/
theorem exists_isSetting_of_ends (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {κ : ℝ} (hκ : C.ratio < κ) {T₀ T₁ : Target}
    (hT₀ : T₀ = ⟨J₀, fun x => ‖x.2‖⁻¹⟩)
    (hT₁ : T₁ = Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) :
    ∃ R₀, ∀ R ≥ R₀, ∀ (𝒮 : Set Target) (A₀ A₁ : Set Phase), (∀ T ∈ 𝒮, T.IsTwoEnded T₀ T₁ A₀ A₁) →
      (∀ T : ℕ → Target, (∀ n, T n ∈ 𝒮) → ∃ T' ∈ 𝒮, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoTarget (fun n => T (φ n)) T') →
      IsSetting ({S | S.IsSame T₀ ∨ S.IsSame T₁} ∪ ⋃ T ∈ 𝒮, T.family T₀ T₁)
        (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) := by
  subst hT₀ hT₁
  have hκ1 : 1 < κ := C.one_lt_ratio.trans hκ
  obtain ⟨ρ₀, hρ₀⟩ := exists_norm_fst_le K₀ p₀
  obtain ⟨ρ₁, hρ₁⟩ := exists_norm_fst_le K₁ p₁
  have hbound (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (r : ℝ) :
      ∃ r', ∀ q, ‖q‖ ≤ r → ‖φ q‖ ≤ r' := by
    obtain ⟨r', hr'⟩ := (isCompact_closedBall (0 : Space) r).exists_bound_of_continuousOn
      φ.continuous.continuousOn
    exact ⟨r', fun q hq => hr' q (mem_closedBall_zero_iff.2 hq)⟩
  obtain ⟨ρ₂, hρ₂⟩ := hbound C.map.symm ρ₁
  refine ⟨max ρ₀ ρ₂, fun R hR 𝒮 A₀ A₁ h𝒮 hc => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hbound C.map R
  have hlow : IsSetting (cylindricalTargets J₀) (conormalCone K₀ ∪ fibreCone p₀) R
      (chordCylinders _) := isSetting_cylindricalTargets hJ₀ (isLagrangianCone_union h₀.notMem)
    (fun x hx => (hρ₀ x hx).trans ((le_max_left _ _).trans hR)) (finite_chord_union h₀)
      (Chord.isNondegenerate_union h₀)
  have hL₁ := isLagrangianCone_union h₁.notMem
  have hup : IsSetting (cylindricalTargets J₁) (conormalCone K₁ ∪ fibreCone p₁) (max ρ₁ R₁)
      (chordCylinders _) := isSetting_cylindricalTargets hJ₁ hL₁
    (fun x hx => (hρ₁ x hx).trans (le_max_left _ _)) (finite_chord_union h₁)
      (Chord.isNondegenerate_union h₁)
  have hup' := IsSetting.pullBack (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) hup C.map (R' := R)
    (one_pos.trans hκ1) (fun q hq => (hR₁ q hq).trans (le_max_right _ _)) fun i z hz hz0 =>
      (hρ₂ _ ((isBoundedCurve_chordCylinders hJ₁ hL₁ hρ₁ i
        (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).norm_le z ⟨hz0, hz⟩)).trans
          ((le_max_right _ _).trans hR)
  rw [C.preimage_union] at hup'
  refine IsSetting.of_forall_isTwoEnded (T₀ := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) hlow hup' h𝒮 hc
    fun i j s hs hij => ?_
  by_contra! hcon
  -- the lengths of the chords agree, so the actions differ
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h1 : (chordCylinders (conormalCone K₀ ∪ fibreCone p₀)).map i Complex.I =
      scaleFibre s (cotangentLift C.map.symm ((chordCylinders _).map j Complex.I)) :=
    hcon _ hI Complex.I_ne_zero
  have h2 : (chordCylinders (conormalCone K₀ ∪ fibreCone p₀)).map i ((2 : ℝ) * Complex.I) =
      scaleFibre s (cotangentLift C.map.symm ((chordCylinders _).map j ((2 : ℝ) * Complex.I))) :=
    hcon _ (by simp [upperHalf]) (by simp)
  rw [chordCylinders_map, chordCylinders_map, flowStrip_mul _ _ two_pos Complex.I_ne_zero,
    flowStrip_mul _ _ two_pos Complex.I_ne_zero, ← chordCylinders_map, ← chordCylinders_map,
    cotangentLift_scaleFibre, scaleFibre_scaleFibre, mul_comm s, ← scaleFibre_scaleFibre,
    ← h1] at h2
  have h3 := smul_left_injective ℝ (hlow.map_snd_ne_zero i hI Complex.I_ne_zero)
    (congrArg Prod.snd h2)
  have h4 := (div_left_inj' Real.pi_ne_zero).1
    ((Real.rpow_right_inj two_pos (by norm_num)).1 h3)
  have h5 : (chordCylinders (conormalCone K₀ ∪ fibreCone p₀)).action i =
      κ * (chordCylinders (conormalCone K₁ ∪ fibreCone p₁)).action j := hij
  have h6 := hup.action_ne_zero j
  rw [h4] at h5
  exact hκ1.ne' (mul_right_cancel₀ h6 (h5.symm.trans (one_mul _).symm))

/-- **The setting of a cobordism.** -/
theorem exists_isSetting_cobordismTargets (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {κ : ℝ} (hκ : C.ratio < κ) {f : Phase → ℝ}
    {A₀ A₁ : Set Phase} (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁) :
    ∃ R₀, ∀ R ≥ R₀, IsSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) := by
  obtain ⟨R₀, h⟩ := exists_isSetting_of_ends C hJ₀ hJ₁ h₀ h₁ hκ rfl rfl
  refine ⟨R₀, fun R hR => ?_⟩
  convert h R hR {⟨C.acs, f⟩} A₀ A₁ (by simpa) fun T hT =>
    ⟨_, rfl, id, strictMono_id, Target.tendstoTarget_of_isSame fun n => hT n ▸ .refl _⟩ using 1
  rw [biUnion_singleton]
  exact (union_eq_right.2 fun S hS => hS.imp_right .inl).symm

end KnotContact.Compactness
