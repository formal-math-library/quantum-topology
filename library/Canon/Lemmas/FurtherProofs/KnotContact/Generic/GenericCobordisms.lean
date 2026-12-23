/-
Generic structures of a cobordism are regular.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedSequence
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.CobordismInjectivity
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LayerDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalCokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SingularDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Confined
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SettingRates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ClosedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.UpperDiscs

/-!
# Generic structures of a cobordism

The almost complex structure of a cobordism is varied between its ends, and in a ball outside which
it is the standard one.  A disc that does not meet this part is in the upper end, and regular if the
discs of the upper data are.  The other discs are regular for generic structures.

## Main results

* `KnotContact.Cobordism.Disc.exists_isEndDisc`: the discs of a cobordism are discs of its setting.
* `KnotContact.Cobordism.Disc.exists_isSingularDisc`: discs that are not regular are singular.
* `KnotContact.Cobordism.exists_isGδ_isRegular`: generic structures are regular.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact

open Compactness (Chord.isNondegenerate_union IsEndDisc IsSetting Target cobordismCylinders
  cobordismTargets finite_chord_union isBoundedCurve_chordCylinders isLagrangianCone_union)
open Gluing (MarkedDisc)

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- A bijection that is the identity outside a ball preserves the ball. -/
theorem norm_apply_le {φ : Space → Space} (hφ : φ.Injective) (h : ∀ q, R < ‖q‖ → φ q = q)
    {q : Space} (hq : ‖q‖ ≤ R) : ‖φ q‖ ≤ R := by
  by_contra! h1
  rw [hφ (h _ h1)] at h1
  exact h1.not_ge hq

/-- The cylinders of a cobordism are in a ball that contains the lower knot and point and outside
which the diffeomorphism is the identity. -/
theorem Cobordism.norm_map_cobordismCylinders_le (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (h₁ : ∀ s, K₁ 0 s ≠ p₁) (hK : ∀ s, ‖K₀ 0 s‖ ≤ R) (hp : ‖p₀‖ ≤ R)
    (hC : ∀ q, R < ‖q‖ → C.map q = q) (κ : ℝ) (i) {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) :
    ‖((cobordismCylinders C κ).map i z).1‖ ≤ R := by
  obtain i | i := i
  · refine (isBoundedCurve_chordCylinders hJ₀ (isLagrangianCone_union h₀) ?_ i
      (T := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).norm_le z ⟨hz0, hz⟩
    rintro x (⟨-, s, hs, -⟩ | ⟨hx, -⟩)
    exacts [hs ▸ hK s, hx ▸ hp]
  · refine norm_apply_le C.map.symm.injective (fun q hq => ?_)
      ((isBoundedCurve_chordCylinders hJ₁ (isLagrangianCone_union h₁) ?_ i
        (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).norm_le z ⟨hz0, hz⟩)
    · exact (C.map.symm_apply_eq).2 (hC q hq).symm
    · rintro x (⟨-, s, hs, -⟩ | ⟨hx, -⟩)
      · rw [← hs, ← C.map_knot]
        exact norm_apply_le C.map.injective hC (hK s)
      · rw [hx, ← C.map_point]
        exact norm_apply_le C.map.injective hC hp

/-- The discs of a cobordism are discs of its setting, in a ball outside which it is trivial. -/
theorem Cobordism.Disc.exists_isEndDisc {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {κ : ℝ} {f : Phase → ℝ} {A₀ A₁ : Set Phase}
    (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁)
    (hK : ∀ s, ‖K₀ 0 s‖ ≤ R) (hpR : ‖p₀‖ ≤ R) (hmap : ∀ q, R < ‖q‖ → C.map q = q)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      C.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) (D : C.Disc) :
    ∃ e, IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) D.puncture
      (.inr (.ofLinkChord D.top, false)) e D.toFun := by
  obtain ⟨R', hR'⟩ := Compactness.exists_isDisc_iff_isEndDisc C hJ₀ hJ₁ h₀ h₁ hf
  obtain ⟨hi, Z, e', h1, h2, h3⟩ :=
    (hR' R' le_rfl D.puncture D.toFun D.top D.chord D.isDisc.strictMono).1 D.isDisc
  exact ⟨_, hi, Z, e', h1, h2, h3.of_standard ((norm_nonneg p₀).trans hpR) (fun x hx => by
    rcases hx with ⟨-, s, hs, -⟩ | ⟨hx, -⟩
    exacts [hs ▸ hK s, hx ▸ hpR]) (fun i z hz h0 =>
      C.norm_map_cobordismCylinders_le hJ₀ hJ₁ h₀.notMem h₁.notMem hK hpR hmap κ i hz h0) hstd⟩

/-- **Discs of a cobordism that are not regular** are singular for a small weight, if they meet the
set where the structure varies. -/
theorem Cobordism.Disc.exists_isSingularDisc {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hC : C.IsShort)
    (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {N : Phase → Phase}
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {f : Phase → ℝ} {κ : ℝ}
    (hset : IsSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ))
    {W : Phase → Phase →L[ℝ] Phase} {O : Set Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}
    (hμ : IsLocalFamily J₀ W O μ) (hO : IsOpen O) {a b : ℝ} (ha : 0 < a)
    (hOab : ∀ x ∈ O, ‖x.2‖ ∈ Icc a b) {t : Parameters} (ht : ‖t‖ < 1)
    (hCt : C.acs = vary J₀ (W + combine μ t)) (D : C.Disc) (hD : D.IsCountedShape) {c}
    {e : Fin D.arity → _} (hDe : IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) D.puncture c e D.toFun)
    (hDO : ∃ z : ℂ, 0 < z.im ∧ D.toFun z ∈ O) (hreg : ¬ D.problem.IsRegular) :
    ∃ (m : ℕ) (E : MarkedDisc D.arity 0), IsSingularDisc J₀ W μ f (conormalCone K₀ ∪ fibreCone p₀) N
      R (1 / (m + 1)) (cobordismCylinders C κ) (cobordismTargets C f κ) c e t E := by
  have hfin₀ := finite_chord_union h₀
  have hfin₁ := finite_chord_union h₁
  let T : Target := ⟨C.acs, f⟩
  have hT : T ∈ cobordismTargets C f κ := .inr (.inr ⟨1, one_pos, by
    rw [Target.scale_one]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩)
  -- separated points where the structure varies
  set H : Set ℂ := {z | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHD : H ⊆ puncturedHalf D.puncture := fun y hy => ⟨le_of_lt hy, fun i e => by
    rw [e] at hy
    simp [H] at hy⟩
  obtain ⟨S, hSO, hS, hS0, hSu⟩ := D.exists_isOpen_separated h₀.notMem hD
    ((D.isDisc.contDiffOn.continuousOn.mono hHD).isOpen_inter_preimage hHo hO) hDO fun z hz => hz.1
  -- the weight
  obtain ⟨ρ, hspread, δ₁, hδ₁, honto⟩ := D.exists_isRegular_of_isOnto hC hJ₀ hJ₁ h₀ h₁ hN (T := T)
    fun _ _ => rfl
  obtain ⟨δ₂, hδ₂, hrate⟩ := Gluing.exists_hasRate_cobordism C hJ₀ hJ₁
    (isLagrangianCone_union h₀.notMem) (isLagrangianCone_union h₁.notMem)
    (Chord.isNondegenerate_union h₀) (Chord.isNondegenerate_union h₁) f κ R
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ₁ (half_pos hδ₂))
  have hm0 : (0 : ℝ) < 1 / (m + 1) := Nat.one_div_pos_of_nat
  rw [lt_min_iff] at hm
  let E : MarkedDisc D.arity 0 := ⟨T, D.puncture, D.toFun, ρ, nofun⟩
  have hfred := (honto _ ⟨hm0, hm.1⟩).1
  obtain ⟨B, hw, hu⟩ := exists_isWeight_isBoundedMap (E := E) hset hT hDe (1 / (m + 1))
  exact ⟨m, E, {
    target_eq := congrArg (fun J => (⟨J, f⟩ : Target)) hCt
    mem := hT
    isSpread := hspread
    strictMono := D.isDisc.strictMono
    isEndDisc := hDe
    hasRate := hrate.of_le (by linarith)
    exists_memLp := hμ.exists_memLp ha hOab hset hT hDe _
    exists_eq := hμ.exists_eq_operator_add hset.isFamily hT ht (fun x _ => congrFun hCt x) hN
      MarkedDisc.isMarking hw hu (fun z hz => holomorphic_of_isEndDisc hDe (fun _ _ => rfl) hz)
      hfred hS hS0 fun z hz => ⟨(hSO hz).1, (hSO hz).2, (hSu z hz).1, fun A hA => by
        obtain ⟨V, hV, hVA⟩ := (hSu z hz).2 A hA
        exact ⟨V, hV, fun z' hz' => hVA z' (E.sdiff_marks.le hz')⟩⟩
    isFredholm := hfred
    not_isOnto := fun hO => hreg ((honto _ ⟨hm0, hm.1⟩).2 hO) }⟩

/-- A local family does not change the structure off its set. -/
theorem IsLocalFamily.vary_eq {J W : Phase → Phase →L[ℝ] Phase} {O : Set Phase}
    {μ : ℕ → Phase → Phase →L[ℝ] Phase} (h : IsLocalFamily J W O μ) (t : Parameters) {x : Phase}
    (hx : x.2 ≠ 0) (hxO : x ∉ O) : vary J (W + combine μ t) x = vary J W x := by
  have h1 : combine μ t x = 0 := (tsum_congr fun i => (congrArg (t i • ·)
    (h.eventually_eq_zero i x hxO hx).self_of_nhds).trans
      (smul_zero (A := Phase →L[ℝ] Phase) (t i : ℝ))).trans tsum_zero
  rw [vary, vary, Pi.add_apply, h1, add_zero]

/-- **Generic structures of a cobordism are regular**, in a family that varies the part between its
ends. -/
theorem Cobordism.exists_isGδ_isRegular {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {R : ℝ} (hK : ∀ s, ‖K₀ 0 s‖ < R) (hpR : ‖p₀‖ < R)
    (hR : ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → C.map x.1 = x.1 ∧
      ∀ v : Phase, C.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hup : ∀ x : Phase, b ≤ ‖x.2‖ → C.acs x = pullBack (cotangentLift C.map) J₁ x)
    {μ : ℕ → Phase → Phase →L[ℝ] Phase} (hμ : IsLocalFamily J₀ (fun x => cayley (J₀ x) (C.acs x))
      {x | a < ‖x.2‖ ∧ ‖x.2‖ < b ∧ ‖x.1‖ < R} μ) :
    ∃ G : Set Parameters, IsGδ G ∧ Dense G ∧ ∀ t ∈ G, ‖t‖ < 1 →
      ∀ C' : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C'.map = C.map → C'.ratio = C.ratio →
        C'.acs = vary J₀ ((fun x => cayley (J₀ x) (C.acs x)) + combine μ t) → C'.IsShort →
          ∀ D : C'.Disc, D.IsCountedShape → (∀ E : LinkDisc K₁ p₁ J₁, E.top = D.top →
            E.arity = 0 ∨ E.arity = 1 ∧ E.IsProductShape → E.IsRegular) → D.problem.IsRegular := by
  obtain ⟨N, hN⟩ := exists_isRetraction K₀ h₀.notMem
  obtain ⟨f, κ, R₀, A₀, A₁, hκ, hf, hset⟩ := Compactness.exists_isSetting_of_tendsto C hJ₀ hJ₁ h₀ h₁
  have hfin₀ := finite_chord_union h₀
  have hfin₁ := finite_chord_union h₁
  set W : Phase → Phase →L[ℝ] Phase := fun x => cayley (J₀ x) (C.acs x)
  set O : Set Phase := {x | a < ‖x.2‖ ∧ ‖x.2‖ < b ∧ ‖x.1‖ < R}
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_snd.norm).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))
  have hmap (q : Space) (hq : R < ‖q‖) : C.map q = q :=
    (hR (q, EuclideanSpace.single 0 1) (by simp) hq.le).1
  obtain ⟨G, hG, hGd, hGD⟩ := hμ.toIsVariedFamily.exists_isGδ_not_isSingularDisc (f := f)
    (R := max R R₀) (V := cobordismCylinders C κ) hN
    (P := {t | ‖t‖ < 1 ∧ ∃ C' : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C'.map = C.map ∧ C'.ratio = C.ratio ∧
      C'.acs = vary J₀ (W + combine μ t)})
    (𝒯 := fun t => Target.family ⟨vary J₀ (W + combine μ t), f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)) (fun t ht => ht.1)
    fun t₀ ht₀ t ht hlim => by
      obtain ⟨ht₀, C₀, h1, h2, h3⟩ := ht₀
      choose ht D hD1 hD2 hD3 using ht
      have := hset D C₀ h1 h2 (fun n => ⟨hD1 n, hD2 n⟩) (by
        simp only [h3, hD3]
        exact tendstoSmoothlyOn_of_tendstoNear fun z hz => hμ.tendstoNear_vary hlim ht₀ hz)
        (max R R₀) (le_max_right _ _)
      simpa only [cobordismTargets, h1, hD1, h3, hD3] using this
  refine ⟨G, hG, hGd, fun t htG ht C' hmap' hratio hacs hC' D hD hE => ?_⟩
  by_contra hreg
  -- the structure does not change off the layer
  have hsame (x : Phase) (hx : x.2 ≠ 0) (hxO : x ∉ O) : C'.acs x = C.acs x := by
    rw [hacs, hμ.vary_eq t hx hxO]
    exact (hJ₀.isCompatible hx).uncayley_cayley ⟨C.apply_apply x hx, C.pairing_pos x hx⟩
  have hstd (x : Phase) (hx : x.2 ≠ 0) (hxR : R ≤ ‖x.1‖) (v : Phase) :
      C'.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := by
    rw [hsame x hx fun h => h.2.2.not_ge hxR, (hR x hx hxR).2]
  -- the disc in the setting
  have hV : cobordismCylinders C' κ = cobordismCylinders C κ := by
    simp only [cobordismCylinders, hmap']
  have hset' : IsSetting (cobordismTargets C' f κ) (conormalCone K₀ ∪ fibreCone p₀) (max R R₀)
      (cobordismCylinders C' κ) := by
    simpa only [iUnion_const, union_self, hV] using hset (fun _ => C') C' hmap' hratio
      (fun _ => ⟨hmap', hratio⟩) (Compactness.tendstoSmoothlyOn_const _ _ _) _ (le_max_right R R₀)
  have hDe {r : ℝ} (hr : R ≤ r) := D.exists_isEndDisc (R := r) hJ₀ hJ₁ h₀ h₁
    (hmap' ▸ hf C' hmap' hratio) (fun s => (hK s).le.trans hr) (hpR.le.trans hr)
    (fun q hq => hmap' ▸ hmap q (hr.trans_lt hq)) fun x hx hxr => hstd x hx (hr.trans hxr.le)
  by_cases hDO : ∃ z : ℂ, 0 < z.im ∧ D.toFun z ∈ O
  · obtain ⟨e, he⟩ := hDe (le_max_left R R₀)
    obtain ⟨m, E, hE'⟩ := D.exists_isSingularDisc hC' hJ₀ hJ₁ h₀ h₁ hN hset' hμ hOo
      (one_pos.trans_le ha) (fun x hx => ⟨hx.1.le, hx.2.1.le⟩) ht hacs hD he hDO hreg
    refine hGD t ⟨ht, C', hmap', hratio, hacs⟩ htG m _ (.inr (.ofLinkChord D.top, false)) e E ?_
    simpa only [cobordismTargets, hmap', hacs, hV] using hE'
  · push Not at hDO
    obtain ⟨e, he⟩ := hDe le_rfl
    have hb : 0 < b := one_pos.trans_le (ha.trans hab.le)
    have hbO (x : Phase) (hx : b ≤ ‖x.2‖) : x.2 ≠ 0 ∧ x ∉ O :=
      ⟨norm_pos_iff.1 (hb.trans_le hx), fun h => h.2.1.not_ge hx⟩
    refine hreg (D.isRegular_of_upper hC' hJ₁ h₀.notMem hD hE hb (fun x hx => ?_) fun z hz =>
      D.isDisc.le_norm_snd hab hstd (fun z hz => ?_) hDO ?_ hz)
    · rw [hsame x (hbO x hx).1 (hbO x hx).2, hup x hx, hmap']
    · exact he.isBoundedCurve.norm_le z ⟨fun i hi => by simp [hi] at hz, hz.le⟩
    · obtain ⟨κ', hκ', hV'⟩ := hset'.exists_isHomogeneous (.inr (.ofLinkChord D.top, false))
      obtain ⟨s, hs, hlim⟩ := he.exists_top
      have hκ' : 0 < κ' := (mul_pos_iff_of_pos_right
        (mul_pos (C.ratio_pos.trans hκ) D.top.length_pos)).1 hκ'
      have hI : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop
          (Bornology.cobounded ℂ ⊓ 𝓟 upperHalf) := by
        refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
        · simpa using tendsto_abs_atTop_atTop
        · exact (eventually_ge_atTop 0).mono fun y hy => by simpa [upperHalf] using hy
      have := (Gluing.tendsto_norm_snd_atTop hV' hκ' hs hlim).comp hI
      obtain ⟨y, hy, hy0⟩ := ((this.eventually_ge_atTop b).and (eventually_gt_atTop 0)).exists
      exact ⟨_, by simpa using hy0, hy⟩

end KnotContact

end
