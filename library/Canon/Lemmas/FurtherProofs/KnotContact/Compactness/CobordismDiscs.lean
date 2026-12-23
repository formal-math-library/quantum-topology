/-
The discs of a cobordism as discs of its setting.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackEnds

/-!
# Discs of a cobordism

Near an end with a chord of the lower data a disc of a cobordism is a curve for the lower structure,
and near one with a chord of the upper data its image under the cotangent lift is a curve for the
upper structure.  So exponential convergence at the ends is convergence in values, and the discs of
a cobordism are the discs of its setting of compactness.

## Main results

* `KnotContact.Compactness.exists_isDisc_iff_isEndDisc`
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact.Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}

/-- The cylinders of a cobordism in the coordinate of the strip. -/
def cobordismStrip (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) :
    Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → ℂ → Phase :=
  Sum.elim stripCylinder fun i => cotangentLift C.map.symm ∘ stripCylinder i

/-- At the end `σ` of the strip the covectors of the cylinder tend to zero if it is one of the lower
end and to infinity if it is one of the upper end. -/
def IsProper (σ : ℝ) : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool → Prop :=
  Sum.elim (fun i => σ * (chordCylinders _).action i < 0) fun i =>
    0 < σ * (chordCylinders _).action i

section Ends

variable {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {κ a σ R s : ℝ} {f : Phase → ℝ} {A₀ A₁ : Set Phase}
  {l : Filter ℂ} {l' : Filter ℝ} {D : Set ℂ} {u : ℂ → Phase}
  {i : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
    Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool}
  (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
  (h₁ : HasMorseLinkChords K₁ p₁)
  (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
    (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁)

include hJ₀ hJ₁ h₀ h₁ hf

/-- Near its ends a disc of a cobordism is a curve for a cylindrical structure pulled back by a
diffeomorphism of space. -/
theorem exists_pullBack (h : IsEnd a σ l l') (hi : IsProper σ i) :
    ∃ (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (κ' : ℝ) (J : Phase → Phase →L[ℝ] Phase)
      (L : Set Phase) (i' : Chord L × Bool), IsCylindrical J ∧ IsLagrangianCone L ∧
      i'.1.IsNondegenerate ∧ cotangentLift φ ⁻¹' L = conormalCone K₀ ∪ fibreCone p₀ ∧
      cobordismStrip C i = cotangentLift φ.symm ∘ stripCylinder i' ∧
      (cobordismCylinders C κ).map i = cotangentLift φ.symm ∘ (chordCylinders L).map i' ∧
      (cobordismCylinders C κ).action i = κ' * (chordCylinders L).action i' ∧
      ∀ (u : ℂ → Phase) (s : ℝ), 0 < s → (∀ᶠ z in l ⊓ 𝓟 upperHalf, (u z).2 ≠ 0) →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((cobordismCylinders C κ).map i (z - a))))
          (l ⊓ 𝓟 upperHalf) (𝓝 0) → ∀ᶠ z in l ⊓ 𝓟 upperHalf,
            C.acs (u z) = pullBack (cotangentLift φ) J (u z) ∧
              f (u z) = κ' * ‖(cotangentLift φ (u z)).2‖⁻¹ := by
  obtain ⟨r, r', hr, hA⟩ := hf.exists_size
  rcases i with i | i
  · set φ := Diffeomorph.refl 𝓘(ℝ, Space) Space ∞
    have hφ : cotangentLift φ = id := cotangentLift_id
    have hφ' : cotangentLift φ.symm = id := cotangentLift_id
    refine ⟨φ, 1, J₀, _, i, hJ₀, isLagrangianCone_union h₀.notMem, i.1.isNondegenerate_union h₀,
      by rw [hφ]; rfl, by rw [hφ']; rfl, by rw [hφ']; rfl, (one_mul _).symm,
      fun u s hs hu0 hu => ?_⟩
    have h2 := (h.tendsto_norm_snd (i := i) φ hs (by rw [hφ']; exact hu)).2 hi
    filter_upwards [hu0, h2.eventually_le_const hr] with z hz hz'
    rw [hφ, pullBack_id, one_mul]
    exact ⟨hf.lower.1 ((hA _ hz).1 hz'), hf.lower.2 ((hA _ hz).1 hz')⟩
  · refine ⟨C.map, κ, J₁, _, i, hJ₁, isLagrangianCone_union h₁.notMem,
      i.1.isNondegenerate_union h₁, C.preimage_union, rfl, rfl, rfl, fun u s hs hu0 hu => ?_⟩
    filter_upwards [hu0, ((h.tendsto_norm_snd C.map hs hu).1 hi).eventually_ge_atTop r']
      with z hz hz'
    exact ⟨hf.upper.1 ((hA _ hz).2 hz'), hf.upper.2 ((hA _ hz).2 hz')⟩

/-- Exponential convergence of a disc of a cobordism gives convergence in values and of actions. -/
theorem exists_relDist_and_halfAction (h : IsEnd a σ l l') (hi : IsProper σ i) (hD : D ∈ l)
    (hDo : IsOpen D) (hu : ContDiffOn ℝ ∞ u (D ∩ upperHalf))
    (h0 : MapsTo u (D ∩ upperHalf) punctured)
    (hui : IsAsymptoticToCylinder u a σ (cobordismStrip C i)) :
    (∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (u z) (scaleFibre s ((cobordismCylinders C κ).map i (z - a))))
        (l ⊓ 𝓟 upperHalf) (𝓝 0)) ∧
    Tendsto (Target.halfAction ⟨C.acs, f⟩ u a) l' (𝓝 ((cobordismCylinders C κ).action i)) := by
  obtain ⟨φ, κ', J, L, i', -, -, -, -, e1, e2, e3, h1⟩ := exists_pullBack hJ₀ hJ₁ h₀ h₁ hf h hi
  rw [e1] at hui
  have h2 := h.exists_tendsto_relDist φ hui
  obtain ⟨s, hs, h3⟩ := h2
  refine ⟨⟨s, hs, by rwa [e2]⟩, ?_⟩
  rw [e3]
  refine h.tendsto_halfAction φ hD hDo hu h0 ((h1 u s hs ?_ (by rwa [e2])).mono fun z h => h.2) hui
  filter_upwards [mem_inf_of_left hD, mem_inf_of_right (mem_principal_self _)] with z hz hz'
    using h0 ⟨hz, hz'⟩

/-- Convergence in values of a disc of a cobordism is exponential. -/
theorem isAsymptoticToCylinder_strip (h : IsEnd a σ l l') (hi : IsProper σ i) (hD : D ∈ l)
    (hu : IsBoundedCurve ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R upperHalf D u) (hs : 0 < s)
    (hui : Tendsto (fun z => relDist (u z) (scaleFibre s ((cobordismCylinders C κ).map i (z - a))))
      (l ⊓ 𝓟 upperHalf) (𝓝 0)) : IsAsymptoticToCylinder u a σ (cobordismStrip C i) := by
  obtain ⟨φ, κ', J, L, i', hJ, hL, hi', e0, e1, e2, -, h1⟩ :=
    exists_pullBack hJ₀ hJ₁ h₀ h₁ hf h hi
  have h2 := h1 u s hs ?_ hui
  · rw [e1]
    rw [e2] at hui
    rw [← e0] at hu
    exact h.isAsymptoticToCylinder_lift φ hJ hL hi' hs hD hu (h2.mono fun z h => h.1) hui
  · filter_upwards [mem_inf_of_left hD, mem_inf_of_right (mem_principal_self _)] with z hz hz'
      using hu.mapsTo ⟨hz, hz'⟩

end Ends

/-- The cylinders of a cobordism stay in a ball. -/
theorem exists_norm_cobordismCylinders_le (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) :
    ∃ ρ : ℝ, ∀ (κ : ℝ) (i : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool), ∀ z ∈ upperHalf, z ≠ 0 →
        ‖((cobordismCylinders C κ).map i z).1‖ ≤ ρ := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_norm_fst_le K₀ p₀
  obtain ⟨ρ₁, hρ₁⟩ := exists_norm_fst_le K₁ p₁
  obtain ⟨ρ₂, hρ₂⟩ := (isCompact_closedBall (0 : Space) ρ₁).exists_bound_of_continuousOn
    C.map.symm.continuous.continuousOn
  have key : ∀ {L : Set Phase} {ρ : ℝ}, (∀ x ∈ L, ‖x.1‖ ≤ ρ) → ∀ (i : Chord L × Bool),
      ∀ z ∈ upperHalf, z ≠ 0 → ‖((chordCylinders L).map i z).1‖ ≤ ρ := fun hL i z hz hz0 =>
    norm_stripCylinder_le hL i (w := halfLog z) (by
      rw [halfLog_eq_log hz hz0, endStrip, mem_ofPred_eq, Complex.log_im]
      exact ⟨Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩)
  refine ⟨max ρ₀ ρ₂, fun κ i z hz hz0 => ?_⟩
  rcases i with i | i
  · exact (key hρ₀ i z hz hz0).trans (le_max_left _ _)
  · exact (hρ₂ _ (mem_closedBall_zero_iff.2 (key hρ₁ i z hz hz0))).trans (le_max_right _ _)

/-- **Discs of a cobordism** are the discs of its setting. -/
theorem exists_isDisc_iff_isEndDisc (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {κ : ℝ} {f : Phase → ℝ} {A₀ A₁ : Set Phase}
    (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) A₀ A₁) :
    ∃ R₀, ∀ R ≥ R₀, ∀ {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (c : LinkChord K₁ p₁)
      (e : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁), StrictMono x →
      (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder c false)
        (fun j => C.endCylinder (e j)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord c, false))
        (fun j => (e j).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_norm_fst_le K₀ p₀
  obtain ⟨ρ₁, hρ₁⟩ := exists_norm_cobordismCylinders_le C
  obtain ⟨ρ₂, hρ₂⟩ := C.far
  refine ⟨max (max ρ₀ ρ₁) (max ρ₂ 0), fun R hR k x u c e hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  set v : Fin k → Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool := fun j => (e j).elim
    (fun b => .inl (.ofLinkChord b, false)) fun a => .inr (.ofLinkChord a, true) with hv
  set t : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
      Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool := .inr (.ofLinkChord c, false) with ht
  have e1 : C.upperCylinder c false = cobordismStrip C t := rfl
  have e2 : ∀ j, C.endCylinder (e j) = cobordismStrip C (v j) := fun j => by
    simp only [hv]
    cases e j <;> rfl
  have hpt : IsProper 1 t := by
    have := c.length_pos
    change 0 < 1 * c.length
    linarith
  have hpv : ∀ j, IsProper (-1) (v j) := fun j => by
    simp only [hv]
    rcases e j with b | b
    · have := b.length_pos
      change -1 * b.length < 0
      linarith
    · have := b.length_pos
      change 0 < -1 * -b.length
      linarith
  rw [e1, funext e2]
  -- the domain
  set Z := Finset.univ.image x with hZ
  have hZr : range x = Z := by simp [hZ]
  have hZx : ∀ z : ℂ, (∀ b ∈ Z, z ≠ (b : ℂ)) ↔ ∀ i, z ≠ (x i : ℂ) := fun z => by simp [hZ]
  set D : Set ℂ := {z | ∀ b ∈ Z, z ≠ (b : ℂ)} with hDdef
  have hDo : IsOpen D := by
    simpa only [hDdef, ofPred_forall] using isOpen_biInter_finset fun b _ => isOpen_ne
  have hD0 : D ∈ cobounded ℂ :=
    (eventually_all_finset Z).2 fun b _ => eventually_ne_cobounded (b : ℂ)
  have hDj : ∀ j, D ∈ 𝓝[≠] (x j : ℂ) := fun j => (eventually_all_finset Z).2 fun b _ => by
    rcases eq_or_ne (x j) b with rfl | hb
    · exact eventually_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Complex.ofReal_injective.ne hb))
  have hm : ∀ {z : ℂ}, z ∈ D ∩ upperHalf ↔ z ∈ puncturedHalf x := fun {z} =>
    ⟨fun hz => ⟨hz.2, (hZx z).1 hz.1⟩, fun hz => ⟨(hZx z).2 hz.2, hz.1⟩⟩
  refine ⟨fun hu => ?_, fun ⟨_, Z', e', hZ', he', hu⟩ => ?_⟩
  · have hc : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf D u :=
      { isOpen := hDo
        contDiffOn := hu.contDiffOn.mono fun z hz => hm.1 hz
        mapsTo := fun z hz => hu.fibre_ne_zero z (hm.1 hz)
        holomorphic := fun z hz => hu.holomorphic z (hm.1 hz)
        boundary := fun z hz => by
          have hz0 : z = (z.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hz.2)
          rw [hz0]
          exact hu.boundary z.re fun i hi => (hZx z).1 hz.1 i (hz0.trans (congrArg _ hi)) }
    -- near an end the disc stays in a ball
    have hnear : ∀ {a σ s : ℝ} {l : Filter ℂ} {l' : Filter ℝ} {i}, IsEnd a σ l l' →
        Tendsto (fun z => relDist (u z) (scaleFibre s ((cobordismCylinders C κ).map i (z - a))))
          (l ⊓ 𝓟 upperHalf) (𝓝 0) → ∀ ε > 0, ∀ᶠ z in l ⊓ 𝓟 upperHalf, ‖(u z).1‖ ≤ R + ε := by
      intro a σ s l l' i h h1 ε hε
      filter_upwards [h1.eventually_le_const hε, mem_inf_of_left h.eventually_ne,
        mem_inf_of_right (mem_principal_self _)] with z h2 hza hz
      have h3 := hρ₁ κ i (z - a) (by simpa [upperHalf] using hz) (sub_ne_zero.2 hza)
      have h4 : ‖(u z).1 - ((cobordismCylinders C κ).map i (z - a)).1‖ ≤ ε :=
        (le_add_of_nonneg_right (by positivity)).trans h2
      linarith [norm_sub_norm_le (u z).1 ((cobordismCylinders C κ).map i (z - a)).1]
    obtain ⟨⟨s, hs, h1⟩, h2⟩ := exists_relDist_and_halfAction hJ₀ hJ₁ h₀ h₁ hf .infinity hpt hD0 hDo
      hc.contDiffOn hc.mapsTo hu.asymptotic_top
    have h3 := fun j => exists_relDist_and_halfAction hJ₀ hJ₁ h₀ h₁ hf (.point (x j)) (hpv j)
      (hDj j) hDo hc.contDiffOn hc.mapsTo (hu.asymptotic j)
    have he' : ∀ j, Function.extend x v (fun _ => t) (x j) = v j := hx.injective.extend_apply v _
    refine ⟨hx.injective, Z, _, hZr, he', ⟨hc, fun z hz => norm_le_of_standard (T := ⟨C.acs, f⟩)
      hR.2.2 (fun x hx => (hρ₀ x hx).trans hR.1.1)
      (fun x hx hxR v => (hρ₂ x hx (hR.2.1.trans hxR.le)).2 v) hc (hnear .infinity h1)
      (fun b hb => ?_) z hz.2 hz.1⟩, ⟨s, hs, by simpa using h1⟩, h2, fun b hb => ?_, fun b hb => ?_⟩
      <;> obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    · obtain ⟨⟨s, -, h4⟩, -⟩ := h3 j
      exact nhdsNE_inf_upperHalf (x j) ▸ hnear (.point (x j)) h4
    · rw [he', ← nhdsNE_inf_upperHalf]
      exact (h3 j).1
    · rw [he']
      exact (h3 j).2
  · obtain rfl : Z' = Z := Finset.coe_injective (hZ'.symm.trans hZr)
    obtain ⟨s, hs, h1⟩ := hu.top
    refine ⟨hx, hu.contDiffOn.mono fun z hz => hm.2 hz, fun z hz => hu.mapsTo (hm.2 hz),
      fun z hz => hu.holomorphic z (hm.2 hz), fun s hs => hu.boundary ⟨(hZx s).2 fun i h =>
        hs i (Complex.ofReal_injective h), ofReal_mem_frontier_upperHalf s⟩,
      isAsymptoticToCylinder_strip hJ₀ hJ₁ h₀ h₁ hf .infinity hpt hD0 hu.toIsBoundedCurve hs
        (by simpa using h1), fun j => ?_⟩
    obtain ⟨s, hs, h1⟩ := hu.ends (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j))
    rw [he', ← nhdsNE_inf_upperHalf] at h1
    exact isAsymptoticToCylinder_strip hJ₀ hJ₁ h₀ h₁ hf (.point (x j)) (hpv j) (hDj j)
      hu.toIsBoundedCurve hs h1

end KnotContact.Compactness
