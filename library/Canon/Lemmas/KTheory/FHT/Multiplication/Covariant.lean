/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.FHT.Multiplication.Absorption
import Canon.Lemmas.KTheory.FHT.Multiplication.Coherent
import Canon.Lemmas.KTheory.FHT.Multiplication.Obstruction
import Canon.Lemmas.KTheory.SquareIntegrable.Sequences
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# A covariant section for the square of a twisting of a group

For a twisting of a compact simply connected group acting on itself by conjugation, the
comparisons of the exterior square with the pullback along the multiplication, written in local
sections, form a torsor with an action up to phases.  Measurable families of unitary operators
indexed by sequences give a section of it that moves exactly as the group does.

## Main results

* `KTheory.exists_covariant_section`.
-/

open Set MeasureTheory AngleCocycle
open scoped Topology unitInterval

noncomputable section

namespace KTheory

/-- A product of phases and operators on both sides. -/
theorem phase_mul_mul_phase_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a b : UnitAddCircle) (m N m' : unitary (H →L[ℂ] H)) :
    phase a * m * N * (phase b * m') = phase (a + b) * (m * N * m') := by
  rw [mul_phase_mul, phase_add, mul_assoc (phase a) (phase b), mul_phase_mul (phase a)]
  simp only [mul_assoc]

/-- The adjoint of a phase times an operator. -/
theorem star_phase_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
    star (phase a * u) = phase (-a) * star u := by
  have h : star (phase a : unitary (H →L[ℂ] H)) = phase (-a) := by
    refine left_inv_eq_right_inv (Unitary.star_mul_self _) ?_
    rw [← phase_add, add_neg_cancel, phase_zero]
  rw [star_mul, h, mul_phase]

/-- The rearrangement of a square that commutes up to a phase. -/
theorem star_mul_eq_of_mul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {x y z w : unitary (H →L[ℂ] H)} {e : UnitAddCircle}
    (h : x * y = phase e * (z * w)) :
    star z * x = phase e * (w * star y) ∧ star x * z = phase (-e) * (y * star w) := by
  have h' : star z * x = phase e * (w * star y) := by
    have hx : x = phase e * (z * w) * star y := by
      rw [← h, mul_assoc, Unitary.mul_star_self, mul_one]
    rw [hx, mul_assoc, mul_phase_mul, mul_assoc z, ← mul_assoc (star z), Unitary.star_mul_self,
      one_mul]
  refine ⟨h', ?_⟩
  have h'' := congrArg star h'
  rwa [star_mul, star_star, star_phase_mul, star_mul, star_star] at h''

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [SecondCountableTopology K] [TopologicalSpace P] [MulAction G P]

/-- **The covariant section.** -/
theorem exists_covariant_section (τ : CompactOperatorBundle G (Conjugation G) K P) (ν : Measure G)
    [IsProbabilityMeasure ν]
    (θ : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K))
    (hθp : ∀ a b u v, θ (phase a * u, phase b * v) = phase (a + b) * θ (u, v))
    (hθs : ∀ {Y : Type} [TopologicalSpace Y] (u v : Y → unitary (K →L[ℂ] K)) (s : Set Y),
      IsStrongOn u s → IsStrongOn v s → IsStrongOn (fun y => θ (u y, v y)) s) :
    ∃ (ι κ : Type) (U : ι → Set (Conjugation G)) (sc : ι → Conjugation G → P)
      (A : κ → Set (Conjugation G × Conjugation G)) (π : κ → ι × ι × ι)
      (V : κ → Conjugation G × Conjugation G → (ℕ → G × I) → unitary (K →L[ℂ] K))
      (hV : ∀ a x, IsMeasurableFamily (V a x)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContinuousOn (sc i) (U i)) ∧
      (∀ i, ∀ x ∈ U i, τ.proj (sc i x) = x) ∧ (∀ a, IsOpen (A a)) ∧ (∀ z, ∃ a, z ∈ A a) ∧
      (∀ a, ∀ z ∈ A a, z.1 ∈ U (π a).1 ∧ z.2 ∈ U (π a).2.1 ∧
        Conjugation.mulMap.1 z ∈ U (π a).2.2) ∧
      (∀ a, IsStrongOn (fun z => (multiplier (hV a z) :
        unitary (Lp K 2 (sequenceMeasure ν) →L[ℂ] Lp K 2 (sequenceMeasure ν)))) (A a)) ∧
      ∀ a b g z, z ∈ A a → g • z ∈ A b → ∀ r s t : unitary (K →L[ℂ] K),
        τ.act (sc (π b).1 (g • z.1)) r = g • sc (π a).1 z.1 →
        τ.act (sc (π b).2.1 (g • z.2)) s = g • sc (π a).2.1 z.2 →
        τ.act (sc (π b).2.2 (g • Conjugation.mulMap.1 z)) t =
          g • sc (π a).2.2 (Conjugation.mulMap.1 z) →
        ∃ e, ∀ ω, V b (g • z) (translateSequence g ω) = phase e * t * V a z ω * star (θ (r, s)) := by
  classical
  have hcG : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have hscG : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have hlpG : LocallyPathConnectedSpace (Conjugation G) :=
    inferInstanceAs (LocallyPathConnectedSpace G)
  have hsG : SecondCountableTopology (Conjugation G) :=
    inferInstanceAs (SecondCountableTopology G)
  have : SimplyConnectedSpace (Conjugation G × Conjugation G) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  obtain ⟨ι, _, U, sc, u, hU, hUcov, hsc, hscp, hu, hu'⟩ := τ.exists_atlas
  have hc : ∀ i j k x, ∃ e : UnitAddCircle, x ∈ U i ∩ U j ∩ U k →
      u i j x * u j k x = phase e * u i k x := by
    intro i j k x
    by_cases hx : x ∈ U i ∩ U j ∩ U k
    · refine (τ.exists_phase_of_act_eq (p := sc i x) ?_).imp fun e h _ => h
      rw [← τ.act_mul, hu' i j x hx.1, hu' j k x ⟨hx.1.2, hx.2⟩, hu' i k x ⟨hx.1.1, hx.2⟩]
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hc
  have hcc : IsCocycle₂ U c := by
    refine ⟨fun i j k => continuousOn_phase (((hu i j).mono inter_subset_left).mul
      ((hu j k).mono fun x hx => ⟨hx.1.2, hx.2⟩)) ((hu i k).mono fun x hx => ⟨hx.1.1, hx.2⟩)
      (hc i j k), fun a b d e x hx => ?_⟩
    obtain ⟨⟨⟨ha, hb⟩, hd⟩, he⟩ := hx
    have h := mul_assoc (u a b x) (u b d x) (u d e x)
    rw [hc a b d x ⟨⟨ha, hb⟩, hd⟩, mul_assoc, hc a d e x ⟨⟨ha, hd⟩, he⟩,
      hc b d e x ⟨⟨hb, hd⟩, he⟩, mul_phase_mul (u a b x), hc a b e x ⟨⟨ha, hb⟩, he⟩, ← mul_assoc,
      ← phase_add, ← mul_assoc, ← phase_add] at h
    have h' := phase_mul_inj h
    linear_combination (norm := abel) -h'
  obtain ⟨κ, _, A₀, π, β, hA₀, hAcov, hAW, hβ, hβc⟩ :=
    exists_multiplicative_primitive (G := G) (U := U) hU hUcov hcc
  let A : κ → Set (Conjugation G × Conjugation G) := A₀
  have hA : ∀ a, IsOpen (A a) := hA₀
  have hmem : ∀ a, ∀ z ∈ A a, z.1 ∈ U (π a).1 ∧ z.2 ∈ U (π a).2.1 ∧
      Conjugation.mulMap.1 z ∈ U (π a).2.2 := hAW
  let Γ : κ → κ → Conjugation G × Conjugation G → unitary (K →L[ℂ] K) → unitary (K →L[ℂ] K) :=
    fun a b z N => phase (β a b z) * star (u (π a).2.2 (π b).2.2 (Conjugation.mulMap.1 z)) * N *
      θ (u (π a).1 (π b).1 z.1, u (π a).2.1 (π b).2.1 z.2)
  have hΓ : ∀ a b, IsTwoSidedOn (Γ a b) (A a ∩ A b) := fun a b => isTwoSidedOn_of_strong
    (((hu _ _).star.comp Conjugation.mulMap.1.continuous.continuousOn
      fun z hz => ⟨(hmem a z hz.1).2.2, (hmem b z hz.2).2.2⟩).phase_mul (hβ a b))
    (hθs _ _ _ ((hu _ _).comp continuous_fst.continuousOn
        fun z hz => ⟨(hmem a z hz.1).1, (hmem b z hz.2).1⟩)
      ((hu _ _).comp continuous_snd.continuousOn
        fun z hz => ⟨(hmem a z hz.1).2.1, (hmem b z hz.2).2.1⟩)) fun z _ N => rfl
  have hΓc : ∀ a b d, ∀ z ∈ A a ∩ A b ∩ A d, ∀ N, Γ b d z (Γ a b z N) = Γ a d z N := by
    intro a b d z hz N
    obtain ⟨⟨ha, hb⟩, hd⟩ := hz
    have h₁ := hc (π a).1 (π b).1 (π d).1 z.1 ⟨⟨(hmem a z ha).1, (hmem b z hb).1⟩, (hmem d z hd).1⟩
    have h₂ := hc (π a).2.1 (π b).2.1 (π d).2.1 z.2
      ⟨⟨(hmem a z ha).2.1, (hmem b z hb).2.1⟩, (hmem d z hd).2.1⟩
    have h₃ := hc (π a).2.2 (π b).2.2 (π d).2.2 (Conjugation.mulMap.1 z)
      ⟨⟨(hmem a z ha).2.2, (hmem b z hb).2.2⟩, (hmem d z hd).2.2⟩
    calc Γ b d z (Γ a b z N)
        = phase (β b d z) * (phase (β a b z) *
            (star (u (π a).2.2 (π b).2.2 (Conjugation.mulMap.1 z) *
              u (π b).2.2 (π d).2.2 (Conjugation.mulMap.1 z)) * N *
            θ (u (π a).1 (π b).1 z.1 * u (π b).1 (π d).1 z.1,
              u (π a).2.1 (π b).2.1 z.2 * u (π b).2.1 (π d).2.1 z.2))) := by
          rw [← Prod.mk_mul_mk, map_mul, star_mul]
          simp only [Γ, mul_assoc]
          rw [mul_phase_mul (star _)]
      _ = _ := by
          rw [h₁, h₂, h₃, hθp, star_phase_mul, phase_mul_mul_phase_mul, ← mul_assoc, ← mul_assoc,
            ← phase_add, ← phase_add]
          simp only [Γ, mul_assoc]
          congr 2
          have hcb := hβc a b d z ⟨⟨ha, hb⟩, hd⟩
          rw [← hcb]
          change _ = β a b z + β b d z + (c _ _ _ z.1 + c _ _ _ z.2 -
            c _ _ _ (Conjugation.mulMap.1 z))
          abel
  have hid : ∀ a, ∀ z ∈ A a, ∀ N, Γ a a z N = N := fun a z hz N =>
    (hΓ a a).injective ⟨hz, hz⟩ (hΓc a a a z ⟨⟨hz, hz⟩, hz⟩ N)
  have hω : ∀ i j (g : G) (x : Conjugation G), ∃ r : unitary (K →L[ℂ] K), x ∈ U i → g • x ∈ U j →
      τ.act (sc j (g • x)) r = g • sc i x := by
    intro i j g x
    by_cases h : x ∈ U i ∧ g • x ∈ U j
    · refine (τ.exists_act_eq _ (g • sc i x) ?_).imp fun r hr _ _ => hr
      rw [hscp j _ h.2, τ.proj_smul, hscp i x h.1]
    · exact ⟨1, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose ω hω using hω
  have hlift : ∀ i j (z : G × Conjugation G), z.2 ∈ U i → z.1 • z.2 ∈ U j → ∃ O, IsOpen O ∧ z ∈ O ∧
      (∀ y ∈ O, y.2 ∈ U i ∧ y.1 • y.2 ∈ U j) ∧ ∃ r, IsStrongOn r O ∧
        ∀ y ∈ O, ∃ e, ω i j y.1 y.2 = phase e * r y := by
    intro i j z hi hj
    let s : Set (G × Conjugation G) := {y | y.2 ∈ U i ∧ y.1 • y.2 ∈ U j}
    obtain ⟨O, hO, hzO, hOs, r, hr, hr'⟩ := τ.exists_act_lift_near
      (f := fun y : G × Conjugation G => y.1 • sc i y.2) (g := fun y => sc j (y.1 • y.2)) (s := s)
      (((hU i).preimage continuous_snd).inter ((hU j).preimage continuous_smul))
      (τ.continuous_smul.comp_continuousOn (continuousOn_fst.prodMk
        ((hsc i).comp continuousOn_snd fun y hy => hy.1)))
      ((hsc j).comp continuous_smul.continuousOn fun y hy => hy.2)
      (fun y hy => by rw [τ.proj_smul, hscp i _ hy.1, hscp j _ hy.2]) (y₀ := z) ⟨hi, hj⟩
    exact ⟨O, hO, hzO, hOs, r, hr, fun y hy => τ.exists_phase_of_act_eq
      ((hω i j y.1 y.2 (hOs hy).1 (hOs hy).2).trans (hr' y hy).symm)⟩
  have hmove : ∀ i i' j j' (g : G) (x : Conjugation G), x ∈ U i → x ∈ U i' → g • x ∈ U j → g • x ∈ U j' →
      ∃ e, ω i j g x * u i i' x = phase e * (u j j' (g • x) * ω i' j' g x) := by
    intro i i' j j' g x hi hi' hj hj'
    refine τ.exists_phase_of_act_eq (p := sc j (g • x)) ?_
    rw [← τ.act_mul, ← τ.act_mul, hω i j g x hi hj, ← τ.smul_act, hu' i i' x ⟨hi, hi'⟩,
      hu' j j' _ ⟨hj, hj'⟩, hω i' j' g x hi' hj']
  have hchain : ∀ i j k (g h : G) (x : Conjugation G), x ∈ U i → h • x ∈ U j → g • h • x ∈ U k →
      ∃ e, ω j k g (h • x) * ω i j h x = phase e * ω i k (g * h) x := by
    intro i j k g h x hi hj hk
    refine τ.exists_phase_of_act_eq (p := sc k (g • h • x)) ?_
    rw [← τ.act_mul, hω j k g _ hj hk, ← τ.smul_act, hω i j h x hi hj]
    have := hω i k (g * h) x hi (by rwa [mul_smul])
    rw [mul_smul, mul_smul] at this
    exact this.symm
  let Φ : κ → κ → G × (Conjugation G × Conjugation G) → unitary (K →L[ℂ] K) →
      unitary (K →L[ℂ] K) := fun a b y N =>
    ω (π a).2.2 (π b).2.2 y.1 (Conjugation.mulMap.1 y.2) * N *
      star (θ (ω (π a).1 (π b).1 y.1 y.2.1, ω (π a).2.1 (π b).2.1 y.1 y.2.2))
  have hprod : ∀ (g : G) z, g • Conjugation.mulMap.1 z = Conjugation.mulMap.1 (g • z) :=
    fun g z => (Conjugation.mulMap.2 g z).symm
  have hline : HasTrivialLineBundles (G × (Conjugation G × Conjugation G)) :=
    (hasTrivialLineBundles_group.prod (HasTrivialLineBundles.prod (Y := G) (V := G)
      hasTrivialLineBundles_group hasTrivialLineBundles_group) : HasTrivialLineBundles (G × (G × G)))
  obtain ⟨Ψ, hΨ, hΨΓ, hΨc, hΨΦ⟩ := exists_coherent_action (X := Conjugation G × Conjugation G)
    hline
    (x₀ := (Conjugation.mk (1 : G), Conjugation.mk (1 : G)))
    (fun g => Prod.ext (Conjugation.smul_one_mk g) (Conjugation.smul_one_mk g))
    hA hAcov hΓ hΓc (Φ := Φ)
    (fun a b y ha hb => by
      obtain ⟨O₁, hO₁, hy₁, -, r, hr, hr'⟩ :=
        hlift (π a).1 (π b).1 (y.1, y.2.1) (hmem a _ ha).1 (hmem b _ hb).1
      obtain ⟨O₂, hO₂, hy₂, -, s, hs, hs'⟩ :=
        hlift (π a).2.1 (π b).2.1 (y.1, y.2.2) (hmem a _ ha).2.1 (hmem b _ hb).2.1
      obtain ⟨O₃, hO₃, hy₃, -, t, ht, ht'⟩ :=
        hlift (π a).2.2 (π b).2.2 (y.1, Conjugation.mulMap.1 y.2) (hmem a _ ha).2.2
          (by rw [hprod]; exact (hmem b _ hb).2.2)
      have hc₃ : Continuous fun z : G × (Conjugation G × Conjugation G) =>
          (z.1, Conjugation.mulMap.1 z.2) :=
        continuous_fst.prodMk (Conjugation.mulMap.1.continuous.comp continuous_snd)
      have hc₁ : Continuous fun z : G × (Conjugation G × Conjugation G) => (z.1, z.2.1) :=
        continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hc₂ : Continuous fun z : G × (Conjugation G × Conjugation G) => (z.1, z.2.2) :=
        continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      let O : Set (G × (Conjugation G × Conjugation G)) :=
        ((fun z => (z.1, z.2.1)) ⁻¹' O₁ ∩ (fun z => (z.1, z.2.2)) ⁻¹' O₂ ∩
          (fun z => (z.1, Conjugation.mulMap.1 z.2)) ⁻¹' O₃) ∩
        (Prod.snd ⁻¹' A a ∩ (fun z => z.1 • z.2) ⁻¹' A b)
      refine ⟨O, (((hO₁.preimage hc₁).inter (hO₂.preimage hc₂)).inter (hO₃.preimage hc₃)).inter
        (((hA a).preimage continuous_snd).inter ((hA b).preimage continuous_smul)),
        ⟨⟨⟨hy₁, hy₂⟩, hy₃⟩, ha, hb⟩, fun z hz => hz.2,
        fun z N => t (z.1, Conjugation.mulMap.1 z.2) * N *
          star (θ (r (z.1, z.2.1), s (z.1, z.2.2))),
        isTwoSidedOn_of_strong (ht.comp hc₃.continuousOn fun z hz => hz.1.2)
          (hθs _ _ _ (hr.comp hc₁.continuousOn fun z hz => hz.1.1.1)
            (hs.comp hc₂.continuousOn fun z hz => hz.1.1.2)).star fun z _ N => rfl,
        fun z hz => ?_⟩
      obtain ⟨e₁, h₁⟩ := hr' _ hz.1.1.1
      obtain ⟨e₂, h₂⟩ := hs' _ hz.1.1.2
      obtain ⟨e₃, h₃⟩ := ht' _ hz.1.2
      refine ⟨e₃ + -(e₁ + e₂), fun N => ?_⟩
      simp only [Φ] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, h₃, hθp, star_phase_mul, phase_mul_mul_phase_mul])
    (fun a a' b b' g z ha ha' hb hb' => by
      obtain ⟨e₁, h₁⟩ := hmove (π a).1 (π a').1 (π b).1 (π b').1 g z.1 (hmem a _ ha).1
        (hmem a' _ ha').1 (hmem b _ hb).1 (hmem b' _ hb').1
      obtain ⟨e₂, h₂⟩ := hmove (π a).2.1 (π a').2.1 (π b).2.1 (π b').2.1 g z.2 (hmem a _ ha).2.1
        (hmem a' _ ha').2.1 (hmem b _ hb).2.1 (hmem b' _ hb').2.1
      obtain ⟨e₃, h₃⟩ := hmove (π a).2.2 (π a').2.2 (π b).2.2 (π b').2.2 g
        (Conjugation.mulMap.1 z) (hmem a _ ha).2.2 (hmem a' _ ha').2.2
        (by rw [hprod]; exact (hmem b _ hb).2.2) (by rw [hprod]; exact (hmem b' _ hb').2.2)
      have hθm : θ (ω (π a).1 (π b).1 g z.1, ω (π a).2.1 (π b).2.1 g z.2) *
          θ (u (π a).1 (π a').1 z.1, u (π a).2.1 (π a').2.1 z.2) =
          phase (e₁ + e₂) * (θ (u (π b).1 (π b').1 (g • z.1), u (π b).2.1 (π b').2.1 (g • z.2)) *
            θ (ω (π a').1 (π b').1 g z.1, ω (π a').2.1 (π b').2.1 g z.2)) := by
        rw [← map_mul, Prod.mk_mul_mk, h₁, h₂, hθp, ← Prod.mk_mul_mk, map_mul]
      have hk := (star_mul_eq_of_mul_eq h₃).1
      have hij := (star_mul_eq_of_mul_eq hθm).2
      refine ⟨β b b' (g • z) + (e₃ + -(e₁ + e₂)) + -β a a' z, fun N => ?_⟩
      simp only [Γ, Φ, Prod.smul_fst, Prod.smul_snd]
      rw [← hprod]
      calc phase (β b b' (g • z)) * star (u (π b).2.2 (π b').2.2 (g • Conjugation.mulMap.1 z)) *
            (ω (π a).2.2 (π b).2.2 g (Conjugation.mulMap.1 z) * N *
              star (θ (ω (π a).1 (π b).1 g z.1, ω (π a).2.1 (π b).2.1 g z.2))) *
            θ (u (π b).1 (π b').1 (g • z.1), u (π b).2.1 (π b').2.1 (g • z.2))
          = phase (β b b' (g • z)) *
            ((star (u (π b).2.2 (π b').2.2 (g • Conjugation.mulMap.1 z)) *
              ω (π a).2.2 (π b).2.2 g (Conjugation.mulMap.1 z)) * N *
            (star (θ (ω (π a).1 (π b).1 g z.1, ω (π a).2.1 (π b).2.1 g z.2)) *
              θ (u (π b).1 (π b').1 (g • z.1), u (π b).2.1 (π b').2.1 (g • z.2)))) := by
            simp only [mul_assoc]
        _ = _ := by
            rw [hk, hij, phase_mul_mul_phase_mul,
              mul_assoc (phase (β a a' z)) _ N, mul_assoc (phase (β a a' z)) _ _,
              mul_phase_mul (ω _ _ g (Conjugation.mulMap.1 z)),
              mul_assoc (phase (β a a' z)), ← mul_assoc, ← phase_add,
              ← mul_assoc (phase (β b b' (g • z) + _ + _)), ← phase_add, neg_add_cancel_right]
            simp only [mul_assoc])
    (fun a b d g h z ha hb hd => by
      obtain ⟨e₁, h₁⟩ := hchain (π a).1 (π b).1 (π d).1 g h z.1 (hmem a _ ha).1 (hmem b _ hb).1
        (hmem d _ hd).1
      obtain ⟨e₂, h₂⟩ := hchain (π a).2.1 (π b).2.1 (π d).2.1 g h z.2 (hmem a _ ha).2.1
        (hmem b _ hb).2.1 (hmem d _ hd).2.1
      obtain ⟨e₃, h₃⟩ := hchain (π a).2.2 (π b).2.2 (π d).2.2 g h (Conjugation.mulMap.1 z)
        (hmem a _ ha).2.2 (by rw [hprod]; exact (hmem b _ hb).2.2)
        (by rw [hprod, hprod]; exact (hmem d _ hd).2.2)
      refine ⟨e₃ + -(e₁ + e₂), fun N => ?_⟩
      simp only [Φ, Prod.smul_fst, Prod.smul_snd]
      rw [← hprod, ← phase_mul_mul_phase_mul, ← h₃, ← star_phase_mul, ← hθp, ← h₁, ← h₂,
        ← Prod.mk_mul_mk, map_mul, star_mul]
      simp only [mul_assoc])
  borelize (Conjugation G × Conjugation G)
  obtain ⟨V, hV, hVs, -, hVg⟩ := exists_absorbing_section (H := K) ν hA hAcov hid hΨ hΨΓ hΨc
  refine ⟨ι, κ, U, sc, A, π, V, hV, hU, hsc, hscp, hA, hAcov, hmem, hVs,
    fun a b g z ha hb r s t hr hs ht => ?_⟩
  obtain ⟨e, he⟩ := hΨΦ a b g z ha hb
  obtain ⟨e₁, h₁⟩ := τ.exists_phase_of_act_eq
    ((hω (π a).1 (π b).1 g z.1 (hmem a _ ha).1 (hmem b _ hb).1).trans hr.symm)
  obtain ⟨e₂, h₂⟩ := τ.exists_phase_of_act_eq
    ((hω (π a).2.1 (π b).2.1 g z.2 (hmem a _ ha).2.1 (hmem b _ hb).2.1).trans hs.symm)
  obtain ⟨e₃, h₃⟩ := τ.exists_phase_of_act_eq
    ((hω (π a).2.2 (π b).2.2 g (Conjugation.mulMap.1 z) (hmem a _ ha).2.2
      (by rw [hprod]; exact (hmem b _ hb).2.2)).trans ht.symm)
  refine ⟨e + (e₃ + -(e₁ + e₂)), fun w => ?_⟩
  refine (hVg a b g z ha hb w).trans ?_
  rw [he]
  simp only [Φ]
  rw [h₁, h₂, h₃, hθp, star_phase_mul, phase_mul_mul_phase_mul, ← mul_assoc, ← phase_add]
  simp only [mul_assoc]

end KTheory
