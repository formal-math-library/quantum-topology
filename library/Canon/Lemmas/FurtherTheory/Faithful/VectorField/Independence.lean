/-
Independence of the values of one-forms at the partners of a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GeneralPoint
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Parity
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.SerreDuality
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Independence at the partners of a point

Most points `x` of a closed surface with a deck transformation have finitely many partners, and the
values of the holomorphic one-forms with given phases at these points are independent.

## Main definitions

* `FurtherTheory.Faithful.phaseForms`: the holomorphic one-forms with given phases.

## Main results

* `FurtherTheory.Faithful.exists_mem_phaseForms_ne_zero`: they are not all zero.
* `FurtherTheory.Faithful.IsDeck.exists_countable`: independence at the partners of a point.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {φ : Γ ≃* Γ} {t : SL(2, ℝ)} {η : ℂ}
  {ω₀ ω₁ : differentials ι} {F : Γ →* Circle} {D : ℂ → ℤ} {f : ℂ → ℂ} {x y : ℂ}

/-- The half-plane is not countable. -/
theorem exists_notMem_of_countable {B : Set ℂ} (hB : B.Countable) :
    ∃ z ∈ upperHalfPlaneSet, z ∉ B :=
  (hB.dense_compl ℝ).inter_open_nonempty _ isOpen_upperHalfPlaneSet ⟨I, by simp [upperHalfPlaneSet]⟩

/-- The holomorphic one-forms that the group multiplies with the phases `F`, zero elsewhere. -/
def phaseForms (ι : Γ →* SL(2, ℝ)) (F : Γ →* Circle) : Set (ℂ → ℂ) :=
  {ψ | DifferentiableOn ℂ ψ upperHalfPlaneSet ∧ (∀ γ, ∀ z ∈ upperHalfPlaneSet,
    ψ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * ψ z) ∧ ∀ z ∉ upperHalfPlaneSet, ψ z = 0}

/-- A one-form on the half-plane with phases `F`, extended by zero. -/
theorem indicator_mem_phaseForms {ψ : ℂ → ℂ} (h : DifferentiableOn ℂ ψ upperHalfPlaneSet)
    (h' : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ψ (moebius (ι γ) z) * deriv (moebius (ι γ)) z = F γ * ψ z) :
    upperHalfPlaneSet.indicator ψ ∈ phaseForms ι F :=
  ⟨h.congr fun _ hz => indicator_of_mem hz _, fun γ z hz => by
    simp [hz, moebius_mem (ι γ) hz, h' γ z hz], fun _ hz => indicator_of_notMem hz _⟩

/-- **Forms with phases exist**: the holomorphic one-forms with phases `F ≠ 1` are not all zero. -/
theorem exists_mem_phaseForms_ne_zero [Countable Γ] (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hgen : {z ∈ upperHalfPlaneSet | ¬IsGeneral t ω₀ ω₁ z}.Countable) (hF : F ≠ 1) :
    ∃ ψ ∈ phaseForms ι F, ∃ z ∈ upperHalfPlaneSet, ψ z ≠ 0 := by
  by_contra! hn
  have n := fun p z => orbitDivisor_nonneg (ι := ι) p z
  have key : ∀ x ∈ upperHalfPlaneSet, ∃ p ∈ upperHalfPlaneSet,
      HasMultiplier ι (orbitDivisor ι p - orbitDivisor ι x) F⁻¹ := fun x hx => by
    obtain ⟨D, f, hf, h1, h2⟩ := exists_isMultiplicative_of_eq_zero h hx (hfree · x hx)
      fun ψ h1 h2 => by simpa [hx] using hn _ (indicator_mem_phaseForms h1 h2) x hx
    obtain ⟨p, hp, hD⟩ := HasMultiplier.exists_eq_sub h hfree ⟨f, hf⟩ hx (by omega) h2
    exact ⟨p, hp, HasMultiplier.congr ⟨f, hf⟩ hD⟩
  have hpx : ∀ x ∈ upperHalfPlaneSet, ∀ p ∈ upperHalfPlaneSet,
      HasMultiplier ι (orbitDivisor ι p - orbitDivisor ι x) F⁻¹ → ¬∃ γ, moebius (ι γ) p = x :=
    fun x hx p hp ⟨f, hf⟩ hs => hF (inv_eq_one.1 (hf.eq_zero_of_nonneg h fun z _ => by
      simp [orbitDivisor_congr hp hx hs]).1)
  obtain ⟨x, hx, hxB⟩ := exists_notMem_of_countable hgen
  obtain ⟨y, hy, hyB⟩ := exists_notMem_of_countable
    (hgen.union (countable_setOf_exists_moebius ι x))
  obtain ⟨z, hz, hzB⟩ := exists_notMem_of_countable
    ((countable_setOf_exists_moebius ι x).union (countable_setOf_exists_moebius ι y))
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hxB hyB hzB
  obtain ⟨p, hp, hpF⟩ := key x hx
  obtain ⟨q, hq, hqF⟩ := key y hy
  obtain ⟨r, hr, hrF⟩ := key z hz
  obtain ⟨ω, hω⟩ := (hxB hx).exists_eq_one
  have main : ∀ y ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = y) → ∀ q ∈ upperHalfPlaneSet,
      HasMultiplier ι (orbitDivisor ι q - orbitDivisor ι y) F⁻¹ →
      (¬∃ γ, moebius (ι γ) x = q) ∧ ∃ D f, IsMultiplicative ι 1 D f ∧ D x = -1 ∧
        ∀ w ∈ upperHalfPlaneSet, 0 ≤ D w + orbitDivisor ι x w + orbitDivisor ι q w :=
    fun y hy hxy q hq hqF => by
    obtain ⟨f, hf⟩ := hpF.mul hqF.inv
    rw [mul_inv_cancel] at hf
    have h1 : ¬∃ γ, moebius (ι γ) y = x := fun hs => hxy (exists_moebius_symm hy hs)
    have h2 : ¬∃ γ, moebius (ι γ) x = q := fun hs => by
      refine hf.ne_neg_two h hx (hfree · x hx) hω (fun w hw hwx => ?_) ?_
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ← orbitDivisor_congr hx hq hs,
          orbitDivisor_of_notMem hwx]
        linarith [n p w, n y w]
      · simp [← orbitDivisor_congr hx hq hs, orbitDivisor_self hx, orbitDivisor_of_notMem h1,
          orbitDivisor_of_notMem (hpx x hx p hp hpF)]
    refine ⟨h2, _, f, hf, ?_, fun w hw => ?_⟩
    · simp [orbitDivisor_self hx, orbitDivisor_of_notMem h1, orbitDivisor_of_notMem
        (hpx x hx p hp hpF), orbitDivisor_of_notMem fun hs => h2 (exists_moebius_symm hq hs)]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      linarith [n p w, n y w]
  obtain ⟨h1, D, f, hf, h2, h3⟩ := main y hy hyB.2 q hq hqF
  obtain ⟨h1', D', f', hf', h2', h3'⟩ := main z hz hzB.1 r hr hrF
  have hqr := exists_moebius_of_isMultiplicative h hx hq hr (hfree · x hx) hω hf hf' h2 h2' h3 h3'
    h1 h1'
  obtain ⟨g, hg⟩ := hqF.mul hrF.inv
  rw [mul_inv_cancel] at hg
  refine hg.ne_neg_one h hy (hfree · y hy) (hyB.1 hy).left (fun w hw hwy => ?_) ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, orbitDivisor_congr hq hr hqr,
      orbitDivisor_of_notMem hwy]
    linarith [n z w]
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, orbitDivisor_congr hq hr hqr,
      orbitDivisor_self hy, orbitDivisor_of_notMem fun hs => hzB.2 (exists_moebius_symm hz hs)]
    ring

/-- Few general points `x` have given phases of the divisor `t x - x`. -/
theorem IsDeck.countable_setOf_hasMultiplier [Countable Γ] (ht : IsDeck ι φ t)
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (F : Γ →* Circle) :
    {x | IsGeneral t ω₀ ω₁ x ∧
      HasMultiplier ι (orbitDivisor ι (moebius t x) - orbitDivisor ι x) F}.Countable := by
  set S := {x | IsGeneral t ω₀ ω₁ x ∧
    HasMultiplier ι (orbitDivisor ι (moebius t x) - orbitDivisor ι x) F} with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx, hxF⟩
  · exact h0 ▸ countable_empty
  have hxU := hx.mem
  obtain ⟨ω, hω⟩ := hx.exists_eq_one
  set O := {z | ∃ γ, moebius (ι γ) x = z} with hO
  have hOc : O.Countable := countable_setOf_exists_moebius ι x
  have hB := hOc.union (countable_setOf_moebius_mem hOc t)
  have key : ∀ z ∈ S, z ∉ O ∪ {z ∈ upperHalfPlaneSet | moebius t z ∈ O} →
      z ∈ upperHalfPlaneSet ∧ (¬∃ γ, moebius (ι γ) x = moebius t z) ∧
      ∃ D f, IsMultiplicative ι 1 D f ∧ D x = -1 ∧ ∀ w ∈ upperHalfPlaneSet,
        0 ≤ D w + orbitDivisor ι x w + orbitDivisor ι (moebius t z) w := fun z ⟨hz, hzF⟩ hzB => by
    obtain ⟨f, hf⟩ := hxF.mul hzF.inv
    rw [mul_inv_cancel] at hf
    have z1 : ¬∃ γ, moebius (ι γ) z = x := fun hs => hzB (Or.inl (exists_moebius_symm hz.mem hs))
    have z2 : ¬∃ γ, moebius (ι γ) x = moebius t z := fun hs => hzB (Or.inr ⟨hz.mem, hs⟩)
    refine ⟨hz.mem, z2, _, f, hf, ?_, fun w _ => ?_⟩
    · simp [orbitDivisor_self hxU, orbitDivisor_of_notMem z1,
        orbitDivisor_of_notMem fun hs => z2 (exists_moebius_symm (moebius_mem t hz.mem) hs),
        orbitDivisor_of_notMem fun hs => ht.not_exists x hxU
          (exists_moebius_symm (moebius_mem t hxU) hs)]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      linarith [orbitDivisor_nonneg (ι := ι) (moebius t x) w, orbitDivisor_nonneg (ι := ι) z w]
  by_cases hSB : S ⊆ O ∪ {z ∈ upperHalfPlaneSet | moebius t z ∈ O}
  · exact hB.mono hSB
  obtain ⟨y, hy, hyB⟩ := not_subset.1 hSB
  obtain ⟨y1, y2, D, f, hf, h1, h2⟩ := key y hy hyB
  refine (hB.union (countable_setOf_moebius_mem
    (countable_setOf_exists_moebius ι (moebius t y)) t)).mono fun z hz => ?_
  by_cases hzB : z ∈ O ∪ {z ∈ upperHalfPlaneSet | moebius t z ∈ O}
  · exact Or.inl hzB
  obtain ⟨z1, z2, D', f', hf', h1', h2'⟩ := key z hz hzB
  exact Or.inr ⟨z1, exists_moebius_of_isMultiplicative h hxU (moebius_mem t y1) (moebius_mem t z1)
    (hfree · x hxU) hω hf hf' h1 h1' h2 h2' y2 z2⟩

/-- Few general points have a given point of another orbit as a partner. -/
theorem IsDeck.countable_setOf_isPartner (ht : IsDeck ι φ t) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hη : η ≠ 1)
    (hy : y ∈ upperHalfPlaneSet) :
    {x | IsGeneral t ω₀ ω₁ x ∧ (¬∃ γ, moebius (ι γ) x = y) ∧ IsPartner ι t x y}.Countable := by
  set S := {x | IsGeneral t ω₀ ω₁ x ∧ (¬∃ γ, moebius (ι γ) x = y) ∧ IsPartner ι t x y} with hS
  have key : ∀ x ∈ S, ω₀.1 y ≠ 0 ∧ ω₁.1 y ≠ 0 ∧ ω₀.1 x * ω₁.1 y = η * (ω₁.1 x * ω₀.1 y) ∧
      η ^ 2 = 1 := fun x hx => (ht.relation h hfree h₀ h₁ hx.1 hy hx.2.1 hx.2.2).2
  rcases S.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact h0 ▸ countable_empty
  obtain ⟨k0, k1, k2, k3⟩ := key x hx
  have hxU := hx.1.mem
  have hg : AnalyticOnNhd ℂ (fun z => ω₀.1 z * ω₁.1 y - η * (ω₁.1 z * ω₀.1 y)) upperHalfPlaneSet :=
    fun z hz => ((analyticAt_differentials ω₀ hz).mul analyticAt_const).sub
      (analyticAt_const.mul ((analyticAt_differentials ω₁ hz).mul analyticAt_const))
  refine (countable_setOf_eq_zero hg (moebius_mem t hxU) fun h0 => hη ?_).mono fun z hz => by
    exact ⟨hz.1.mem, sub_eq_zero.2 (key z hz).2.2.1⟩
  refine mul_right_cancel₀ (mul_ne_zero hx.1.right k0) ?_
  linear_combination deriv (moebius t) x * h0 - k2 - ω₁.1 y * h₀ x hxU + η * ω₀.1 y * h₁ x hxU +
    ω₁.1 x * ω₀.1 y * k3

/-- The partners of a general point outside its orbit are one point of the surface. -/
theorem IsDeck.exists_moebius_of_isPartner (ht : IsDeck ι φ t) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hx : IsGeneral t ω₀ ω₁ x)
    (hy : y ∈ upperHalfPlaneSet) (hxy : ¬∃ γ, moebius (ι γ) x = y) (hxy' : IsPartner ι t x y)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) (hxw : ¬∃ γ, moebius (ι γ) x = w)
    (hxw' : IsPartner ι t x w) : ∃ γ, moebius (ι γ) y = w := by
  have hxU := hx.mem
  have hTx := moebius_mem t hxU
  obtain ⟨ω, hω⟩ := hx.exists_moebius_eq_one
  have key : ∀ y ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = y) → IsPartner ι t x y →
      (¬∃ γ, moebius (ι γ) (moebius t x) = y) ∧ ∃ D f, IsMultiplicative ι 1 D f ∧
        D (moebius t x) = -1 ∧ ∀ z ∈ upperHalfPlaneSet,
          0 ≤ D z + orbitDivisor ι (moebius t x) z + orbitDivisor ι y z :=
    fun y hy hxy ⟨f, hf⟩ => by
    have f1 := (ht.relation h hfree h₀ h₁ hx hy hxy ⟨f, hf⟩).1
    refine ⟨f1, _, f, hf, ?_, fun z _ => ?_⟩
    · simp [orbitDivisor_self hTx, orbitDivisor_of_notMem (ht.not_exists x hxU),
        orbitDivisor_of_notMem fun hs => f1 (exists_moebius_symm hy hs),
        orbitDivisor_of_notMem fun hs => hxy ((ht.exists_moebius_iff hxU hy).1
          (exists_moebius_symm (moebius_mem t hy) hs))]
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith [orbitDivisor_nonneg (ι := ι) x z, orbitDivisor_nonneg (ι := ι) (moebius t y) z]
  obtain ⟨f1, D, f, hf, h1, h2⟩ := key y hy hxy hxy'
  obtain ⟨f1', D', f', hf', h1', h2'⟩ := key w hw hxw hxw'
  exact exists_moebius_of_isMultiplicative h hTx hy hw (hfree · _ hTx) hω hf hf' h1 h1' h2 h2' f1
    f1'

/-- **Independence at the partners of a point.**  Most points `x` have finitely many partners up to
the group, and the values of the one-forms with phases `F` at them are independent. -/
theorem IsDeck.exists_countable [Countable Γ] (ht : IsDeck ι φ t) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hη : η ≠ 1) (h0 : ω₀ ≠ 0)
    (h1 : ω₁ ≠ 0) (hF : F ≠ 1)
    (hF2 : η ^ 2 = 1 → ∃ τ a, t * t = ι τ ∧ F τ = 1 ∧ (∀ γ, F γ * F (φ γ) = 1) ∧
      (∀ ψ : Γ →* Circle, ψ (φ a) = ψ a) ∧ F a ≠ 1) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ x ∈ upperHalfPlaneSet, x ∉ B → ∀ R : Set ℂ, x ∈ R →
      (∀ y ∈ R, y ∈ upperHalfPlaneSet ∧ IsPartner ι t x y) →
      ∃ S : Finset ℂ, ↑S ⊆ R ∧ (∀ y ∈ R, ∃ z ∈ S, ∃ γ, moebius (ι γ) z = y) ∧
        ∀ c : ℂ → ℂ, (∀ ψ ∈ phaseForms ι F, ∑ z ∈ S, c z * ψ z = 0) → ∀ z ∈ S, c z = 0 := by
  classical
  have hgen := countable_setOf_not_isGeneral (linearIndependent_of_isEigenform h₀ h₁ hη h0 h1) t
  obtain ⟨ψ₀, hψ₀, z₀, hz₀, hψz₀⟩ := exists_mem_phaseForms_ne_zero h hfree hgen hF
  have hZ := countable_setOf_eq_zero (hψ₀.1.analyticOnNhd isOpen_upperHalfPlaneSet) hz₀ hψz₀
  have hB1 := hZ.biUnion fun y hy => ht.countable_setOf_isPartner h hfree h₀ h₁ hη hy.1
  have hB2 := ht.countable_setOf_hasMultiplier (ω₀ := ω₀) (ω₁ := ω₁) h hfree F⁻¹
  refine ⟨_, ((hgen.union hZ).union hB1).union hB2, fun x hx hxB R hxR hR => ?_⟩
  have hg : IsGeneral t ω₀ ω₁ x := by_contra fun hn => hxB (Or.inl (Or.inl (Or.inl ⟨hx, hn⟩)))
  have hψx : ψ₀ x ≠ 0 := fun hs => hxB (Or.inl (Or.inl (Or.inr ⟨hx, hs⟩)))
  have hxx : ∃ γ, moebius (ι γ) x = x := ⟨1, by rw [map_one, moebius_one hx]⟩
  by_cases hy : ∃ y ∈ R, ¬∃ γ, moebius (ι γ) x = y
  · obtain ⟨y, hyR, hxy⟩ := hy
    obtain ⟨hyU, hp⟩ := hR y hyR
    have hne : x ≠ y := fun e => hxy (e ▸ hxx)
    have hψy : ψ₀ y ≠ 0 := fun hs => hxB (Or.inl (Or.inr (mem_biUnion ⟨hyU, hs⟩ ⟨hg, hxy, hp⟩)))
    refine ⟨{x, y}, by simp [insert_subset_iff, hxR, hyR], fun w hw => ?_, fun c hc => ?_⟩
    · by_cases hxw : ∃ γ, moebius (ι γ) x = w
      · exact ⟨x, by simp, hxw⟩
      · exact ⟨y, by simp, ht.exists_moebius_of_isPartner h hfree h₀ h₁ hg hyU hxy hp (hR w hw).1
          hxw (hR w hw).2⟩
    · simp only [Finset.sum_pair hne] at hc
      have hcx : c x = 0 := by
        by_contra hcx
        have hcy : c y ≠ 0 := fun hcy => by simpa [hcx, hcy, hψx] using hc ψ₀ hψ₀
        obtain ⟨D, f, hf, h1, h2, h3⟩ := exists_isMultiplicative_of_add_eq_zero h hx hyU hxy hfree
          hcx hcy fun ψ h1 h2 => by
            simpa [hx, hyU] using hc _ (indicator_mem_phaseForms h1 h2)
        obtain ⟨τ, a, hτ, hFτ, hFφ, ha, hFa⟩ :=
          hF2 (ht.relation h hfree h₀ h₁ hg hyU hxy hp).2.2.2.2
        exact hxB (Or.inr ⟨hg, ht.hasMultiplier_of_isPartner hτ h hfree h₀ h₁ hη hg hyU hxy hp ha
          (fun γ => by simp [← mul_inv, hFφ]) (by simp [hFτ]) (by simpa using hFa) hf h1 h2
          h3⟩)
      have hcy : c y = 0 := by simpa [hcx, hψy] using hc ψ₀ hψ₀
      simp [hcx, hcy]
  · push Not at hy
    exact ⟨{x}, by simpa, fun w hw => ⟨x, by simp, hy w hw⟩, fun c hc => by
      simpa [hψx] using hc ψ₀ hψ₀⟩

end FurtherTheory.Faithful
