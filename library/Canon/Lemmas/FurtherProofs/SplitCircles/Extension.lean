import Canon.Lemmas.FurtherProofs.SplitCircles.Planar
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Twisted functions from the slab

A twisted function on the space of two angles and a height is determined by its values on the slab
between two turns of the first angle.  Conversely, a function on the closed slab which satisfies a
linear equation with twisted coefficients, and is twisted at the ends, comes from a twisted
function.

## Main definitions and results

* `FurtherProofs.SplitCircles.hasFDerivWithinAt_closure_slab`: derivatives at the ends.
* `FurtherProofs.SplitCircles.turnUnit`: the unit by which functions are twisted.
* `FurtherProofs.SplitCircles.mapDeriv`: the linear equation.
* `FurtherProofs.SplitCircles.twistedExtension`: the function on the whole space.
* `FurtherProofs.SplitCircles.hasFDerivAt_twistedExtension`,
  `FurtherProofs.SplitCircles.isTwisted_twistedExtension`: it satisfies the equation, and is
  twisted.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.SplitCircles

section Slab

theorem isOpen_wide (D : Set (ℝ × ℝ)) : IsOpen (wide D) :=
  isOpen_slab.union (isClosed_frontier.isOpen_compl.preimage continuous_snd)

/-- **Derivatives at the ends of the slab** are the limits of the derivatives. -/
theorem hasFDerivWithinAt_closure_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ × ℝ → F} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] F} (hf : ContinuousOn f (closure slab))
    (h : ∀ p ∈ slab, HasFDerivAt f (Φ p) p) {p : ℝ × ℝ × ℝ} (hΦ : ContinuousWithinAt Φ slab p) :
    HasFDerivWithinAt f (Φ p) (closure slab) p :=
  hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (h q hq).differentiableAt.differentiableWithinAt) convex_slab isOpen_slab
    (fun q hq => (hf q hq).mono subset_closure)
    (hΦ.tendsto.congr' (eventually_mem_nhdsWithin.mono fun q hq => (h q hq).fderiv.symm))

end Slab

section Units

/-- The quaternion `i`. -/
def unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

@[simp] theorem re_unitI : unitI.re = 0 := rfl
@[simp] theorem imI_unitI : unitI.imI = 1 := rfl
@[simp] theorem imJ_unitI : unitI.imJ = 0 := rfl
@[simp] theorem imK_unitI : unitI.imK = 0 := rfl
@[simp] theorem re_unitJ : unitJ.re = 0 := rfl
@[simp] theorem imI_unitJ : unitJ.imI = 0 := rfl
@[simp] theorem imJ_unitJ : unitJ.imJ = 1 := rfl
@[simp] theorem imK_unitJ : unitJ.imK = 0 := rfl

theorem star_unitI_mul : star unitI * unitI = 1 := by ext <;> simp

theorem unitI_mul_star : unitI * star unitI = 1 := by ext <;> simp

theorem star_unitJ_mul : star unitJ * unitJ = 1 := by ext <;> simp

theorem unitJ_mul_star : unitJ * star unitJ = 1 := by ext <;> simp

theorem unitI_mul_unitJ : unitI * unitJ = -(unitJ * unitI) := by ext <;> simp

theorem conj_comm (q : ℍ[ℝ]) : star unitI * (star unitJ * q * unitJ) * unitI =
    star unitJ * (star unitI * q * unitI) * unitJ := by
  ext <;> simp

end Units

section Extension

variable {D : Set (ℝ × ℝ)}

open Classical in
/-- The unit by which functions are twisted after a turn of the first angle. -/
def turnUnit (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℍ[ℝ] := if x ∈ D then 1 else unitI

theorem turnUnit_of_mem {x : ℝ × ℝ} (h : x ∈ D) : turnUnit D x = 1 := if_pos h

theorem turnUnit_of_notMem {x : ℝ × ℝ} (h : x ∉ D) : turnUnit D x = unitI := if_neg h

theorem star_turnUnit_mul (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    star (turnUnit D x) * turnUnit D x = 1 := by
  by_cases h : x ∈ D
  · rw [turnUnit_of_mem h, star_one, one_mul]
  · rw [turnUnit_of_notMem h, star_unitI_mul]

theorem turnUnit_mul_star (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    turnUnit D x * star (turnUnit D x) = 1 := by
  by_cases h : x ∈ D
  · rw [turnUnit_of_mem h, star_one, one_mul]
  · rw [turnUnit_of_notMem h, unitI_mul_star]

theorem turnUnit_ne_zero (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : turnUnit D x ≠ 0 :=
  right_ne_zero_of_mul_eq_one (star_turnUnit_mul D x)

theorem notMem_closure (hD : IsOpen D) {x : ℝ × ℝ} (hx : x ∉ frontier D) (h : x ∉ D) :
    x ∉ closure D := fun hc => hx ⟨hc, by rwa [hD.interior_eq]⟩

theorem eventually_turnUnit_eq (hD : IsOpen D) {x : ℝ × ℝ} (hx : x ∉ frontier D) :
    ∀ᶠ y in 𝓝 x, turnUnit D y = turnUnit D x := by
  by_cases h : x ∈ D
  · filter_upwards [hD.mem_nhds h] with y hy
    rw [turnUnit_of_mem h, turnUnit_of_mem hy]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (notMem_closure hD hx h)] with y hy
    rw [turnUnit_of_notMem h, turnUnit_of_notMem fun hyD => hy (subset_closure hyD)]

theorem IsTwisted.add {f : ℝ × ℝ × ℝ → ℍ[ℝ]} (hf : IsTwisted D f) (hD : IsOpen D) (t : ℝ)
    {x : ℝ × ℝ} (hx : x ∉ frontier D) :
    f (t + 2 * Real.pi, x) = star (turnUnit D x) * f (t, x) * turnUnit D x := by
  by_cases h : x ∈ D
  · rw [turnUnit_of_mem h, hf.add_of_mem h, star_one, one_mul, mul_one]
  · rw [turnUnit_of_notMem h]
    exact hf.add_of_notMem (notMem_closure hD hx h)

/-- Conjugation with a unit. -/
def conjEquiv {e : ℍ[ℝ]} (h : star e * e = 1) (h' : e * star e = 1) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] :=
  .equivOfInverse
    (ContinuousLinearMap.mul ℝ _ (star e) ∘L (ContinuousLinearMap.mul ℝ _).flip e)
    (ContinuousLinearMap.mul ℝ _ e ∘L (ContinuousLinearMap.mul ℝ _).flip (star e))
    (fun q => by
      change e * (star e * (q * e) * star e) = q
      rw [mul_assoc, mul_assoc, h', mul_one, ← mul_assoc, h', one_mul])
    (fun q => by
      change star e * (e * (q * star e) * e) = q
      rw [mul_assoc, mul_assoc, h, mul_one, ← mul_assoc, h, one_mul])

theorem conjEquiv_apply {e : ℍ[ℝ]} (h : star e * e = 1) (h' : e * star e = 1) (q : ℍ[ℝ]) :
    conjEquiv h h' q = star e * q * e := (mul_assoc _ _ _).symm

/-- The function on the whole space with the given values on the slab. -/
def twistedExtension (D : Set (ℝ × ℝ)) (f : ℝ × ℝ × ℝ → ℍ[ℝ]) (p : ℝ × ℝ × ℝ) : ℍ[ℝ] :=
  star (turnUnit D p.2 ^ toIcoDiv Real.two_pi_pos 0 p.1) *
    f (toIcoMod Real.two_pi_pos 0 p.1, p.2) * turnUnit D p.2 ^ toIcoDiv Real.two_pi_pos 0 p.1

theorem twistedExtension_add (f : ℝ × ℝ × ℝ → ℍ[ℝ]) (t : ℝ) (x : ℝ × ℝ) :
    twistedExtension D f (t + 2 * Real.pi, x) =
      star (turnUnit D x) * twistedExtension D f (t, x) * turnUnit D x := by
  simp only [twistedExtension, toIcoDiv_add_right, toIcoMod_add_right,
    zpow_add_one₀ (turnUnit_ne_zero D x), star_mul, mul_assoc]

theorem twistedExtension_of_mem (f : ℝ × ℝ × ℝ → ℍ[ℝ]) {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi))
    (x : ℝ × ℝ) : twistedExtension D f (t, x) = f (t, x) := by
  have h₁ : toIcoMod Real.two_pi_pos 0 t = t :=
    (toIcoMod_eq_self _).2 (by rwa [zero_add])
  have h₂ : toIcoDiv Real.two_pi_pos 0 t = 0 :=
    toIcoDiv_eq_of_sub_zsmul_mem_Ico _ (by rwa [zero_zsmul, sub_zero, zero_add])
  simp [twistedExtension, h₁, h₂]

/-- The derivative of a map from the connection `B` to the connection `A`, up to the form `a`. -/
def mapDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B a : V → V →L[ℝ] ℍ[ℝ])
    (u : V → ℍ[ℝ]) (x : V) : V →L[ℝ] ℍ[ℝ] :=
  a x + ContinuousLinearMap.mul ℝ _ (u x) ∘L B x -
    (ContinuousLinearMap.mul ℝ _).flip (u x) ∘L A x

theorem mapDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B a : V → V →L[ℝ] ℍ[ℝ]) (u : V → ℍ[ℝ]) (x v : V) :
    mapDeriv A B a u x v = a x v + u x * B x v - A x v * u x := rfl

theorem continuousWithinAt_mapDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B a : V → V →L[ℝ] ℍ[ℝ]} {u : V → ℍ[ℝ]} {s : Set V} {x : V} (hA : ContinuousWithinAt A s x)
    (hB : ContinuousWithinAt B s x) (ha : ContinuousWithinAt a s x)
    (hu : ContinuousWithinAt u s x) : ContinuousWithinAt (mapDeriv A B a u) s x := by
  have h₁ : Continuous (ContinuousLinearMap.mul ℝ ℍ[ℝ]) := ContinuousLinearMap.continuous _
  have h₂ : Continuous (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip := ContinuousLinearMap.continuous _
  exact (ha.add ((h₁.continuousAt.comp_continuousWithinAt hu).clm_comp hB)).sub
    ((h₂.continuousAt.comp_continuousWithinAt hu).clm_comp hA)

variable (hD : IsOpen D) {A B a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]}
  (hA : ∀ v, IsTwisted D fun p => A p v) (hB : ∀ v, IsTwisted D fun p => B p v)
  (ha : ∀ v, IsTwisted D fun p => a p v) {f : ℝ × ℝ × ℝ → ℍ[ℝ]}

include hD hA hB ha

theorem mapDeriv_add {g : ℝ × ℝ × ℝ → ℍ[ℝ]} {t : ℝ} {x : ℝ × ℝ} (hx : x ∉ frontier D)
    (hg : g (t + 2 * Real.pi, x) = star (turnUnit D x) * g (t, x) * turnUnit D x) :
    mapDeriv A B a g (t + 2 * Real.pi, x) =
      (conjEquiv (star_turnUnit_mul D x) (turnUnit_mul_star D x) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
        mapDeriv A B a g (t, x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h (p q : ℍ[ℝ]) : star (turnUnit D x) * (p * q) * turnUnit D x =
      (star (turnUnit D x) * p * turnUnit D x) * (star (turnUnit D x) * q * turnUnit D x) := by
    simp only [mul_assoc]
    rw [← mul_assoc (turnUnit D x), turnUnit_mul_star, one_mul]
  have h₁ := (hA v).add hD t hx
  have h₂ := (hB v).add hD t hx
  have h₃ := (ha v).add hD t hx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjEquiv_apply,
    mapDeriv_apply, mapDeriv_apply, h₁, h₂, h₃, hg, mul_sub, mul_add, sub_mul, add_mul, h, h]

/-- **Functions on the whole space from the slab**, at points over which they repeat. -/
theorem hasFDerivAt_twistedExtension_of_notMem_frontier (hf : ContinuousOn f (closure slab))
    (hf' : ∀ p ∈ slab, HasFDerivAt f (mapDeriv A B a f p) p)
    (h₀ : ∀ x ∉ frontier D, f (2 * Real.pi, x) = star (turnUnit D x) * f (0, x) * turnUnit D x)
    {x : ℝ × ℝ} (hx : x ∉ frontier D) (t : ℝ) :
    HasFDerivAt (twistedExtension D f) (mapDeriv A B a (twistedExtension D f) (t, x)) (t, x) := by
  let g := twistedExtension D f
  let c := conjEquiv (star_turnUnit_mul D x) (turnUnit_mul_star D x)
  let T : ℝ × ℝ × ℝ := (2 * Real.pi, 0)
  have hT (p : ℝ × ℝ × ℝ) : p + T = (p.1 + 2 * Real.pi, p.2) := Prod.ext rfl (add_zero p.2)
  have hc : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, x), p.2 ∉ frontier D ∧
      ∀ q, star (turnUnit D p.2) * q * turnUnit D p.2 = c q := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_turnUnit_eq hD hx),
      (isClosed_frontier.isOpen_compl.preimage continuous_snd).mem_nhds hx] with p hp hp'
    exact ⟨hp', fun q => by rw [hp, conjEquiv_apply]⟩
  have hQ : Function.Periodic (fun t => HasFDerivAt g (mapDeriv A B a g (t, x)) (t, x))
      (2 * Real.pi) := fun t => by
    have e : (fun p => g (p + T)) =ᶠ[𝓝 (t, x)] c ∘ g := by
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_turnUnit_eq hD hx)]
        with p hp
      rw [hT, Function.comp_apply, conjEquiv_apply, ← hp]
      exact twistedExtension_add f p.1 p.2
    refine propext ?_
    dsimp only
    rw [mapDeriv_add hD hA hB ha hx (twistedExtension_add f t x), ← hT (t, x),
      ← hasFDerivAt_comp_add_right, e.hasFDerivAt_iff]
    exact c.comp_hasFDerivAt_iff
  obtain ⟨s, hs, h⟩ := hQ.exists_mem_Ico₀ Real.two_pi_pos t
  refine h.mpr ?_
  have hg {p : ℝ × ℝ × ℝ} (hp : p.1 ∈ Ico 0 (2 * Real.pi)) : g p = f p :=
    twistedExtension_of_mem f hp p.2
  have hm : mapDeriv A B a g (s, x) = mapDeriv A B a f (s, x) := by rw [mapDeriv, mapDeriv, hg hs]
  rw [hm]
  rcases hs.1.eq_or_lt with rfl | h0
  · -- both sides of the plane
    have hΦ {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) :
        ContinuousWithinAt (mapDeriv A B a f) slab (s, x) := by
      have hC {C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hC : ∀ v, IsTwisted D fun p => C p v) :
          ContinuousWithinAt C slab (s, x) :=
        ((continuousOn_clm_apply.2 fun v => (hC v).contDiffOn.continuousOn).continuousAt
          ((isOpen_wide D).mem_nhds (Or.inr hx))).continuousWithinAt
      have hfs : ContinuousWithinAt f slab (s, x) :=
        (hf _ (closure_slab ▸ ⟨hs, mem_univ _⟩)).mono subset_closure
      exact continuousWithinAt_mapDeriv (hC hA) (hC hB) (hC ha) hfs
    have h₁ := hasFDerivWithinAt_closure_slab hf hf' (hΦ ⟨le_rfl, Real.two_pi_pos.le⟩)
    have h₂ := hasFDerivWithinAt_closure_slab hf hf' (hΦ ⟨Real.two_pi_pos.le, le_rfl⟩)
    have h₁' : HasFDerivWithinAt g (mapDeriv A B a f (0, x)) (closure slab) (0, x) := by
      refine h₁.congr_of_eventuallyEq ?_ (hg hs)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_fst).mem_nhds hs.2)] with p hp hp'
      rw [closure_slab] at hp
      exact hg ⟨hp.1.1, hp'⟩
    have h₂' : HasFDerivWithinAt g (mapDeriv A B a f (0, x)) {p | p + T ∈ closure slab} (0, x) := by
      have e := mapDeriv_add hD hA hB ha hx (g := f) (t := 0) (by rw [zero_add]; exact h₀ x hx)
      rw [zero_add] at e
      have hT₀ : ((0, x) : ℝ × ℝ × ℝ) + T = (2 * Real.pi, x) := by rw [hT, zero_add]
      have h₃ := HasFDerivWithinAt.comp (g := f) (t := closure slab) (0, x) (hT₀.symm ▸ h₂)
        ((hasFDerivWithinAt_id (0, x) {p | p + T ∈ closure slab}).add_const T) fun _ h => h
      rw [ContinuousLinearMap.comp_id, hT₀, e] at h₃
      have hp {p : ℝ × ℝ × ℝ} (hp : p + T ∈ closure slab) (hpc : p.2 ∉ frontier D ∧
          ∀ q, star (turnUnit D p.2) * q * turnUnit D p.2 = c q) : c (g p) = f (p + T) := by
        rw [closure_slab] at hp
        rcases hp.1.2.eq_or_lt with h | h
        · have h' : p = (0, p.2) := Prod.ext (by simpa [T] using h) rfl
          rw [h', hT, zero_add, h₀ p.2 hpc.1, hpc.2, hg hs]
        · rw [← hg ⟨hp.1.1, h⟩, ← hpc.2, hT]
          exact (twistedExtension_add f p.1 p.2).symm
      rw [← c.comp_hasFDerivWithinAt_iff]
      refine h₃.congr_of_eventuallyEq ?_ (hp ?_ hc.self_of_nhds)
      · exact eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hc))
          fun p h => hp h.1 h.2
      · rw [hT₀, closure_slab]
        exact ⟨⟨Real.two_pi_pos.le, le_rfl⟩, mem_univ _⟩
    refine (h₁'.union h₂').hasFDerivAt ?_
    filter_upwards [((isOpen_Ioo (a := -(2 * Real.pi)) (b := 2 * Real.pi)).preimage
      continuous_fst).mem_nhds (show ((0, x) : ℝ × ℝ × ℝ).1 ∈ Ioo _ _ from
        ⟨neg_neg_of_pos Real.two_pi_pos, hs.2⟩)] with p hp
    rw [closure_slab]
    rcases le_total 0 p.1 with h | h
    · exact Or.inl ⟨⟨h, hp.2.le⟩, mem_univ _⟩
    · refine Or.inr ⟨?_, mem_univ _⟩
      rw [hT]
      exact ⟨by linarith [hp.1], by linarith⟩
  · refine (hf' _ ⟨⟨h0, hs.2⟩, mem_univ _⟩).congr_of_eventuallyEq ?_
    exact eventually_of_mem (isOpen_slab.mem_nhds ⟨⟨h0, hs.2⟩, mem_univ _⟩)
      fun p hp => hg ⟨hp.1.1.le, hp.1.2⟩

/-- **Functions on the whole space from the slab** satisfy the same equation. -/
theorem hasFDerivAt_twistedExtension (hf : ContinuousOn f (closure slab))
    (hf' : ∀ p ∈ slab, HasFDerivAt f (mapDeriv A B a f p) p)
    (h₀ : ∀ x ∉ frontier D, f (2 * Real.pi, x) = star (turnUnit D x) * f (0, x) * turnUnit D x)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) :
    HasFDerivAt (twistedExtension D f) (mapDeriv A B a (twistedExtension D f) p) p := by
  rcases hp with hp | hp
  · have hg {q : ℝ × ℝ × ℝ} (hq : q ∈ slab) : twistedExtension D f q = f q :=
      twistedExtension_of_mem f ⟨hq.1.1.le, hq.1.2⟩ q.2
    rw [mapDeriv, hg hp]
    exact (hf' p hp).congr_of_eventuallyEq (eventually_of_mem (isOpen_slab.mem_nhds hp) fun q => hg)
  · exact hasFDerivAt_twistedExtension_of_notMem_frontier hD hA hB ha hf hf' h₀ hp p.1

/-- **Extension of functions from the slab.**  A function that satisfies a linear equation with
twisted coefficients on the slab, and is twisted at its ends, comes from a twisted function. -/
theorem isTwisted_twistedExtension (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    (hf : ContinuousOn f (closure slab)) (hf' : ∀ p ∈ slab, HasFDerivAt f (mapDeriv A B a f p) p)
    (h₀ : ∀ x ∉ frontier D, f (2 * Real.pi, x) = star (turnUnit D x) * f (0, x) * turnUnit D x)
    (hj : ∀ t ∈ Ico 0 (2 * Real.pi), ∀ y z,
      f (t, y + 2 * Real.pi, z) = star unitJ * f (t, y, z) * unitJ) :
    IsTwisted D (twistedExtension D f) := by
  have h := fun p => hasFDerivAt_twistedExtension hD hA hB ha hf hf' h₀ (p := p)
  refine ⟨contDiffOn_infty.2 fun n => ?_, fun {t x} hx => ?_, fun {t x} hx => ?_,
    fun {t y z} _ => ?_⟩
  · induction n with
    | zero => exact contDiffOn_zero.2 fun p hp => (h p hp).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_add_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_wide D)]
      refine ⟨fun p hp => (h p hp).differentiableAt.differentiableWithinAt, by simp,
        (contDiffOn_clm_apply.2 fun v => ?_).congr fun p hp => (h p hp).fderiv⟩
      have hC {C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hC : ∀ v, IsTwisted D fun p => C p v) :
          ContDiffOn ℝ n (fun p => C p v) (wide D) :=
        (hC v).contDiffOn.of_le (by exact_mod_cast le_top)
      exact ((hC ha).add (ih.mul (hC hB))).sub ((hC hA).mul ih)
  · rw [twistedExtension_add, turnUnit_of_mem hx, star_one, one_mul, mul_one]
  · rw [twistedExtension_add, turnUnit_of_notMem fun h => hx (subset_closure h)]
    rfl
  · have hQ : Function.Periodic (fun t => twistedExtension D f (t, y + 2 * Real.pi, z) =
        star unitJ * twistedExtension D f (t, y, z) * unitJ) (2 * Real.pi) := fun t => by
      have e : turnUnit D (y + 2 * Real.pi, z) = turnUnit D (y, z) := by
        by_cases h : (y, z) ∈ D
        · rw [turnUnit_of_mem h, turnUnit_of_mem ((hD' y z).2 h)]
        · rw [turnUnit_of_notMem h, turnUnit_of_notMem (mt (hD' y z).1 h)]
      have hc (q : ℍ[ℝ]) : star unitJ * (star (turnUnit D (y, z)) * q * turnUnit D (y, z)) * unitJ =
          star (turnUnit D (y, z)) * (star unitJ * q * unitJ) * turnUnit D (y, z) := by
        by_cases h : (y, z) ∈ D
        · rw [turnUnit_of_mem h, star_one, one_mul, one_mul, mul_one, mul_one]
        · rw [turnUnit_of_notMem h, conj_comm]
      refine propext ?_
      dsimp only
      rw [twistedExtension_add, twistedExtension_add, e, hc]
      simp only [← conjEquiv_apply (star_turnUnit_mul D (y, z)) (turnUnit_mul_star D (y, z))]
      exact (conjEquiv _ _).injective.eq_iff
    obtain ⟨s, hs, h⟩ := hQ.exists_mem_Ico₀ Real.two_pi_pos t
    refine h.mpr ?_
    rw [twistedExtension_of_mem f hs, twistedExtension_of_mem f hs, hj s hs]

end Extension

end FurtherProofs.SplitCircles
