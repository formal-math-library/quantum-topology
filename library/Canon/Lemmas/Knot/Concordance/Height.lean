/-
Height functions on a periodic strip: the Hamiltonian field and its flow.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Knot.Concordance
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Height functions on the periodic strip

A concordance is a map `F : ℝ × ℝ → M × ℝ` of the plane which is periodic in its first variable.
Its height `g = Prod.snd ∘ F` is a smooth function on the plane, periodic in the first variable,
equal to the second coordinate outside the strip `0 < u < 1` and near its two edges, and with
values strictly between `0` and `1` inside the strip.  This file studies such functions.

## Main definitions

* `Knot.IsAnnulusHeight g`: the function `g` is a height function in this sense.
* `Knot.deck k`: the vector `(2 π k, 0)` of the `k`-th deck translation of the plane.
* `Knot.hamiltonian g`: the Hamiltonian vector field `(∂g/∂u, -∂g/∂t)` of `g`, tangent to the
  level sets of `g`.
* `Knot.IsHamiltonianFlow g φ`: the map `φ` is a global flow of this field.

## Main results

* `Knot.IsConcordance.isAnnulusHeight`: the height of a concordance is a height function.
* `Knot.IsAnnulusHeight.exists_isHamiltonianFlow`: the Hamiltonian field has a smooth global
  flow, which preserves the levels of `g` and commutes with the deck translations.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

/-- The vector of the `k`-th deck translation of the plane: `(2 π k, 0)`. -/
def deck (k : ℤ) : ℝ × ℝ := ((k : ℝ) * (2 * Real.pi), 0)

/-- The zeroth deck translation is the identity. -/
theorem deck_zero : deck 0 = 0 := by
  simp [deck]

/-- Deck translations compose by adding their indices. -/
theorem deck_add (k l : ℤ) : deck (k + l) = deck k + deck l := by
  ext <;> simp [deck, add_mul]

/-- The inverse of a deck translation. -/
theorem deck_neg (k : ℤ) : deck (-k) = -deck k := by
  ext <;> simp [deck]

/-- A deck translation moves the first coordinate by a multiple of `2 π`. -/
theorem deck_fst (k : ℤ) : (deck k).1 = k * (2 * Real.pi) := rfl

/-- A deck translation does not move the second coordinate. -/
theorem deck_snd (k : ℤ) : (deck k).2 = 0 := rfl

/-- Deck translations with different indices are different vectors. -/
theorem deck_injective : Function.Injective deck := by
  intro k l h
  have h1 : (k : ℝ) * (2 * Real.pi) = l * (2 * Real.pi) := congrArg Prod.fst h
  have h2 : (k : ℝ) = l := mul_right_cancel₀ (by positivity) h1
  exact_mod_cast h2

/-- A nonzero deck translation moves every point by at least `2 π`. -/
theorem two_pi_le_norm_deck {k : ℤ} (hk : k ≠ 0) : 2 * Real.pi ≤ ‖deck k‖ := by
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : ‖(deck k).1‖ ≤ ‖deck k‖ := norm_fst_le _
  rw [deck_fst, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    at h2
  nlinarith [Real.pi_pos]

/-- The set of deck translation vectors is closed. -/
theorem isClosed_range_deck : IsClosed (range deck) := by
  have h : range deck = (fun v : ℝ × ℝ => v.1 / (2 * Real.pi)) ⁻¹' range ((↑) : ℤ → ℝ) ∩
      {v | v.2 = 0} := by
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k, ?_⟩, rfl⟩
      simp only [deck]
      field_simp
    · rintro ⟨⟨k, hk⟩, hv⟩
      refine ⟨k, ?_⟩
      have hk' : (k : ℝ) = v.1 / (2 * Real.pi) := hk
      have hv' : v.2 = 0 := hv
      ext
      · simp only [deck]
        rw [hk']
        field_simp
      · simp only [deck]
        exact hv'.symm
  rw [h]
  exact (Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)).inter
    (isClosed_eq continuous_snd continuous_const)

/-- A continuous map of the plane which is invariant under the deck translations and bounded
outside a horizontal strip is bounded. -/
theorem exists_norm_le_of_deck {V : Type*} [SeminormedAddCommGroup V] {G : ℝ × ℝ → V}
    (hG : Continuous G) (hper : ∀ p, G (p + deck 1) = G p) {u₀ u₁ B : ℝ}
    (hout : ∀ p : ℝ × ℝ, p.2 ∉ Icc u₀ u₁ → ‖G p‖ ≤ B) : ∃ C : ℝ≥0, ∀ p, ‖G p‖ ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc u₀ u₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := (hK.image_of_continuousOn hG.norm.continuousOn).bddAbove
  refine ⟨Real.toNNReal (max C₀ B), fun p => ?_⟩
  rw [Real.coe_toNNReal']
  refine le_max_of_le_left ?_
  by_cases hp : p.2 ∈ Icc u₀ u₁
  · have hperiodic : Function.Periodic (fun t : ℝ => G (t, p.2)) (2 * Real.pi) := fun t => by
      have := hper (t, p.2)
      simpa [deck] using this
    obtain ⟨y, hy, hy'⟩ := hperiodic.exists_mem_Ico₀ (by positivity) p.1
    have h1 : ‖G (y, p.2)‖ ≤ C₀ :=
      hC₀ ⟨(y, p.2), ⟨⟨hy.1, hy.2.le⟩, hp⟩, rfl⟩
    have h2 : G p = G (y, p.2) := hy'
    rw [h2]
    exact le_max_of_le_left h1
  · exact le_max_of_le_right (hout p hp)

/-- A **height function on the periodic strip**: a smooth function `g` of `(t, u)` which has
period `2 π` in `t`, equals `u` for `u` below some positive value and for `u` above some value
smaller than `1`, and has values strictly between `0` and `1` for `0 < u < 1`.  The height of a
concordance is such a function. -/
structure IsAnnulusHeight (g : ℝ × ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- The function has period `2 π` in its first variable. -/
  periodic : ∀ t u, g (t + 2 * Real.pi, u) = g (t, u)
  /-- Near and below the lower edge the function is the second coordinate. -/
  bottom : ∃ ε > 0, ∀ t u, u < ε → g (t, u) = u
  /-- Near and above the upper edge the function is the second coordinate. -/
  top : ∃ ε > 0, ∀ t u, 1 - ε < u → g (t, u) = u
  /-- Inside the strip the values lie strictly between `0` and `1`. -/
  mem_Ioo : ∀ t u, 0 < u → u < 1 → 0 < g (t, u) ∧ g (t, u) < 1

/-- The height of a concordance in a normed space is a height function on the periodic strip. -/
theorem IsConcordance.isAnnulusHeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₀ K₁ : Link 𝓘(ℝ, E) E 1} {F : ℝ × ℝ → E × ℝ} (hF : IsConcordance K₀ K₁ F) :
    IsAnnulusHeight fun p => (F p).2 := by
  obtain ⟨h1, h2, ⟨ε₀, hε₀, h3⟩, ⟨ε₁, hε₁, h4⟩, h5, -, -⟩ := hF
  refine ⟨?_, fun t u => by rw [h2], ⟨ε₀, hε₀, fun t u hu => by rw [h3 t u hu]⟩,
    ⟨ε₁, hε₁, fun t u hu => by rw [h4 t u hu]⟩, h5⟩
  have h6 : ContDiff ℝ ∞ F := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      chartedSpaceSelf_prod] at h1
    exact contMDiff_iff_contDiff.1 h1
  exact contDiff_snd.comp h6

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- A height function is invariant under the deck translations. -/
theorem apply_add_deck (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (k : ℤ) : g (p + deck k) = g p := by
  have hperiodic : Function.Periodic (fun t : ℝ => g (t, p.2)) (2 * Real.pi) := fun t =>
    hg.periodic t p.2
  have h := hperiodic.int_mul k p.1
  have e : p + deck k = (p.1 + k * (2 * Real.pi), p.2) := by
    ext <;> simp [deck]
  rw [e]
  exact h

/-- The derivative of a height function is invariant under the deck translations. -/
theorem fderiv_add_deck (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (k : ℤ) :
    fderiv ℝ g (p + deck k) = fderiv ℝ g p := by
  have h : (fun x => g (x + deck k)) = g := funext fun x => hg.apply_add_deck x k
  rw [← fderiv_comp_add_right, h]

/-- Below the strip and near its lower edge the derivative of a height function is the second
coordinate. -/
theorem exists_fderiv_eq_of_lt (hg : IsAnnulusHeight g) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, p.2 < ε → fderiv ℝ g p = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨ε, hε, h⟩ := hg.bottom
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hev : g =ᶠ[𝓝 p] fun q : ℝ × ℝ => q.2 := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
    exact h q.1 q.2 hq
  rw [hev.fderiv_eq]
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv

/-- Above the strip and near its upper edge the derivative of a height function is the second
coordinate. -/
theorem exists_fderiv_eq_of_gt (hg : IsAnnulusHeight g) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, 1 - ε < p.2 → fderiv ℝ g p = ContinuousLinearMap.snd ℝ ℝ ℝ := by
  obtain ⟨ε, hε, h⟩ := hg.top
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hev : g =ᶠ[𝓝 p] fun q : ℝ × ℝ => q.2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
    exact h q.1 q.2 hq
  rw [hev.fderiv_eq]
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv

/-- The critical points of a height function lie in the open strip. -/
theorem snd_mem_Ioo_of_fderiv_eq_zero (hg : IsAnnulusHeight g) {p : ℝ × ℝ}
    (h0 : fderiv ℝ g p = 0) : p.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ε₀, hε₀, h1⟩ := hg.exists_fderiv_eq_of_lt
  obtain ⟨ε₁, hε₁, h2⟩ := hg.exists_fderiv_eq_of_gt
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ ≠ 0 := by
    intro h
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
    simp at this
  constructor
  · by_contra hle
    exact hsnd ((h1 p (by linarith [not_lt.1 hle])).symm.trans h0)
  · by_contra hle
    exact hsnd ((h2 p (by linarith [not_lt.1 hle])).symm.trans h0)

/-- The second coordinate of a point is bounded by its height: it lies between `min (g p) 0`
and `max (g p) 1`.  (So the levels of a height function are compact modulo the deck
translations.) -/
theorem snd_mem_Icc (hg : IsAnnulusHeight g) (p : ℝ × ℝ) :
    p.2 ∈ Icc (min (g p) 0) (max (g p) 1) := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.bottom
  obtain ⟨ε₁, hε₁, h1⟩ := hg.top
  constructor
  · by_contra hlt
    rw [not_le, lt_min_iff] at hlt
    have := h0 p.1 p.2 (by linarith [hlt.2])
    rw [Prod.mk.eta] at this
    linarith [hlt.1]
  · by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    have := h1 p.1 p.2 (by linarith [hlt.2])
    rw [Prod.mk.eta] at this
    linarith [hlt.1]

/-- A height function vanishes exactly on the lower edge of the strip. -/
theorem apply_eq_zero_iff (hg : IsAnnulusHeight g) (p : ℝ × ℝ) : g p = 0 ↔ p.2 = 0 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.bottom
  obtain ⟨ε₁, hε₁, h1⟩ := hg.top
  constructor
  · intro h
    rcases lt_trichotomy p.2 0 with hlt | heq | hgt
    · have := h0 p.1 p.2 (by linarith)
      rw [Prod.mk.eta] at this
      linarith
    · exact heq
    · rcases lt_or_ge p.2 1 with hlt | hge
      · have := (hg.mem_Ioo p.1 p.2 hgt hlt).1
        rw [Prod.mk.eta] at this
        linarith
      · have := h1 p.1 p.2 (by linarith)
        rw [Prod.mk.eta] at this
        linarith
  · intro h
    have := h0 p.1 p.2 (by linarith)
    rw [Prod.mk.eta] at this
    rw [this, h]

/-- A height function has the value `1` exactly on the upper edge of the strip. -/
theorem apply_eq_one_iff (hg : IsAnnulusHeight g) (p : ℝ × ℝ) : g p = 1 ↔ p.2 = 1 := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.bottom
  obtain ⟨ε₁, hε₁, h1⟩ := hg.top
  constructor
  · intro h
    rcases lt_trichotomy p.2 1 with hlt | heq | hgt
    · rcases lt_or_ge 0 p.2 with hpos | hle
      · have := (hg.mem_Ioo p.1 p.2 hpos hlt).2
        rw [Prod.mk.eta] at this
        linarith
      · have := h0 p.1 p.2 (by linarith)
        rw [Prod.mk.eta] at this
        linarith
    · exact heq
    · have := h1 p.1 p.2 (by linarith)
      rw [Prod.mk.eta] at this
      linarith
  · intro h
    have := h1 p.1 p.2 (by linarith)
    rw [Prod.mk.eta] at this
    rw [this, h]

end IsAnnulusHeight

/-- The **Hamiltonian vector field** `(∂g/∂u, -∂g/∂t)` of a function `g` on the plane.  It is
tangent to the level sets of `g`, and on the two product ends of a height function it is the
unit vector field of the first coordinate. -/
def hamiltonian (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ g p (0, 1), -fderiv ℝ g p (1, 0))

/-- A continuous linear form on the plane is the combination of its values on the two basis
vectors. -/
theorem clm_apply_eq (A : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : A v = v.1 * A (1, 0) + v.2 * A (0, 1) := by
  have h : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The derivative of a function vanishes on its Hamiltonian vector. -/
theorem fderiv_hamiltonian (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : fderiv ℝ g p (hamiltonian g p) = 0 := by
  rw [clm_apply_eq]
  simp only [hamiltonian]
  ring

/-- The Hamiltonian vector vanishes exactly at the critical points. -/
theorem hamiltonian_eq_zero_iff (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hamiltonian g p = 0 ↔ fderiv ℝ g p = 0 := by
  constructor
  · intro h
    have h1 : fderiv ℝ g p (0, 1) = 0 := congrArg Prod.fst h
    have h2 : fderiv ℝ g p (1, 0) = 0 := by
      have := congrArg Prod.snd h
      simpa [hamiltonian] using this
    refine ContinuousLinearMap.ext fun v => ?_
    rw [clm_apply_eq, h1, h2]
    simp
  · intro h
    simp [hamiltonian, h]

/-- The Hamiltonian field of a smooth function is smooth. -/
theorem contDiff_hamiltonian {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (hamiltonian g) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (h.clm_apply contDiff_const).prodMk (h.clm_apply contDiff_const).neg

/-- `φ` is a **Hamiltonian flow** of the function `g` on the plane: a global flow of the
Hamiltonian field of `g`, smooth in time and point, which is a one-parameter group, preserves the
levels of `g` and commutes with the deck translations. -/
structure IsHamiltonianFlow (g : ℝ × ℝ → ℝ) (φ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The flow is smooth in time and point. -/
  contDiff : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2)
  /-- At time zero the flow is the identity. -/
  zero : ∀ p, φ 0 p = p
  /-- The orbits are integral curves of the Hamiltonian field. -/
  hasDerivAt : ∀ s p, HasDerivAt (fun r => φ r p) (hamiltonian g (φ s p)) s
  /-- The flow is additive in time. -/
  add : ∀ r s p, φ (r + s) p = φ r (φ s p)
  /-- The flow preserves the levels. -/
  level : ∀ s p, g (φ s p) = g p
  /-- The flow commutes with the deck translations. -/
  apply_add_deck : ∀ s p (k : ℤ), φ s (p + deck k) = φ s p + deck k

namespace IsHamiltonianFlow

variable {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- Flowing back and forth gives the identity. -/
theorem neg_apply (hφ : IsHamiltonianFlow g φ) (s : ℝ) (p : ℝ × ℝ) : φ (-s) (φ s p) = p := by
  rw [← hφ.add, neg_add_cancel, hφ.zero]

/-- Flowing forth and back gives the identity. -/
theorem apply_neg (hφ : IsHamiltonianFlow g φ) (s : ℝ) (p : ℝ × ℝ) : φ s (φ (-s) p) = p := by
  rw [← hφ.add, add_neg_cancel, hφ.zero]

/-- The orbit of a point is a smooth curve. -/
theorem contDiff_orbit (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) :
    ContDiff ℝ ∞ fun s => φ s p :=
  hφ.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-- The time-`s` map of the flow is smooth. -/
theorem contDiff_time (hφ : IsHamiltonianFlow g φ) (s : ℝ) : ContDiff ℝ ∞ (φ s) :=
  hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The flow is continuous in time and point. -/
theorem continuous (hφ : IsHamiltonianFlow g φ) :
    Continuous fun q : ℝ × (ℝ × ℝ) => φ q.1 q.2 :=
  hφ.contDiff.continuous

/-- The velocity of an orbit run through at the constant speed `a`. -/
theorem hasDerivAt_mul (hφ : IsHamiltonianFlow g φ) (p : ℝ × ℝ) (a s : ℝ) :
    HasDerivAt (fun s : ℝ => φ (s * a) p) (a • hamiltonian g (φ (s * a) p)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s * a) a s := by
    simpa using (hasDerivAt_id s).mul_const a
  exact (hφ.hasDerivAt (s * a) p).scomp s h1

end IsHamiltonianFlow

namespace IsAnnulusHeight

variable {g : ℝ × ℝ → ℝ}

/-- The Hamiltonian field of a height function is invariant under the deck translations. -/
theorem hamiltonian_add_deck (hg : IsAnnulusHeight g) (p : ℝ × ℝ) (k : ℤ) :
    hamiltonian g (p + deck k) = hamiltonian g p := by
  simp only [hamiltonian, hg.fderiv_add_deck]

/-- Outside the open strip the Hamiltonian field of a height function is the unit field of the
first coordinate. -/
theorem exists_hamiltonian_eq (hg : IsAnnulusHeight g) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, (p.2 < ε ∨ 1 - ε < p.2) → hamiltonian g p = (1, 0) := by
  obtain ⟨ε₀, hε₀, h0⟩ := hg.exists_fderiv_eq_of_lt
  obtain ⟨ε₁, hε₁, h1⟩ := hg.exists_fderiv_eq_of_gt
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun p hp => ?_⟩
  have h : fderiv ℝ g p = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rcases hp with hp | hp
    · exact h0 p (lt_of_lt_of_le hp (min_le_left _ _))
    · exact h1 p (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) 1) hp)
  simp [hamiltonian, h]

/-- The Hamiltonian field of a height function is bounded and Lipschitz. -/
theorem exists_lipschitzWith_hamiltonian (hg : IsAnnulusHeight g) :
    ∃ K C : ℝ≥0, LipschitzWith K (hamiltonian g) ∧ ∀ p, ‖hamiltonian g p‖ ≤ C := by
  have hX : ContDiff ℝ ∞ (hamiltonian g) := contDiff_hamiltonian hg.contDiff
  obtain ⟨ε, hε, hout⟩ := hg.exists_hamiltonian_eq
  have hper : ∀ p, hamiltonian g (p + deck 1) = hamiltonian g p := fun p =>
    hg.hamiltonian_add_deck p 1
  obtain ⟨C, hC⟩ := exists_norm_le_of_deck (u₀ := 0) (u₁ := 1) (B := 1) hX.continuous hper
    (fun p hp => by
      have hp' : p.2 < ε ∨ 1 - ε < p.2 := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hp ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      rw [hout p hp']
      simp [Prod.norm_def])
  have hper' : ∀ p, fderiv ℝ (hamiltonian g) (p + deck 1) = fderiv ℝ (hamiltonian g) p := by
    intro p
    have h : (fun x => hamiltonian g (x + deck 1)) = hamiltonian g := funext hper
    rw [← fderiv_comp_add_right, h]
  have hcont : Continuous (fderiv ℝ (hamiltonian g)) := hX.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := exists_norm_le_of_deck (u₀ := 0) (u₁ := 1) (B := 0) hcont hper'
    (fun p hp => by
      have hp' : p.2 < ε ∨ 1 - ε < p.2 := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hp ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      have hev : hamiltonian g =ᶠ[𝓝 p] fun _ => ((1 : ℝ), (0 : ℝ)) := by
        have hopen : IsOpen {q : ℝ × ℝ | q.2 < ε ∨ 1 - ε < q.2} :=
          (isOpen_lt continuous_snd continuous_const).union
            (isOpen_lt continuous_const continuous_snd)
        filter_upwards [hopen.mem_nhds hp'] with q hq
        exact hout q hq
      rw [hev.fderiv_eq]
      simp)
  exact ⟨K, C, lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable (by simp)) fun p => by
    exact_mod_cast hK p, hC⟩

/-- **The Hamiltonian flow of a height function.**  The Hamiltonian field of a height function
on the periodic strip has a Hamiltonian flow: a global flow, smooth in time and point, which is a
one-parameter group, preserves the levels of the function and commutes with the deck
translations. -/
theorem exists_isHamiltonianFlow (hg : IsAnnulusHeight g) :
    ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ, IsHamiltonianFlow g φ := by
  obtain ⟨K, C, hK, hC⟩ := hg.exists_lipschitzWith_hamiltonian
  obtain ⟨φ, hφ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded
    (contDiff_hamiltonian hg.contDiff) hK hC
  refine ⟨φ, hφ, h0, hd, hadd, fun s p => ?_, fun s p k => ?_⟩
  · -- the level is constant along the orbits
    have hderiv : ∀ r, HasDerivAt (fun r => g (φ r p)) 0 r := fun r => by
      have h1 : HasFDerivAt g (fderiv ℝ g (φ r p)) (φ r p) :=
        (hg.contDiff.differentiable (by simp) _).hasFDerivAt
      have h2 := h1.comp_hasDerivAt r (hd r p)
      rwa [fderiv_hamiltonian] at h2
    have hconst := is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
      (fun r => (hderiv r).deriv) s 0
    simpa [h0] using hconst
  · -- both sides solve the equation with the same value at time zero
    have hsol1 : LipschitzFlow.IsSol (fun _ => hamiltonian g) fun r => φ r (p + deck k) :=
      fun r => hd r _
    have hsol2 : LipschitzFlow.IsSol (fun _ => hamiltonian g) fun r => φ r p + deck k := by
      intro r
      have h := (hd r p).add_const (deck k)
      show HasDerivAt (fun r => φ r p + deck k) (hamiltonian g (φ r p + deck k)) r
      rw [hg.hamiltonian_add_deck]
      exact h
    have := hsol1.eq_of_eq (fun _ => hK) hsol2 (s := 0) (by simp [h0])
    exact congrFun this s

end IsAnnulusHeight

namespace IsConcordance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ K₁ : Link 𝓘(ℝ, E) E 1}
  {F : ℝ × ℝ → E × ℝ}

/-- A concordance in a normed space is a smooth map of the plane. -/
theorem contDiff (hF : IsConcordance K₀ K₁ F) : ContDiff ℝ ∞ F := by
  have h1 := hF.1
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    chartedSpaceSelf_prod] at h1
  exact contMDiff_iff_contDiff.1 h1

/-- A concordance is invariant under the deck translations. -/
theorem apply_add_deck (hF : IsConcordance K₀ K₁ F) (p : ℝ × ℝ) (k : ℤ) :
    F (p + deck k) = F p := by
  have hperiodic : Function.Periodic (fun t : ℝ => F (t, p.2)) (2 * Real.pi) := fun t =>
    hF.2.1 t p.2
  have h := hperiodic.int_mul k p.1
  have e : p + deck k = (p.1 + k * (2 * Real.pi), p.2) := by
    ext <;> simp [deck]
  rw [e]
  exact h

/-- Two points of the plane with the same image under a concordance differ by a deck
translation. -/
theorem exists_eq_add_deck (hF : IsConcordance K₀ K₁ F) {p q : ℝ × ℝ} (h : F p = F q) :
    ∃ k : ℤ, p = q + deck k := by
  obtain ⟨hu, k, hk⟩ := hF.2.2.2.2.2.1 p.1 q.1 p.2 q.2 (by rw [Prod.mk.eta, Prod.mk.eta]; exact h)
  refine ⟨k, ?_⟩
  ext
  · simp only [Prod.fst_add, deck_fst]
    linarith
  · simp only [Prod.snd_add, deck_snd, add_zero]
    exact hu

/-- The derivative of a concordance in a normed space is injective at every point. -/
theorem injective_fderiv (hF : IsConcordance K₀ K₁ F) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ F p) := by
  have h := hF.2.2.2.2.2.2 p
  have e : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p = fderiv ℝ F p := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
      chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  rw [e] at h
  exact h

end IsConcordance

end Knot
