/-
Buildings of regular discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star

/-!
# Buildings of regular discs

Regular discs are framed for all small exponents, so finitely many of them are for one.  The targets
of buildings of a cobordism have necks: where covectors are short the target is that of the lower
data, and where they are long that of the upper data.

## Main results

* `KnotContact.Gluing.IsGluingSetting.exists_isStar`: buildings of regular discs are framed.
* `KnotContact.Gluing.isBelow_const`, `KnotContact.Gluing.isAbove_scale`: targets with necks.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsEndDisc punctured)

variable {𝒯 : Set Target} {T T₀ : Target} {r : ℝ}

/-- Some scalings are not trivial. -/
theorem posSubgroup_ne_bot : Units.posSubgroup ℝ ≠ ⊥ := fun h => by
  have h1 : Units.mk0 (2 : ℝ) two_ne_zero ∈ Units.posSubgroup ℝ := by simp
  simp [h, Units.ext_iff] at h1

/-- A target that agrees with an invariant one where covectors are short does so below the necks. -/
theorem isBelow_const (hT₀ : ∀ c : ℝ, 0 < c → (T₀.scale c).IsSame T₀) (hr : 0 < r)
    (h : ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z) :
    IsBelow (fun _ => T) T₀ r⁻¹ := fun s z hz hzr => by
  refine Target.scale_eq_of_mem (hT₀ _ (Real.exp_pos _)) (A := {z | z ∈ punctured ∧ ‖z.2‖ ≤ r})
    ⟨fun z hz => (h z hz.1 hz.2).1, fun z hz => (h z hz.1 hz.2).2⟩ hz
    ⟨smul_ne_zero (Real.exp_pos _).ne' hz, ?_⟩
  rw [inv_mul_le_iff₀ hr] at hzr
  rw [scaleFibre, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hzr

/-- The scalings of a target that agrees with an invariant one where covectors are long do so above
the necks. -/
theorem isAbove_scale {T₁ : Target} (hT₁ : ∀ c : ℝ, 0 < c → (T₁.scale c).IsSame T₁)
    (h : ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z) :
    IsAbove (fun s => T.scale (Real.exp s)) T₁ r := fun s z hz hzr => by
  refine Target.scale_eq_of_mem (hT₁ _ (Real.exp_pos _)) (A := {z | z ∈ punctured ∧ r ≤ ‖z.2‖})
    ⟨fun z hz => (h z hz.1 hz.2).1, fun z hz => (h z hz.1 hz.2).2⟩ hz
    ⟨smul_ne_zero (Real.exp_pos _).ne' hz, ?_⟩
  rwa [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm,
    ← Real.norm_of_nonneg (Real.exp_pos s).le, ← norm_smul] at hzr

variable {L : Set Phase} {R : ℝ} {ι ν : Type*} [Finite ι] {V : Cylinders ν} {N : Phase → Phase}
  {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)}
  {p : ι → Fin k} {c : ν} {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **Buildings of regular discs** are framed with one exponent. -/
theorem IsGluingSetting.exists_isStar (hG : IsGluingSetting 𝒯 L R V N δ) (hp : Function.Injective p)
    (hT : ∀ s, T s ∈ 𝒯) (hD : D.IsRegular 𝒯 L N) (hD' : StrictMono D.point)
    (hdisc : D.target ∈ 𝒯 ∧ IsEndDisc D.target L R V D.point c e D.map)
    (hE : ∀ i, (E i).IsRegular 𝒯 L N) (hE' : ∀ i, StrictMono (E i).point)
    (hlow : ∀ i, (E i).target ∈ 𝒯 ∧
      IsEndDisc (E i).target L R V (E i).point (e (p i)) (e' i) (E i).map)
    (hpos : 0 < V.action c ∧ ∀ i, 0 < V.action (e (p i)))
    (hab : ∃ b : ℝ, 0 ≤ b ∧ (b = 0 ∨ ∀ j ∉ range p, V.action (e j) < 0) ∧ IsAbove T D.target b)
    (hbe : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ (b = 0 ∨ ∀ j, 0 < V.action (e' i j)) ∧
      IsBelow T (E i).target b) :
    ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D E p c e e' T := by
  obtain ⟨d, hd, h1⟩ := hD.2
  choose hE₀ d' hd' h2 using hE
  have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, x < d' i := eventually_all.2 fun i =>
    (eventually_lt_nhds (hd' i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ', ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((h3.and ((eventually_lt_nhds hd).filter_mono
    nhdsWithin_le_nhds)).and ((eventually_lt_nhds hG.pos).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨δ', ⟨h6, h5⟩, hp, hT, ⟨hD.1, hD'⟩, fun i => ⟨hE₀ i, hE' i⟩, hdisc, hlow,
    (h1 δ' ⟨h6, h4⟩).1, fun i => (h2 i δ' ⟨h6, h3 i⟩).2, hG.exists_exponent, hpos, hab, hbe⟩

end KnotContact.Gluing

end
