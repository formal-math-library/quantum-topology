/-
Discs that converge to a chain of discs are near it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Near

/-!
# Near a chain of discs

Discs that converge to a chain are, as maps of the open half plane, near each of its discs in the
coordinate of this disc.  The coordinate of the next disc zooms in at the puncture where it hangs.

## Main results

* `KnotContact.Compactness.ChainLimit.eventually_isNearMap`.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k m : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- The units of length of the discs of a chain shrink from one to the next. -/
theorem ChainLimit.tendsto_unit_div (s : ChainLimit 𝒯 L R V m T a u c e) (l : Fin m) :
    Tendsto (fun n => s.unit n l.succ / s.unit n l.castSucc) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := s.tendstoChain.tendsto_radius l
  refine (h1.div_atTop h2).congr fun n => ?_
  have h3 := (s.tendstoChain.pos.2 n l).ne'
  have h4 := (s.tendstoChain.pos.1 n l.succ).1.ne'
  have h5 := (s.tendstoChain.pos.1 n l.castSucc).1.ne'
  field_simp

/-- **Discs that converge to a chain are near it**, as maps of the open half plane. -/
theorem ChainLimit.eventually_isNearMap (s : ChainLimit 𝒯 L R V m T a u c e) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {D : Fin (m + 1) → HalfMap}
    (hD : ∀ l, ∀ z : ℍ, D l z = s.map l z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ g : Fin (m + 1) → SL(2, ℝ), (∀ l, g l 1 0 = 0 ∧
      IsNearMap ε (HalfMap.move (g l) (s.factor n l) (U (s.index n))) (D l)) ∧
        ∀ l : Fin m, IsNearBoundary ε (((g l.castSucc)⁻¹ * g l.succ) • I) (s.joint l : ℝ) ∧
          IsNearBoundary ε (((g l.succ)⁻¹ * g l.castSucc) • I) ∞ := by
  have him : ∀ (z : ℍ) (x : ℝ), z.im ≤ ‖(z : ℂ) - x‖ := fun z x => by
    simpa [abs_of_pos z.im_pos] using Complex.abs_im_le_norm ((z : ℂ) - x)
  have hpos := s.tendstoChain.pos
  have hnear : ∀ᶠ n in atTop, ∀ l, ∀ v : HalfMap, (∀ z : ℍ, v z = scaleFibre (s.factor n l)
      (u (s.index n) (s.place n l + s.unit n l * z))) → IsNearMap ε v (D l) := by
    refine eventually_all.2 fun l => ?_
    obtain ⟨δ, hδ, hδD⟩ := exists_isNearMap_of_relDist
      (fun z => by rw [hD]; exact (s.isEndDisc l).snd_ne_zero z) hε
    filter_upwards [(s.tendstoChain.tendsto l).near ε hε δ hδ, eventually_all.2 fun i : Fin m =>
      (s.tendstoChain.tendsto_radius i).1.eventually_le_const hε, eventually_all.2 fun i : Fin m =>
      (s.tendstoChain.tendsto_radius i).2.eventually_ge_atTop ε⁻¹] with n hn hn1 hn2 v hv
    refine hδD v fun z hz hz' => ?_
    have ht := (hpos.1 n l).1
    rw [hv, hD]
    refine hn z ⟨z.im_pos.le, fun j h2 => ?_, ?_, ?_⟩ fun i => hz'.trans (him z _)
    · simpa [ht.ne', z.im_pos.ne'] using congrArg Complex.im h2
    · rintro i rfl
      have h1 := hn2 i
      rw [le_div_iff₀ ht] at h1
      nlinarith
    · rintro i rfl
      have h1 := hn1 i
      rw [div_le_iff₀ ht] at h1
      refine (h1.trans (mul_le_mul_of_nonneg_right hz' ht.le)).trans ?_
      have h2 := Complex.abs_im_le_norm
        (s.place n i.castSucc + s.unit n i.castSucc * (z : ℂ) - s.place n i.succ)
      simpa [abs_of_pos ht, abs_of_pos z.im_pos, mul_comm] using h2
  have hjoint : ∀ᶠ n in atTop, ∀ l : Fin m, s.unit n l.succ / s.unit n l.castSucc < ε ∧
      ‖((s.place n l.succ - s.place n l.castSucc) / s.unit n l.castSucc +
        s.unit n l.succ / s.unit n l.castSucc * Complex.I - s.joint l : ℂ)‖ < ε := by
    refine eventually_all.2 fun l => ((s.tendsto_unit_div l).eventually_lt_const hε).and ?_
    have h1 : Tendsto (fun n => ((s.place n l.succ - s.place n l.castSucc) / s.unit n l.castSucc +
        s.unit n l.succ / s.unit n l.castSucc * Complex.I - s.joint l : ℂ)) atTop (𝓝 0) := by
      have h2 := (((s.tendstoChain.tendsto l.castSucc).tendsto_point (.inr ⟨l, rfl⟩)).ofReal.add
        ((s.tendsto_unit_div l).ofReal.mul_const Complex.I)).sub_const (s.joint l : ℂ)
      simpa using h2
    exact h1.norm.eventually_lt_const (by simpa)
  filter_upwards [hnear, hjoint] with n hn hn1
  choose g hg0 hg using fun l => exists_smul_eq_add_mul (s.place n l) (hpos.1 n l).1
  refine ⟨g, fun l => ⟨hg0 l, hn l _ fun z => ?_⟩, fun l => ?_⟩
  · change ((U (s.index n) (g l • z)).1, _ • (U (s.index n) (g l • z)).2) = _
    rw [hU, hg]
    rfl
  obtain ⟨h1, h2⟩ := hn1 l
  have ht := (hpos.1 n l.castSucc).1
  have ht' := (hpos.1 n l.succ).1
  constructor
  · change ‖((((g l.castSucc)⁻¹ * g l.succ) • I : ℍ) : ℂ) - s.joint l‖ < ε
    have h3 := hg l.castSucc (((g l.castSucc)⁻¹ * g l.succ) • I)
    rw [← mul_smul, mul_inv_cancel_left, hg, coe_I] at h3
    convert h2 using 3
    have h4 : (s.unit n l.castSucc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    field_simp
    linear_combination -h3
  · have h3 := congrArg Complex.im (hg l.succ (((g l.succ)⁻¹ * g l.castSucc) • I))
    rw [← mul_smul, mul_inv_cancel_left, hg, coe_I] at h3
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    change ε⁻¹ < (((g l.succ)⁻¹ * g l.castSucc) • I : ℍ).im
    have h4 : s.unit n l.castSucc =
        s.unit n l.succ * (((g l.succ)⁻¹ * g l.castSucc) • I : ℍ).im := by simpa using h3
    rw [inv_lt_iff_one_lt_mul₀ hε]
    rw [div_lt_iff₀ ht, h4] at h1
    nlinarith

end KnotContact.Compactness
