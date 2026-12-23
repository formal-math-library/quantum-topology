/-
Discs with one positive end seen from places that move.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TurnedLimits

/-!
# Discs with one positive end

The actions of the half circles of a disc with one positive end, at infinity, are nonnegative, and
so are those of its limits.  So Möbius transformations that move such discs nearly to such a disc
cannot carry bounded points to infinity.

## Main results

* `KnotContact.Compactness.IsSetting.finite_halfAction_neg`: half circles of limits of discs.
* `KnotContact.Compactness.IsSetting.exists_affine`: the transformations are nearly affine.
-/

open Set Filter Topology Metric UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {T' : Target} {u : ℕ → ℂ → Phase} {w : ℂ → Phase} {c : ι}

/-- **Half circles of limits.**  If discs with positive actions at their punctures converge, in the
open half plane, to a curve, its half circles have nonnegative actions, but for finitely many. -/
theorem IsSetting.finite_halfAction_neg (h : IsSetting 𝒯 L R V) (hT : ∀ n, T n ∈ 𝒯) (hT' : T' ∈ 𝒯)
    (hTT' : TendstoTarget T T') {Z : ℕ → Finset ℝ} {e : ℕ → ℝ → ι}
    (hu : ∀ n, HasCylinderEnds (T n) L R V (Z n) c (e n) (u n))
    (hpos : ∀ n, ∀ a ∈ Z n, 0 < V.action (e n a)) {D : Set ℂ} (hD : Dᶜ.Finite)
    (hw : IsCurve T'.acs L upperHalf D w)
    (hconv : ∀ z : ℂ, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) (x : ℝ) :
    {r : ℝ | 0 < r ∧ T'.halfAction w x r < 0}.Finite := by
  obtain ⟨φ, S, hφ, hS, hlim⟩ := h.exists_subseq_sdiff hT hu (M := V.action c) (fun n => by
    rw [Finset.sum_congr rfl fun a ha => abs_of_pos (hpos n a ha), sub_add_cancel]) hw hconv
  have hfin : (D \ S)ᶜ.Finite := by
    rw [compl_sdiff]
    exact S.finite_toSet.union hD
  refine (hfin.image fun z : ℂ => ‖z - x‖).subset fun r hr => by_contra fun hrF => ?_
  obtain ⟨h1, h2⟩ := h.tendsto_halfAction_sdiff (fun n => hT (φ n)) hT'
    ⟨hTT'.1.comp hφ.tendsto_atTop, hTT'.2.comp hφ.tendsto_atTop⟩ (fun n => hu (φ n)) hw hS hlim hr.1
    fun z hz => by_contra fun hzD => hrF ⟨z, hzD, hz⟩
  exact hr.2.not_ge (ge_of_tendsto h2 (h1.mono fun n hn =>
    (hu _).halfAction_nonneg h (hT _) hr.1 (fun a ha _ => (hpos _ a ha).le) hn))

/-- **One positive end.**  Möbius transformations that move discs with one positive end, at
infinity, nearly to such a disc are nearly affine. -/
theorem IsSetting.exists_affine (h : IsSetting 𝒯 L R V) [Finite κ] {κ₁ : ℕ → Type*}
    [∀ n, Finite (κ₁ n)] {e : ∀ n, κ₁ n → ι} {e' : κ → ι} {a : ∀ n, κ₁ n → ℝ} {b : κ → ℝ} {c' : ι}
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c (e n) (u n))
    (hpos : ∀ n i, 0 < V.action (e n i)) (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c' e' w)
    (hc : 0 < V.action c') {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z) {W : HalfMap}
    (hW : ∀ z : ℍ, W z = w z) {g : ℕ → SL(2, ℝ)} {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hT : TendstoTarget (fun n => (T n).scale (s n)⁻¹) T')
    (hconv : Tendsto (fun n => (U n).move (g n) (s n)) atTop (𝓝 W)) :
    ∃ k : ℕ → SL(2, ℝ), (∀ n, (k n) 1 0 = 0) ∧ Tendsto (fun n => (g n)⁻¹ * k n) atTop (𝓝 1) := by
  refine exists_affine_of_eventually_lt fun M => by_contra fun hcon => ?_
  obtain ⟨φ, ξ, p, t, hφ, ht, hpt⟩ := exists_tendsto_turned hU hW hconv (not_eventually.1 hcon)
  choose _ Z e'' hZ he'' hũ using fun n =>
    (hu (φ n)).2.comp_affine h (hu (φ n)).1 (ht n) (p n) (hs (φ n))
  obtain ⟨-, Z', e₂, -, -, hw'⟩ := hw.2
  obtain ⟨D, hD, hcurve, h1⟩ := hw'.exists_turned h hw.1 hc ξ
  have hfin := h.finite_halfAction_neg
    (fun n => h.isFamily.scale_mem _ (hu (φ n)).1 _ (inv_pos.2 (hs (φ n)))) hw.1
    ⟨hT.1.comp hφ.tendsto_atTop, hT.2.comp hφ.tendsto_atTop⟩ hũ (fun n x hx => by
      obtain ⟨i, rfl⟩ : x ∈ range _ := hZ n ▸ Finset.mem_coe.2 hx
      rw [he'' n i]
      exact hpos (φ n) i) hD hcurve hpt 0
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∉ {r | 0 < r ∧ T'.halfAction (fun z => w (ξ - z⁻¹)) 0 r < 0} :=
    nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds fun h => lt_irrefl _ h.1)
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact h2 ⟨hr, h1⟩

end KnotContact.Compactness
