import Canon.Bridge.Proofs.Surface.CurveGraph.AxisCurveGraph
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Published2.CurveConjugacy

/-!
# Axes and curves that match

Let `p` present the surface `S` as the quotient of the upper half-plane by a subgroup `Γ` of the
modular group. In the proofs on curve graphs an axis of a hyperbolic matrix of `Γ` matches a class
of essential simple closed curves of `S` when the matrix moves a lift of such a curve by one period.
Officially a conjugacy class of `Γ` belongs to the class of curves. Each of the two relations is
determined by the other.

## Main results

* `Published2.Links.Surface.axisMatches_iff`: an axis matches a class of curves exactly when the
  conjugacy class of one of the matrices with this axis belongs to the class of curves.
* `Published2.Links.Surface.corresponds_iff`: the conjugacy class of a matrix belongs to a class of
  curves exactly when the matrix has a matching axis and is not a proper power.
-/

open scoped MatrixGroups UpperHalfPlane
open Function Set

namespace Published2.Links.Surface

open _root_.Surface

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- The conjugacy class of the matrix `g` belongs to a class of curves exactly if some curve of the
class has a lift which `g` moves by one period. -/
theorem corresponds_mk_iff (hp : IsModularUniformization Γ p) (g : Γ) (a : EssentialCurveClass S) :
    CurveConjugacy.Corresponds p (ConjClasses.mk g) a ↔ ∃ C ∈ a, ∃ L, IsCurveLift Γ p C L g := by
  constructor
  · rintro ⟨g', hg', x, γ, hγ, ha⟩
    obtain ⟨j, hj⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
      (ConjClasses.mem_carrier_iff_mk_eq.1 hg'))
    have hpγ : p (g' • x) = p x := hp.map_smul g'.2 x
    obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap
      ((γ.map hp.isCoveringMap.continuous).cast rfl hpγ.symm)
    have hc : Continuous fun t : ℝ => ℓ (Circle.exp (2 * Real.pi * t)) := by fun_prop
    have h0 : p x = ℓ (Circle.exp (2 * Real.pi * 0)) := by simpa using (hℓ 0).symm
    obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts ⟨_, hc⟩ 0 x h0
    have hLp : ∀ t, p (L t) = ℓ (Circle.exp (2 * Real.pi * t)) := congrFun hL
    have hLγ : ∀ t : unitInterval, L t = γ t := congrFun (hp.isCoveringMap.eq_of_comp_eq
      (L.continuous.comp continuous_subtype_val) γ.continuous
      (funext fun t => (hLp t).trans (hℓ t)) 0 (by simpa using hL0))
    obtain ⟨k, hk, hLk⟩ := hp.exists_deck L.continuous fun t => by
      rw [hLp, hLp, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hLg : ∀ t, L (t + 1) = (g' : SL(2, ℤ)) • L t := fun t => by
      have h1 : k • x = (g' : SL(2, ℤ)) • x := by
        rw [← hL0, ← hLk, zero_add, hL0]
        exact (hLγ 1).trans γ.target
      rcases hp.isSurfaceGroup.eq_or_eq_neg_of_smul_eq hk g'.2 h1 with e | e <;> rw [hLk, e]
      rw [neg_modular_smul]
    have hfract : ∀ t : ℝ, p (L t) =
        p (γ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩) := fun t => by
      have h := map_add_intCast hLg (Int.fract t) ⌊t⌋
      rw [Int.fract_add_floor] at h
      rw [h, hp.map_smul (zpow_mem g'.2 _), ← hLγ]
    have hne : ∀ t : ℝ, (⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ :
        unitInterval) ∈ ({1}ᶜ : Set unitInterval) := fun t h =>
      (Int.fract_lt_one t).ne (congrArg Subtype.val h)
    have hlift : IsCurveLift Γ p (range (p ∘ γ)) L g' := by
      refine ⟨g'.2, L.continuous, hLg, ?_, fun t t' e => ?_⟩
      · exact Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (hfract t).symm⟩)
          (range_subset_iff.2 fun t => ⟨t, congrArg p (hLγ t)⟩)
      · rw [hfract, hfract] at e
        have h : Int.fract t = Int.fract t' := congrArg Subtype.val (hγ (hne t) (hne t') e)
        refine ⟨⌊t'⌋ - ⌊t⌋, ?_⟩
        rw [← Int.self_sub_floor, ← Int.self_sub_floor] at h
        push_cast
        linarith
    have he : (j : SL(2, ℤ)) * g' * (j : SL(2, ℤ))⁻¹ = g := congrArg Subtype.val hj
    exact ⟨_, ha, _, he ▸ hlift.translate hp j.2⟩
  · rintro ⟨C, hC, L, hL⟩
    have h1 : L 1 = g • L 0 := by
      rw [← zero_add (1 : ℝ), hL.map_add_one]
      rfl
    have hr : range (fun t : unitInterval => p (L t)) = C := by
      rw [← hL.range_eq]
      refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t, rfl⟩) (range_subset_iff.2 fun s => ?_)
      refine ⟨⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have h := map_add_intCast hL.map_add_one (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at h
      exact ((congrArg p h).trans (hp.map_smul (zpow_mem hL.mem _) _)).symm
    refine ⟨g, ConjClasses.mem_carrier_mk, L 0,
      ⟨⟨fun t => L t, hL.continuous.comp continuous_subtype_val⟩, rfl, h1⟩, fun s hs t ht e => ?_,
      hr.symm ▸ hC⟩
    have hlt : ∀ u : unitInterval, u ∈ ({1}ᶜ : Set unitInterval) → (u : ℝ) < 1 := fun u hu =>
      u.2.2.lt_of_ne fun h => hu (Subtype.ext h)
    obtain ⟨n, hn⟩ := hL.eq_imp s t e
    have h0 : n = 0 := by
      have h1 : n < 1 := by exact_mod_cast (by linarith [hlt t ht, s.2.1] : (n : ℝ) < 1)
      have h2 : -1 < n := by exact_mod_cast (by linarith [hlt s hs, t.2.1] : (-1 : ℝ) < n)
      omega
    exact Subtype.ext (by simpa [h0] using hn.symm)

/-- **Axes and curves that match.** Let `p` present the surface `S` as the quotient of the upper
half-plane by the group `Γ` of matrices. A class `c` of axes matches a class `a` of essential simple
closed curves exactly if there is a matrix with an axis of the class `c` whose conjugacy class in
the group `Γ` belongs to `a`. -/
theorem axisMatches_iff (hp : IsModularUniformization Γ p) (c : AxisClass Γ)
    (a : EssentialCurveClass S) :
    AxisMatches p c a ↔
      ∃ g : Γ, IsAxisOf (g : SL(2, ℤ)) c ∧ CurveConjugacy.Corresponds p (ConjClasses.mk g) a := by
  constructor
  · rintro ⟨C, L, k, hC, hL, hk⟩
    exact ⟨⟨k, hL.mem⟩, hk, (corresponds_mk_iff hp _ a).2 ⟨C, hC, L, hL⟩⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨C, hC, L, hL⟩ := (corresponds_mk_iff hp g a).1 h
    exact ⟨C, L, g, hC, hL, hg⟩

/-- A power of a power, up to the sign, is a power, up to the sign. -/
theorem eq_zpow_mul_or_neg {g h k : SL(2, ℤ)} {m n : ℤ} (hm : h = k ^ m ∨ h = -k ^ m)
    (hn : g = h ^ n ∨ g = -h ^ n) : g = k ^ (m * n) ∨ g = -k ^ (m * n) := by
  have hh : h ^ n = k ^ (m * n) ∨ h ^ n = -k ^ (m * n) := by
    rw [zpow_mul]
    rcases hm with rfl | rfl
    · exact .inl rfl
    · exact (Int.even_or_odd n).imp (·.neg_zpow _) (·.neg_zpow _)
  rcases hh with e | e <;> simpa [e, or_comm] using hn

/-- **Conjugacy classes and matching axes.** The conjugacy class of a matrix `g` of `Γ` belongs to a
class `a` of essential simple closed curves exactly if `g` has a simple axis whose class matches `a`
and `g` is not a proper power of another matrix of `Γ`, up to the sign. -/
theorem corresponds_iff [T2Space S] (hp : IsModularUniformization Γ p) (g : Γ)
    (a : EssentialCurveClass S) :
    CurveConjugacy.Corresponds p (ConjClasses.mk g) a ↔
      (∃ c : AxisClass Γ, IsAxisOf (g : SL(2, ℤ)) c ∧ AxisMatches p c a) ∧
        ∀ h ∈ Γ, ∀ n : ℤ, (g : SL(2, ℤ)) = h ^ n ∨ (g : SL(2, ℤ)) = -h ^ n → n.natAbs = 1 := by
  rw [corresponds_mk_iff hp]
  constructor
  · rintro ⟨C, hC, L, hL⟩
    have hg := hL.hyperbolic_of_isEssentialCurve hp hC.choose
    have hs := hL.isSimpleHyperbolic hp hg
    refine ⟨⟨_, ⟨hs, rfl⟩, C, L, g, hC, hL, hs, rfl⟩, fun h hh n hn => ?_⟩
    obtain ⟨_, k, -, hk, -, hk', -, -, -, -, hgen⟩ := hp.exists_axisLoop hs
    obtain ⟨m, hm⟩ := hgen h hh <| by
      rcases hn with e | e <;> rw [e]
      · exact Commute.self_zpow h n
      · exact (Commute.self_zpow h n).neg_right
    have h1 := hL.natAbs_eq_one_of_eq_zpow hp hg hk hk' (eq_zpow_mul_or_neg hm hn)
    rw [Int.natAbs_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1
  · rintro ⟨⟨c, hg, C, L, k, hC, hL, hk⟩, hprim⟩
    obtain ⟨hs, j, hj, hcomm⟩ := (isAxisOf_iff hk).1 hg
    have hL' := hL.translate hp hj
    obtain ⟨_, k₀, -, hk₀, -, hk₀', -, -, -, -, hgen⟩ := hp.exists_axisLoop hs
    obtain ⟨d, hd⟩ := hgen g g.2 (Commute.refl _)
    obtain ⟨d', hd'⟩ := hgen _ hL'.mem hcomm
    have h1 := hprim k₀ hk₀ d hd
    have h1' := hL'.natAbs_eq_one_of_eq_zpow hp (hk.conj hj).hyperbolic hk₀ hk₀' hd'
    have key : ∀ {H : ℝ → ℍ} {m : SL(2, ℤ)}, IsCurveLift Γ p C H m → (m = g ∨ m = -g) →
        ∃ C ∈ a, ∃ L, IsCurveLift Γ p C L g := fun {H m} hH hm =>
      ⟨C, hC, H, g.2, hH.continuous, fun t => by
        rcases hm with e | e <;> rw [hH.map_add_one, e]
        rw [neg_modular_smul], hH.range_eq, hH.eq_imp⟩
    rcases (by omega : d' = d ∨ d' = -d) with rfl | rfl
    · refine key hL' ?_
      rcases hd with u | u <;> rcases hd' with v | v <;> simp [u, v]
    · refine key hL'.reverse ?_
      have hneg : ∀ m : SL(2, ℤ), (-m)⁻¹ = -m⁻¹ := fun m =>
        inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
      rw [zpow_neg] at hd'
      rcases hd with u | u <;> rcases hd' with v | v <;> simp [u, v, hneg]

end Published2.Links.Surface
