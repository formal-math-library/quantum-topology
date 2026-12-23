/-
The hat homology of a complex with two generators.
-/
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact

/-!
# Two generators

The homology of the hat levels of a complex over `ℤ` with two generators, the first of which is sent
to a multiple of the second: it is free of rank two when the multiple is zero and is otherwise
cyclic of that order.

## Main results

* `FurtherTheory.OrientationSystems.nonempty_hat_equiv_of_eq_zero`: no differential.
* `FurtherTheory.OrientationSystems.nonempty_hat_equiv_of_ne_zero`: a differential.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis

noncomputable section

namespace FurtherTheory.OrientationSystems

/-- A map that is onto on cycles, with the boundaries as kernel, gives the homology. -/
theorem nonempty_addEquiv_of_cycles {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup A] {U δ : Module.End R M} (h : Commute U δ) (F : M →+ A)
    (hF : ∀ v, δ v = 0 → (F v = 0 ↔ v ∈ LinearMap.range δ))
    (hs : ∀ a, ∃ v, δ v = 0 ∧ F v = a) : Nonempty (polynomialHomology U δ ≃+ A) := by
  choose s hs hFs using hs
  have key : ∀ v w (hv : δ v = 0) (hw : δ w = 0), F v = F w →
      cycleClass h v hv = cycleClass h w hw := fun v w hv hw e =>
    cycleClass_eq h ((hF _ (by rw [map_sub, hv, hw, sub_zero])).1 (by rw [map_sub, e, sub_self]))
  let g : A →+ polynomialHomology U δ := AddMonoidHom.mk' (fun a => cycleClass h (s a) (hs a))
    fun a b => (key _ (s a + s b) _ (by rw [map_add, hs, hs, add_zero])
      (by rw [map_add, hFs, hFs, hFs])).trans
        (FloerAnalysis.PolynomialHomology.cycleClass_add h _ _ (hs a) (hs b))
  refine ⟨(AddEquiv.ofBijective g
    ⟨(injective_iff_map_eq_zero g).2 fun a ha => ?_, fun c => ?_⟩).symm⟩
  · rw [← hFs a]
    exact (hF _ (hs a)).2 ((cycleClass_eq_zero h (hv := hs a)).1 ha)
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    exact ⟨F v, key _ _ (hs _) hv (hFs _)⟩

variable {G : Type*} {x y : G} {c : G → G → ℤ → ℤ}

/-- The one level of the hat flavour. -/
abbrev hatLevel : Flavour.hat.levels := ⟨0, rfl⟩

/-- There is no other level. -/
theorem eq_hatLevel (i : Flavour.hat.levels) : i = hatLevel := Subtype.ext i.2

/-- On the hat flavour `U` is zero, so it commutes with the differential. -/
theorem commute_hat : Commute (lowerLevel ℤ G Flavour.hat.levels)
    (levelDifferential c Flavour.hat.levels) := by
  have h : lowerLevel ℤ G Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p r => by
    have hp : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
      have h0 : (p.2 : ℤ) = 0 := p.2.2
      have h1 : (p.2 : ℤ) - 1 = 0 := h
      omega
    simp [lowerLevel, hp]
  exact h ▸ Commute.zero_left _

variable (hxy : x ≠ y) (hG : ∀ u, u = x ∨ u = y)
  (hc : ∀ u v n, c u v n ≠ 0 → u = x ∧ v = y ∧ n = 0)

include hc in
/-- The differential sends the first generator to a multiple of the second. -/
theorem levelDifferential_apply (v : G × Flavour.hat.levels →₀ ℤ) :
    levelDifferential c Flavour.hat.levels v =
      Finsupp.single (y, hatLevel) (v (x, hatLevel) * c x y 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, hv, hw, Finsupp.add_apply, add_mul, Finsupp.single_add]
  | single p r =>
    obtain ⟨u, i⟩ := p
    obtain rfl := eq_hatLevel i
    by_cases hu : u = x
    · subst hu
      rw [levelDifferential_single_of_forall c u y hatLevel hatLevel r fun p hp => ?_,
        Finsupp.single_eq_same, sub_self]
      by_contra h
      exact hp (Prod.ext (hc _ _ _ h).2.1 (eq_hatLevel _))
    · rw [levelDifferential_single_of_forall_eq_zero c u hatLevel r fun p => ?_,
        Finsupp.single_eq_of_ne (by simpa [eq_comm] using hu), zero_mul, Finsupp.single_zero]
      by_contra h
      exact hu (hc _ _ _ h).1

include hxy hG in
/-- An element is its two coefficients. -/
theorem eq_single_add_single (v : G × Flavour.hat.levels →₀ ℤ) :
    v = Finsupp.single (x, hatLevel) (v (x, hatLevel)) +
      Finsupp.single (y, hatLevel) (v (y, hatLevel)) := by
  ext ⟨u, i⟩
  obtain rfl := eq_hatLevel i
  rcases hG u with rfl | rfl
  · simp [hxy.symm]
  · simp [hxy]

include hxy hG hc

/-- **Without differential the homology is free of rank two.** -/
theorem nonempty_hat_equiv_of_eq_zero (h0 : c x y 0 = 0) :
    Nonempty (levelHomology c Flavour.hat.levels ≃+ ℤ × ℤ) := by
  have hδ : ∀ v, levelDifferential c Flavour.hat.levels v = 0 := fun v => by
    rw [levelDifferential_apply hc, h0, mul_zero, Finsupp.single_zero]
  refine nonempty_addEquiv_of_cycles commute_hat
    ((Finsupp.applyAddHom (x, hatLevel)).prod (Finsupp.applyAddHom (y, hatLevel)))
    (fun v _ => ⟨fun h => ?_, ?_⟩) fun a =>
      ⟨Finsupp.single (x, hatLevel) a.1 + Finsupp.single (y, hatLevel) a.2, hδ _, ?_⟩
  · have h1 : v (x, hatLevel) = 0 := congrArg Prod.fst h
    have h2 : v (y, hatLevel) = 0 := congrArg Prod.snd h
    rw [eq_single_add_single hxy hG v, h1, h2, Finsupp.single_zero, Finsupp.single_zero, add_zero]
    exact zero_mem _
  · rintro ⟨w, rfl⟩
    rw [hδ, map_zero]
  · refine Prod.ext ?_ ?_ <;> simp [hxy, hxy.symm]

/-- **With a differential the homology is cyclic** of the order of its coefficient. -/
theorem nonempty_hat_equiv_of_ne_zero {e : ℕ} [NeZero e] (he : (c x y 0).natAbs = e) :
    Nonempty (levelHomology c Flavour.hat.levels ≃+ ZMod e) := by
  have hne : c x y 0 ≠ 0 := fun h => NeZero.ne e (by rw [← he, h, Int.natAbs_zero])
  refine nonempty_addEquiv_of_cycles commute_hat
    ((Int.castAddHom (ZMod e)).comp (Finsupp.applyAddHom (y, hatLevel))) (fun v hv => ?_)
    fun a => ?_
  · rw [levelDifferential_apply hc, Finsupp.single_eq_zero, mul_eq_zero, or_iff_left hne] at hv
    have h1 : (v (y, hatLevel) : ZMod e) = 0 ↔ c x y 0 ∣ v (y, hatLevel) := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← he, Int.natAbs_dvd]
    refine h1.trans ⟨fun ⟨k, hk⟩ => ⟨Finsupp.single (x, hatLevel) k, ?_⟩, fun ⟨w, hw⟩ => ?_⟩
    · rw [levelDifferential_apply hc, eq_single_add_single hxy hG v, hv, hk]
      simp [mul_comm]
    · rw [← hw, levelDifferential_apply hc, Finsupp.single_eq_same]
      exact dvd_mul_left _ _
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨Finsupp.single (y, hatLevel) k, ?_, ?_⟩
    · rw [levelDifferential_apply hc]
      simp [hxy.symm]
    · simp

end FurtherTheory.OrientationSystems

end
