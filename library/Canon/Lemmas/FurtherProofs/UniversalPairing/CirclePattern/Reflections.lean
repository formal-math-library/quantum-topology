/-
The reflections of a two-coloured graph of faces act on hyperbolic space as reflections.
-/
import Canon.Lemmas.Manifold3.ColourCover.AlgebraTorus
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Recognition

/-!
# The reflections of a square

Let the extension of the reflection group of a two-coloured graph of faces act on hyperbolic space
so that the even elements are the group of a complete hyperbolic structure.  The translations of a
square span the group of a cusp, where each reflection of the square inverts one of them and
commutes with the other.  So it acts as the reflection in a plane, and the action is faithful.

## Main results

* `Canon.CirclePattern.exists_refl_eq_gen`
* `Canon.CirclePattern.injective_of_isMedialSquare`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Hyperbolic Manifold3 CoxeterExtension

namespace Canon.CirclePattern

variable {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {κ : F → Bool}
  (hM : IsMedialGraph G D κ)

/-- The product of two reflections of one colour is even. -/
theorem gen_mul_gen_mem_ker {p q : F} (h : κ p = κ q) :
    gen hM.invariant p * gen hM.invariant q ∈
      (colourHom hM.invariant κ hM.colour_smul).ker := by
  rw [MonoidHom.mem_ker, map_mul, colourHom, lift_gen, lift_gen, h]
  exact funext fun k => Int.units_mul_self _

/-- A reflection inverts its product with another one. -/
theorem gen_mul_mul_gen (p q : F) :
    gen hM.invariant p * (gen hM.invariant p * gen hM.invariant q) * gen hM.invariant p =
      (gen hM.invariant p * gen hM.invariant q)⁻¹ := by
  rw [← mul_assoc, gen_mul_self, one_mul, mul_inv_rev, inv_gen, inv_gen]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  (e : (colourHom hM.invariant κ hM.colour_smul).ker ≃* S.Γ)
  {ρ : Ext hM.invariant →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  (hρ : ∀ h : (colourHom hM.invariant κ hM.colour_smul).ker, ρ h = e h)
  {a c v v' : F} (hs : IsMedialSquare D κ a c v v')
include hρ

/-- Even elements act faithfully. -/
theorem eq_one_of_mem_ker {z : Ext hM.invariant}
    (hz : z ∈ (colourHom hM.invariant κ hM.colour_smul).ker) (h : ρ z = 1) : z = 1 :=
  congrArg Subtype.val (e.map_eq_one_iff.1 (Subtype.ext ((hρ ⟨z, hz⟩).symm.trans h)))

include hs

/-- **The reflections of a square act as reflections.** -/
theorem exists_refl_eq_gen :
    (∃ w : Wall, w.refl = ρ (gen hM.invariant a)) ∧
      ∃ w : Wall, w.refl = ρ (gen hM.invariant v) := by
  have key : ∀ {p q r t : F}, κ p = κ q → κ r = κ t → D.Adj p r → D.Adj p t → D.Adj q r →
      D.Adj q t → (∀ m n : ℤ, (gen hM.invariant p * gen hM.invariant q) ^ m *
        (gen hM.invariant r * gen hM.invariant t) ^ n = 1 → m = 0 ∧ n = 0) →
      ∃ w : Wall, w.refl = ρ (gen hM.invariant p) := by
    intro p q r t hpq hrt hpr hpt hqr hqt hind
    have hT := gen_mul_gen_mem_ker hM hpq
    have hU := gen_mul_gen_mem_ker hM hrt
    have hpU := (commute_gen hM.invariant hpr).mul_right (commute_gen hM.invariant hpt)
    have hqU := (commute_gen hM.invariant hqr).mul_right (commute_gen hM.invariant hqt)
    refine exists_refl_eq_of_cusp S.free S.properlyDiscontinuous
      (hρ ⟨_, hT⟩ ▸ (e ⟨_, hT⟩).2) (hρ ⟨_, hU⟩ ▸ (e ⟨_, hU⟩).2) ((hpU.mul_left hqU).map ρ)
      (fun m n h => hind m n (eq_one_of_mem_ker hM S e hρ
        (mul_mem (zpow_mem hT m) (zpow_mem hU n)) (by rw [map_mul, map_zpow, map_zpow, h])))
      (by rw [← map_mul, gen_mul_self, map_one])
      (by rw [← map_mul, ← map_mul, gen_mul_mul_gen hM, map_inv]) (hpU.map ρ)
  have hc := hM.commute_translations hs
  exact ⟨key (hs.plain_left.trans hs.plain_right.symm) (hs.shaded_left.trans hs.shaded_right.symm)
      hs.adj_left_left hs.adj_left_right hs.adj_right_left hs.adj_right_right
      fun m n h => hM.translations_independent hs h,
    key (hs.shaded_left.trans hs.shaded_right.symm) (hs.plain_left.trans hs.plain_right.symm)
      hs.adj_left_left.symm hs.adj_right_left.symm hs.adj_left_right.symm hs.adj_right_right.symm
      fun m n h => (hM.translations_independent hs ((hc.zpow_zpow n m).eq.trans h)).symm⟩

/-- **The action is faithful.** -/
theorem injective_of_isMedialSquare (htf : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) :
    Function.Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun z hz => ?_
  obtain ⟨y, hy, r, hr, rfl⟩ := hM.exists_ker_mul_eq hs.plain_left hs.shaded_left z
  have hav := commute_gen hM.invariant hs.adj_left_left
  have hT := gen_mul_gen_mem_ker hM (hs.plain_left.trans hs.plain_right.symm)
  have hU := gen_mul_gen_mem_ker hM (hs.shaded_left.trans hs.shaded_right.symm)
  -- the even factor has order at most two
  have hr2 : r * r = 1 := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact one_mul 1
    · exact gen_mul_self _ _
    · exact gen_mul_self _ _
    · rw [hav.symm.mul_mul_mul_comm, gen_mul_self, gen_mul_self, one_mul]
  have hyr : ρ y = ρ r := by
    rw [map_mul] at hz
    rw [eq_inv_of_mul_eq_one_left hz, inv_eq_of_mul_eq_one_left (by rw [← map_mul, hr2, map_one])]
  have hy1 : y = 1 := eq_one_of_pow_eq_one_of_colour hM.invariant κ hM.colour_smul hM.colour_ne htf
    hy two_ne_zero (eq_one_of_mem_ker hM S e hρ (pow_mem hy 2) (by
      rw [map_pow, hyr, ← map_pow, pow_two, hr2, map_one]))
  subst hy1
  rw [one_mul] at hz ⊢
  -- a factor other than the identity inverts a translation
  have key : ∀ {T : Ext hM.invariant}, T ∈ (colourHom hM.invariant κ hM.colour_smul).ker →
      r * T * r = T⁻¹ → T ^ (2 : ℤ) = 1 := fun {T} hT h => by
    have h' := congrArg ρ h
    rw [map_mul, map_mul, hz, one_mul, mul_one, map_inv] at h'
    refine eq_one_of_mem_ker hM S e hρ (zpow_mem hT 2) ?_
    rw [zpow_two, map_mul]
    nth_rw 2 [h']
    exact mul_inv_cancel _
  rcases hr with rfl | rfl | rfl | rfl
  · rfl
  · have := hM.translations_independent hs (i := 2) (j := 0) (by
      rw [key hT (gen_mul_mul_gen hM a c), zpow_zero, one_mul])
    simp at this
  · have := hM.translations_independent hs (i := 0) (j := 2) (by
      rw [key hU (gen_mul_mul_gen hM v v'), zpow_zero, one_mul])
    simp at this
  · have hvT := (hav.mul_left (commute_gen hM.invariant hs.adj_right_left)).symm
    have := hM.translations_independent hs (i := 2) (j := 0) (by
      rw [key hT ?_, zpow_zero, one_mul]
      rw [mul_assoc (gen hM.invariant a), hvT.eq, hav.eq, mul_assoc, mul_assoc,
        ← mul_assoc (gen hM.invariant v), gen_mul_self, one_mul, ← mul_assoc, gen_mul_mul_gen hM])
    simp at this

end Canon.CirclePattern

end
