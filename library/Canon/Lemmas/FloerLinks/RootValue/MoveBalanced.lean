/-
Maps of Reidemeister moves carry the monochrome functional and cycle by one power.
-/
import Canon.Lemmas.FloerLinks.RootValue.LocalMatrices
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# Root powers of Reidemeister moves

Of two homotopy inverse maps made of pieces, one from a ranked source carries the functional and
the other, into a ranked target, the cycle, and the two factors are inverse.  So if one of them is
a power of the value of a sphere both maps are balanced.  In a first or second move one side has
no crossing inside and is ranked; in a third move both sides must be.

## Main results

* `FloerLinks.RootValue.exists_balanced_of_functional`,
  `exists_balanced_of_vector`: the two criteria.
* `FloerLinks.RootValue.exists_isRootBalanced_of_crossingless`: a move with a crossingless side.
* `FloerLinks.RootValue.exists_isRootBalanced_of_ranked`: ranked sides.
-/

open GlFoam FoamCat FloerLinks.Monochrome

namespace FloerLinks.RootValue

open TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {m a : ℕ} {U : Set (ℝ × ℝ)}
  {F : GradedChainMap N D D' 0} {G : GradedChainMap N D' D 0}

/-- The factors of the functional of one and of the cycle of its homotopy inverse are inverse. -/
theorem mul_eq_one_of_carries (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (h : F.IsHomotopyInverse G) (b : Fin N) {w u : RatFunInt N}
    (hF : CarriesFunctional (monochromeFunctional D b) (monochromeFunctional D' b) (F.toFun 0) w)
    (hG : CarriesVector (monochromeCycle hD' b) (monochromeCycle hD b) (G.toFun 0) u) :
    w * u = 1 := by
  have hz := extendedDifferential_monochromeCycle (N := N) hD' b
  have e := value_eq_of_vector_functional (monochromeFunctional_differential hD b) hz hG hF
  rw [monochromeFunctional_monochromeCycle, mul_one] at e
  have e' := eq_of_sub_mem (monochromeFunctional_differential hD' b)
    ((homotopicInZero_of_isHomotopyInverse (isHomotopyInverse_symm h)).sub_mem hz)
  rw [extendedMap_id, monochromeFunctional_monochromeCycle, e] at e'
  exact e'

/-- A map that carries both by one power, and its inverse, are balanced. -/
theorem exists_balanced_of_both (h : F.IsHomotopyInverse G) {p : ℤ}
    (hF : IsRootBalanced p F) : (∃ q, IsRootBalanced q F) ∧ ∃ q, IsRootBalanced q G :=
  ⟨⟨p, hF⟩, -p, hF.inverse h⟩

/-- The functional carried by a power and the cycle of the inverse by some factor. -/
theorem exists_balanced_of_functional (h : F.IsHomotopyInverse G) {p : ℤ}
    (hF : ∀ b, CarriesFunctional (monochromeFunctional D b) (monochromeFunctional D' b)
      (F.toFun 0) (rootFactor p D D' b))
    (hG : ∀ (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) b, ∃ u,
      CarriesVector (monochromeCycle hD' b) (monochromeCycle hD b) (G.toFun 0) u) :
    (∃ q, IsRootBalanced q F) ∧ ∃ q, IsRootBalanced q G := by
  refine exists_balanced_of_both h (p := p) fun hD hD' b => ⟨hF b, ?_⟩
  obtain ⟨u, hu⟩ := hG hD hD' b
  exact hu.inverse (extendedDifferential_monochromeCycle hD' b) (isHomotopyInverse_symm h)
    (mul_eq_one_of_carries hD hD' h b (hF b) hu)

/-- The cycle of the inverse carried by a power and the functional by some factor. -/
theorem exists_balanced_of_vector (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (h : F.IsHomotopyInverse G) {p : ℤ}
    (hG : ∀ b, CarriesVector (monochromeCycle hD' b) (monochromeCycle hD b) (G.toFun 0)
      (rootFactor p D' D b))
    (hF : ∀ b, ∃ w, CarriesFunctional (monochromeFunctional D b) (monochromeFunctional D' b)
      (F.toFun 0) w) : (∃ q, IsRootBalanced q F) ∧ ∃ q, IsRootBalanced q G := by
  refine (exists_balanced_of_both (isHomotopyInverse_symm h) (p := p) fun _ _ b => ⟨?_, hG b⟩).symm
  obtain ⟨w, hw⟩ := hF b
  exact hw.inverse (monochromeFunctional_differential hD' b) h
    ((mul_comm _ _).trans (mul_eq_one_of_carries hD hD' h b hw (hG b)))

variable {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- **A move with a side without crossings inside is balanced.** -/
theorem exists_isRootBalanced_of_crossingless (hA : AgreeOutside D D' U m)
    (hs : IsMoveShape D U m a 0) (hF : IsLocalMapWith U m tf F) (hG : IsLocalMapWith U m tg G)
    (h : F.IsHomotopyInverse G) {through through' : Prop}
    (hn : IsNormalized U m through F ∨ IsNormalized U m through' G) :
    (∃ q, IsRootBalanced q F) ∧ ∃ q, IsRootBalanced q G := by
  have hr : ∀ r, IsRankedInside U (D.resolution r) :=
    isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.1 hs
  rcases hn with hn | hn
  · obtain ⟨p, hp⟩ := exists_carriesFunctional_of_isNormalized hA hF hr hn
    exact exists_balanced_of_functional h hp fun _ _ b =>
      exists_carriesVector hA.symm hG hr b
  · obtain ⟨p, hp⟩ := exists_carriesVector_of_isNormalized hA.symm hG hr hn
    exact exists_balanced_of_vector hA.2.2.2.1 hA.2.2.2.2.1 h hp fun b =>
      exists_carriesFunctional hA hF hr b

/-- A normalised map between ranked sides is balanced. -/
theorem exists_isRootBalanced_of_ranked (hA : AgreeOutside D D' U m)
    (hr : ∀ r, IsRankedInside U (D.resolution r)) (hr' : ∀ r, IsRankedInside U (D'.resolution r))
    (hF : IsLocalMapWith U m tf F) {through : Prop} (hn : IsNormalized U m through F) :
    ∃ q, IsRootBalanced q F := by
  obtain ⟨p, hp⟩ := exists_carriesFunctional_of_isNormalized hA hF hr hn
  refine ⟨p, fun hD hD' b => ⟨hp b, ?_⟩⟩
  obtain ⟨q, hq⟩ := exists_carriesVector_of_isNormalized hA hF hr' hn
  have hz := extendedDifferential_monochromeCycle (N := N) hD b
  have e₁ := (hp b).value hz
  have e₂ := (hq b).value (monochromeFunctional_differential hD' b)
  rw [monochromeFunctional_monochromeCycle, mul_one] at e₁
  rw [monochromeFunctional_monochromeCycle, mul_one, e₁] at e₂
  rw [e₂]
  exact hq b

end FloerLinks.RootValue
