/-
Lemmas only: a map of minus complexes is given by its coefficients at the top level.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching

/-!
# Coefficients at the top level

The minus complex of finitely many generators is generated over `F[U]` by the generators at the top
level.  So a map of minus complexes that commutes with `U` is given by coefficients, read off at
the top level, and these give a map of the complexes of every flavour, a chain map if the first
one is.

## Main definitions

* `FurtherProofs.FloerNaturality.topCoefficient`: the coefficients of a map of minus complexes.

## Main results

* `FurtherProofs.FloerNaturality.eq_levelMap_topCoefficient`: they give the map.
* `FurtherProofs.FloerNaturality.levelMap_topCoefficient_comm`: chain maps of every flavour.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {G G' G'' : Type*}

/-- Powers of `U` carry the top level down to every level of the minus flavour. -/
theorem lowerLevel_pow_top (x : G) (n : ℕ) :
    ((lowerLevel (ZMod 2) G Flavour.minus.levels) ^ n)
        (Finsupp.single (x, ⟨-1, by change _ < (0 : ℤ); norm_num⟩) 1) =
      Finsupp.single (x, ⟨-1 - (n : ℤ), by change _ < (0 : ℤ); omega⟩) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : (-1 - (n : ℤ)) - 1 ∈ Flavour.minus.levels := by change _ < (0 : ℤ); omega
    rw [pow_succ', Module.End.mul_apply, ih, lowerLevel, Finsupp.linearCombination_single,
      one_smul, dif_pos hm]
    exact congrArg (Finsupp.single · 1) (Prod.ext rfl (Subtype.ext (by push_cast; ring)))

/-- The top level of the minus flavour. -/
def topLevel : Flavour.minus.levels :=
  ⟨-1, by change _ < (0 : ℤ); norm_num⟩

/-- The coefficient at `n ≥ 0` of a map of minus complexes: that of `[y, -1 - n]` in the image of
`[x, -1]`. -/
def topCoefficient
    (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2))
    (x : G) (y : G') (n : ℤ) : ZMod 2 :=
  if h : 0 ≤ n then
    φ (Finsupp.single (x, topLevel) 1) (y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩)
  else 0

/-- Finitely many coefficients occur, none at a negative multiplicity. -/
theorem hasFiniteSupport_topCoefficient
    (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)) :
    HasFiniteSupport (topCoefficient φ) where
  neg x y n hn := by rw [topCoefficient, dif_neg (by omega)]
  finite x y := by
    refine ((φ (Finsupp.single (x, topLevel) 1)).support.finite_toSet.image
      fun p => -1 - (p.2 : ℤ)).subset fun n hn => ?_
    rw [Set.mem_ofPred_eq, topCoefficient] at hn
    split_ifs at hn with h
    · exact ⟨(y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩), Finsupp.mem_support_iff.2 hn,
        sub_sub_cancel _ _⟩
    · exact absurd rfl hn

/-- The image of a top level shows the coefficients. -/
theorem levelMap_top_apply [Finite G'] {a : G → G' → ℤ → ZMod 2} (ha : HasFiniteSupport a)
    (x : G) (y : G') {n : ℤ} (hn : 0 ≤ n) :
    levelMap a Flavour.minus.levels (Finsupp.single (x, topLevel) 1)
      (y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩) = a x y n := by
  rw [levelMap_single_apply (ha.isSummable _), one_mul]
  congr 1
  simp [topLevel]

/-- **The coefficients give the map**: a map that commutes with `U` is the map of its
coefficients. -/
theorem eq_levelMap_topCoefficient [Finite G']
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    (hU : φ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G' Flavour.minus.levels ∘ₗ φ) :
    φ = levelMap (topCoefficient φ) Flavour.minus.levels := by
  have ha := hasFiniteSupport_topCoefficient φ
  have top : ∀ x, φ (Finsupp.single (x, topLevel) 1) =
      levelMap (topCoefficient φ) Flavour.minus.levels (Finsupp.single (x, topLevel) 1) := by
    intro x
    refine Finsupp.ext fun ⟨y, j, hj⟩ => ?_
    have hj' : j < 0 := hj
    obtain ⟨n, hn, rfl⟩ : ∃ n, 0 ≤ n ∧ j = -1 - n := ⟨-1 - j, by omega, by ring⟩
    rw [levelMap_top_apply ha x y hn, topCoefficient, dif_pos hn]
  refine Finsupp.lhom_ext' fun ⟨x, j, hj⟩ => LinearMap.ext_ring ?_
  have hj' : j < 0 := hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = -1 - (m : ℤ) := ⟨(-1 - j).toNat, by omega⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← lowerLevel_pow_top x m]
  clear hj hj'
  induction m with
  | zero => exact top x
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ← LinearMap.comp_apply φ, hU, LinearMap.comp_apply,
      ih, lowerLevel_levelMap _ (ha.isSummable _) ha.neg]

/-- Equal maps of minus complexes have equal coefficients. -/
theorem eq_of_levelMap_minus [Finite G'] {a b : G → G' → ℤ → ZMod 2} (ha : HasFiniteSupport a)
    (hb : HasFiniteSupport b)
    (h : levelMap a Flavour.minus.levels = levelMap b Flavour.minus.levels) : a = b := by
  refine funext fun x => funext fun y => funext fun n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [ha.neg x y n hn, hb.neg x y n hn]
  · rw [← levelMap_top_apply ha x y hn, h, levelMap_top_apply hb x y hn]

/-- The composite on the levels of a flavour, as maps. -/
theorem levelMap_comp_levelMap [Finite G'] [Finite G''] {a : G → G' → ℤ → ZMod 2}
    {b : G' → G'' → ℤ → ZMod 2} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b)
    (f : Flavour) :
    levelMap b f.levels ∘ₗ levelMap a f.levels = levelMap (convolve a b) f.levels :=
  LinearMap.ext (levelMap_levelMap ha hb f)

/-- The coefficients of the identity. -/
theorem levelMap_id_coefficient (L : Set ℤ) :
    levelMap (pointCoefficient fun x y : G => y = x) L =
      (LinearMap.id : (G × L →₀ ZMod 2) →ₗ[ZMod 2] (G × L →₀ ZMod 2)) := by
  rw [levelMap_pointCoefficient_equiv (Equiv.refl G) (by simp) L]
  exact Finsupp.lmapDomain_id (ZMod 2) (ZMod 2)

/-- The identity has finitely many coefficients. -/
theorem hasFiniteSupport_id_coefficient :
    HasFiniteSupport (pointCoefficient fun x y : G => y = x) where
  neg x y n hn := if_neg fun h => absurd h.1 (by omega)
  finite x y := (Set.finite_singleton 0).subset fun n hn => by
    by_contra h
    exact hn (if_neg fun e => h e.1)

variable {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}

/-- A chain map stays one on every flavour. -/
theorem levelMap_topCoefficient_comm [Finite G] [Finite G'] (hc : HasFiniteSupport c)
    (hc' : HasFiniteSupport c')
    {φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
    (hφ : IsEquivariantChainMap (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelMap c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelMap c' Flavour.minus.levels) φ) (f : Flavour) :
    levelMap (topCoefficient φ) f.levels ∘ₗ levelMap c f.levels =
      levelMap c' f.levels ∘ₗ levelMap (topCoefficient φ) f.levels := by
  have ha := hasFiniteSupport_topCoefficient φ
  have e := eq_levelMap_topCoefficient hφ.1
  rw [levelMap_comp_levelMap hc ha, levelMap_comp_levelMap ha hc',
    eq_of_levelMap_minus (hc.convolve ha) (ha.convolve hc')
      (by rw [← levelMap_comp_levelMap hc ha, ← levelMap_comp_levelMap ha hc', ← e]; exact hφ.2)]

end FurtherProofs.FloerNaturality

end
