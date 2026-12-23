/-
Maps of minus complexes give maps of the complexes of every flavour.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.FlavourMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.TopLevels

/-!
# From minus complexes to the complexes of a flavour

A map of minus complexes that commutes with `U` has coefficients, and these give a map of the
complexes of every flavour.  This is compatible with composites, homotopies and homotopy inverses.
A minus complex with at most one generator is a free module of rank one at most over the
polynomials in `U`, so it has no automorphism but the identity.

## Main definitions

* `FurtherProofs.FloerNaturality.inFlavour f φ`: the map of complexes of the flavour `f`.

## Main results

* `FurtherProofs.FloerNaturality.inFlavour_comp`: composites.
* `FurtherProofs.FloerNaturality.areEquivariantlyHomotopic_inFlavour`: homotopies.
* `FurtherProofs.FloerNaturality.eq_id_of_comp_eq_id`: one generator has one automorphism.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels HeegaardFloer
open FurtherTheory.FloerNaturality.Associativity (HasFlavour)
open Polynomial (aeval aeval_eq_sum_range aeval_monomial coeff_eq_zero_of_natDegree_lt monomial)
open scoped Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {G G' G'' : Type*} {f : Flavour}

/-- The map of complexes of the flavour `f` with the coefficients of a map of minus complexes. -/
def inFlavour (f : Flavour)
    (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)) :
    (G × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × f.levels →₀ ZMod 2) :=
  levelMap (topCoefficient φ) f.levels

variable {φ ψ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (G' × Flavour.minus.levels →₀ ZMod 2)}
  {φ' : (G' × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G'' × Flavour.minus.levels →₀ ZMod 2)}

/-- Coefficients of minus maps have finite support. -/
theorem hasFiniteSupport_of_hasFlavour {c : G → G' → ℤ → ZMod 2} (hc : HasFlavour .minus c) :
    HasFiniteSupport c :=
  ⟨hc.neg, hc.finite topLevel.2⟩

/-- Coefficients of a relation have finite support. -/
theorem hasFiniteSupport_pointCoefficient (r : G → G' → Prop) :
    HasFiniteSupport (pointCoefficient r : G → G' → ℤ → ZMod 2) where
  neg x y k hk := if_neg fun h => hk.ne h.1
  finite x y := (Set.finite_singleton 0).subset fun k hk => by
    by_contra h
    exact hk (if_neg fun e => h e.1)

/-- An infinite sum counts as zero, so the coefficients of an injective map have finite support. -/
theorem hasFiniteSupport_of_injective {c : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (h : Function.Injective (levelMap c Flavour.minus.levels)) : HasFiniteSupport c where
  neg := hneg
  finite x y := by
    have hfin : (Function.support fun p : G' × Flavour.minus.levels =>
        Finsupp.single p (c x p.1 ((topLevel : ℤ) - p.2))).Finite := by
      by_contra hinf
      have h0 : levelMap c Flavour.minus.levels (Finsupp.single (x, topLevel) 1) = 0 := by
        rw [levelMap, Finsupp.linearCombination_single, one_smul]
        exact finsum_of_infinite_support hinf
      exact one_ne_zero (Finsupp.single_eq_zero.1 (h (h0.trans (map_zero _).symm)))
    refine (hfin.image fun p => (topLevel : ℤ) - p.2).subset fun n hn => ?_
    have hn0 : 0 ≤ n := not_lt.1 fun hlt => hn (hneg x y n hlt)
    refine ⟨(y, ⟨-1 - n, by change _ < (0 : ℤ); omega⟩), ?_, by simp [topLevel]⟩
    simpa [topLevel] using hn

section Finite

variable [Finite G']

/-- The coefficients of the map with given coefficients. -/
theorem topCoefficient_levelMap {c : G → G' → ℤ → ZMod 2} (hc : HasFiniteSupport c) :
    topCoefficient (levelMap c Flavour.minus.levels) = c :=
  eq_of_levelMap_minus (hasFiniteSupport_topCoefficient _) hc
    (eq_levelMap_topCoefficient (LinearMap.ext fun v =>
      (lowerLevel_levelMap _ (hc.isSummable _) hc.neg v).symm)).symm

/-- Maps given by coefficients keep them. -/
theorem inFlavour_levelMap {c : G → G' → ℤ → ZMod 2} (hc : HasFiniteSupport c) :
    inFlavour f (levelMap c Flavour.minus.levels) = levelMap c f.levels :=
  congrArg (levelMap · f.levels) (topCoefficient_levelMap hc)

/-- The map of the identity. -/
theorem inFlavour_id [Finite G] :
    inFlavour f (LinearMap.id : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] _) =
      LinearMap.id := by
  rw [← levelMap_id_coefficient, inFlavour_levelMap hasFiniteSupport_id_coefficient,
    levelMap_id_coefficient]

/-- The map in a flavour commutes with `U`. -/
theorem inFlavour_lowerLevel (φ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (G' × Flavour.minus.levels →₀ ZMod 2)) :
    inFlavour f φ ∘ₗ lowerLevel (ZMod 2) G f.levels =
      lowerLevel (ZMod 2) G' f.levels ∘ₗ inFlavour f φ :=
  have h := hasFiniteSupport_topCoefficient φ
  LinearMap.ext fun v => (lowerLevel_levelMap _ (h.isSummable _) h.neg v).symm

/-- **Composites** give composites. -/
theorem inFlavour_comp [Finite G'']
    (hφ : φ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G' Flavour.minus.levels ∘ₗ φ)
    (hφ' : φ' ∘ₗ lowerLevel (ZMod 2) G' Flavour.minus.levels =
      lowerLevel (ZMod 2) G'' Flavour.minus.levels ∘ₗ φ') :
    inFlavour f (φ' ∘ₗ φ) = inFlavour f φ' ∘ₗ inFlavour f φ := by
  have ha := hasFiniteSupport_topCoefficient φ
  have hb := hasFiniteSupport_topCoefficient φ'
  conv_lhs => rw [eq_levelMap_topCoefficient hφ, eq_levelMap_topCoefficient hφ',
    levelMap_comp_levelMap ha hb, inFlavour_levelMap (ha.convolve hb)]
  exact (levelMap_comp_levelMap ha hb f).symm

end Finite

section Homotopy

variable [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
  (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c')
include hc hc'

/-- Chain maps give chain maps. -/
theorem isEquivariantChainMap_inFlavour
    (hφ : IsEquivariantChainMap (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) φ) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) G f.levels) (levelDifferential c f.levels)
      (lowerLevel (ZMod 2) G' f.levels) (levelDifferential c' f.levels) (inFlavour f φ) :=
  ⟨inFlavour_lowerLevel φ, levelMap_topCoefficient_comm hc hc' hφ f⟩

/-- **Homotopic maps** give homotopic maps. -/
theorem areEquivariantlyHomotopic_inFlavour
    (h : AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) φ ψ) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G f.levels) (levelDifferential c f.levels)
      (lowerLevel (ZMod 2) G' f.levels) (levelDifferential c' f.levels) (inFlavour f φ)
      (inFlavour f ψ) := by
  obtain ⟨hφ, hψ, H, hH, he⟩ := h
  refine ⟨isEquivariantChainMap_inFlavour hc hc' hφ, isEquivariantChainMap_inFlavour hc hc' hψ,
    inFlavour f H, inFlavour_lowerLevel H, ?_⟩
  have ha := hasFiniteSupport_topCoefficient φ
  have hb := hasFiniteSupport_topCoefficient ψ
  have hh := hasFiniteSupport_topCoefficient H
  have hsum := (hh.convolve hc').add (hc.convolve hh)
  have key : topCoefficient φ = topCoefficient ψ +
      (convolve (topCoefficient H) c' + convolve c (topCoefficient H)) := by
    refine eq_of_levelMap_minus ha (hb.add hsum) ?_
    rw [levelMap_add (hb.isSummable _) (hsum.isSummable _),
      levelMap_add ((hh.convolve hc').isSummable _) ((hc.convolve hh).isSummable _),
      ← levelMap_comp_levelMap hh hc', ← levelMap_comp_levelMap hc hh,
      ← eq_levelMap_topCoefficient hφ.1, ← eq_levelMap_topCoefficient hψ.1,
      ← eq_levelMap_topCoefficient hH]
    exact (sub_eq_iff_eq_add' (a := φ)).1 he
  rw [inFlavour, key, levelMap_add (hb.isSummable _) (hsum.isSummable _),
    levelMap_add ((hh.convolve hc').isSummable _) ((hc.convolve hh).isSummable _),
    ← levelMap_comp_levelMap hh hc', ← levelMap_comp_levelMap hc hh]
  exact add_sub_cancel_left (levelMap (topCoefficient ψ) f.levels) _

/-- **Homotopy inverses** give homotopy inverses. -/
theorem isEquivariantHomotopyInverse_inFlavour
    {χ : (G' × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G × Flavour.minus.levels →₀ ZMod 2)}
    (h : IsEquivariantHomotopyInverse (lowerLevel (ZMod 2) G Flavour.minus.levels)
      (levelDifferential c Flavour.minus.levels) (lowerLevel (ZMod 2) G' Flavour.minus.levels)
      (levelDifferential c' Flavour.minus.levels) φ χ) :
    IsEquivariantHomotopyInverse (lowerLevel (ZMod 2) G f.levels) (levelDifferential c f.levels)
      (lowerLevel (ZMod 2) G' f.levels) (levelDifferential c' f.levels) (inFlavour f φ)
      (inFlavour f χ) := by
  obtain ⟨hφ, hχ, hl, hr⟩ := h
  refine ⟨isEquivariantChainMap_inFlavour hc hc' hφ, isEquivariantChainMap_inFlavour hc' hc hχ,
    ?_, ?_⟩
  · rw [← inFlavour_comp hφ.1 hχ.1, ← inFlavour_id]
    exact areEquivariantlyHomotopic_inFlavour hc hc hl
  · rw [← inFlavour_comp hχ.1 hφ.1, ← inFlavour_id]
    exact areEquivariantlyHomotopic_inFlavour hc' hc' hr

end Homotopy

/-- **One generator has one automorphism**: the identity. -/
theorem eq_id_of_comp_eq_id [Subsingleton G]
    {φ ψ : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G × Flavour.minus.levels →₀ ZMod 2)}
    (hφ : φ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G Flavour.minus.levels ∘ₗ φ)
    (hψ : ψ ∘ₗ lowerLevel (ZMod 2) G Flavour.minus.levels =
      lowerLevel (ZMod 2) G Flavour.minus.levels ∘ₗ ψ) (h : ψ ∘ₗ φ = LinearMap.id) :
    φ = LinearMap.id := by
  set U := lowerLevel (ZMod 2) G Flavour.minus.levels with hU
  have hpow : ∀ {χ : Module.End (ZMod 2) (G × Flavour.minus.levels →₀ ZMod 2)}, χ ∘ₗ U = U ∘ₗ χ →
      ∀ (p : (ZMod 2)[X]) v, χ (aeval U p v) = aeval U p (χ v) := fun {χ} hχ p v => by
    refine LinearMap.congr_fun (show Commute χ (aeval U p) from ?_) v
    rw [aeval_eq_sum_range]
    exact .sum_right _ _ _ fun i _ => ((show Commute χ U from hχ).pow_right i).smul_right _
  refine Finsupp.lhom_ext' fun ⟨x, j, hj⟩ => LinearMap.ext_ring ?_
  -- every chain is a polynomial in `U` on the top level, and only one
  let top : G × Flavour.minus.levels →₀ ZMod 2 := Finsupp.single (x, topLevel) 1
  have hcoef : ∀ (p : (ZMod 2)[X]) (n : ℕ),
      aeval U p top (x, ⟨-1 - (n : ℤ), by change _ < (0 : ℤ); omega⟩) = p.coeff n := fun p n => by
    have h1 : ∀ i : ℕ, (U ^ i) top (x, ⟨-1 - (n : ℤ), by change _ < (0 : ℤ); omega⟩) =
        if i = n then 1 else 0 := fun i => by
      rw [hU, show top = Finsupp.single (x, ⟨-1, by change _ < (0 : ℤ); norm_num⟩) 1 from rfl,
        lowerLevel_pow_top x i, Finsupp.single_apply]
      simp
    simp only [aeval_eq_sum_range, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      LinearMap.smul_apply, Finsupp.smul_apply, h1, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hgen : ∀ v, ∃ p : (ZMod 2)[X], aeval U p top = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add v w hv hw =>
      obtain ⟨p, rfl⟩ := hv
      obtain ⟨q, rfl⟩ := hw
      exact ⟨p + q, by simp⟩
    | single y r =>
      obtain ⟨y, i, hi⟩ := y
      obtain rfl : x = y := Subsingleton.elim _ _
      have hi' : i < 0 := hi
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -1 - (m : ℤ) := ⟨(-1 - i).toNat, by omega⟩
      refine ⟨monomial m r, ?_⟩
      rw [aeval_monomial, Module.End.mul_apply, hU,
        show top = Finsupp.single (x, ⟨-1, by change _ < (0 : ℤ); norm_num⟩) 1 from rfl,
        lowerLevel_pow_top x m, Module.algebraMap_end_apply,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  have htop : φ top = top := by
    obtain ⟨p, hp⟩ := hgen (φ top)
    obtain ⟨q, hq⟩ := hgen (ψ top)
    have h1 : aeval U (p * q) top = aeval U (1 : (ZMod 2)[X]) top := by
      rw [map_mul, Module.End.mul_apply, hq, ← hpow hψ, hp, map_one]
      exact LinearMap.congr_fun h top
    have h2 : p * q = 1 := Polynomial.ext fun n => by rw [← hcoef, h1, hcoef]
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h2)
    obtain rfl : r = 1 := (show ∀ r : ZMod 2, r ≠ 0 → r = 1 by decide) r hr.ne_zero
    rw [← hp, map_one, map_one, Module.End.one_apply]
  obtain ⟨p, hp⟩ := hgen (Finsupp.single (x, ⟨j, hj⟩) 1)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  rw [← hp, hpow hφ, htop]

end FurtherProofs.FloerNaturality

end
