import Canon.Lemmas.FurtherNotions.CharacterDual.Connective
import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLane
import Mathlib.GroupTheory.Torsion

/-!
# Homomorphisms from `π_0` to the complex numbers

Serre proved that the stable stems in positive degrees are torsion groups, so that they have no
homomorphisms to `ℂ`. It follows that the spectrum that represents the homomorphisms from `π_0` to
`ℂ` is an Eilenberg–MacLane spectrum.

## Main results

* `FurtherNotions.CharacterDual.representsCharacters_of_isEilenbergMacLane`: the Eilenberg–MacLane
  spectrum of `ℂ` represents the homomorphisms from `π_0` to `ℂ`, when the positive stable stems are
  torsion groups.
* `FurtherNotions.CharacterDual.isMulTorsion_of_isAndersonDual`: the converse, for `Iℤ(1)`.
-/

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.CharacterDual

/-- A group without homomorphisms to a field of characteristic zero is a torsion group. -/
theorem isMulTorsion_of_subsingleton {G F : Type*} [CommGroup G] [Field F] [CharZero F]
    (h : Subsingleton (G →* Multiplicative F)) : IsMulTorsion G := by
  by_contra hG
  obtain ⟨g, hg⟩ := (not_isMulTorsion_iff G).1 hG
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_ker_le (M := F) (.of_divisible F)
    (zmultiplesHom (Additive G) (Additive.ofMul g)) (Int.castAddHom F) fun n hn => by
      rw [injective_zpow_iff_not_isOfFinOrder.2 hg ((zpow_zero g).symm ▸ hn : g ^ n = g ^ (0 : ℤ)),
        map_zero]
  have h1 : ψ (Additive.ofMul g) = 1 := by simpa using DFunLike.congr_fun hψ 1
  have h0 : ψ (Additive.ofMul g) = 0 := DFunLike.congr_fun (h.elim ψ.toMultiplicativeRight 1) g
  exact one_ne_zero (h1.symm.trans h0)

variable (hS : ∀ j : ℕ, 0 < j → IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j))
include hS

/-- The spectrum that represents the homomorphisms from `π_0` to `ℂ` is an Eilenberg–MacLane
spectrum, when the positive stable stems are torsion groups. -/
theorem isEilenbergMacLane_of_representsCharacters {K : SequentialSpectrum.{0}}
    {κ : K.homotopyGroup 0 →* Multiplicative ℂ} (hK : K.RepresentsCharacters κ) :
    K.IsEilenbergMacLane κ := by
  refine ⟨⟨injective_character_of_sphereUnit K κ (hK _).1, fun z => ?_⟩, fun k hk => ?_⟩
  · obtain ⟨H, θ, hH⟩ := exists_isEilenbergMacLane ℂ
    obtain ⟨g, hg⟩ := (hK H).2 θ
    obtain ⟨x, rfl⟩ := hH.1.2 z
    exact ⟨_, DFunLike.congr_fun hg x⟩
  rcases lt_or_gt_of_ne hk with h | h
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by omega⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_neg_character K κ hK j
    have (χ : sphereSpectrum.{0}.homotopyGroup j →* Multiplicative ℂ) : χ = 1 := by
      ext x
      obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 (hS j (by omega) x)
      have h : n • Multiplicative.toAdd (χ x) = 0 := by
        rw [← toAdd_pow, ← map_pow, hx, map_one, toAdd_one]
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    exact e.toEquiv.subsingleton_congr.2 ⟨fun a b => (this a).trans (this b).symm⟩
  · exact subsingleton_homotopyGroup_of_pos_of_character K κ (fun B => (hK B).1) k h

/-- The Eilenberg–MacLane spectrum of `ℂ` represents the homomorphisms from `π_0` to `ℂ`, when the
positive stable stems are torsion groups. -/
theorem representsCharacters_of_isEilenbergMacLane {H : SequentialSpectrum.{0}}
    {θ : H.homotopyGroup 0 →* Multiplicative ℂ} (hH : H.IsEilenbergMacLane θ) :
    H.RepresentsCharacters θ := by
  obtain ⟨K, κ, hK⟩ := exists_representsCharacters (Multiplicative ℂ) (.of_divisible ℂ)
  obtain ⟨a, ha, haθ⟩ := exists_isIso_of_isEilenbergMacLane (.of_divisible ℂ) hH
    (isEilenbergMacLane_of_representsCharacters hS hK)
  intro B
  refine (congrArg Function.Bijective (funext fun g => MonoidHom.ext fun x => ?_)).mpr
    ((hK B).comp (asIso a).homToEquiv.bijective)
  refine (haθ _).symm.trans (congrArg κ ?_)
  exact (ConcreteCategory.congr_hom ((hoHomotopyGroupCommGrp 0).map_comp g a) x).symm

omit hS in
/-- If there is a spectrum `Iℤ(1)`, the positive stable stems are torsion groups. -/
theorem isMulTorsion_of_isAndersonDual {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    {j : ℕ} (hj : 0 < j) : IsMulTorsion (sphereSpectrum.{0}.homotopyGroup j) := by
  obtain ⟨H, -, θ, -, -, hH, hR, -⟩ := hJ
  obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_neg_character H θ hR j
  have := hH.2 (-(j : ℤ)) (by omega)
  exact isMulTorsion_of_subsingleton e.symm.toEquiv.subsingleton

end FurtherNotions.CharacterDual
