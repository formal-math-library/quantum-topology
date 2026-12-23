import Canon.Lemmas.FurtherNotions.CharacterDual.Connective
import Canon.Lemmas.FurtherNotions.CharacterDual.EilenbergMacLaneMap
import Canon.Lemmas.FurtherNotions.CharacterDual.RationalCocycles
import Canon.Lemmas.StableHomotopy.StageShift

/-!
# Spectra with homotopy in one degree

The suspensions of an Eilenberg–MacLane spectrum, and the maps between those of the rational
numbers.

## Main definitions

* `FurtherNotions.CharacterDual.IsConcentrated A a X`: the only homotopy group of `X` is `A`, in degree
  `a`.

## Main results

* `FurtherNotions.CharacterDual.IsConcentrated.eq_zero`: maps from the rational numbers in degree `a` to
  the rational numbers in degree `a + j` vanish for `j ≥ 2`.
-/

open CategoryTheory SequentialSpectrum CobordismProgram CobordismProgram.coherentMapsSpace
open FoundationalLemmas.EilenbergMacLaneSpectrum

noncomputable section

namespace FurtherNotions.CharacterDual

/-- The only homotopy group of the spectrum `X` is `A`, in the degree `a`. -/
structure IsConcentrated (A : Type) [AddCommGroup A] (a : ℤ) (X : SequentialSpectrum.{0}) :
    Prop where
  /-- The group in the degree `a` is `A`. -/
  nonempty_equiv : Nonempty (X.homotopyGroup a ≃* Multiplicative A)
  /-- The other homotopy groups are trivial. -/
  subsingleton : ∀ k ≠ a, Subsingleton (X.homotopyGroup k)

namespace IsConcentrated

variable {A : Type} [AddCommGroup A] {a : ℤ} {X Y : SequentialSpectrum.{0}}

/-- Suspension raises the degree by one. -/
theorem suspension (h : IsConcentrated A a X) : IsConcentrated A (a + 1) X.suspension where
  nonempty_equiv := by
    obtain ⟨e⟩ := h.nonempty_equiv
    exact ⟨(X.suspensionHomotopyGroupEquiv a).symm.trans e⟩
  subsingleton k hk := by
    obtain ⟨l, rfl⟩ : ∃ l : ℤ, k = l + 1 := ⟨k - 1, by omega⟩
    have := h.subsingleton l (by omega)
    exact (X.suspensionHomotopyGroupEquiv l).symm.toEquiv.subsingleton

/-- The loop spectrum lowers the degree by one. -/
theorem loop (h : IsConcentrated A (a + 1) X) : IsConcentrated A a X.loop where
  nonempty_equiv := by
    obtain ⟨e⟩ := h.nonempty_equiv
    exact ⟨(X.loopHomotopyGroupEquiv a).trans e⟩
  subsingleton k hk := by
    have := h.subsingleton (k + 1) (by omega)
    exact (X.loopHomotopyGroupEquiv k).toEquiv.subsingleton

/-- In degree zero these are the Eilenberg–MacLane spectra. -/
theorem exists_isEilenbergMacLane (h : IsConcentrated A 0 X) :
    ∃ θ : X.homotopyGroup 0 →* Multiplicative A, X.IsEilenbergMacLane θ := by
  obtain ⟨e⟩ := h.nonempty_equiv
  exact ⟨e.toMonoidHom, e.bijective, h.subsingleton⟩

/-- Two such spectra are isomorphic in the homotopy category, for a divisible group. -/
theorem nonempty_iso (hA : Module.Baer ℤ A) {n : ℕ} (hX : IsConcentrated A n X)
    (hY : IsConcentrated A n Y) :
    Nonempty (toHomotopyCategory.obj X ≅ toHomotopyCategory.obj Y) := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨θ, hθ⟩ := hX.exists_isEilenbergMacLane
    obtain ⟨θ', hθ'⟩ := hY.exists_isEilenbergMacLane
    obtain ⟨u, hu, -⟩ := exists_isIso_of_isEilenbergMacLane hA hθ hθ'
    exact ⟨asIso u⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih (X := X.loop) (Y := Y.loop) hX.loop hY.loop
    exact ⟨hoLoop.preimageIso e⟩

end IsConcentrated

section Cocycles

variable (A : Type) [AddCommGroup A] (m : ℕ)

/-- The spectrum of the cocycles from the degree `m + 2` on has its homotopy in that degree. -/
theorem isConcentrated_cocyclesFrom :
    IsConcentrated A (m + 2 : ℕ) (spectrumRealisation.obj (cocyclesFrom A m)) where
  nonempty_equiv := by
    let X := spectrumRealisation.obj (cocyclesFrom A m)
    have h₁ : ((m + 2 : ℕ) : ℤ).toNat = m + 2 := by omega
    have h₂ : (-((m + 2 : ℕ) : ℤ)).toNat = 0 := by omega
    let e : X.homotopyGroup (m + 2 : ℕ) ≃* (spectrumOf A).homotopyGroup 0 :=
      stageShift (m + 2 : ℕ) 0 (m + 2)
        (fun j => (spectrumOf A).castLevel
          (k := m + ((-((m + 2 : ℕ) : ℤ)).toNat + 2 + j) + 2)
          (k' := (-(0 : ℤ)).toNat + 2 + (m + 2 + j)) (by omega) (by omega))
        (fun j x => ((spectrumOf A).suspensionHom_castLevel
          (k := m + ((-((m + 2 : ℕ) : ℤ)).toNat + 2 + j) + 2)
          (k' := (-(0 : ℤ)).toNat + 2 + (m + 2 + j)) (m' := (0 : ℤ).toNat + 2 + (m + 2 + j))
          (by omega) (by omega) x).symm)
    exact ⟨e.trans (classEquiv A).symm⟩
  subsingleton k hk := by
    have key : ∀ z : (spectrumRealisation.obj (cocyclesFrom A m)).homotopyGroup k, z = 1 :=
      fun z => by
        obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf k z
        have := subsingleton_level A (p := k.toNat + 2 + j) (q := m + ((-k).toNat + 2 + j) + 2)
          (by omega) (by omega)
        rw [Subsingleton.elim (α := HomotopyGroup (Fin (k.toNat + 2 + j)) ((spectrumOf A).space
          (m + ((-k).toNat + 2 + j) + 2)) ((spectrumOf A).base _)) x 1]
        exact map_one _
    exact ⟨fun x y => (key x).trans (key y).symm⟩

end Cocycles

/-- **There are no maps from the rational numbers in the degree `a` to those in a degree higher by
two or more.** -/
theorem IsConcentrated.eq_zero {a : ℤ} {j : ℕ} (hj : 2 ≤ j) {X Y : SequentialSpectrum.{0}}
    (hX : IsConcentrated ℚ a X) (hY : IsConcentrated ℚ (a + j) Y) (u : HomotopyClasses X Y) :
    u = 0 := by
  obtain ⟨m, k, hm, hk⟩ : ∃ m k : ℕ, j < m + 2 ∧ a + k = (m + 2 : ℕ) :=
    ⟨j + a.toNat, (j + a.toNat + 2 - a).toNat, by omega, by omega⟩
  induction k generalizing a X Y with
  | zero =>
    obtain rfl : a = (m + 2 : ℕ) := by omega
    obtain ⟨e⟩ := hX.nonempty_iso (.of_divisible ℚ) (isConcentrated_cocyclesFrom ℚ m)
    obtain ⟨e'⟩ := IsConcentrated.nonempty_iso (n := m + j + 2) (.of_divisible ℚ)
      ((by push_cast; ring : ((m + 2 : ℕ) : ℤ) + j = (m + j + 2 : ℕ)) ▸ hY)
      (isConcentrated_cocyclesFrom ℚ (m + j))
    have h := eq_zero_of_rational hj hm (e.inv ≫ u ≫ e'.hom)
    rw [← cancel_epi e.inv, ← cancel_mono e'.hom, Category.assoc, h, Limits.comp_zero,
      Limits.zero_comp]
  | succ k ih =>
    refine hoSuspension.map_injective ?_
    rw [Functor.map_zero]
    exact ih hX.suspension ((by ring : a + j + 1 = a + 1 + j) ▸ hY.suspension) _
      (by push_cast at hk ⊢; omega)

end FurtherNotions.CharacterDual
