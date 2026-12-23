/-
The hat versions of the maps of the plus cone, on the parts killed by the variable.
-/
import Canon.Lemmas.KnotFloer.HatCone.KilledHomology
import Canon.Lemmas.KnotFloer.PlusCone.TowerLift

/-!
# `v̂ₛ` and `ĥₛ` from `vₛ` and `hₛ`

The part of `A⁺ₛ` killed by `U` is the hook `Âₛ`.  Followed by the functional on `B⁺` that reads
the class of the three-sphere, the maps `vₛ` and `hₛ` give functionals on its homology.  The
translations between the `A⁺` compare them at different labels.

## Main definitions

* `KnotFloer.HatCone.hatSpace C s`: the homology of the part of `A⁺ₛ` killed by `U`.
* `KnotFloer.HatCone.vHat`, `KnotFloer.HatCone.hHat`: the two functionals.

## Main results

* `KnotFloer.HatCone.vHat_hatClass_eq_iff`, `hHat_hatClass_eq_iff`: their values.
* `KnotFloer.HatCone.vHat_translate`, `hHat_translate`: the translations.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

namespace KnotFloer.SurgeryFormula.Tower

/-- The variable of a tower commutes with its differential. -/
theorem commute {B : Type*} (T : Tower B) : Commute T.U T.d :=
  LinearMap.ext T.U_d

end KnotFloer.SurgeryFormula.Tower

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} {s t k : ℤ}

variable (C s) in
/-- The homology of the part of `A⁺ₛ` killed by `U`. -/
abbrev hatSpace : ModuleCat (ZMod 2) :=
  differentialHomology (killedPart (aTower C s).commute)

/-- The class of a cycle of `A⁺ₛ` killed by `U`. -/
def hatClass (x : (aComplex C s).Chain) (hU : (aTower C s).U x = 0)
    (hd : (aTower C s).d x = 0) : hatSpace C s :=
  homologyMk _ ⟨⟨x, hU⟩, Subtype.ext hd⟩

/-- Every class is that of such a cycle. -/
theorem exists_hatClass_eq (a : hatSpace C s) : ∃ x hU hd, hatClass x hU hd = a := by
  obtain ⟨⟨⟨x, hU⟩, hd⟩, rfl⟩ := homologyMk_surjective _ a
  exact ⟨x, hU, congrArg Subtype.val hd, rfl⟩

/-- Such a class vanishes exactly when the cycle bounds an element killed by `U`. -/
theorem hatClass_eq_zero {x : (aComplex C s).Chain} {hU hd} :
    hatClass x hU hd = 0 ↔ ∃ u, (aTower C s).U u = 0 ∧ (aTower C s).d u = x := by
  rw [hatClass, homologyMk_eq_zero_iff]
  exact ⟨fun ⟨⟨u, hu⟩, e⟩ => ⟨u, hu, congrArg Subtype.val e⟩,
    fun ⟨u, hu, e⟩ => ⟨⟨u, hu⟩, Subtype.ext e⟩⟩

/-- The generators that carry the elements killed by `U` stand at one place each. -/
theorem eq_neg_max_of_killed {x : (aComplex C s).Chain} (hU : (aTower C s).U x = 0)
    {p : (aComplex C s).basis} (hp : x p ≠ 0) :
    p.1.2 = -max 0 (C.alexander p.1.1 - s) := by
  have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
  by_contra hne
  have h1 : (p.1.1, p.1.2 - 1) ∈ (aComplex C s).basis :=
    show (0 : ℤ) ≤ max (p.1.2 - 1) (p.1.2 - 1 + C.alexander p.1.1 - s) by omega
  refine hp ?_
  rw [← PlusCone.projection_shift_apply 1 _ _ x p h1]
  exact DFunLike.congr_fun hU _

/-- A translate that leaves the target at every such place kills the elements killed by `U`. -/
theorem projection_eq_zero_of_killed {Q : Set (G × ℤ)} (k : ℤ)
    (hQ : ∀ g, (g, -max 0 (C.alexander g - s) - k) ∉ Q) {x : (aComplex C s).Chain}
    (hU : (aTower C s).U x = 0) :
    projection (infinityShift G k) (aComplex C s).basis Q x = 0 := by
  rw [← Finsupp.sum_single x, map_finsuppSum]
  refine Finset.sum_eq_zero fun p hp => ?_
  show projection (infinityShift G k) _ Q (single p (x p)) = 0
  rw [← smul_single_one, map_smul, projection_shift_single_eq_zero, smul_zero]
  rw [eq_neg_max_of_killed hU (mem_support_iff.1 hp)]
  exact hQ p.1.1

/-- The hook is finite. -/
theorem finite_killedPart : FiniteDimensional (ZMod 2) (LinearMap.ker (aTower C s).U) := by
  have := C.finite_generator
  let H : Set (aComplex C s).basis := {p | p.1.2 = -max 0 (C.alexander p.1.1 - s)}
  have hH : H.Finite := ((Set.finite_range fun g => (g, -max 0 (C.alexander g - s))).preimage
    Subtype.val_injective.injOn).subset fun p (hp : p.1.2 = _) => ⟨p.1.1, Prod.ext rfl hp.symm⟩
  have : Finite H := hH.to_subtype
  have : FiniteDimensional (ZMod 2) (supported (ZMod 2) (ZMod 2) H) :=
    (supportedEquivFinsupp (R := ZMod 2) (M := ZMod 2) H).symm.finiteDimensional
  exact Submodule.finiteDimensional_of_le (S₂ := supported (ZMod 2) (ZMod 2) H)
    fun x hx p hp => eq_neg_max_of_killed hx (mem_support_iff.1 hp)

instance instFiniteHatSpace (C : KnotComplex G) (s : ℤ) :
    FiniteDimensional (ZMod 2) (hatSpace C s) :=
  have := finite_killedPart (C := C) (s := s)
  finite_differentialHomology _

/-- The values of `hₛ`, which ends in the chosen flip. -/
theorem horizontalMap_apply (hC : HasFlipEquivalence C) (x : (aComplex C s).Chain) :
    (horizontalMap C s hC).1 x = (flipEquivalence C hC).1
      (projection (infinityShift G s) (aComplex C s).basis (bComplex' C).basis x) :=
  rfl

section Functional

variable (hcol : HasSphereColumn C)

/-- The functional on `B⁺` that is one on the class of the three-sphere and zero on boundaries. -/
def columnValue : (bComplex C).Chain →ₗ[ZMod 2] ZMod 2 :=
  hcol.choose_spec.exists_functional.choose

/-- It vanishes on boundaries. -/
theorem columnValue_d (v : (bComplex C).Chain) :
    columnValue hcol ((columnTower C).d v) = 0 :=
  hcol.choose_spec.exists_functional.choose_spec.2.1 v

/-- It is one on the class. -/
theorem columnValue_choose : columnValue hcol hcol.choose = 1 :=
  hcol.choose_spec.exists_functional.choose_spec.1

/-- Its value on a cycle killed by `U` is the coefficient of the class. -/
theorem columnValue_eq_iff {w : (bComplex C).Chain} (hU : (columnTower C).U w = 0)
    (hd : (columnTower C).d w = 0) {a : ZMod 2} :
    columnValue hcol w = a ↔ w - a • hcol.choose ∈ LinearMap.range (columnTower C).d := by
  refine ⟨fun h => ?_, fun ⟨u, hu⟩ => ?_⟩
  · obtain ⟨b, u, -, rfl⟩ := hcol.choose_spec.span w hU hd
    rw [map_add, map_smul, columnValue_d, columnValue_choose, add_zero, smul_eq_mul,
      mul_one] at h
    subst h
    rw [add_sub_cancel_left]
    exact LinearMap.mem_range_self _ u
  · have := congrArg (columnValue hcol) hu
    rw [columnValue_d, map_sub, map_smul, columnValue_choose, smul_eq_mul, mul_one] at this
    exact sub_eq_zero.1 this.symm

/-- It vanishes on such a cycle exactly when the cycle bounds. -/
theorem columnValue_eq_zero_iff {w : (bComplex C).Chain} (hU : (columnTower C).U w = 0)
    (hd : (columnTower C).d w = 0) :
    columnValue hcol w = 0 ↔ w ∈ LinearMap.range (columnTower C).d := by
  rw [columnValue_eq_iff hcol hU hd, zero_smul, sub_zero]

/-- The functional of a map of towers into `B⁺` on the homology of the part killed by `U`. -/
def hatFunctional {c : ℤ} {f : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (hf : (aTower C s).IsChainMap (columnTower C) c f) : hatSpace C s →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ _
    (columnValue hcol ∘ₗ f ∘ₗ (LinearMap.ker (aTower C s).U).subtype ∘ₗ
      (LinearMap.ker (killedPart (aTower C s).commute)).subtype)
    (by
      rintro ⟨⟨x, hU⟩, hd⟩ ⟨u, hu⟩
      rw [LinearMap.mem_ker]
      show columnValue hcol (f x) = 0
      rw [show x = (aTower C s).d u.1 from (congrArg Subtype.val hu).symm, hf.map_d,
        columnValue_d])

/-- Its value on a class. -/
theorem hatFunctional_hatClass {c : ℤ} {f : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (hf : (aTower C s).IsChainMap (columnTower C) c f) (x : (aComplex C s).Chain) (hU hd) :
    hatFunctional hcol hf (hatClass x hU hd) = columnValue hcol (f x) :=
  rfl

/-- The functional `v̂ₛ`. -/
def vHat (s : ℤ) : hatSpace C s →ₗ[ZMod 2] ZMod 2 :=
  hatFunctional hcol isChainMap_vertical

/-- The functional `ĥₛ`. -/
def hHat (hC : HasFlipEquivalence C) (s : ℤ) : hatSpace C s →ₗ[ZMod 2] ZMod 2 :=
  hatFunctional hcol (isChainMap_horizontal hC)

/-- The value of `v̂ₛ` on a class. -/
theorem vHat_hatClass (x : (aComplex C s).Chain) (hU hd) :
    vHat hcol s (hatClass x hU hd) = columnValue hcol ((verticalMap C s).1 x) :=
  rfl

/-- The value of `ĥₛ` on a class. -/
theorem hHat_hatClass (hC : HasFlipEquivalence C) (x : (aComplex C s).Chain) (hU hd) :
    hHat hcol hC s (hatClass x hU hd) = columnValue hcol ((horizontalMap C s hC).1 x) :=
  rfl

/-- The value of `v̂ₛ` read on boundaries. -/
theorem vHat_hatClass_eq_iff {x : (aComplex C s).Chain} {hU hd} {a : ZMod 2} :
    vHat hcol s (hatClass x hU hd) = a ↔
      (verticalMap C s).1 x - a • hcol.choose ∈ LinearMap.range (columnTower C).d :=
  columnValue_eq_iff hcol (w := (verticalMap C s).1 x)
    (by rw [← isChainMap_vertical.map_U, hU, map_zero])
    (by rw [← isChainMap_vertical.map_d, hd, map_zero])

/-- The value of `ĥₛ` read on boundaries. -/
theorem hHat_hatClass_eq_iff (hC : HasFlipEquivalence C) {x : (aComplex C s).Chain} {hU hd}
    {a : ZMod 2} :
    hHat hcol hC s (hatClass x hU hd) = a ↔
      (horizontalMap C s hC).1 x - a • hcol.choose ∈ LinearMap.range (columnTower C).d :=
  columnValue_eq_iff hcol (w := (horizontalMap C s hC).1 x)
    (by rw [← (isChainMap_horizontal hC).map_U, hU, map_zero])
    (by rw [← (isChainMap_horizontal hC).map_d, hd, map_zero])

end Functional

section Translate

variable {x : (aComplex C s).Chain} (hU : (aTower C s).U x = 0) (hd : (aTower C s).d x = 0)
  (hk : 0 ≤ k) (hst : s ≤ t + k)
include hU hd hk hst

/-- The translate of a cycle killed by `U` is one. -/
theorem translate_killed :
    (aTower C t).U (projection (infinityShift G k) _ (aComplex C t).basis x) = 0 ∧
      (aTower C t).d (projection (infinityShift G k) _ (aComplex C t).basis x) = 0 := by
  have h := isChainMap_translate (C := C) hk hst
  exact ⟨by rw [← h.map_U, hU, map_zero], by rw [← h.map_d, hd, map_zero]⟩

variable (hcol : HasSphereColumn C)

/-- `v̂` after a translation. -/
theorem vHat_translate : vHat hcol t (hatClass _ (translate_killed hU hd hk hst).1
      (translate_killed hU hd hk hst).2) =
    columnValue hcol (projection (infinityShift G k) _ (bComplex C).basis x) := by
  rw [vHat_hatClass, vertical_translate]

/-- `ĥ` after a translation. -/
theorem hHat_translate (hC : HasFlipEquivalence C) :
    hHat hcol hC t (hatClass _ (translate_killed hU hd hk hst).1
        (translate_killed hU hd hk hst).2) =
      columnValue hcol ((flipEquivalence C hC).1
        (projection (infinityShift G (t + k)) _ (bComplex' C).basis x)) := by
  have e : projection (infinityShift G t) (aComplex C t).basis (bComplex' C).basis ∘ₗ
      projection (infinityShift G k) (aComplex C s).basis (aComplex C t).basis =
      projection (infinityShift G (t + k)) _ _ := by
    rw [projection_comp_of_closed fun q hq r hr => by
      simp only [infinityShift, lmapDomain_apply, mapDomain_single]
      refine single_eq_of_ne fun e => hq ?_
      subst e
      exact le_max_of_le_right (le_trans (show (0 : ℤ) ≤ _ from hr) (by simp only; omega))]
    congr 1
    refine Finsupp.lhom_ext fun p a => ?_
    simp [infinityShift, sub_sub, add_comm k t]
  rw [hHat_hatClass, ← LinearMap.congr_fun e x, horizontalMap_apply]
  rfl

end Translate

end KnotFloer.HatCone

end
