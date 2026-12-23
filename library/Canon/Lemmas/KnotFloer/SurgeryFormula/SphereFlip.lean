/-
Flip equivalences of knot complexes over the three-sphere: existence and uniqueness.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# Flips of knot complexes with the homology of the sphere on the axes

For a knot complex whose complexes `C{i ≥ 0}` and `C{j ≥ 0}` have the homology of the three-sphere
on their bottom lines, a flip equivalence `C{j ≥ 0} → C{i ≥ 0}` exists and any two are chain
homotopic.

## Main results

* `SurgeryFormula.exists_flipEquivalence`: existence.
* `SurgeryFormula.flip_homotopic`: uniqueness up to an equivariant homotopy.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

variable {G : Type*}

/-- A projection of a shift on a basis element with target in the region. -/
theorem projection_shift_single (k : ℤ) (P Q : Set (G × ℤ)) (p : P)
    (h : (p.1.1, p.1.2 - k) ∈ Q) :
    projection (infinityShift G k) P Q (single p 1) = single ⟨(p.1.1, p.1.2 - k), h⟩ 1 := by
  classical
  refine Finsupp.ext fun q => ?_
  rw [projection_apply_single]
  simp only [infinityShift, lmapDomain_apply, mapDomain_single]
  exact (single_apply_left Subtype.val_injective (⟨_, h⟩ : Q) q (1 : ZMod 2))

/-- A projection of a shift on a basis element with target outside the region. -/
theorem projection_shift_single_eq_zero (k : ℤ) (P Q : Set (G × ℤ)) (p : P)
    (h : (p.1.1, p.1.2 - k) ∉ Q) :
    projection (infinityShift G k) P Q (single p 1) = 0 := by
  refine Finsupp.ext fun q => ?_
  rw [projection_apply_single]
  simp only [infinityShift, lmapDomain_apply, mapDomain_single, Finsupp.coe_zero, Pi.zero_apply]
  exact single_eq_of_ne fun e => h (e ▸ q.2)

/-- A region closed upwards that meets every column of generators in a half line gives a tower. -/
def regionTower (C : KnotComplex G) {R : Set (ℤ × ℤ)} (hR : IsUpperSet R)
    (hbot : ∀ x : G, ∃ a : ℤ, ∀ b ≤ a, (x, b) ∉ regionBasis C.alexander R) :
    Tower (region C R hR.ordConnected).basis where
  d := (region C R hR.ordConnected).differential
  U := (region C R hR.ordConnected).U
  S := projection (infinityShift G (-1)) _ _
  gr := (region C R hR.ordConnected).grading
  d_sq v := LinearMap.congr_fun (region C R hR.ordConnected).differential_sq v
  U_d v := LinearMap.congr_fun (region C R hR.ordConnected).U_comp_differential v
  U_S v := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single p c =>
      have hp : (p.1.1, p.1.2 - -1) ∈ regionBasis C.alexander R := hR (by
        simp only [Prod.mk_le_mk]; omega) p.2
      rw [← smul_single_one p c, map_smul, map_smul]
      refine congrArg (c • ·) ?_
      rw [projection_shift_single (-1) _ _ p hp, projection_shift_single 1 _ _ _ (by
        convert p.2 using 1; ext <;> simp)]
      congr 1
      ext <;> simp
  exists_pow_eq_zero v := by
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add u w hu hw =>
      obtain ⟨m, hm⟩ := hu
      obtain ⟨n, hn⟩ := hw
      refine ⟨m + n, ?_⟩
      rw [map_add]
      conv_lhs => arg 1; rw [add_comm, pow_add, Module.End.mul_apply, hm, map_zero]
      rw [pow_add, Module.End.mul_apply, hn, map_zero, add_zero]
    | single p c =>
      obtain ⟨⟨x, a⟩, hp⟩ := p
      obtain ⟨b, hb⟩ := hbot x
      obtain ⟨n, hn⟩ : ∃ n : ℕ, a - n ≤ b := ⟨(a - b).toNat, by omega⟩
      refine ⟨n, ?_⟩
      induction n generalizing a with
      | zero => exact absurd hp (hb a (by simpa using hn))
      | succ n ih =>
        rw [pow_succ, Module.End.mul_apply,
          ← smul_single_one (⟨(x, a), hp⟩ : regionBasis C.alexander R) c, map_smul, map_smul]
        by_cases h : (x, a - 1) ∈ regionBasis C.alexander R
        · rw [projection_shift_single 1 _ _ _ h, ← map_smul, smul_single_one]
          exact ih (a - 1) h (by push_cast at hn; omega)
        · rw [projection_shift_single_eq_zero 1 _ _ _ h, map_zero, smul_zero]
  d_hom := (region C R hR.ordConnected).differential_homogeneous
  U_hom := (region C R hR.ordConnected).U_homogeneous
  S_hom p q hq := by
    rw [mem_support_iff, projection_apply_single] at hq
    simp only [infinityShift, lmapDomain_apply, mapDomain_single] at hq
    simp only [infinityGrading, (Finsupp.single_apply_ne_zero.1 hq).1]
    ring

/-- The tower `B⁺ = C{i ≥ 0}`. -/
def columnTower (C : KnotComplex G) : Tower (bComplex C).basis :=
  regionTower C isUpperSet_bRegion fun x => ⟨-1, fun b hb h => by
    have : (0 : ℤ) ≤ b := h
    omega⟩

/-- The tower `C{j ≥ 0}`. -/
def rowTower (C : KnotComplex G) : Tower (bComplex' C).basis :=
  regionTower C isUpperSet_bRegion' fun x => ⟨-1 - C.alexander x, fun b hb h => by
    have : (0 : ℤ) ≤ b + C.alexander x := h
    omega⟩

/-- The bottom line of `B⁺` has the homology of the three-sphere. -/
def HasSphereColumn (C : KnotComplex G) : Prop :=
  ∃ c, (columnTower C).IsSphereClass c

/-- The bottom line of `C{j ≥ 0}` has the homology of the three-sphere. -/
def HasSphereRow (C : KnotComplex G) : Prop :=
  ∃ c, (rowTower C).IsSphereClass c

variable {C : KnotComplex G}

/-- A tower chain map between the two models is a graded chain map. -/
theorem isGradedChainMap_of_towerMap {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : (rowTower C).IsChainMap (columnTower C) 0 e) :
    IsGradedChainMap (bComplex' C) (bComplex C) 0 e :=
  ⟨LinearMap.ext he.map_d, LinearMap.ext he.map_U, he.hom⟩

/-- A graded chain map from `C{j ≥ 0}` to `B⁺` is a tower chain map. -/
theorem towerMap_of_isGradedChainMap {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsGradedChainMap (bComplex' C) (bComplex C) 0 e) :
    (rowTower C).IsChainMap (columnTower C) 0 e :=
  ⟨LinearMap.congr_fun he.1, LinearMap.congr_fun he.2.1, he.2.2⟩

/-- With the homology of the sphere on both axes a chain homotopy equivalence from `C{j ≥ 0}` to `B⁺`
exists. -/
theorem exists_flipEquivalence (hcol : HasSphereColumn C) (hrow : HasSphereRow C) :
    ∃ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨r, hr⟩ := hrow
  obtain ⟨e, he, her⟩ := Tower.exists_chainMap hr hc
  obtain ⟨f, hf, hfc⟩ := Tower.exists_chainMap hc hr
  refine ⟨e, isGradedChainMap_of_towerMap he, f,
    ⟨LinearMap.ext hf.map_d, LinearMap.ext hf.map_U, hf.hom⟩, ?_, ?_⟩
  · exact Tower.exists_homotopy hc hc (he.comp hf) Tower.isChainMap_id
      ⟨0, map_zero _, by simp [hfc, her, ZModModule.add_self]⟩
  · exact Tower.exists_homotopy hr hr (hf.comp he) Tower.isChainMap_id
      ⟨0, map_zero _, by simp [hfc, her, ZModModule.add_self]⟩

/-- Any two chain homotopy equivalences from `C{j ≥ 0}` to `B⁺` are homotopic. -/
theorem flip_homotopic (hcol : HasSphereColumn C) (hrow : HasSphereRow C)
    {e₁ e₂ : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he₁ : IsHomotopyEquiv (bComplex' C) (bComplex C) e₁)
    (he₂ : IsHomotopyEquiv (bComplex' C) (bComplex C) e₂) :
    IsHomotopic (bComplex' C) (bComplex C) 0 e₁ e₂ := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨r, hr⟩ := hrow
  have key : ∀ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e →
      ∃ w, (columnTower C).U w = 0 ∧ e r + c = (columnTower C).d w := by
    rintro e ⟨he, e', he', -, h⟩
    exact Tower.isSphereClass_eq hr hc (towerMap_of_isGradedChainMap he)
      ⟨LinearMap.congr_fun he'.1, LinearMap.congr_fun he'.2.1, he'.2.2⟩ h
  obtain ⟨w₁, h₁, h₁'⟩ := key e₁ he₁
  obtain ⟨w₂, h₂, h₂'⟩ := key e₂ he₂
  refine Tower.exists_homotopy hr hc (towerMap_of_isGradedChainMap he₁.1)
    (towerMap_of_isGradedChainMap he₂.1)
    ⟨w₁ + w₂, by rw [map_add, h₁, h₂, add_zero], ?_⟩
  rw [map_add, ← h₁', ← h₂']
  rw [add_add_add_comm, ZModModule.add_self c, add_zero]

end KnotFloer.SurgeryFormula
