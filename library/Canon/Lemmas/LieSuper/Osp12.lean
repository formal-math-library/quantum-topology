import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The data of `osp(1|2)`

The orthosymplectic Lie superalgebra `osp(1|2)` has dimension `3 + 2`.  In the basis
`h, e, f` (even) and `q₁, q₂` (odd) its brackets are
`[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`, `[h, q₁] = q₁`, `[h, q₂] = -q₂`, `[e, q₂] = q₁`,
`[f, q₁] = q₂`, `[e, q₁] = [f, q₂] = 0`, `[q₁, q₁] = -2e`, `[q₂, q₂] = 2f`, `[q₁, q₂] = h`.

This file holds the bracket on `F⁵` in coordinates, for a field `F`, and the identities that make
it a Lie superalgebra, stated for the bare bilinear map, together with the fact that in
characteristic zero a nonzero graded subspace stable under the bracket is everything.
-/

namespace LieSuperalgebraB.Witness

variable {F : Type*} [Field F]

/-- The bracket of `osp(1|2)` in the coordinates of the basis `h, e, f, q₁, q₂`. -/
def ospBr (v w : Fin 5 → F) : Fin 5 → F :=
  ![v 1 * w 2 - v 2 * w 1 + v 3 * w 4 + v 4 * w 3,
    2 * (v 0 * w 1 - v 1 * w 0) - 2 * v 3 * w 3,
    2 * (v 2 * w 0 - v 0 * w 2) + 2 * v 4 * w 4,
    v 0 * w 3 + v 1 * w 4 - v 3 * w 0 - v 4 * w 1,
    v 2 * w 3 - v 0 * w 4 + v 4 * w 0 - v 3 * w 2]

/-- The even part of `osp(1|2)`: the span of `h, e, f`. -/
def ospEven : Submodule F (Fin 5 → F) where
  carrier := {v | v 3 = 0 ∧ v 4 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The odd part of `osp(1|2)`: the span of `q₁, q₂`. -/
def ospOdd : Submodule F (Fin 5 → F) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The two parts of `osp(1|2)`. -/
def ospPart (i : ZMod 2) : Submodule F (Fin 5 → F) :=
  if i = 0 then ospEven else ospOdd

/-- The bracket of `osp(1|2)` as a bilinear map. -/
def ospBracket : (Fin 5 → F) →ₗ[F] (Fin 5 → F) →ₗ[F] (Fin 5 → F) :=
  LinearMap.mk₂ F ospBr
    (fun v v' w => by ext k; fin_cases k <;> simp [ospBr] <;> ring)
    (fun c v w => by ext k; fin_cases k <;> simp [ospBr] <;> ring)
    (fun v w w' => by ext k; fin_cases k <;> simp [ospBr] <;> ring)
    (fun c v w => by ext k; fin_cases k <;> simp [ospBr] <;> ring)

theorem ospBracket_apply (v w : Fin 5 → F) : ospBracket v w = ospBr v w :=
  rfl

theorem mem_ospPart_zero {v : Fin 5 → F} : v ∈ ospPart (F := F) 0 ↔ v 3 = 0 ∧ v 4 = 0 :=
  Iff.rfl

theorem mem_ospPart_one {v : Fin 5 → F} :
    v ∈ ospPart (F := F) 1 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
  Iff.rfl

theorem isCompl_ospPart : IsCompl (ospPart (F := F) 0) (ospPart 1) := by
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨h0, h1⟩ := Submodule.mem_inf.1 hv
    rw [mem_ospPart_zero] at h0
    rw [mem_ospPart_one] at h1
    ext k
    fin_cases k <;> simp_all
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : v = ![v 0, v 1, v 2, 0, 0] + ![0, 0, 0, v 3, v 4] := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    refine Submodule.add_mem_sup ?_ ?_
    · simp [mem_ospPart_zero]
    · simp [mem_ospPart_one]

theorem ospBracket_mem (i j : ZMod 2) (v w : Fin 5 → F) (hv : v ∈ ospPart (F := F) i)
    (hw : w ∈ ospPart (F := F) j) : ospBracket v w ∈ ospPart (F := F) (i + j) := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp_all [mem_ospPart_zero, mem_ospPart_one, ospBracket_apply, ospBr]

theorem ospBracket_skew (i j : ZMod 2) (v w : Fin 5 → F) (hv : v ∈ ospPart (F := F) i)
    (hw : w ∈ ospPart (F := F) j) :
    ospBracket v w = -((-1 : F) ^ (i.val * j.val) • ospBracket w v) := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    · simp only [mem_ospPart_zero, mem_ospPart_one] at hv hw
      ext k
      fin_cases k <;> simp [ospBracket_apply, ospBr, hv, hw, ZMod.val_one] <;> ring

set_option maxHeartbeats 4000000 in
theorem ospBracket_jacobi (i j k : ZMod 2) (x y z : Fin 5 → F) (hx : x ∈ ospPart (F := F) i)
    (hy : y ∈ ospPart (F := F) j) (hz : z ∈ ospPart (F := F) k) :
    (-1 : F) ^ (k.val * i.val) • ospBracket x (ospBracket y z) +
      (-1 : F) ^ (j.val * k.val) • ospBracket z (ospBracket x y) +
      (-1 : F) ^ (i.val * j.val) • ospBracket y (ospBracket z x) = 0 := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
    · simp only [mem_ospPart_zero, mem_ospPart_one] at hx hy hz
      ext l
      fin_cases l <;> simp [ospBracket_apply, ospBr, hx, hy, hz, ZMod.val_one] <;> ring

/-- A scalar multiple of a vector by a nonzero scalar lies in a submodule only if the vector
does. -/
theorem mem_of_smul_mem {I : Submodule F (Fin 5 → F)} {c : F} (hc : c ≠ 0) {v : Fin 5 → F}
    (h : c • v ∈ I) : v ∈ I := by
  have h' := I.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

/-- In characteristic zero a nonzero graded subspace of `osp(1|2)` that is stable under brackets
with all elements is the whole space. -/
theorem osp_eq_top_of_stable [CharZero F] (I : Submodule F (Fin 5 → F))
    (hgr : I ≤ (I ⊓ ospPart 0) ⊔ (I ⊓ ospPart 1))
    (hI : ∀ x y : Fin 5 → F, y ∈ I → ospBracket x y ∈ I) (hne : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hgr hxI)
  obtain ⟨haI, ha0⟩ := Submodule.mem_inf.1 ha
  obtain ⟨hbI, hb1⟩ := Submodule.mem_inf.1 hb
  rw [mem_ospPart_zero] at ha0
  rw [mem_ospPart_one] at hb1
  -- a nonzero even element of `I`
  have heven : ∃ c : Fin 5 → F, c ∈ I ∧ c 3 = 0 ∧ c 4 = 0 ∧ c ≠ 0 := by
    by_cases ha' : a = 0
    · have hb' : b ≠ 0 := by
        rintro rfl
        exact hx0 (by rw [← hab, ha', add_zero])
      refine ⟨ospBracket ![0, 0, 0, 1, 0] b, hI _ _ hbI, ?_, ?_, ?_⟩
      · simp [ospBracket_apply, ospBr, hb1]
      · simp [ospBracket_apply, ospBr, hb1]
      · intro h0
        apply hb'
        have e0 := congrFun h0 0
        have e1 := congrFun h0 1
        simp [ospBracket_apply, ospBr, hb1] at e0 e1
        ext k
        fin_cases k <;> simp [hb1, e0, e1]
    · exact ⟨a, haI, ha0.1, ha0.2, ha'⟩
  obtain ⟨c, hcI, hc3, hc4, hc0⟩ := heven
  -- the element `e` lies in `I`
  have hE : ![(0 : F), 1, 0, 0, 0] ∈ I := by
    by_cases h2 : c 2 = 0
    · by_cases h0 : c 0 = 0
      · have h1 : c 1 ≠ 0 := by
          intro h1
          apply hc0
          ext k
          fin_cases k <;> simp [h0, h1, h2, hc3, hc4]
        refine mem_of_smul_mem h1 ?_
        have : c 1 • ![(0 : F), 1, 0, 0, 0] = c := by
          ext k
          fin_cases k <;> simp [h0, h2, hc3, hc4]
        rw [this]
        exact hcI
      · have hm : (-2 * c 0) ≠ 0 := by simpa using h0
        refine mem_of_smul_mem hm ?_
        have : (-2 * c 0) • ![(0 : F), 1, 0, 0, 0] = ospBracket ![0, 1, 0, 0, 0] c := by
          ext k
          fin_cases k <;> simp [ospBracket_apply, ospBr, h2, hc3, hc4]
        rw [this]
        exact hI _ _ hcI
    · have hm : (-2 * c 2) ≠ 0 := by simpa using h2
      refine mem_of_smul_mem hm ?_
      have : (-2 * c 2) • ![(0 : F), 1, 0, 0, 0] =
          ospBracket ![0, 1, 0, 0, 0] (ospBracket ![0, 1, 0, 0, 0] c) := by
        ext k
        fin_cases k <;> simp [ospBracket_apply, ospBr, hc3, hc4]
      rw [this]
      exact hI _ _ (hI _ _ hcI)
  -- hence so do `h`, `f`, `q₁`, `q₂`
  have hH : ![(1 : F), 0, 0, 0, 0] ∈ I := by
    refine mem_of_smul_mem (c := -1) (by norm_num) ?_
    have : (-1 : F) • ![(1 : F), 0, 0, 0, 0] = ospBracket ![0, 0, 1, 0, 0] ![0, 1, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp [ospBracket_apply, ospBr]
    rw [this]
    exact hI _ _ hE
  have hF : ![(0 : F), 0, 1, 0, 0] ∈ I := by
    refine mem_of_smul_mem (c := 2) (by norm_num) ?_
    have : (2 : F) • ![(0 : F), 0, 1, 0, 0] = ospBracket ![0, 0, 1, 0, 0] ![1, 0, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp [ospBracket_apply, ospBr]
    rw [this]
    exact hI _ _ hH
  have hQ1 : ![(0 : F), 0, 0, 1, 0] ∈ I := by
    refine mem_of_smul_mem (c := -1) (by norm_num) ?_
    have : (-1 : F) • ![(0 : F), 0, 0, 1, 0] = ospBracket ![0, 0, 0, 1, 0] ![1, 0, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp [ospBracket_apply, ospBr]
    rw [this]
    exact hI _ _ hH
  have hQ2 : ![(0 : F), 0, 0, 0, 1] ∈ I := by
    have : ![(0 : F), 0, 0, 0, 1] = ospBracket ![0, 0, 0, 0, 1] ![1, 0, 0, 0, 0] := by
      ext k
      fin_cases k <;> simp [ospBracket_apply, ospBr]
    rw [this]
    exact hI _ _ hH
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 0 • ![(1 : F), 0, 0, 0, 0] + v 1 • ![(0 : F), 1, 0, 0, 0] +
      v 2 • ![(0 : F), 0, 1, 0, 0] + v 3 • ![(0 : F), 0, 0, 1, 0] +
      v 4 • ![(0 : F), 0, 0, 0, 1] := by
    ext k
    fin_cases k <;> simp
  rw [hv]
  exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.smul_mem _ hH) (I.smul_mem _ hE))
    (I.smul_mem _ hF)) (I.smul_mem _ hQ1)) (I.smul_mem _ hQ2)

end LieSuperalgebraB.Witness
