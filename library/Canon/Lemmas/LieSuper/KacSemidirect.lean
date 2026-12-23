import Canon.Lemmas.LieSuper.SuperBracket
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The data of a semisimple Lie superalgebra that is not a direct sum of simple ones

Let `s` be the Lie algebra of dimension `3` with basis `e₀, e₁, e₂` and brackets
`[e₀, e₁] = e₂`, `[e₁, e₂] = e₀`, `[e₂, e₀] = e₁` (the cross product), and let `ξ` be an odd
variable with `ξ² = 0`.  The Lie superalgebra `s ⊗ Λ(ξ) = s ⊕ sξ` has the odd derivation
`d = ∂/∂ξ`, and the semidirect product `(s ⊕ sξ) ⋊ ⟨d⟩` has dimension `3 + 4`: its brackets are
`[a, b] = a × b`, `[a, bξ] = (a × b)ξ`, `[aξ, bξ] = 0`, `[d, aξ] = a`, `[d, a] = 0`, `[d, d] = 0`.

This file holds the bracket on `F⁷` in the coordinates of the basis `e₀, e₁, e₂` (even),
`e₀ξ, e₁ξ, e₂ξ, d` (odd), the identities that make it a Lie superalgebra, stated for the bare
bilinear map, the fact that a nonzero graded subspace stable under the bracket contains
`s ⊕ sξ`, and the solvable subalgebra spanned by `e₀, e₁ξ, e₂ξ`.
-/

namespace LieSuperalgebraB.Witness

variable {F : Type*} [Field F]

/-- The bracket of `(s ⊕ sξ) ⋊ ⟨d⟩` in the coordinates of the basis
`e₀, e₁, e₂, e₀ξ, e₁ξ, e₂ξ, d`. -/
def kacBr (v w : Fin 7 → F) : Fin 7 → F :=
  ![v 1 * w 2 - v 2 * w 1 + v 6 * w 3 + w 6 * v 3,
    v 2 * w 0 - v 0 * w 2 + v 6 * w 4 + w 6 * v 4,
    v 0 * w 1 - v 1 * w 0 + v 6 * w 5 + w 6 * v 5,
    v 1 * w 5 - v 2 * w 4 + v 4 * w 2 - v 5 * w 1,
    v 2 * w 3 - v 0 * w 5 + v 5 * w 0 - v 3 * w 2,
    v 0 * w 4 - v 1 * w 3 + v 3 * w 1 - v 4 * w 0,
    0]

/-- The even part: the span of `e₀, e₁, e₂`. -/
def kacEven : Submodule F (Fin 7 → F) where
  carrier := {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The odd part: the span of `e₀ξ, e₁ξ, e₂ξ, d`. -/
def kacOdd : Submodule F (Fin 7 → F) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The two parts of `(s ⊕ sξ) ⋊ ⟨d⟩`. -/
def kacPart (i : ZMod 2) : Submodule F (Fin 7 → F) :=
  if i = 0 then kacEven else kacOdd

/-- The ideal `s ⊕ sξ`: the vectors without a component along `d`. -/
def kacCore : Submodule F (Fin 7 → F) where
  carrier := {v | v 6 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The bracket of `(s ⊕ sξ) ⋊ ⟨d⟩` as a bilinear map. -/
def kacBracket : (Fin 7 → F) →ₗ[F] (Fin 7 → F) →ₗ[F] (Fin 7 → F) :=
  LinearMap.mk₂ F kacBr
    (fun v v' w => by ext k; fin_cases k <;> simp [kacBr] <;> ring)
    (fun c v w => by ext k; fin_cases k <;> simp [kacBr] <;> ring)
    (fun v w w' => by ext k; fin_cases k <;> simp [kacBr] <;> ring)
    (fun c v w => by ext k; fin_cases k <;> simp [kacBr] <;> ring)

/-- The bilinear bracket is given by the coordinate formula `kacBr`. -/
theorem kacBracket_apply (v w : Fin 7 → F) : kacBracket v w = kacBr v w :=
  rfl

/-- A vector lies in the even part exactly when its last four coordinates vanish. -/
theorem mem_kacPart_zero {v : Fin 7 → F} :
    v ∈ kacPart (F := F) 0 ↔ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 :=
  Iff.rfl

/-- A vector lies in the odd part exactly when its first three coordinates vanish. -/
theorem mem_kacPart_one {v : Fin 7 → F} :
    v ∈ kacPart (F := F) 1 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 :=
  Iff.rfl

/-- A vector lies in `s ⊕ sξ` exactly when its last coordinate vanishes. -/
theorem mem_kacCore {v : Fin 7 → F} : v ∈ kacCore (F := F) ↔ v 6 = 0 :=
  Iff.rfl

/-- The even part and the odd part are complementary subspaces. -/
theorem isCompl_kacPart : IsCompl (kacPart (F := F) 0) (kacPart 1) := by
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨h0, h1⟩ := Submodule.mem_inf.1 hv
    rw [mem_kacPart_zero] at h0
    rw [mem_kacPart_one] at h1
    ext k
    fin_cases k <;> simp_all
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : v = ![v 0, v 1, v 2, 0, 0, 0, 0] + ![0, 0, 0, v 3, v 4, v 5, v 6] := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    refine Submodule.add_mem_sup ?_ ?_
    · simp [mem_kacPart_zero]
    · simp [mem_kacPart_one]

/-- The bracket of an element of the part `i` with an element of the part `j` lies in the part `i +
j`. -/
theorem kacBracket_mem (i j : ZMod 2) (v w : Fin 7 → F) (hv : v ∈ kacPart (F := F) i)
    (hw : w ∈ kacPart (F := F) j) : kacBracket v w ∈ kacPart (F := F) (i + j) := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    simp_all [mem_kacPart_zero, mem_kacPart_one, kacBracket_apply, kacBr]

/-- The bracket is graded skew-symmetric: `[v, w] = -(-1) ^ (i * j) [w, v]` for `v` in the part `i`
and `w` in the part `j`. -/
theorem kacBracket_skew (i j : ZMod 2) (v w : Fin 7 → F) (hv : v ∈ kacPart (F := F) i)
    (hw : w ∈ kacPart (F := F) j) :
    kacBracket v w = -((-1 : F) ^ (i.val * j.val) • kacBracket w v) := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    · simp only [mem_kacPart_zero, mem_kacPart_one] at hv hw
      ext k
      fin_cases k <;> simp [kacBracket_apply, kacBr, hv, hw, ZMod.val_one] <;> ring

set_option maxHeartbeats 4000000 in
/-- The bracket satisfies the graded Jacobi identity on elements of the parts `i`, `j` and `k`. -/
theorem kacBracket_jacobi (i j k : ZMod 2) (x y z : Fin 7 → F) (hx : x ∈ kacPart (F := F) i)
    (hy : y ∈ kacPart (F := F) j) (hz : z ∈ kacPart (F := F) k) :
    (-1 : F) ^ (k.val * i.val) • kacBracket x (kacBracket y z) +
      (-1 : F) ^ (j.val * k.val) • kacBracket z (kacBracket x y) +
      (-1 : F) ^ (i.val * j.val) • kacBracket y (kacBracket z x) = 0 := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;>
    · simp only [mem_kacPart_zero, mem_kacPart_one] at hx hy hz
      ext l
      fin_cases l <;> simp [kacBracket_apply, kacBr, hx, hy, hz, ZMod.val_one] <;> ring

/-- The vector of the basis with index `i`. -/
def kacE (i : Fin 7) : Fin 7 → F :=
  Pi.single i 1

/-- If a subspace stable under the bracket contains one of `e₀, e₁, e₂`, it contains all three. -/
theorem kacE_even_mem_of_stable (I : Submodule F (Fin 7 → F))
    (hst : ∀ x y : Fin 7 → F, y ∈ I → kacBracket x y ∈ I)
    (h : kacE 0 ∈ I ∨ kacE 1 ∈ I ∨ kacE 2 ∈ I) : kacE 0 ∈ I ∧ kacE 1 ∈ I ∧ kacE 2 ∈ I := by
  have h12 : kacE (F := F) 2 ∈ I → kacE (F := F) 0 ∈ I := fun h2 => by
    have e : kacBracket (kacE 1) (kacE 2) = kacE (F := F) 0 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ h2
  have h20 : kacE (F := F) 0 ∈ I → kacE (F := F) 1 ∈ I := fun h0 => by
    have e : kacBracket (kacE 2) (kacE 0) = kacE (F := F) 1 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ h0
  have h01 : kacE (F := F) 1 ∈ I → kacE (F := F) 2 ∈ I := fun h1 => by
    have e : kacBracket (kacE 0) (kacE 1) = kacE (F := F) 2 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ h1
  rcases h with h0 | h1 | h2
  · exact ⟨h0, h20 h0, h01 (h20 h0)⟩
  · exact ⟨h12 (h01 h1), h1, h01 h1⟩
  · exact ⟨h12 h2, h20 (h12 h2), h2⟩

/-- A subspace stable under the bracket that contains a nonzero even vector contains
`e₀, e₁, e₂`. -/
theorem kacE_even_mem_of_even_mem (I : Submodule F (Fin 7 → F))
    (hst : ∀ x y : Fin 7 → F, y ∈ I → kacBracket x y ∈ I) {v : Fin 7 → F} (hv : v ∈ I)
    (hv0 : v ∈ kacPart (F := F) 0) (hne : v ≠ 0) :
    kacE 0 ∈ I ∧ kacE 1 ∈ I ∧ kacE 2 ∈ I := by
  rw [mem_kacPart_zero] at hv0
  obtain ⟨h3, h4, h5, h6⟩ := hv0
  apply kacE_even_mem_of_stable I hst
  have hc : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext k
    fin_cases k <;> simp [hcon.1, hcon.2.1, hcon.2.2, h3, h4, h5, h6]
  rcases hc with h0 | h1 | h2
  · right; right
    have e : kacBracket (kacE 0) (kacBracket (kacE 2) v) = v 0 • kacE (F := F) 2 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE, h3, h4, h5, h6]
    exact (Submodule.smul_mem_iff I h0).1 (e ▸ hst _ _ (hst _ _ hv))
  · left
    have e : kacBracket (kacE 1) (kacBracket (kacE 0) v) = v 1 • kacE (F := F) 0 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE, h3, h4, h5, h6]
    exact (Submodule.smul_mem_iff I h1).1 (e ▸ hst _ _ (hst _ _ hv))
  · right; left
    have e : kacBracket (kacE 2) (kacBracket (kacE 1) v) = v 2 • kacE (F := F) 1 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE, h3, h4, h5, h6]
    exact (Submodule.smul_mem_iff I h2).1 (e ▸ hst _ _ (hst _ _ hv))

/-- A nonzero graded subspace that is stable under the bracket contains `s ⊕ sξ`. -/
theorem kacCore_le_of_stable (I : Submodule F (Fin 7 → F))
    (hgr : I ≤ (I ⊓ kacPart 0) ⊔ (I ⊓ kacPart 1))
    (hst : ∀ x y : Fin 7 → F, y ∈ I → kacBracket x y ∈ I) (hne : I ≠ ⊥) : kacCore ≤ I := by
  obtain ⟨v, hvI, hv0⟩ := (Submodule.ne_bot_iff I).1 hne
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hgr hvI)
  obtain ⟨hpI, hp0⟩ := Submodule.mem_inf.1 hp
  obtain ⟨hqI, hq1⟩ := Submodule.mem_inf.1 hq
  have hE : kacE (F := F) 0 ∈ I ∧ kacE (F := F) 1 ∈ I ∧ kacE (F := F) 2 ∈ I := by
    by_cases hpz : p = 0
    · have hqz : q ≠ 0 := by
        rintro rfl
        exact hv0 (by rw [hpz, add_zero])
      have hq1' := hq1
      rw [mem_kacPart_one] at hq1'
      obtain ⟨q0, q1, q2⟩ := hq1'
      by_cases h6 : q 6 = 0
      · have e : kacBracket (kacE 6) q = ![q 3, q 4, q 5, 0, 0, 0, 0] := by
          ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE, q0, q1, q2]
        refine kacE_even_mem_of_even_mem I hst (e ▸ hst _ _ hqI) (by simp [mem_kacPart_zero]) ?_
        intro hz
        apply hqz
        have z3 := congrFun hz 0
        have z4 := congrFun hz 1
        have z5 := congrFun hz 2
        simp at z3 z4 z5
        ext k
        fin_cases k <;> simp [q0, q1, q2, z3, z4, z5, h6]
      · have e : kacBracket (kacE 3) q = q 6 • kacE (F := F) 0 := by
          ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE, q0, q1, q2]
        exact kacE_even_mem_of_stable I hst
          (Or.inl ((Submodule.smul_mem_iff I h6).1 (e ▸ hst _ _ hqI)))
    · exact kacE_even_mem_of_even_mem I hst hpI hp0 hpz
  obtain ⟨hE0, hE1, hE2⟩ := hE
  have hE3 : kacE (F := F) 3 ∈ I := by
    have e : kacBracket (kacE 4) (kacE 2) = kacE (F := F) 3 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ hE2
  have hE4 : kacE (F := F) 4 ∈ I := by
    have e : kacBracket (kacE 5) (kacE 0) = kacE (F := F) 4 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ hE0
  have hE5 : kacE (F := F) 5 ∈ I := by
    have e : kacBracket (kacE 3) (kacE 1) = kacE (F := F) 5 := by
      ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]
    exact e ▸ hst _ _ hE1
  intro w hw
  rw [mem_kacCore] at hw
  have hsum : w = w 0 • kacE 0 + w 1 • kacE 1 + w 2 • kacE 2 + w 3 • kacE 3 + w 4 • kacE 4 +
      w 5 • kacE 5 := by
    ext k
    fin_cases k <;> simp [kacE, hw]
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hE0) (Submodule.smul_mem _ _ hE1))
    (Submodule.smul_mem _ _ hE2)) (Submodule.smul_mem _ _ hE3)) (Submodule.smul_mem _ _ hE4))
    (Submodule.smul_mem _ _ hE5)

/-- Every vector of `s ⊕ sξ` is a sum of brackets of two vectors of `s ⊕ sξ`. -/
theorem kacCore_le_span_bracket :
    kacCore (F := F) ≤ Submodule.span F
      {z | ∃ x ∈ kacCore (F := F), ∃ y ∈ kacCore (F := F), kacBracket x y = z} := by
  have hst : ∀ i j k : Fin 7, kacE (F := F) i ∈ kacCore (F := F) →
      kacE (F := F) j ∈ kacCore (F := F) → kacBracket (kacE i) (kacE j) = kacE (F := F) k →
      kacE (F := F) k ∈ Submodule.span F
        {z | ∃ x ∈ kacCore (F := F), ∃ y ∈ kacCore (F := F), kacBracket x y = z} :=
    fun i j k hi hj e => Submodule.subset_span ⟨_, hi, _, hj, e⟩
  have hmem : ∀ i : Fin 7, i ≠ 6 → kacE (F := F) i ∈ kacCore (F := F) := by
    intro i hi
    rw [mem_kacCore]
    simp [kacE, Ne.symm hi]
  have h0 := hst 1 2 0 (hmem 1 (by decide)) (hmem 2 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  have h1 := hst 2 0 1 (hmem 2 (by decide)) (hmem 0 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  have h2 := hst 0 1 2 (hmem 0 (by decide)) (hmem 1 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  have h3 := hst 4 2 3 (hmem 4 (by decide)) (hmem 2 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  have h4 := hst 5 0 4 (hmem 5 (by decide)) (hmem 0 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  have h5 := hst 3 1 5 (hmem 3 (by decide)) (hmem 1 (by decide))
    (by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE])
  intro w hw
  rw [mem_kacCore] at hw
  have hsum : w = w 0 • kacE 0 + w 1 • kacE 1 + w 2 • kacE 2 + w 3 • kacE 3 + w 4 • kacE 4 +
      w 5 • kacE 5 := by
    ext k
    fin_cases k <;> simp [kacE, hw]
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4))
    (Submodule.smul_mem _ _ h5)

/-- The subalgebra spanned by `e₀, e₁ξ, e₂ξ`: solvable, not nilpotent, and not an ideal. -/
def kacBorel : Submodule F (Fin 7 → F) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- The abelian subspace spanned by `e₁ξ, e₂ξ`. -/
def kacBorelDerived : Submodule F (Fin 7 → F) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- A vector lies in the span of `e₀, e₁ξ, e₂ξ` exactly when its coordinates along `e₁`, `e₂`, `e₀ξ`
and `d` vanish. -/
theorem mem_kacBorel {v : Fin 7 → F} :
    v ∈ kacBorel (F := F) ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 :=
  Iff.rfl

/-- A vector lies in the span of `e₁ξ, e₂ξ` exactly when its coordinates along `e₀`, `e₁`, `e₂`,
`e₀ξ` and `d` vanish. -/
theorem mem_kacBorelDerived {v : Fin 7 → F} :
    v ∈ kacBorelDerived (F := F) ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 :=
  Iff.rfl

/-- The span of `e₁ξ, e₂ξ` lies in the span of `e₀, e₁ξ, e₂ξ`. -/
theorem kacBorelDerived_le_kacBorel : kacBorelDerived (F := F) ≤ kacBorel := fun _ hv =>
  ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩

/-- The bracket of two elements of the span of `e₀, e₁ξ, e₂ξ` lies in the span of `e₁ξ, e₂ξ`. -/
theorem kacBracket_mem_kacBorelDerived {v w : Fin 7 → F} (hv : v ∈ kacBorel (F := F))
    (hw : w ∈ kacBorel (F := F)) : kacBracket v w ∈ kacBorelDerived (F := F) := by
  rw [mem_kacBorel] at hv hw
  simp [mem_kacBorelDerived, kacBracket_apply, kacBr, hv, hw]

/-- Two elements of the span of `e₁ξ, e₂ξ` bracket to zero. -/
theorem kacBracket_eq_zero_of_mem_kacBorelDerived {v w : Fin 7 → F}
    (hv : v ∈ kacBorelDerived (F := F)) (hw : w ∈ kacBorelDerived (F := F)) :
    kacBracket v w = 0 := by
  rw [mem_kacBorelDerived] at hv hw
  ext k
  fin_cases k <;> simp [kacBracket_apply, kacBr, hv, hw]

/-- Every element of the span of `e₁ξ, e₂ξ` is a sum of brackets `[x, y]` with `x` in that span
and `y` in the span of `e₀, e₁ξ, e₂ξ`: in fact `e₁ξ = [e₂ξ, e₀]` and `e₂ξ = [-e₁ξ, e₀]`. -/
theorem kacBorelDerived_le_span_bracket :
    kacBorelDerived (F := F) ≤ Submodule.span F
      {z | ∃ x ∈ kacBorelDerived (F := F), ∃ y ∈ kacBorel (F := F), kacBracket x y = z} := by
  have h0 : kacE (F := F) 0 ∈ kacBorel (F := F) := by simp [mem_kacBorel, kacE]
  have h4 : kacE (F := F) 4 ∈ kacBorelDerived (F := F) := by simp [mem_kacBorelDerived, kacE]
  have h5 : kacE (F := F) 5 ∈ kacBorelDerived (F := F) := by simp [mem_kacBorelDerived, kacE]
  have e4 : kacE (F := F) 4 ∈ Submodule.span F
      {z | ∃ x ∈ kacBorelDerived (F := F), ∃ y ∈ kacBorel (F := F), kacBracket x y = z} :=
    Submodule.subset_span ⟨_, h5, _, h0,
      by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]⟩
  have e5 : kacE (F := F) 5 ∈ Submodule.span F
      {z | ∃ x ∈ kacBorelDerived (F := F), ∃ y ∈ kacBorel (F := F), kacBracket x y = z} :=
    Submodule.subset_span ⟨_, Submodule.neg_mem _ h4, _, h0,
      by ext k; fin_cases k <;> simp [kacBracket_apply, kacBr, kacE]⟩
  intro w hw
  rw [mem_kacBorelDerived] at hw
  have hsum : w = w 4 • kacE 4 + w 5 • kacE 5 := by
    ext k
    fin_cases k <;> simp [kacE, hw]
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ e4) (Submodule.smul_mem _ _ e5)

/-- The span of `e₀, e₁ξ, e₂ξ` is not stable under the bracket with `e₁`: `[e₁, e₀] = -e₂`. -/
theorem kacBracket_kacE_one_kacE_zero_notMem_kacBorel :
    kacBracket (kacE (F := F) 1) (kacE 0) ∉ kacBorel (F := F) := by
  simp [mem_kacBorel, kacBracket_apply, kacBr, kacE]

end LieSuperalgebraB.Witness
