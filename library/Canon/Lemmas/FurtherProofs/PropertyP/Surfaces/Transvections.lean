/-
Groups of isometries of the symplectic lattice with the transvections along a chain.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RigidForm
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser

/-!
# Isometries from the transvections along a chain

A group of isometries of the standard symplectic lattice that contains the transvections along the
classes `b i`, `a (i + 1) - a i`, `a 0` and `a 1` contains every isometry.

The proof is by induction on the number of handles.  The isometries of the lower handles are in the
group, hence so are the transvections along their primitive classes, and then those along the sums
of these with the class `a` of the last handle.

## Main results

* `FurtherProofs.PropertyP.exists_isometry_eq`: the isometries are transitive on the primitive
  vectors.
* `FurtherProofs.PropertyP.isometries_le`
-/

open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular

namespace FurtherProofs.PropertyP

variable {n : ℕ}

/-- The isometries are transitive on the primitive vectors. -/
theorem exists_isometry_eq {v w : Homology n} (hv : IsPrimitive form v) (hw : IsPrimitive form w) :
    ∃ A ∈ isometries form, A v = w := by
  obtain _ | n := n
  · exact ⟨1, one_mem _, Subsingleton.elim _ _⟩
  induction reachable_form n.succ_pos hv hw with
  | refl => exact ⟨1, one_mem _, rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨A, hA, hAv⟩ := ih hyz.isPrimitive
    obtain ⟨B, hB, hBx⟩ := exists_isometry_transvection (y - z) (-form y z)
    have h : -form y z * form (y - z) y = -1 := by
      rw [map_sub, LinearMap.sub_apply, form_self, zero_sub, (isLattice_form _).swap y z, neg_neg,
        neg_mul, hyz.mul_self]
    exact ⟨B * A, mul_mem hB hA, by rw [LinearEquiv.mul_apply, hAv, hBx, h]; module⟩

/-- The group contains the powers of the transvection along a vector. -/
def HasTransvections (G : Subgroup (Homology n ≃ₗ[ℤ] Homology n)) (v : Homology n) : Prop :=
  ∀ k : ℤ, ∃ A ∈ G, ∀ x, A x = x + (k * form v x) • v

namespace HasTransvections

variable {G : Subgroup (Homology n ≃ₗ[ℤ] Homology n)} {v w : Homology n}

/-- The transvections along the opposite vector. -/
theorem neg (hv : HasTransvections G v) : HasTransvections G (-v) := fun k => by
  obtain ⟨A, hA, hAx⟩ := hv k
  exact ⟨A, hA, fun x => by rw [hAx]; simp⟩

/-- The transvections along the sum of two adjacent vectors. -/
theorem add (hG : G ≤ isometries form) (hw : HasTransvections G w) (hv : HasTransvections G v)
    (h : Adj form v w) : HasTransvections G (w + v) := fun k => by
  obtain ⟨A, hA, hAx⟩ := hv (form v w)
  obtain ⟨B, hB, hBx⟩ := hw k
  refine ⟨A * B * A⁻¹, mul_mem (mul_mem hA hB) (inv_mem hA), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := A.surjective x
  have h1 : w + v = A w := by rw [hAx, h.mul_self, one_smul]
  rw [h1, hG hA w y, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
    show (A⁻¹ : Homology n ≃ₗ[ℤ] Homology n) (A y) = y from A.symm_apply_apply y, hBx, map_add,
    map_zsmul]

end HasTransvections

/-- **The isometries from the transvections along a chain.** -/
theorem isometries_le {G : Subgroup (Homology n ≃ₗ[ℤ] Homology n)} (hG : G ≤ isometries form)
    (hb : ∀ i, HasTransvections G (Finsupp.single (.inr i) 1))
    (ha : ∀ i, i.1 ≤ 1 → HasTransvections G (Finsupp.single (.inl i) 1))
    (hd : ∀ i j, j.1 = i.1 + 1 →
      HasTransvections G (Finsupp.single (.inl j) 1 - Finsupp.single (.inl i) 1)) :
    isometries form ≤ G := by
  induction n with
  | zero =>
    intro A _
    rw [show A = 1 from LinearEquiv.ext fun x => Subsingleton.elim _ _]
    exact one_mem G
  | succ n ih =>
  have h := isLattice_form (n + 1)
  -- the isometries of the lower handles
  have h0 : ∀ {A C}, HasNormalForm (n := n) A 0 0 C ↔ A (topA n) = topA n ∧ A (topB n) = topB n ∧
      ∀ v, A (inclVec (lower n) v) = inclVec (lower n) (C v) := fun {A C} =>
    ⟨fun h => ⟨h.1, by simpa using h.2, by simpa using h.3⟩,
      fun h => ⟨h.1, by simpa using h.2.1, by simpa using h.2.2⟩⟩
  let L : Subgroup (Homology n ≃ₗ[ℤ] Homology n) :=
    { carrier := {C | C ∈ isometries form ∧ ∃ A ∈ G, HasNormalForm A 0 0 C}
      one_mem' := ⟨one_mem _, 1, one_mem G, h0.2 ⟨rfl, rfl, fun _ => rfl⟩⟩
      mul_mem' := fun {C D} ⟨hC, A, hA, hAC⟩ ⟨hD, B, hB, hBD⟩ => by
        obtain ⟨a1, a2, a3⟩ := h0.1 hAC
        obtain ⟨b1, b2, b3⟩ := h0.1 hBD
        exact ⟨mul_mem hC hD, A * B, mul_mem hA hB, h0.2 ⟨(congrArg A b1).trans a1,
          (congrArg A b2).trans a2, fun v => (congrArg A (b3 v)).trans (a3 _)⟩⟩
      inv_mem' := fun {C} ⟨hC, A, hA, hAC⟩ => by
        obtain ⟨a1, a2, a3⟩ := h0.1 hAC
        refine ⟨inv_mem hC, A⁻¹, inv_mem hA, h0.2 ⟨A.symm_apply_eq.2 a1.symm,
          A.symm_apply_eq.2 a2.symm, fun v => A.symm_apply_eq.2 ?_⟩⟩
        rw [a3]
        exact congrArg _ (C.apply_symm_apply v).symm }
  have ab := form_topA_topB n
  have ba : form (topB n) (topA n) = 1 := by rw [h.swap (topA n), ab, neg_neg]
  have at0 (u : Homology n) : form (topA n) (inclVec (lower n) u) = 0 := (form_top_inclVec u).1
  have bt0 (u : Homology n) : form (topB n) (inclVec (lower n) u) = 0 := (form_top_inclVec u).2
  have ta0 (u : Homology n) : form (inclVec (lower n) u) (topA n) = 0 := by
    rw [h.swap (topA n), at0, neg_zero]
  have tb0 (u : Homology n) : form (inclVec (lower n) u) (topB n) = 0 := by
    rw [h.swap (topB n), bt0, neg_zero]
  have shear {u : Homology n} {A : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)}
      {C : Homology n ≃ₗ[ℤ] Homology n} {k : ℤ}
      (hA : ∀ x, A x = x + (k * form (inclVec (lower n) u) x) • inclVec (lower n) u)
      (hC : ∀ x, C x = x + (k * form u x) • u) : HasNormalForm A 0 0 C :=
    h0.2 ⟨by rw [hA, ta0]; simp, by rw [hA, tb0]; simp, fun v => by
      rw [hA, form_inclVec, hC, map_add, map_zsmul]⟩
  have down {u} (hu : HasTransvections G (inclVec (lower n) u)) : HasTransvections L u := by
    intro k
    obtain ⟨A, hA, hAx⟩ := hu k
    obtain ⟨C, hC, hCx⟩ := exists_isometry_transvection u k
    exact ⟨C, ⟨hC, A, hA, shear hAx hCx⟩, hCx⟩
  have hL : isometries form ≤ L := ih (fun C hC => hC.1)
    (fun i => down (by rw [inclVec_single]; exact hb i.castSucc))
    (fun i hi => down (by rw [inclVec_single]; exact ha i.castSucc hi))
    fun i j hij => down (by
      rw [map_sub, inclVec_single, inclVec_single]
      exact hd i.castSucc j.castSucc hij)
  have low (u) : HasTransvections G (inclVec (lower n) u) := fun k => by
    obtain ⟨C, hC, hCx⟩ := exists_isometry_transvection u k
    obtain ⟨-, A, hA, hAC⟩ := hL hC
    obtain ⟨D, -, hDx⟩ := exists_isometry_transvection (inclVec (lower n) u) k
    exact ⟨A, hA, normalForm_eq hAC (shear hDx hCx) ▸ hDx⟩
  -- the sums with the class of the last handle
  have sum {u} (hu : IsPrimitive form u) : HasTransvections G (topA n + inclVec (lower n) u) := by
    obtain _ | m := n
    · obtain ⟨w, hw⟩ := hu
      rw [Subsingleton.elim u 0] at hw
      simp at hw
    induction reachable_form (Nat.succ_pos m) (x := -topA m)
      ⟨topB m, by rw [map_neg, LinearMap.neg_apply, form_topA_topB, neg_neg]⟩ hu with
    | refl =>
      rw [map_neg, inclVec_single, ← sub_eq_add_neg]
      exact hd (Fin.last m).castSucc (Fin.last (m + 1)) rfl
    | @tail y z _ hyz ih =>
      have h1 := (ih hyz.isPrimitive).add hG (low (z - y)) (by
        rw [Adj, map_add, ta0, form_inclVec, zero_add, map_sub, LinearMap.sub_apply, form_self,
          sub_zero]
        exact (isLattice_form _).adj_symm hyz)
      rwa [map_sub, add_add_sub_cancel] at h1
  -- the class of the last handle
  have top : HasTransvections G (topA n) := by
    by_cases hn : n ≤ 1
    · exact ha (Fin.last n) hn
    let c (i : Fin n) : Homology n := Finsupp.single (.inl i) 1
    have hc (i j) : form (c i) (c j) = 0 := by simp [c, Surface.Johnson.form_single, Matrix.J]
    have hp {x : Homology n} (i : Fin n) (hx : x (.inl i) = 1) : IsPrimitive form x :=
      ⟨-Finsupp.single (.inr i) 1, by rw [map_neg, form_single_inr, neg_neg, hx]⟩
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have h1 := (sum (u := c i + c j) (hp j (by simp [c, hij]))).add hG (hb (Fin.last n)) (.inl (by
      rw [map_add, ba, bt0, add_zero]))
    have h2 := h1.add hG (sum (hp (x := c j) j (by simp [c]))).neg (.inl (by
      simp [ab, at0, ta0, tb0, form_self, form_inclVec, hc]))
    have h3 := (sum (IsPrimitive.neg (hp (x := c i) i (by simp [c])))).add hG h2 (.inl (by
      simp [ba, at0, bt0, ta0, form_self, form_inclVec, hc]))
    have h4 := h3.add hG (hb (Fin.last n)).neg (.inr (by simp [ba, bt0, form_self]))
    convert h4 using 1
    rw [map_neg, map_add]
    abel
  -- the vectors that pair with it as the other class of the last handle
  have fix {y} (hy : form (topA n) y = -1) : ∃ A ∈ G, A (topA n) = topA n ∧ A y = topB n := by
    obtain ⟨r, hr⟩ := exists_inclVec_eq (v := y - topB n - form (topB n) y • topA n)
      (by simp [-Finsupp.smul_single, hy, ab, form_self])
      (by simp [-Finsupp.smul_single, ba, form_self])
    obtain ⟨A, hA, hAa, m, hAy⟩ : ∃ A ∈ G, A (topA n) = topA n ∧
        ∃ m : ℤ, A y = topB n + m • topA n := by
      by_cases hr0 : r = 0
      · refine ⟨1, one_mem G, rfl, form (topB n) y, ?_⟩
        rw [hr0, map_zero, eq_comm, sub_eq_zero, sub_eq_iff_eq_add'] at hr
        exact hr
      obtain ⟨d, u, -, rfl, hu⟩ := (isLattice_form n).divides r hr0
      obtain ⟨A, hA, hAx⟩ := sum hu d
      have h1 : y = topB n + form (topB n) y • topA n + d • inclVec (lower n) u := by
        rw [← map_zsmul, hr]
        abel
      have h2 : form (topA n + inclVec (lower n) u) y = -1 := by
        rw [map_add, LinearMap.add_apply, hy, h1]
        simp [-Finsupp.smul_single, ta0, tb0, form_self]
      refine ⟨A, hA, by rw [hAx]; simp [form_self, ta0], form (topB n) y - d, ?_⟩
      rw [hAx, h2]
      nth_rw 1 [h1]
      module
    obtain ⟨B, hB, hBx⟩ := top m
    refine ⟨B * A, mul_mem hB hA, ?_, ?_⟩
    · rw [LinearEquiv.mul_apply, hAa, hBx, form_self, mul_zero, zero_smul, add_zero]
    · rw [LinearEquiv.mul_apply, hAy, hBx]
      simp [-Finsupp.smul_single, ab, form_self]
  -- transitivity on the primitive vectors
  have trans {x} (hx : IsPrimitive form x) : ∃ A ∈ G, A (topA n) = x := by
    induction reachable_form (Nat.succ_pos n) (x := topA n) ⟨-topB n, by simp [ab]⟩ hx with
    | refl => exact ⟨1, one_mem G, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨A, hA, rfl⟩ := ih hyz.isPrimitive
      obtain ⟨w, rfl⟩ := A.surjective z
      rw [Adj, hG hA] at hyz
      have h1 := Adj.mul_self hyz
      set k := form (topA n) w
      obtain ⟨B, hB, hBa, hBw⟩ := fix (y := -k • w) (by simp [k, h1])
      obtain ⟨C, hC, hCx⟩ := hb (Fin.last n) (-k)
      obtain ⟨D, hD, hDx⟩ := top (-k)
      have h2 : D (C (topA n)) = B w := by
        have h3 : B w = -k • topB n := by
          rw [← hBw, map_zsmul, smul_smul, neg_mul_neg, h1, one_smul]
        have h4 : form (topA n) (topA n + (-k * 1) • topB n) = k := by
          simp [-Finsupp.smul_single, form_self, ab]
        rw [h3, hCx, ba, hDx, h4, show -k * k = -1 by rw [neg_mul, h1]]
        module
      exact ⟨A * B⁻¹ * D * C, mul_mem (mul_mem (mul_mem hA (inv_mem hB)) hD) hC,
        congrArg A (B.symm_apply_eq.2 h2)⟩
  intro A hA
  obtain ⟨B, hB, hBa⟩ := trans (x := A (topA n)) ⟨A (-topB n), by rw [hA]; simp [ab]⟩
  obtain ⟨y, hy⟩ := B.surjective (A (topB n))
  obtain ⟨C, hC, hCa, hCy⟩ := fix (y := y) (by rw [← hG hB, hBa, hy, hA, ab])
  have ha' : (C * B⁻¹ * A) (topA n) = topA n :=
    (congrArg C (B.symm_apply_eq.2 hBa.symm)).trans hCa
  have hb' : (C * B⁻¹ * A) (topB n) = topB n :=
    (congrArg C (B.symm_apply_eq.2 hy.symm)).trans hCy
  obtain ⟨r, m, D, hD, hN⟩ := exists_normalForm
    (mul_mem (mul_mem (hG hC) (inv_mem (hG hB))) hA) ha'
  obtain ⟨-, E, hE, hED⟩ := hL hD
  have h1 := hN.apply_topB
  rw [hb', add_assoc, left_eq_add] at h1
  obtain rfl : m = 0 := by
    simpa [-Finsupp.smul_single, ba, bt0] using congrArg (form (topB n)) h1
  rw [zero_smul, zero_add] at h1
  obtain rfl : r = 0 := inclVec_injective (lower n) (h1.trans (map_zero _).symm)
  have h2 : A = B * C⁻¹ * E := by
    rw [← normalForm_eq hN hED]
    group
  exact h2 ▸ mul_mem (mul_mem hB (inv_mem hC)) hE

end FurtherProofs.PropertyP
