/-
The quotients of the upper half plane by subgroups of the modular group, glued from ideal triangles.
-/
import Canon.Lemmas.Links2.Farey.StandardTriangle
import Mathlib.GroupTheory.DoubleCoset

/-!
# The quotients of the upper half plane, glued from ideal triangles

A subgroup `Γ` of the modular group permutes the triangles and the edges of the Farey tessellation
of the upper half plane. When `Γ` has no elements of finite order apart from `1` and `-1`, the
quotient by `Γ` is glued from ideal triangles, one for each orbit of triangles, along the arcs below
the edges of the tessellation. If `Γ` has finite index, the triangles are finite in number, and the
arcs are the edges of an ideal triangulation of the quotient.

## Main definitions

* `Published2.Farey.Tessellation.arc Γ g`: the arc in the quotient below the image of the imaginary
  axis under `g`.
* `Published2.Farey.Tessellation.Triangle Γ`, `Published2.Farey.Tessellation.side Γ`: the triangles
  of the quotient, and the arcs below their sides.
* `Published2.Farey.Tessellation.quotientHomeomorph`: the quotient is glued from the triangles.
* `Published2.Farey.Tessellation.idealTriangulation`: the ideal triangulation of the quotient by a
  subgroup of finite index.

## Main results

* `Published2.Farey.Tessellation.arc_eq_of_mem`: two arcs are equal or disjoint.
* `Published2.Farey.Tessellation.edgeSet_idealTriangulation`,
  `Published2.Farey.Tessellation.faceSet_idealTriangulation`: the edges and the faces of the
  triangulation are the images of the edges and the triangles of the tessellation.
-/

open UpperHalfPlane ModularGroup Teichmuller Topology
open scoped MatrixGroups

namespace Published2.Farey.Tessellation

/-! ### The rotations of the standard triangle -/

/-- The rotations of the standard triangle have order three, up to the sign. -/
theorem pow_three : (S * T) ^ 3 = -1 := by decide

/-- The rotations of the standard triangle have finite order. -/
theorem isOfFinOrder_rotation : IsOfFinOrder (S * T) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, by decide⟩

/-- The barycentric coordinates in another order depend continuously on the coordinates. -/
theorem continuous_shift (k : Fin 3) : Continuous (shift k) :=
  continuous_induced_rng.2 (continuous_pi fun i =>
    (continuous_apply (i + k)).comp continuous_subtype_val)

/-- The rotations of the standard triangle act on the barycentric coordinates. -/
theorem exists_continuous_smul_face {r : SL(2, ℤ)} (h : r ∈ Subgroup.zpowers (S * T)) :
    ∃ σ : Surface.idealTriangle → Surface.idealTriangle, Continuous σ ∧
      ∀ y, r • face y = face (σ y) := by
  obtain ⟨n, rfl⟩ := isOfFinOrder_rotation.mem_powers_iff_mem_zpowers.2 h
  refine ⟨(shift 1)^[n], (continuous_shift 1).iterate n, fun y => ?_⟩
  clear h
  change (S * T) ^ n • face y = _
  induction n with
  | zero => exact one_smul _ _
  | succ n ih => rw [pow_succ', mul_smul, Function.iterate_succ_apply', ih, smul_face]

/-- Up to the sign, a rotation of the standard triangle carries the imaginary axis to one of the
sides. -/
theorem exists_eq_of_mem_zpowers {r : SL(2, ℤ)} (h : r ∈ Subgroup.zpowers (S * T)) :
    ∃ (k : Fin 3) (m : SL(2, ℤ)), (m = 1 ∨ m = -1) ∧ r = ((S * T) ^ (k : ℕ))⁻¹ * m := by
  obtain ⟨n, hn⟩ := isOfFinOrder_rotation.mem_powers_iff_mem_zpowers.2 (inv_mem h)
  refine ⟨⟨n % 3, Nat.mod_lt _ (by norm_num)⟩, (-1) ^ (n / 3), neg_one_pow_eq_or _ _, ?_⟩
  have e : (S * T) ^ n = (-1) ^ (n / 3) * (S * T) ^ (n % 3) := by
    rw [← pow_three, ← pow_mul, ← pow_add, Nat.div_add_mod]
  replace hn : (S * T) ^ n = r⁻¹ := hn
  rw [← inv_inv r, ← hn, e, mul_inv_rev]
  refine congrArg (((S * T) ^ (n % 3))⁻¹ * ·) ?_
  rcases neg_one_pow_eq_or SL(2, ℤ) (n / 3) with h | h <;> rw [h]
  · exact inv_one
  · decide

/-! ### The arcs in the quotient -/

variable (Γ : Subgroup SL(2, ℤ))

/-- The points of one orbit have the same image in the quotient. -/
theorem mk_smul_eq {g : SL(2, ℤ)} (hg : g ∈ Γ) (z : ℍ) :
    (Quotient.mk _ (g • z) : MulAction.orbitRel.Quotient Γ ℍ) = Quotient.mk _ z :=
  Quotient.sound ⟨⟨g, hg⟩, rfl⟩

/-- The arc in the quotient of the upper half plane by `Γ` below the image of the imaginary axis
under an element of the modular group. -/
def arc (g : SL(2, ℤ)) : Set (MulAction.orbitRel.Quotient Γ ℍ) :=
  (fun z : ℍ => Quotient.mk _ (g • z)) '' {z | z.re = 0}

/-- The elements of `Γ` do not change the arc. -/
theorem arc_mul {γ g : SL(2, ℤ)} (h : γ ∈ Γ) : arc Γ (γ * g) = arc Γ g :=
  Set.image_congr fun z _ => by rw [mul_smul, mk_smul_eq Γ h]

/-- The elements of the modular group that preserve the imaginary axis do not change the arc. -/
theorem arc_mul_right {g m : SL(2, ℤ)} (h : (m = 1 ∨ m = -1) ∨ m = S ∨ m = -S) :
    arc Γ (g * m) = arc Γ g := by
  have key : ∀ g : SL(2, ℤ), arc Γ (g * S) ⊆ arc Γ g := by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨S • z, re_S_smul hz, by simp only [mul_smul]⟩
  have hneg : ∀ g : SL(2, ℤ), arc Γ (-g) = arc Γ g := fun g =>
    Set.image_congr fun z _ => by rw [SL_neg_smul]
  have hS : arc Γ (g * S) = arc Γ g := by
    refine (key g).antisymm ?_
    have := key (g * S)
    rwa [mul_assoc, show S * S = -1 by decide, mul_neg, mul_one, hneg] at this
  rcases h with (rfl | rfl) | rfl | rfl
  · rw [mul_one]
  · rw [mul_neg, mul_one, hneg]
  · exact hS
  · rw [mul_neg, hneg, hS]

/-- Two images of the imaginary axis that have a common point in the quotient by `Γ` are carried to
each other by an element of `Γ`. -/
theorem exists_of_mem_arc {g g' : SL(2, ℤ)} {q : MulAction.orbitRel.Quotient Γ ℍ}
    (h : q ∈ arc Γ g) (h' : q ∈ arc Γ g') : ∃ γ ∈ Γ, ∃ m : SL(2, ℤ),
      ((m = 1 ∨ m = -1) ∨ m = S ∨ m = -S) ∧ γ * g = g' * m := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', h⟩ := h'
  obtain ⟨⟨γ, hγ⟩, h⟩ := Quotient.exact h
  refine ⟨γ, hγ, g'⁻¹ * (γ * g), eq_of_re_eq_zero hz ?_, by rw [mul_inv_cancel_left]⟩
  have h2 : γ • g • z = g' • z' := h
  rw [mul_smul, mul_smul, h2, inv_smul_smul]
  exact hz'

/-- Two arcs with a common point are equal. -/
theorem arc_eq_of_mem {g g' : SL(2, ℤ)} {q : MulAction.orbitRel.Quotient Γ ℍ}
    (h : q ∈ arc Γ g) (h' : q ∈ arc Γ g') : arc Γ g = arc Γ g' := by
  obtain ⟨γ, hγ, m, hm, e⟩ := exists_of_mem_arc Γ h h'
  rw [← arc_mul Γ hγ, e, arc_mul_right Γ hm]

/-- Two arcs are equal exactly when an element of `Γ` carries one image of the imaginary axis to the
other. -/
theorem arc_eq_iff {g g' : SL(2, ℤ)} : arc Γ g = arc Γ g' ↔ ∃ γ ∈ Γ, ∃ m : SL(2, ℤ),
    ((m = 1 ∨ m = -1) ∨ m = S ∨ m = -S) ∧ γ * g = g' * m := by
  constructor
  · intro h
    have h0 : (Quotient.mk _ (g • I) : MulAction.orbitRel.Quotient Γ ℍ) ∈ arc Γ g :=
      ⟨I, I_re, rfl⟩
    exact exists_of_mem_arc Γ h0 (h ▸ h0)
  · rintro ⟨γ, hγ, m, hm, e⟩
    rw [← arc_mul Γ hγ, e, arc_mul_right Γ hm]

/-! ### The triangles of the quotient -/

/-- The triangles of the quotient of the upper half plane by a subgroup `Γ` of the modular group:
the orbits of the triangles of the Farey tessellation. -/
abbrev Triangle : Type :=
  DoubleCoset.Quotient (Γ : Set SL(2, ℤ)) (Subgroup.zpowers (S * T) : Set SL(2, ℤ))

/-- The point of the quotient below the point of a triangle with given barycentric coordinates. -/
noncomputable def facePoint (p : (_ : Triangle Γ) × Surface.idealTriangle) :
    MulAction.orbitRel.Quotient Γ ℍ :=
  Quotient.mk _ (Quotient.out p.1 • face p.2)

/-- The arc below a side of a triangle. -/
noncomputable def side (f : Triangle Γ) (k : Fin 3) : Set.range (arc Γ) :=
  ⟨arc Γ (Quotient.out f * ((S * T) ^ (k : ℕ))⁻¹), _, rfl⟩

/-- The points below a triangle of the tessellation are the points of its orbit. -/
theorem exists_mk_smul_face_eq (g : SL(2, ℤ)) :
    ∃ σ : Surface.idealTriangle → Surface.idealTriangle, Continuous σ ∧
      ∀ y, (Quotient.mk _ (g • face y) : MulAction.orbitRel.Quotient Γ ℍ) =
        facePoint Γ ⟨DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g, σ y⟩ := by
  obtain ⟨γ, r, hγ, hr, h⟩ := DoubleCoset.mk_out_eq_mul Γ (Subgroup.zpowers (S * T)) g
  obtain ⟨σ, hσ, hσ'⟩ := exists_continuous_smul_face (inv_mem hr)
  refine ⟨σ, hσ, fun y => ?_⟩
  rw [facePoint, ← hσ']
  change _ = Quotient.mk _ (Quotient.out (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g) • _)
  rw [h, mul_smul, smul_inv_smul, mul_smul, mk_smul_eq Γ hγ]

/-- The quotient carries the topology of the triangles. -/
theorem isQuotientMap_facePoint : IsQuotientMap (facePoint Γ) := by
  have hf (f : Triangle Γ) : Continuous fun y => facePoint Γ ⟨f, y⟩ :=
    (continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ)).comp
      ((continuous_smul_modular (Quotient.out f)).comp continuous_face)
  have hc : Continuous (facePoint Γ) := continuous_sigma hf
  refine (isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage hc⟩, fun q => ?_⟩
  · refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_of_forall_isOpen fun g => ?_)
    obtain ⟨σ, hσ, hσ'⟩ := exists_mk_smul_face_eq Γ g
    have h := (isOpen_sigma_iff.1 hs (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g)).preimage hσ
    convert h using 1
    ext y
    exact Eq.to_iff (congrArg (· ∈ s) (hσ' y))
  · induction q using Quotient.ind with
    | _ z =>
      obtain ⟨g, y, rfl⟩ := exists_smul_face_eq z
      obtain ⟨σ, -, hσ⟩ := exists_mk_smul_face_eq Γ g
      exact ⟨_, (hσ y).symm⟩

/-- Every arc lies below a side of a triangle. -/
theorem exists_side_eq (e : Set.range (arc Γ)) : ∃ f k, side Γ f k = e := by
  obtain ⟨_, g, rfl⟩ := e
  obtain ⟨γ, r, hγ, hr, h⟩ := DoubleCoset.mk_out_eq_mul Γ (Subgroup.zpowers (S * T)) g
  obtain ⟨k, m, hm, e⟩ := exists_eq_of_mem_zpowers (inv_mem hr)
  refine ⟨DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g, k, Subtype.ext ?_⟩
  change arc Γ (Quotient.out (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g) * _) = arc Γ g
  rw [← arc_mul_right Γ (Or.inl hm), mul_assoc, ← e, h, mul_inv_cancel_right, arc_mul Γ hγ]

variable {Γ}

/-- The point of a side with given barycentric coordinates. -/
theorem smul_face_shift (g : SL(2, ℤ)) (k : Fin 3) (y : Surface.idealTriangle) :
    (g * ((S * T) ^ (k : ℕ))⁻¹) • face (shift k y) = g • face y := by
  rw [mul_smul, ← pow_smul_face, inv_smul_smul]

/-- The points of a side of a triangle lie on its arc. -/
theorem facePoint_mem_side (f : Triangle Γ) (k : Fin 3) {y : Surface.idealTriangle}
    (hy : y.1 (k + 2) = 0) : facePoint Γ ⟨f, y⟩ ∈ (side Γ f k).1 := by
  refine ⟨face (shift k y), (re_face_eq_zero_iff _).2 (by rw [← hy, add_comm]; rfl), ?_⟩
  exact congrArg (Quotient.mk _) (smul_face_shift (Quotient.out f) k y)

/-- Two triangles are equal when an element of `Γ` carries one to the other. -/
theorem eq_of_mul_eq {f f' : Triangle Γ} {γ r : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (hr : r ∈ Subgroup.zpowers (S * T)) (h : γ * Quotient.out f = Quotient.out f' * r) :
    f = f' := by
  rw [← DoubleCoset.out_eq' Γ (Subgroup.zpowers (S * T)) f,
    ← DoubleCoset.out_eq' Γ (Subgroup.zpowers (S * T)) f', DoubleCoset.eq]
  exact ⟨γ, hγ, r⁻¹, inv_mem hr, by rw [h, mul_inv_cancel_right]⟩

/-- A subgroup of finite index has finitely many orbits of triangles. -/
theorem finite_triangle [Γ.FiniteIndex] : Finite (Triangle Γ) := by
  let f : SL(2, ℤ) ⧸ Γ → Triangle Γ := Quotient.lift
    (fun g => DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g⁻¹) fun g g' h =>
      (DoubleCoset.eq _ _ _ _).2 ⟨g'⁻¹ * g, ?_, 1, one_mem _, ?_⟩
  · refine Finite.of_surjective f fun t => ?_
    induction t using Quotient.ind with
    | _ g => exact ⟨(g⁻¹ : SL(2, ℤ)), congrArg (DoubleCoset.mk Γ _) (inv_inv g)⟩
  · have := QuotientGroup.leftRel_apply.1 h
    simpa using inv_mem this
  · group

/-! ### Groups without elements of finite order -/

variable (hΓ : ∀ g ∈ Γ, IsOfFinOrder g → g = 1 ∨ g = -1)
include hΓ

/-- An element of `Γ` that rotates a triangle is `1` or `-1`. -/
theorem eq_one_or_of_mul_eq {γ g r : SL(2, ℤ)} (hγ : γ ∈ Γ) (hr : r ∈ Subgroup.zpowers (S * T))
    (h : γ * g = g * r) : γ = 1 ∨ γ = -1 := by
  refine hΓ γ hγ ?_
  obtain ⟨n, rfl⟩ := hr
  rw [← mul_inv_cancel_right γ g, h]
  exact (MulAut.conj g).toMonoidHom.isOfFinOrder isOfFinOrder_rotation.zpow

/-- No element of `Γ` turns over an edge. -/
theorem mul_ne_mul_S {γ g m : SL(2, ℤ)} (hγ : γ ∈ Γ) (hm : m = S ∨ m = -S) : γ * g ≠ g * m := by
  intro h
  have hS : IsOfFinOrder m := isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by
    rcases hm with rfl | rfl <;> decide⟩
  have h1 : γ = 1 ∨ γ = -1 := by
    refine hΓ γ hγ ?_
    rw [← mul_inv_cancel_right γ g, h]
    exact (MulAut.conj g).toMonoidHom.isOfFinOrder hS
  have h2 : m = 1 ∨ m = -1 := by
    rcases h1 with rfl | rfl
    · left; simpa using h
    · exact Or.inr (mul_left_cancel (a := g) (by rw [mul_neg, mul_one]; simpa using h.symm))
  revert h2
  rcases hm with rfl | rfl <;> decide

/-- Two sides of triangles are equal when an element of `Γ` carries one to the other and preserves
their directions. -/
theorem prod_eq_of_mul_eq {p q : Triangle Γ × Fin 3} {γ m : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (hm : m = 1 ∨ m = -1) (e : γ * (Quotient.out p.1 * ((S * T) ^ (p.2 : ℕ))⁻¹) =
      Quotient.out q.1 * ((S * T) ^ (q.2 : ℕ))⁻¹ * m) : p = q := by
  obtain ⟨f, k⟩ := p
  obtain ⟨f', l⟩ := q
  have hm' : m ∈ Subgroup.zpowers (S * T) := by
    rcases hm with rfl | rfl
    · exact one_mem _
    · rw [← pow_three]
      exact Subgroup.npow_mem_zpowers _ 3
  have hr : ((S * T) ^ (l : ℕ))⁻¹ * m * (S * T) ^ (k : ℕ) ∈ Subgroup.zpowers (S * T) :=
    mul_mem (mul_mem (inv_mem (Subgroup.npow_mem_zpowers _ _)) hm') (Subgroup.npow_mem_zpowers _ _)
  have e' : γ * Quotient.out f =
      Quotient.out f' * (((S * T) ^ (l : ℕ))⁻¹ * m * (S * T) ^ (k : ℕ)) := by
    rw [← mul_assoc, ← mul_assoc, ← e, ← mul_assoc, inv_mul_cancel_right]
  obtain rfl := eq_of_mul_eq hγ hr e'
  have key : ∀ k l : Fin 3, ((S * T) ^ (k : ℕ))⁻¹ = ((S * T) ^ (l : ℕ))⁻¹ ∨
      ((S * T) ^ (k : ℕ))⁻¹ = -((S * T) ^ (l : ℕ))⁻¹ → k = l := by decide
  refine congrArg (Prod.mk f) (key k l ?_)
  rcases eq_one_or_of_mul_eq hΓ hγ hr e' with rfl | rfl <;> rcases hm with rfl | rfl
  · exact Or.inl (mul_left_cancel (a := Quotient.out f) (by simpa using e))
  · exact Or.inr (mul_left_cancel (a := Quotient.out f) (by simpa using e))
  · exact Or.inr (mul_left_cancel (a := Quotient.out f) (by simpa [neg_eq_iff_eq_neg] using e))
  · exact Or.inl (mul_left_cancel (a := Quotient.out f) (by simpa using e))

/-- Two points of the triangles have the same image in the quotient exactly when they are equal or
glued along sides with the same arc. -/
theorem facePoint_eq_iff (p q : (_ : Triangle Γ) × Surface.idealTriangle) :
    facePoint Γ p = facePoint Γ q ↔ p = q ∨ Surface.SideGlued (side Γ) p q := by
  obtain ⟨f, y⟩ := p
  obtain ⟨f', y'⟩ := q
  constructor
  · intro h
    obtain ⟨⟨γ, hγ⟩, h⟩ := Quotient.exact h.symm
    replace h : γ • Quotient.out f • face y = Quotient.out f' • face y' := h
    have h1 : ((Quotient.out f')⁻¹ * (γ * Quotient.out f)) • face y = face y' := by
      rw [mul_smul, mul_smul, h, inv_smul_smul]
    rcases smul_face_eq h1 with hr | ⟨k, l, hk, hl, h2, h3, hm⟩
    · left
      generalize hR : (Quotient.out f')⁻¹ * (γ * Quotient.out f) = r at hr
      have e : γ * Quotient.out f = Quotient.out f' * r := by rw [← hR, mul_inv_cancel_left]
      obtain rfl := eq_of_mul_eq hγ hr e
      have h4 : γ • Quotient.out f • face y = Quotient.out f • face y := by
        rcases eq_one_or_of_mul_eq hΓ hγ hr e with rfl | rfl
        · exact one_smul _ _
        · rw [SL_neg_smul, one_smul]
      rw [face_injective (smul_left_cancel _ (h4.symm.trans h))]
    · right
      generalize hR : (S * T) ^ (l : ℕ) * ((Quotient.out f')⁻¹ * (γ * Quotient.out f)) *
        ((S * T) ^ (k : ℕ))⁻¹ = m at hm
      have e : γ * (Quotient.out f * ((S * T) ^ (k : ℕ))⁻¹) =
          Quotient.out f' * ((S * T) ^ (l : ℕ))⁻¹ * m := by
        rw [← hR]
        group
      refine ⟨k, l, ?_, Subtype.ext ?_, hk, hl, h2, h3⟩
      · intro hkl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
        exact mul_ne_mul_S hΓ hγ hm e
      · exact (arc_eq_iff Γ).2 ⟨γ, hγ, m, Or.inr hm, e⟩
  · rintro (h | ⟨k, l, hkl, hs, hk, hl, h2, h3⟩)
    · rw [h]
    · have hk' : (shift k y).1 2 = 0 := by rw [← hk, add_comm]; rfl
      have hl' : (shift l y').1 2 = 0 := by rw [← hl, add_comm]; rfl
      obtain ⟨γ, hγ, m, hm, e⟩ := (arc_eq_iff Γ).1 (congrArg Subtype.val hs)
      rcases hm with hm | hm
      · exact absurd (prod_eq_of_mul_eq hΓ (p := (f, k)) (q := (f', l)) hγ hm e) hkl
      · have h4 : m • face (shift k y) = face (shift l y') := by
          have h5 : S • face (shift k y) = face (shift l y') := by
            refine (S_smul_face_iff hk').2 ⟨hl', ?_, ?_⟩
            · simpa [shift, add_comm] using h2
            · simpa [shift, add_comm] using h3
          rcases hm with rfl | rfl
          · exact h5
          · rwa [SL_neg_smul]
        change Quotient.mk _ (Quotient.out f • face y) = Quotient.mk _ (Quotient.out f' • face y')
        rw [← smul_face_shift (Quotient.out f) k y, ← smul_face_shift (Quotient.out f') l y', ← h4,
          ← mul_smul _ m, ← e, mul_smul γ, mk_smul_eq Γ hγ]

/-- The quotient of the upper half plane by a subgroup `Γ` of the modular group without elements of
finite order, apart from `1` and `-1`, is glued from ideal triangles, one for each orbit of
triangles of the Farey tessellation, along the arcs below the edges of the tessellation. -/
noncomputable def quotientHomeomorph :
    Surface.IdealRealization (side Γ) ≃ₜ MulAction.orbitRel.Quotient Γ ℍ :=
  Surface.IdealRealization.homeomorphOfIsQuotientMap (facePoint Γ) (isQuotientMap_facePoint Γ)
    (facePoint_eq_iff hΓ)

/-- Every arc lies below at most two sides of triangles. -/
theorem side_le_two (p q r : Triangle Γ × Fin 3) (h1 : side Γ p.1 p.2 = side Γ q.1 q.2)
    (h2 : side Γ q.1 q.2 = side Γ r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  obtain ⟨γ, hγ, m, hm, e⟩ := (arc_eq_iff Γ).1 (congrArg Subtype.val h1)
  obtain ⟨γ', hγ', m', hm', e'⟩ := (arc_eq_iff Γ).1 (congrArg Subtype.val h2)
  rcases hm with hm | hm
  · exact Or.inl (prod_eq_of_mul_eq hΓ hγ hm e)
  rcases hm' with hm' | hm'
  · exact Or.inr (Or.inl (prod_eq_of_mul_eq hΓ hγ' hm' e'))
  · refine Or.inr (Or.inr (prod_eq_of_mul_eq hΓ (mul_mem hγ' hγ) (m := m' * m) ?_ ?_))
    · rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;> decide
    · rw [mul_assoc γ', e, ← mul_assoc, e', mul_assoc _ m']

/-- Every arc lies below two sides of triangles. -/
theorem exists_ne_side_eq (p : Triangle Γ × Fin 3) :
    ∃ q : Triangle Γ × Fin 3, q ≠ p ∧ side Γ q.1 q.2 = side Γ p.1 p.2 := by
  set g := Quotient.out p.1 * ((S * T) ^ (p.2 : ℕ))⁻¹ with hg
  obtain ⟨γ, r, hγ, hr, h⟩ := DoubleCoset.mk_out_eq_mul Γ (Subgroup.zpowers (S * T)) (g * S)
  obtain ⟨k, m, hm, e⟩ := exists_eq_of_mem_zpowers (inv_mem hr)
  have h1 : Quotient.out (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) (g * S)) *
      ((S * T) ^ (k : ℕ))⁻¹ = γ * g * (S * m) := by
    have h2 : ((S * T) ^ (k : ℕ))⁻¹ = r⁻¹ * m := by
      rw [e, mul_assoc]
      rcases hm with rfl | rfl <;> simp
    rw [h, h2, ← mul_assoc, mul_inv_cancel_right, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hm' : S * m = S ∨ S * m = -S := by rcases hm with rfl | rfl <;> simp
  refine ⟨(DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) (g * S), k), ?_, Subtype.ext ?_⟩
  · intro hp
    refine mul_ne_mul_S hΓ (inv_mem hγ) hm' (g := g) ?_
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1]
    exact (congrArg (fun q => Quotient.out q.1 * ((S * T) ^ (q.2 : ℕ))⁻¹) hp).symm
  · change arc Γ (Quotient.out (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) (g * S)) *
      ((S * T) ^ (k : ℕ))⁻¹) = arc Γ g
    rw [h1, arc_mul_right Γ (Or.inr hm'), arc_mul Γ hγ]

/-- The arcs below the edges of the Farey tessellation are the edges of an ideal triangulation of
the quotient of the upper half plane by a subgroup of finite index of the modular group without
elements of finite order, apart from `1` and `-1`. -/
noncomputable def idealTriangulation [Γ.FiniteIndex] :
    Surface.IdealTriangulation (MulAction.orbitRel.Quotient Γ ℍ) (Triangle Γ)
      (Set.range (arc Γ)) where
  side := side Γ
  finite_faces := finite_triangle
  side_surjective := exists_side_eq Γ
  side_le_two := side_le_two hΓ
  toHomeomorph := quotientHomeomorph hΓ

/-- The edges of the ideal triangulation are the arcs below the edges of the Farey tessellation. -/
theorem edgeSet_idealTriangulation [Γ.FiniteIndex] (e : Set.range (arc Γ)) :
    (idealTriangulation hΓ).edgeSet e = e := by
  ext q
  constructor
  · rintro ⟨f, k, y, rfl, hy, rfl⟩
    exact facePoint_mem_side f k hy
  · intro hq
    obtain ⟨f, k, rfl⟩ := exists_side_eq Γ e
    obtain ⟨z, hz, rfl⟩ := hq
    obtain ⟨u, rfl⟩ : z ∈ Set.range face := by
      rw [range_face]
      exact mem_standardTriangle_of_re_eq_zero hz
    have hu : shift k (shift (-k) u) = u :=
      Subtype.ext (funext fun i => congrArg u.1 (add_neg_cancel_right i k))
    refine ⟨f, k, shift (-k) u, rfl, ?_, ?_⟩
    · refine Eq.trans (congrArg u.1 ?_) ((re_face_eq_zero_iff u).1 hz)
      rw [add_comm k, add_neg_cancel_right]
    · refine (congrArg (Quotient.mk _) (smul_face_shift (Quotient.out f) k _)).symm.trans ?_
      rw [hu]

/-- The faces of the ideal triangulation are the images of the triangles of the Farey
tessellation. -/
theorem faceSet_idealTriangulation [Γ.FiniteIndex] (g : SL(2, ℤ)) :
    (idealTriangulation hΓ).faceSet (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g) =
      (fun z : ℍ => Quotient.mk _ (g • z)) '' standardTriangle := by
  have h : (idealTriangulation hΓ).faceSet (DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g) =
      Set.range fun y => facePoint Γ ⟨DoubleCoset.mk Γ (Subgroup.zpowers (S * T)) g, y⟩ := rfl
  rw [h, ← range_face, ← Set.range_comp]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨γ, r, hγ, hr, h⟩ := DoubleCoset.mk_out_eq_mul Γ (Subgroup.zpowers (S * T)) g
    obtain ⟨σ, -, hσ⟩ := exists_continuous_smul_face hr
    refine ⟨σ y, ?_⟩
    change Quotient.mk _ (g • face (σ y)) = Quotient.mk _ (Quotient.out _ • face y)
    rw [h, ← hσ, mul_smul, mul_smul, mk_smul_eq Γ hγ]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨σ, -, hσ⟩ := exists_mk_smul_face_eq Γ g
    exact ⟨σ y, (hσ y).symm⟩

end Published2.Farey.Tessellation
