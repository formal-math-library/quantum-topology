/-
The cochain complexes of the chains of a link diagram: terms, differential and homology.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.Pieces
import Canon.Lemmas.Khovanov.Incidence

/-!
# The complexes of the Khovanov chains of a link diagram

The Khovanov differential of a diagram raises the height by one, keeps the degree and squares to
zero.  So the chains of a fixed degree `b`, with the chains of height `i + a` placed in degree
`i`, form a cochain complex `ModuleComplex.ofPieces`, whose differential is the Khovanov
differential and whose homology is `KhovanovB.bracketHomology`.

* `ModuleComplex.exists_ofPieces_equiv`: terms, differential and homology of a complex of pieces;
  `ModuleComplex.subsingleton_ofPieces_X`: a zero piece gives a zero module.
* `KhovanovB.bracketPiece_condition`: the two conditions for the chains of height `i + a`.
* `KhovanovB.exists_ofPieces_bracketPiece_equiv`: the terms, the differential and the homology
  of the complex of the chains of height `i + a` and degree `b`;
  `KhovanovB.exists_ofPieces_bracketPiece_equiv_zero`: the same without a shift.
* `KhovanovB.bracketPieceEquiv`: the chains of height `i` and degree `j` are the functions on the
  enhanced states of this height and degree; `KhovanovB.finrank_bracketPiece`: their rank.
-/

namespace ModuleComplex

universe u v

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (d : M →ₗ[R] M) (P : ℤ → Submodule R M) (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
  (hd : ∀ i, ∀ x ∈ P i, d (d x) = 0)

/-- **The complex of pieces.**  The module in degree `i` of `ModuleComplex.ofPieces d P` is
identified with `P i`, the differential corresponds to `d`, and the homology in degree `i` is the
module of the elements of `P i` killed by `d` modulo the images of the elements of `P (i - 1)`. -/
theorem exists_ofPieces_equiv :
    ∃ e : ∀ i, (ofPieces d P hP hd).X i ≃ₗ[R] ↥(P i),
      (∀ (i : ℤ) (x : (ofPieces d P hP hd).X i),
        ((e (i + 1) (((ofPieces d P hP hd).d i (i + 1)).hom x) : ↥(P (i + 1))) : M) =
          d (e i x : ↥(P i))) ∧
      ∀ i, Nonempty ((ofPieces d P hP hd).homology i ≃ₗ[R]
        (↥(LinearMap.ker d ⊓ P i) ⧸
          ((P (i - 1)).map d).comap (LinearMap.ker d ⊓ P i).subtype)) :=
  ⟨fun _ => LinearEquiv.refl R _, fun _ x => ofPieces_d_apply d P hP hd rfl x,
    fun i => ⟨ofPiecesHomologyEquiv d P hP hd i⟩⟩

/-- The module in degree `i` of the complex of pieces is zero when the piece `P i` is zero. -/
theorem subsingleton_ofPieces_X (i : ℤ) [Subsingleton (P i)] :
    Subsingleton ((ofPieces d P hP hd).X i) :=
  inferInstanceAs (Subsingleton (P i))

end ModuleComplex

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The Khovanov differential carries the chains of height `i + a` and degree `b` to chains of
height `i + 1 + a` and degree `b`, and it squares to zero. -/
theorem bracketPiece_condition (hD : D.IsPlanar) (a b : ℤ) :
    (∀ i : ℤ, ∀ x ∈ bracketPiece R D (i + a) b,
        differential R D x ∈ bracketPiece R D (i + 1 + a) b) ∧
      ∀ i : ℤ, ∀ x ∈ bracketPiece R D (i + a) b, differential R D (differential R D x) = 0 := by
  refine ⟨fun i x hx => ?_, fun i x _ => LinearMap.congr_fun (differential_comp_differential R hD) x⟩
  have h := differential_mem_bracketPiece R hD hx
  rwa [show i + a + 1 = i + 1 + a by ring] at h

/-- **The complex of the chains of a diagram.**  The module in degree `i` of the complex of the
chains of height `i + a` and degree `b` is identified with the module of these chains, the
differential corresponds to the Khovanov differential, and the homology in degree `i` is
isomorphic to `KhovanovB.bracketHomology R D (i + a) b`. -/
theorem exists_ofPieces_bracketPiece_equiv (a b : ℤ)
    (hP : ∀ i : ℤ, ∀ x ∈ bracketPiece R D (i + a) b,
      differential R D x ∈ bracketPiece R D (i + 1 + a) b)
    (hd : ∀ i : ℤ, ∀ x ∈ bracketPiece R D (i + a) b,
      differential R D (differential R D x) = 0) :
    ∃ e : ∀ i, (ModuleComplex.ofPieces (differential R D)
        (fun i => bracketPiece R D (i + a) b) hP hd).X i ≃ₗ[R] ↥(bracketPiece R D (i + a) b),
      (∀ (i : ℤ) (x : (ModuleComplex.ofPieces (differential R D)
          (fun i => bracketPiece R D (i + a) b) hP hd).X i),
        ((e (i + 1) (((ModuleComplex.ofPieces (differential R D)
            (fun i => bracketPiece R D (i + a) b) hP hd).d i (i + 1)).hom x) :
            ↥(bracketPiece R D (i + 1 + a) b)) : EnhancedState D → R) =
          differential R D (e i x : ↥(bracketPiece R D (i + a) b))) ∧
      ∀ i, Nonempty ((ModuleComplex.ofPieces (differential R D)
        (fun i => bracketPiece R D (i + a) b) hP hd).homology i ≃ₗ[R]
          bracketHomology R D (i + a) b) := by
  obtain ⟨e, he, hh⟩ := ModuleComplex.exists_ofPieces_equiv (differential R D)
    (fun i => bracketPiece R D (i + a) b) hP hd
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨E⟩ := hh i
  have hi : bracketPiece R D (i - 1 + a) b = bracketPiece R D (i + a - 1) b := by
    rw [show i - 1 + a = i + a - 1 by ring]
  exact ⟨E.trans (Submodule.quotEquivOfEq _ _ (by rw [hi]))⟩

/-- **The complex of the chains of a diagram, without a shift.**  The module in degree `i` of the
complex of the chains of degree `b` is identified with the module of the chains of height `i` and
degree `b`, the differential corresponds to the Khovanov differential, and the homology in degree
`i` is isomorphic to `KhovanovB.bracketHomology R D i b`. -/
theorem exists_ofPieces_bracketPiece_equiv_zero (b : ℤ)
    (hP : ∀ i : ℤ, ∀ x ∈ bracketPiece R D i b, differential R D x ∈ bracketPiece R D (i + 1) b)
    (hd : ∀ i : ℤ, ∀ x ∈ bracketPiece R D i b, differential R D (differential R D x) = 0) :
    ∃ e : ∀ i, (ModuleComplex.ofPieces (differential R D)
        (fun i => bracketPiece R D i b) hP hd).X i ≃ₗ[R] ↥(bracketPiece R D i b),
      (∀ (i : ℤ) (x : (ModuleComplex.ofPieces (differential R D)
          (fun i => bracketPiece R D i b) hP hd).X i),
        ((e (i + 1) (((ModuleComplex.ofPieces (differential R D)
            (fun i => bracketPiece R D i b) hP hd).d i (i + 1)).hom x) :
            ↥(bracketPiece R D (i + 1) b)) : EnhancedState D → R) =
          differential R D (e i x : ↥(bracketPiece R D i b))) ∧
      ∀ i, Nonempty ((ModuleComplex.ofPieces (differential R D)
        (fun i => bracketPiece R D i b) hP hd).homology i ≃ₗ[R] bracketHomology R D i b) :=
  ModuleComplex.exists_ofPieces_equiv (differential R D) (fun i => bracketPiece R D i b) hP hd

variable (D)

/-- The chains of height `i` and degree `j` are the functions on the enhanced states of height
`i` and degree `j`: a chain of this bidegree vanishes at the other enhanced states. -/
noncomputable def bracketPieceEquiv (i j : ℤ) :
    ↥(bracketPiece R D i j) ≃ₗ[R] ({x : EnhancedState D // x.height = i ∧ x.qDegree = j} → R) := by
  classical
  exact
    { toFun := fun f x => (f : EnhancedState D → R) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun x => if h : x.height = i ∧ x.qDegree = j then g ⟨x, h⟩ else 0, by
        intro x hx
        by_contra hpx
        simp [hpx] at hx⟩
      left_inv := fun f => by
        ext x
        by_cases hpx : x.height = i ∧ x.qDegree = j
        · simp [hpx]
        · have : (f : EnhancedState D → R) x = 0 := by
            by_contra h0
            exact hpx (f.2 x h0)
          simp [hpx, this]
      right_inv := fun g => by
        ext x
        simp [x.2] }

/-- The module of the chains of height `i` and degree `j` is zero when no enhanced state has
this height and degree. -/
theorem subsingleton_bracketPiece_of_degrees (i j : ℤ)
    (h : ∀ x : EnhancedState D, ¬ (x.height = i ∧ x.qDegree = j)) :
    Subsingleton ↥(bracketPiece R D i j) :=
  have : IsEmpty {x : EnhancedState D // x.height = i ∧ x.qDegree = j} := ⟨fun x => h x.1 x.2⟩
  (bracketPieceEquiv R D i j).toEquiv.subsingleton

/-- The number of the enhanced states of height `i` and degree `j`, read off the multiset of the
bidegrees of all enhanced states. -/
theorem card_bidegree_eq_count (i j : ℤ) :
    Fintype.card {x : EnhancedState D // x.height = i ∧ x.qDegree = j} =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun x => (x.height, x.qDegree)).count (i, j) := by
  rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  refine Multiset.filter_congr fun x _ => ?_
  rw [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The module of the chains of height `i` and degree `j` is free, of rank the number of the
enhanced states of this height and degree. -/
theorem finrank_bracketPiece [Nontrivial R] (i j : ℤ) :
    Module.finrank R ↥(bracketPiece R D i j) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun x => (x.height, x.qDegree)).count (i, j) := by
  rw [(bracketPieceEquiv R D i j).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_bidegree_eq_count]

end KhovanovB
