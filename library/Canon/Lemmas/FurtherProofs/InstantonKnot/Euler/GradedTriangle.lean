/-
Euler characteristics in exact triangles with gradings modulo two.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Parity
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Triangle

/-!
# Euler characteristics in an exact triangle

An exact triangle of finite-dimensional complex vector spaces with gradings modulo two, whose maps
change the degree by `α`, `β` and `γ` with odd sum, gives the relation
`χ(A) - (-1) ^ α χ(B) + (-1) ^ (α + β) χ(C) = 0`.  It holds on every triple of graded subspaces on
which the triangle is exact, such as the simultaneous generalised eigenspaces of operators that the
three maps intertwine.

## Main results

* `FurtherProofs.InstantonKnot.gradedDifference_of_triangle`: the relation.
* `FurtherProofs.InstantonKnot.map_inf_maxGenEigenspace_eq`: exactness on generalised eigenspaces.
* `FurtherProofs.InstantonKnot.GradedOperators.euler_sub_euler`: the relation for the Laurent
  polynomials of Euler characteristics.
* `FurtherProofs.InstantonKnot.GradedOperators.euler_eq_of_equiv`,
  `FurtherProofs.InstantonKnot.GradedOperators.exists_euler_eq_mul`: the polynomials of two terms
  which are equivalent, or whose third term has no summands.
-/

noncomputable section

open scoped LaurentPolynomial
open InstantonFloer.Admissible Module
open FurtherProofs.AdmissibleFloer

namespace FurtherProofs.InstantonKnot

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {a : A →ₗ[ℂ] B} {b : B →ₗ[ℂ] C} {c : C →ₗ[ℂ] A}

/-- The subspace `S` is the sum of its parts in two independent subspaces. -/
def IsGradedBy (S : Submodule ℂ A) (P : ZMod 2 → Submodule ℂ A) : Prop :=
  Disjoint (P 0) (P 1) ∧ S ≤ S ⊓ P 0 ⊔ S ⊓ P 1

variable {P : ZMod 2 → Submodule ℂ A} {Q : ZMod 2 → Submodule ℂ B} {R : ZMod 2 → Submodule ℂ C}
  {S : Submodule ℂ A} {T : Submodule ℂ B} {U : Submodule ℂ C} {α β γ : ZMod 2}

theorem eq_zero_or_eq_one : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide

theorem IsGradedBy.exists_add (h : IsGradedBy S P) (p : ZMod 2) {x : A} (hx : x ∈ S) :
    ∃ y ∈ S ⊓ P p, ∃ z ∈ S ⊓ P (p + 1), y + z = x := by
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (h.2 hx)
  obtain rfl | rfl := eq_zero_or_eq_one p
  · exact ⟨y, hy, z, hz, e⟩
  · exact ⟨z, hz, y, hy, by rw [add_comm, e]⟩

theorem IsGradedBy.eq_zero (h : IsGradedBy S P) (p : ZMod 2) {x : A} (hx : x ∈ P p)
    (hx' : x ∈ P (p + 1)) : x = 0 := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · exact Submodule.disjoint_def.1 h.1 x hx hx'
  · exact Submodule.disjoint_def.1 h.1 x hx' hx

/-- A graded exact sequence is exact in each degree. -/
theorem map_inf_eq_of_exact (hS : IsGradedBy S P) (hT : IsGradedBy T Q)
    (ha : ∀ p, ∀ x ∈ P p, a x ∈ Q (p + α)) (h : S.map a = LinearMap.ker b ⊓ T) (p : ZMod 2) :
    (S ⊓ P p).map a = LinearMap.ker b ⊓ (T ⊓ Q (p + α)) := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : a x ∈ LinearMap.ker b ⊓ T := h ▸ ⟨x, hx.1, rfl⟩
    exact ⟨h1.1, h1.2, ha p x hx.2⟩
  · obtain ⟨x, hx, rfl⟩ : y ∈ S.map a := h ▸ ⟨hy.1, hy.2.1⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := hS.exists_add p hx
    refine ⟨u, hu, ?_⟩
    have h1 : a v ∈ Q (p + α) := by
      have h2 := (Q (p + α)).sub_mem hy.2.2 (ha p u hu.2)
      rwa [map_add, add_sub_cancel_left] at h2
    have h3 : a v ∈ Q (p + α + 1) := by
      have h4 := ha (p + 1) v hv.2
      rwa [add_right_comm] at h4
    rw [map_add, hT.eq_zero _ h1 h3, add_zero]

/-- The dimension of a part of a graded exact triangle is the sum of the ranks of the two maps at
it. -/
theorem finrank_inf_of_exact [FiniteDimensional ℂ A] (hU : IsGradedBy U R) (hS : IsGradedBy S P)
    (hc : ∀ p, ∀ x ∈ R p, c x ∈ P (p + γ)) (h : U.map c = LinearMap.ker a ⊓ S) (p : ZMod 2) :
    finrank ℂ ↥(S ⊓ P p) = finrank ℂ ↥((S ⊓ P p).map a) + finrank ℂ ↥((U ⊓ R (p + γ)).map c) := by
  have hp : p + γ + γ = p := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hk : (LinearMap.ker (a.domRestrict (S ⊓ P p))).map (S ⊓ P p).subtype =
      LinearMap.ker a ⊓ (S ⊓ P p) := by
    rw [LinearMap.ker_domRestrict, inf_comm (LinearMap.ker a)]
    exact Submodule.map_comap_subtype (S ⊓ P p) (LinearMap.ker a)
  rw [map_inf_eq_of_exact hU hS hc h, hp, ← hk,
    ← LinearMap.finrank_range_add_finrank_ker (a.domRestrict (S ⊓ P p)),
    LinearMap.range_domRestrict, (Submodule.equivSubtypeMap _ _).finrank_eq]

theorem alternating_sum_eq_zero {x y z u v w : ZMod 2 → ℕ} (h1 : ∀ p, x p = u p + w (p + γ))
    (h2 : ∀ p, y p = v p + u (p + α)) (h3 : ∀ p, z p = w p + v (p + β)) (hodd : α + β + γ = 1) :
    ((x 0 : ℤ) - x 1) - (-1) ^ α.val * (y 0 - y 1) + (-1) ^ (α + β).val * (z 0 - z 1) = 0 := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1, h1, h2, h2, h3, h3]
  obtain rfl | rfl := eq_zero_or_eq_one α
  all_goals obtain rfl | rfl := eq_zero_or_eq_one β
  all_goals obtain rfl | rfl := eq_zero_or_eq_one γ
  all_goals first
    | exact absurd hodd (by decide)
    | (simp only [add_zero, zero_add, h11, v0, v1]; push_cast; ring)

/-- **The Euler characteristics in a graded exact triangle**, on subspaces on which it is exact. -/
theorem gradedDifference_of_triangle [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ C] (hS : IsGradedBy S P) (hT : IsGradedBy T Q) (hU : IsGradedBy U R)
    (ha : ∀ p, ∀ x ∈ P p, a x ∈ Q (p + α)) (hb : ∀ p, ∀ x ∈ Q p, b x ∈ R (p + β))
    (hc : ∀ p, ∀ x ∈ R p, c x ∈ P (p + γ)) (hab : S.map a = LinearMap.ker b ⊓ T)
    (hbc : T.map b = LinearMap.ker c ⊓ U) (hca : U.map c = LinearMap.ker a ⊓ S)
    (hodd : α + β + γ = 1) :
    gradedDifference S P - (-1) ^ α.val * gradedDifference T Q +
      (-1) ^ (α + β).val * gradedDifference U R = 0 :=
  alternating_sum_eq_zero (x := fun p => finrank ℂ ↥(S ⊓ P p)) (y := fun p => finrank ℂ ↥(T ⊓ Q p))
    (z := fun p => finrank ℂ ↥(U ⊓ R p)) (u := fun p => finrank ℂ ↥((S ⊓ P p).map a))
    (v := fun p => finrank ℂ ↥((T ⊓ Q p).map b)) (w := fun p => finrank ℂ ↥((U ⊓ R p).map c))
    (finrank_inf_of_exact hU hS hc hca) (finrank_inf_of_exact hS hT ha hab)
    (finrank_inf_of_exact hT hU hb hbc) hodd

section Eigenspaces

variable {X X' : A →ₗ[ℂ] A} {Y Y' : B →ₗ[ℂ] B} {Z Z' : C →ₗ[ℂ] C}

/-- A generalised eigenspace of an operator that preserves the degree is graded. -/
theorem IsGradedBy.inf_maxGenEigenspace (h : IsGradedBy S P) (hX : ∀ p, ∀ x ∈ P p, X x ∈ P p)
    (z : ℂ) : IsGradedBy (S ⊓ End.maxGenEigenspace X z) P := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.2 hx.1)
  exact Submodule.mem_sup.2 ⟨y, ⟨⟨hy.1, mem_maxGenEigenspace_of_add h.1 (hX 0) (hX 1) hy.2 hy'.2
      hx.2⟩, hy.2⟩, y', ⟨⟨hy'.1, mem_maxGenEigenspace_of_add h.1.symm (hX 1) (hX 0) hy'.2 hy.2
      (by rw [add_comm]; exact hx.2)⟩, hy'.2⟩, rfl⟩

/-- **Exactness on generalised eigenspaces**, inside subspaces on which the sequence is exact. -/
theorem map_inf_maxGenEigenspace_eq [FiniteDimensional ℂ A] (ha : ∀ x, a (X x) = Y (a x))
    (hS : ∀ x ∈ S, X x ∈ S) (h : S.map a = LinearMap.ker b ⊓ T) (z : ℂ) :
    (S ⊓ End.maxGenEigenspace X z).map a = LinearMap.ker b ⊓ (T ⊓ End.maxGenEigenspace Y z) := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : a x ∈ LinearMap.ker b ⊓ T := h ▸ ⟨x, hx.1, rfl⟩
    exact ⟨h1.1, h1.2, apply_mem_maxGenEigenspace ha hx.2⟩
  · obtain ⟨x, hx, rfl⟩ : y ∈ S.map a := h ▸ ⟨hy.1, hy.2.1⟩
    have hx' : x ∈ S ⊓ End.maxGenEigenspace X z ⊔
        ⨆ (w : ℂ) (_ : w ≠ z), S ⊓ End.maxGenEigenspace X w := by
      rw [← iSup_split_single (fun w => S ⊓ End.maxGenEigenspace X w) z,
        ← Submodule.eq_iSup_inf_genEigenspace ⊤ hS (End.iSup_maxGenEigenspace_eq_top X)]
      exact hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx'
    have h1 : a v ∈ ⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace Y w := by
      have h2 : (⨆ (w : ℂ) (_ : w ≠ z), S ⊓ End.maxGenEigenspace X w).map a ≤
          ⨆ (w : ℂ) (_ : w ≠ z), End.maxGenEigenspace Y w := by
        simp only [Submodule.map_iSup]
        refine iSup₂_mono fun w _ => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact apply_mem_maxGenEigenspace ha hx.2
      exact h2 ⟨v, hv, rfl⟩
    have h3 : a v ∈ End.maxGenEigenspace Y z := by
      have h4 := sub_mem hy.2.2 (apply_mem_maxGenEigenspace ha hu.2)
      rwa [map_add, add_sub_cancel_left] at h4
    refine ⟨u, hu, ?_⟩
    rw [map_add, Submodule.disjoint_def.1 (End.independent_maxGenEigenspace Y z) _ h3 h1, add_zero]

end Eigenspaces

/-- A grading modulo two and three commuting operators that preserve it: the instanton homology of a
closed 3-manifold with the operators of a surface, of the point and of a second surface. -/
structure GradedOperators (A : Type*) [AddCommGroup A] [Module ℂ A] where
  /-- The parts of even and of odd degree. -/
  part : ZMod 2 → Submodule ℂ A
  /-- They are complementary. -/
  isCompl : IsCompl (part 0) (part 1)
  /-- The operator of the surface. -/
  surface : A →ₗ[ℂ] A
  /-- The operator of the point. -/
  point : A →ₗ[ℂ] A
  /-- The operator of the second surface. -/
  grading : A →ₗ[ℂ] A
  commute_surface_point : Commute (surface : End ℂ A) point
  commute_surface_grading : Commute (surface : End ℂ A) grading
  commute_point_grading : Commute (point : End ℂ A) grading
  surface_mem (p : ZMod 2) : ∀ x ∈ part p, surface x ∈ part p
  point_mem (p : ZMod 2) : ∀ x ∈ part p, point x ∈ part p
  grading_mem (p : ZMod 2) : ∀ x ∈ part p, grading x ∈ part p

namespace GradedOperators

variable (G : GradedOperators A) (G' : GradedOperators B) {G'' : GradedOperators C} (g : ℤ)

/-- The simultaneous generalised eigenspace for the eigenvalues `2 g - 2` of the surface, `2` of the
point and `2 i` of the second surface. -/
def summand (i : ℤ) : Submodule ℂ A :=
  doubledEigenPart (topEigenspace G.surface G.point g) G.grading i

theorem finite_support_gradedDifference [FiniteDimensional ℂ A] :
    (Function.support fun i => gradedDifference (G.summand g i) G.part).Finite := by
  have h := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (End.independent_maxGenEigenspace G.grading)).preimage
      (f := fun i : ℤ => 2 * (i : ℂ)) fun i _ j _ e => by simpa using e
  refine h.subset fun i hi => fun h0 => hi ?_
  have h1 : G.summand g i = ⊥ := le_bot_iff.1 (inf_le_right.trans h0.le)
  show gradedDifference (G.summand g i) G.part = 0
  rw [gradedDifference, h1, bot_inf_eq, bot_inf_eq, sub_self]

/-- The Laurent polynomial whose coefficients are the Euler characteristics of the summands. -/
def euler [FiniteDimensional ℂ A] : ℤ[T;T⁻¹] :=
  .ofCoeff (Finsupp.ofSupportFinite _ (G.finite_support_gradedDifference g))

theorem coeff_euler [FiniteDimensional ℂ A] (i : ℤ) :
    (G.euler g).coeff i = gradedDifference (G.summand g i) G.part := rfl

/-- The linear map `a` changes the degree by `α` and intertwines the operators. -/
structure IsHom (a : A →ₗ[ℂ] B) (α : ZMod 2) : Prop where
  mem (p : ZMod 2) : ∀ x ∈ G.part p, a x ∈ G'.part (p + α)
  surface (x : A) : a (G.surface x) = G'.surface (a x)
  point (x : A) : a (G.point x) = G'.point (a x)
  grading (x : A) : a (G.grading x) = G'.grading (a x)

variable {G G' g}

theorem isGradedBy_summand (i : ℤ) : IsGradedBy (G.summand g i) G.part := by
  have h : IsGradedBy ⊤ G.part := ⟨G.isCompl.disjoint, by simp [G.isCompl.sup_eq_top]⟩
  have h' := ((h.inf_maxGenEigenspace G.surface_mem (2 * (g : ℂ) - 2)).inf_maxGenEigenspace
    G.point_mem 2).inf_maxGenEigenspace G.grading_mem (2 * (i : ℂ))
  rwa [top_inf_eq] at h'

/-- An exact sequence of homomorphisms is exact on the summands. -/
theorem IsHom.map_summand [FiniteDimensional ℂ A] (ha : IsHom G G' a α)
    (h : LinearMap.range a = LinearMap.ker b) (i : ℤ) :
    (G.summand g i).map a = LinearMap.ker b ⊓ G'.summand g i := by
  have h' : (⊤ : Submodule ℂ A).map a = LinearMap.ker b ⊓ ⊤ := by
    rw [Submodule.map_top, h, inf_top_eq]
  have h1 := map_inf_maxGenEigenspace_eq ha.surface (fun _ _ => Submodule.mem_top) h'
    (2 * (g : ℂ) - 2)
  rw [top_inf_eq, top_inf_eq] at h1
  have h2 := map_inf_maxGenEigenspace_eq ha.point
    (End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_point _) h1 2
  exact map_inf_maxGenEigenspace_eq (S := topEigenspace G.surface G.point g) ha.grading
    (fun x hx => ⟨End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_grading _ hx.1,
      End.mapsTo_maxGenEigenspace_of_comm G.commute_point_grading _ hx.2⟩) h2 (2 * (i : ℂ))

section Triangle

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
  (hab : LinearMap.range a = LinearMap.ker b) (hbc : LinearMap.range b = LinearMap.ker c)
  (hca : LinearMap.range c = LinearMap.ker a)
include hab hbc hca

/-- **The Euler characteristics in an exact triangle.** -/
theorem gradedDifference_summand (ha : IsHom G G' a α) (hb : IsHom G' G'' b β)
    (hc : IsHom G'' G c γ) (hodd : α + β + γ = 1) (i : ℤ) :
    gradedDifference (G.summand g i) G.part -
        (-1) ^ α.val * gradedDifference (G'.summand g i) G'.part +
      (-1) ^ (α + β).val * gradedDifference (G''.summand g i) G''.part = 0 :=
  gradedDifference_of_triangle (G.isGradedBy_summand i) (G'.isGradedBy_summand i)
    (G''.isGradedBy_summand i) ha.mem hb.mem hc.mem (ha.map_summand hab i) (hb.map_summand hbc i)
    (hc.map_summand hca i) hodd

/-- The relation for a triangle whose second map is odd and whose other maps are even. -/
theorem euler_sub_euler (ha : IsHom G G' a 0) (hb : IsHom G' G'' b 1) (hc : IsHom G'' G c 0) :
    G.euler g - G'.euler g = G''.euler g := by
  refine LaurentPolynomial.ext fun i => ?_
  have h := gradedDifference_summand (g := g) hab hbc hca ha hb hc rfl i
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (0 + 1 : ZMod 2).val = 1 := rfl
  rw [v0, v1, pow_zero, one_mul, pow_one] at h
  show gradedDifference _ _ - gradedDifference _ _ = gradedDifference _ _
  linarith

/-- If the third term of a triangle has no summands, then the other two have the same Euler
characteristics up to one sign. -/
theorem exists_euler_eq_mul (ha : IsHom G G' a α) (hb : IsHom G' G'' b β) (hc : IsHom G'' G c γ)
    (hodd : α + β + γ = 1) (h0 : ∀ i, G''.summand g i = ⊥) :
    ∃ s : ℤ, IsUnit s ∧ ∀ i, (G.euler g).coeff i = s * (G'.euler g).coeff i := by
  refine ⟨(-1) ^ α.val, isUnit_neg_one.pow _, fun i => ?_⟩
  have h := gradedDifference_summand (g := g) hab hbc hca ha hb hc hodd i
  have h1 : gradedDifference (G''.summand g i) G''.part = 0 := by
    rw [gradedDifference, h0, bot_inf_eq, bot_inf_eq, sub_self]
  rw [h1, mul_zero, add_zero] at h
  exact sub_eq_zero.1 h

end Triangle

/-- **An equivalence of degree `α` carries the Euler characteristics along**, up to the sign of
`α`. -/
theorem euler_eq_of_equiv [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (e : A ≃ₗ[ℂ] B)
    (he : IsHom G G' e.toLinearMap α) : G'.euler g = (-1) ^ α.val * G.euler g := by
  have h (i : ℤ) (p : ZMod 2) : finrank ℂ ↥(G'.summand g i ⊓ G'.part (p + α)) =
      finrank ℂ ↥(G.summand g i ⊓ G.part p) := by
    have h1 := map_inf_eq_of_exact (G.isGradedBy_summand (g := g) i) (G'.isGradedBy_summand i)
      he.mem (he.map_summand (b := (0 : B →ₗ[ℂ] B))
        (by rw [LinearEquiv.range, LinearMap.ker_zero]) i) p
    rw [LinearMap.ker_zero, top_inf_eq] at h1
    rw [← h1]
    exact e.finrank_map_eq _
  refine LaurentPolynomial.ext fun i => ?_
  have h0 := h i 0
  have h1 := h i 1
  obtain rfl | rfl := eq_zero_or_eq_one α
  · rw [add_zero] at h0 h1
    rw [ZMod.val_zero, pow_zero, one_mul, coeff_euler, coeff_euler, gradedDifference, h0, h1]
    rfl
  · rw [show (0 + 1 : ZMod 2) = 1 from rfl] at h0
    rw [show (1 + 1 : ZMod 2) = 0 from rfl] at h1
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_mul]
    show gradedDifference _ _ = -gradedDifference _ _
    rw [gradedDifference, gradedDifference, h0, h1, neg_sub]

end GradedOperators

end FurtherProofs.InstantonKnot
