/-
The coordinates of a braided fusion category are unique up to a change of bases.
-/
import Canon.FusionTheory.Coordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The coordinates of a braided fusion category up to a change of bases

Two braided fusion theories that give the coordinates of one category for the same simple objects
differ by a change of the bases of the spaces of splittings: invertible matrices carry the F-symbols
and the exchanges of one to those of the other.  So a category determines the associator and the
braiding of its coordinates up to the choice of bases.

## Main results

* `FusionTheory.Braiding.IsCoordinatesOf.eq_zero_of_forall_comp`: a morphism from a simple object
  is determined by its composites with the morphisms back to this object.
* `FusionTheory.Braiding.IsCoordinatesOf.exists_change_of_bases`: the coordinates are unique up to
  a change of bases.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FusionTheory.Braiding.IsCoordinatesOf

universe u v w

variable {M : Type w} [Fintype M] [DecidableEq M] {T T' : FusionTheory M} {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  {B : T.Braiding} {B' : T'.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- There is no morphism but zero between the objects of different labels. -/
theorem hom_eq_zero (h : B.IsCoordinatesOf θ S) {a c : M} (hac : a ≠ c) (f : S c ⟶ S a) :
    f = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unit, e, -⟩ := h
  have : IsEmpty (T.V a T.one c) := ⟨fun i => hac (T.vacuum_right a c i)⟩
  have h0 : f ≫ (ρ_ (S a)).inv ≫ S a ◁ unit.inv = 0 :=
    (e a T.one c).ext_elem fun i => isEmptyElim i
  exact (cancel_mono ((ρ_ (S a)).inv ≫ S a ◁ unit.inv)).1 (h0.trans zero_comp.symm)

/-- An endomorphism of the object of a label is a multiple of the identity. -/
theorem exists_smul_id (h : B.IsCoordinatesOf θ S) {a : M} (f : S a ⟶ S a) :
    ∃ z : ℂ, f = z • 𝟙 (S a) := by
  have := h.2.2.2.2.1 a
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (S a)) (id_nonzero (S a))).1
    (h.2.2.2.2.2.2.2.1 a) f
  exact ⟨z, hz.symm⟩

/-- A morphism from the object of a label is zero if all its composites with morphisms back to this
object are. -/
theorem eq_zero_of_forall_comp (h : B.IsCoordinatesOf θ S) {a : M} {X : C} (f : S a ⟶ X)
    (hf : ∀ g : X ⟶ S a, f ≫ g = 0) : f = 0 := by
  obtain ⟨n, P, b, hP, ⟨hb⟩, ⟨i⟩⟩ := h.2.2.1.isSemisimpleObject X
  have key (j : Fin n) : f ≫ i.hom ≫ b.π j = 0 := by
    obtain ⟨c, ⟨g⟩⟩ := h.2.2.2.2.2.2.1 (P j) (hP j)
    have h0 : f ≫ i.hom ≫ b.π j ≫ g.hom = 0 := by
      obtain rfl | hca := eq_or_ne c a
      · exact hf _
      · exact h.hom_eq_zero hca _
    rw [← cancel_mono g.hom, zero_comp, ← h0, Category.assoc, Category.assoc]
  have h1 : f = ∑ j, (f ≫ i.hom ≫ b.π j) ≫ b.ι j ≫ i.inv := by
    have h2 := congrArg (fun t => f ≫ i.hom ≫ t ≫ i.inv) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h2.symm
  rw [h1]
  exact Finset.sum_eq_zero fun j _ => by rw [key, zero_comp]

/-- The right trees of `a`, `b`, `c` with total charge `u` are linearly independent. -/
theorem rightTree_coeff_eq_zero (h : B.IsCoordinatesOf θ S) {a b c u : M}
    (e : ∀ a b c, Module.Basis (T.V a b c) ℂ (S c ⟶ S a ⊗ S b))
    (z : (Σ q, T.V a q u × T.V b c q) → ℂ)
    (hz : ∑ r, z r • (e a r.1 u r.2.1 ≫ S a ◁ e b c r.1 r.2.2) = 0)
    (r : Σ q, T.V a q u × T.V b c q) : z r = 0 := by
  obtain ⟨⟨_, _⟩, -⟩ := id h
  obtain ⟨q, ξ, η⟩ := r
  have hf : ∑ η, z ⟨q, ξ, η⟩ • e b c q η = 0 := by
    refine h.eq_zero_of_forall_comp _ fun g => ?_
    choose y hy using fun η => h.exists_smul_id (e b c q η ≫ g)
    have h0 : ∑ ξ, (∑ η, z ⟨q, ξ, η⟩ * y η) • e a q u ξ = 0 := by
      have h1 := congrArg (· ≫ S a ◁ g) hz
      simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, zero_comp,
        ← MonoidalCategory.whiskerLeft_comp] at h1
      have h2 (p : M) (hp : p ≠ q) (r : T.V a p u × T.V b c p) :
          z ⟨p, r⟩ • (e a p u r.1 ≫ S a ◁ (e b c p r.2 ≫ g)) = 0 := by
        rw [h.hom_eq_zero hp.symm (e b c p r.2 ≫ g), MonoidalPreadditive.whiskerLeft_zero,
          comp_zero, smul_zero]
      rw [Fintype.sum_sigma, Fintype.sum_eq_single q fun p hp => Finset.sum_eq_zero fun r _ =>
        h2 p hp r, Fintype.sum_prod_type] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hy, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
        Category.comp_id, smul_smul]
    have h2 := Fintype.linearIndependent_iff.1 (e a q u).linearIndependent _ h0 ξ
    calc _ = (∑ η, z ⟨q, ξ, η⟩ * y η) • 𝟙 (S q) := by
          simp only [Preadditive.sum_comp, Linear.smul_comp, hy, smul_smul, Finset.sum_smul]
      _ = 0 := by rw [h2, zero_smul]
  exact Fintype.linearIndependent_iff.1 (e b c q).linearIndependent _ hf η

/-- **The coordinates are unique up to a change of bases.**  Two braided fusion theories that give
the coordinates of one category with twist for the same objects have F-symbols and exchanges that
invertible matrices `U a b c` between their spaces of splittings carry to each other. -/
theorem exists_change_of_bases (h : B.IsCoordinatesOf θ S) (h' : B'.IsCoordinatesOf θ S) :
    ∃ (U : ∀ a b c, Matrix (T.V a b c) (T'.V a b c) ℂ)
      (W : ∀ a b c, Matrix (T'.V a b c) (T.V a b c) ℂ),
      (∀ a b c, U a b c * W a b c = 1 ∧ W a b c * U a b c = 1) ∧
      (∀ (a b c u : M) (l : Σ p, T.V a b p × T.V p c u) (q : M) (ξ' : T'.V a q u)
          (η' : T'.V b c q),
        ∑ ξ, ∑ η, T.F a b c u l ⟨q, ξ, η⟩ * (U a q u ξ ξ' * U b c q η η') =
          ∑ ξ, ∑ η, U a b l.1 l.2.1 ξ * U l.1 c u l.2.2 η *
            T'.F a b c u ⟨l.1, ξ, η⟩ ⟨q, ξ', η'⟩) ∧
      ∀ a b c, B.R a b c * U b a c = U a b c * B'.R a b c := by
  obtain ⟨⟨_, _⟩, -, -, -, -, -, -, -, -, -, -, e, -, -, hF, hR⟩ := id h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e', -, -, hF', hR'⟩ := id h'
  let U (a b c : M) : Matrix (T.V a b c) (T'.V a b c) ℂ := ((e' a b c).toMatrix (e a b c)).transpose
  have hU (a b c : M) (ψ : T.V a b c) : e a b c ψ = ∑ ψ', U a b c ψ ψ' • e' a b c ψ' :=
    ((e' a b c).sum_repr (e a b c ψ)).symm
  refine ⟨U, fun a b c => ((e a b c).toMatrix (e' a b c)).transpose, fun a b c => ⟨?_, ?_⟩,
    fun a b c u l q ξ' η' => ?_, fun a b c => ?_⟩
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  · have hl : e l.1 c u l.2.2 ≫ e a b l.1 l.2.1 ▷ S c ≫ (α_ (S a) (S b) (S c)).hom =
        ∑ r : Σ q, T'.V a q u × T'.V b c q,
          (∑ k : T'.V a b l.1 × T'.V l.1 c u, U a b l.1 l.2.1 k.1 * U l.1 c u l.2.2 k.2 *
            T'.F a b c u ⟨l.1, k⟩ r) • (e' a r.1 u r.2.1 ≫ S a ◁ e' b c r.1 r.2.2) := by
      rw [hU l.1 c u l.2.2, hU a b l.1 l.2.1]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      simp only [Preadditive.sum_comp, sum_whiskerRight, Preadditive.comp_sum, Linear.smul_comp,
        MonoidalLinear.smul_whiskerRight, Linear.comp_smul, hF' a b c u ⟨l.1, _, _⟩,
        Finset.smul_sum, smul_smul, mul_assoc]
    have hr (q : M) (k : T.V a q u × T.V b c q) : e a q u k.1 ≫ S a ◁ e b c q k.2 =
        ∑ k' : T'.V a q u × T'.V b c q, (U a q u k.1 k'.1 * U b c q k.2 k'.2) •
          (e' a q u k'.1 ≫ S a ◁ e' b c q k'.2) := by
      rw [hU a q u, hU b c q, Fintype.sum_prod_type, Preadditive.sum_comp]
      simp only [whiskerLeft_sum, Preadditive.comp_sum, Linear.smul_comp,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, smul_smul, mul_comm (U b c q _ _)]
    have hr' : ∑ r : Σ q, T.V a q u × T.V b c q,
          T.F a b c u l r • (e a r.1 u r.2.1 ≫ S a ◁ e b c r.1 r.2.2) =
        ∑ r : Σ q, T'.V a q u × T'.V b c q,
          (∑ k, T.F a b c u l ⟨r.1, k⟩ * (U a r.1 u k.1 r.2.1 * U b c r.1 k.2 r.2.2)) •
            (e' a r.1 u r.2.1 ≫ S a ◁ e' b c r.1 r.2.2) := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hr, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h0 := h'.rightTree_coeff_eq_zero e' (fun r =>
      (∑ k, T.F a b c u l ⟨r.1, k⟩ * (U a r.1 u k.1 r.2.1 * U b c r.1 k.2 r.2.2)) -
        ∑ k : T'.V a b l.1 × T'.V l.1 c u, U a b l.1 l.2.1 k.1 * U l.1 c u l.2.2 k.2 *
          T'.F a b c u ⟨l.1, k⟩ r)
      (by simp only [sub_smul, Finset.sum_sub_distrib]
          rw [← hl, ← hr', hF a b c u l, sub_self]) ⟨q, ξ', η'⟩
    simpa only [Fintype.sum_prod_type] using sub_eq_zero.1 h0
  · ext ψ ψ'
    have h1 := hR a b c ψ
    rw [hU a b c ψ, Preadditive.sum_comp] at h1
    simp only [Linear.smul_comp, hR', hU b a c, Finset.smul_sum, smul_smul] at h1
    rw [Finset.sum_comm, Finset.sum_comm (γ := T.V b a c)] at h1
    simp only [← Finset.sum_smul] at h1
    have h2 := congrArg (fun f => (e' b a c).repr f ψ') h1
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    exact h2.symm

end FusionTheory.Braiding.IsCoordinatesOf
