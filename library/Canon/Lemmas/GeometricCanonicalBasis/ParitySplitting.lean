import Canon.Lemmas.GeometricCanonicalBasis.EvenPieces
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.KTheory.KrullSchmidtBasis

/-!
# Complexes that split by parity

Let the cohomology of a complex `K` consist of copies of one object `A` in the degrees `0, 2, …`. If
an exact functor `G` takes `A` to an object without morphisms of odd degree to itself, then it takes
`K` to a direct sum of shifts of this object.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D] {C : Type*}
  [Category* C] [Abelian C] [HasDerivedCategory C]

open Plus.TStructure in
/-- **Splitting by parity.** -/
theorem nonempty_iso_biproduct_of_odd (G : Plus C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {A : C}
    (h : ∀ m : ℤ, Odd m → ∀ f : G.obj ((Plus.singleFunctor C 0).obj A) ⟶
      (G.obj ((Plus.singleFunctor C 0).obj A))⟦m⟧, f = 0) (N : ℕ) {K : Plus C}
    (hK : ∀ j < N, Nonempty ((Plus.homologyFunctor C (2 * j)).obj K ≅ A))
    (hK' : ∀ i : ℤ, (∀ j < N, i ≠ 2 * j) → IsZero ((Plus.homologyFunctor C i).obj K)) :
    Nonempty (G.obj K ≅ ⨁ fun j : Fin N =>
      (G.obj ((Plus.singleFunctor C 0).obj A))⟦(-(2 * j) : ℤ)⟧) := by
  induction N generalizing K with
  | zero =>
    have : K.IsLE (-1) := (plus_isLE_iff K _).2 fun i _ => hK' i (by simp)
    have : K.IsGE 0 := (plus_isGE_iff K _).2 fun i _ => hK' i (by simp)
    have h₀ : IsZero (⨁ fun j : Fin 0 =>
        (G.obj ((Plus.singleFunctor C 0).obj A))⟦(-(2 * j) : ℤ)⟧) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim0)
    exact ⟨(G.map_isZero (t.isZero K (-1) 0)).iso h₀⟩
  | succ N ih =>
    have h₁ : t.IsLE ((t.truncLT (2 * N)).obj K) (2 * N - 1) := t.isLE_truncLT_obj _ _ _ (by lia)
    obtain ⟨e₁⟩ := ih (K := (t.truncLT (2 * N)).obj K) (fun j hj => by
        have := isIso_homologyMap_truncLTι (K := K) (n := 2 * N) (i := 2 * j) (by lia)
        obtain ⟨e⟩ := hK j (by lia)
        exact ⟨asIso ((Plus.homologyFunctor C (2 * j)).map ((t.truncLTι (2 * N)).app K)) ≪≫ e⟩)
      fun i hi => by
        by_cases h₂ : i < 2 * N
        · have := isIso_homologyMap_truncLTι (K := K) h₂
          refine (hK' i fun j hj hij => ?_).of_iso
            (asIso ((Plus.homologyFunctor C i).map ((t.truncLTι (2 * N)).app K)))
          exact hi j (by lia) hij
        · exact (plus_isLE_iff _ _).1 h₁ i (by lia)
    have hπ {i : ℤ} (hi : 2 * N ≤ i) := isIso_homologyMap_truncGEπ K hi
    have h₂ : ((t.truncGE (2 * N)).obj K).IsLE (2 * N) := (plus_isLE_iff _ _).2 fun i hi => by
      have := hπ hi.le
      exact (hK' i (by lia)).of_iso
        (asIso ((Plus.homologyFunctor C i).map ((t.truncGEπ (2 * N)).app K))).symm
    have h₃ : ((t.truncGE (2 * N)).obj K).IsGE (2 * N) := t.isGE_truncGE_obj _ _ _ le_rfl
    obtain ⟨B, ⟨e₂⟩⟩ := exists_iso_plusSingleFunctor_obj ((t.truncGE (2 * N)).obj K) (2 * N)
    obtain ⟨e₃⟩ := hK N (by lia)
    have := hπ le_rfl
    let e₄ : (t.truncGE (2 * N)).obj K ≅ ((Plus.singleFunctor C 0).obj A)⟦(-(2 * N) : ℤ)⟧ :=
      e₂ ≪≫ (Plus.singleFunctor C (2 * N)).mapIso
        (((singleFunctorCompHomologyFunctorIso C (2 * N)).app B).symm ≪≫
          (Plus.homologyFunctor C (2 * N)).mapIso e₂.symm ≪≫
          (asIso ((Plus.homologyFunctor C (2 * N)).map ((t.truncGEπ (2 * N)).app K))).symm ≪≫ e₃) ≪≫
        (((Plus.singleFunctors C).shiftIso (-(2 * N)) (2 * N) 0 (by lia)).app A).symm
    let X := G.obj ((Plus.singleFunctor C 0).obj A)
    let e₅ : G.obj ((t.truncGE (2 * N)).obj K) ≅ X⟦(-(2 * N) : ℤ)⟧ :=
      G.mapIso e₄ ≪≫ (G.commShiftIso (-(2 * N) : ℤ)).app _
    have h₄ (f : G.obj ((t.truncGE (2 * N)).obj K) ⟶
        (G.obj ((t.truncLT (2 * N)).obj K))⟦(1 : ℤ)⟧) : f = 0 := by
      rw [← cancel_epi e₅.inv, ← cancel_mono ((shiftFunctor D (1 : ℤ)).map e₁.hom),
        ← cancel_mono ((shiftFunctor D (1 : ℤ)).mapBiproduct _).hom, comp_zero, zero_comp,
        zero_comp]
      refine biproduct.hom_ext _ _ fun j => ?_
      rw [zero_comp, ← cancel_mono ((shiftFunctorAdd D (-(2 * j) : ℤ) 1).inv.app X), zero_comp]
      exact eq_zero_of_shift (m := 2 * N - 2 * j + 1) (by lia) (h _ ⟨N - j, by lia⟩) _
    obtain ⟨e₆, -⟩ := exists_iso_binaryBiproduct_of_distTriang _
      (G.map_distinguished _ (t.triangleLTGE_distinguished (2 * N) K)) (h₄ _)
    let S (j : Fin (N + 1)) : D := X⟦(-(2 * j) : ℤ)⟧
    obtain ⟨e₇⟩ := nonempty_biprod_iso_biproduct_sum fun x : Fin N ⊕ Fin 1 => S (finSumFinEquiv x)
    let e₈ : X⟦(-(2 * N) : ℤ)⟧ ≅ ⨁ fun x : Fin 1 => S (finSumFinEquiv (.inr x)) :=
      (biproductUniqueIso fun x : Fin 1 => S (finSumFinEquiv (.inr x))).symm
    exact ⟨e₆ ≪≫ biprod.mapIso e₁ (e₅ ≪≫ e₈) ≪≫ e₇ ≪≫ biproduct.whiskerEquiv
      (f := fun x => S (finSumFinEquiv x)) (g := S) finSumFinEquiv fun _ => Iso.refl _⟩

end ComparisonTheorems.GeometricCanonicalBasis
