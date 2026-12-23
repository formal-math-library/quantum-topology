import Canon.Lemmas.FurtherTheory.AGS.ModuliStates
import Canon.Lemmas.FurtherTheory.AGS.PositiveStar

/-!
# The `*` of the moduli algebra

## Main results

* `FurtherTheory.AGS.exists_starAlgEquiv`: two moduli `*`-algebras are isomorphic.
* `FurtherTheory.AGS.exists_star_of_isModuliAlgebra`: in a unitary modular category every moduli
  algebra has a `*`.
* `FurtherTheory.AGS.eq_zero_of_star_mul_self`: the `*` is positive.
* `FurtherTheory.AGS.exists_algEquiv_star`: the moduli `*`-algebra is that of the complex matrices
  with conjugate transposition.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open _root_.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace FurtherTheory.AGS

section Unique

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] {A : C} [MonObj A] {p : 𝟙_ C ⟶ A} {i : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A)} {R S : Type*}
  [Ring R] [Algebra k R] [StarRing R] [Ring S] [Algebra k S] [StarRing S]

/-- **The `*` of the moduli algebra is unique**: two moduli `*`-algebras are isomorphic. -/
theorem exists_starAlgEquiv {e : (𝟙_ C ⟶ A) →ₗ[k] R} {f : (𝟙_ C ⟶ A) →ₗ[k] S}
    (he : IsCornerMap k p e) (hf : IsCornerMap k p f) (hes : ∀ x, e (i x) = star (e x))
    (hfs : ∀ x, f (i x) = star (f x)) : ∃ φ : R ≃ₐ[k] S, ∀ x, φ (star x) = star (φ x) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_of_isCornerMap he hf
  refine ⟨φ, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := he.1 x
  rw [← hes, hφ, hφ, hfs]

end Unique

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}
  {F : CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C}

/-- **Every moduli algebra of a unitary modular category has a `*`**, which the projection onto it
respects. -/
theorem exists_star_of_isModuliAlgebra {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
    (h : IsModuliAlgebra ℂ κ F g K 𝔸) :
    ∃ (_ : StarRing 𝔸) (M : Monodromy (graphAlgebra F g m).X)
      (e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸) (s : _), IsBoundaryMonodromy κ F g m M ∧
        IsCornerMap ℂ (markedProjection ℂ κ F g K M) e ∧ IsGraphStar κ F g m s ∧
          ∀ x, e (invariantStar s x) = star (e x) := by
  obtain ⟨-, M, hM, ⟨-, -, e, he⟩, hstar⟩ := h
  obtain ⟨⟨s, hs⟩, t, ht, -⟩ := hstar e he _ _ (RingEquiv.refl ℂ) (fun _ _ _ _ => rfl)
    ⟨inferInstance, inferInstance⟩
  exact ⟨t, M, e, s, hM, he, hs, ht.2 s hs⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)]

section Star

variable {M : Monodromy (graphAlgebra F g m).X} {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [StarRing 𝔸]
  {e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}
  {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}

/-- **The `*` of the moduli algebra is positive**: `x^* x = 0` only for `x = 0`. -/
theorem eq_zero_of_star_mul_self (h : IsModular ℂ (κ ≪≫ κ).symm)
    (hM : IsBoundaryMonodromy κ F g m M)
    (hA : IsCornerAlgebra ℂ (markedProjection ℂ κ F g K M) 𝔸)
    (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e) (hs : IsGraphStar κ F g m s)
    (hes : ∀ x, e (invariantStar s x) = star (e x)) {x : 𝔸} (hx : star x * x = 0) : x = 0 := by
  obtain ⟨hi, hcen, -⟩ := hA
  obtain ⟨y, rfl⟩ := he.1 x
  have hp := star_markedProjection_of_isGraphStar h hs hM K
  have hmul := (isStarOperation_of_isGraphStar hs).2.2.2
  have hassoc : ∀ x y z : 𝟙_ C ⟶ (graphAlgebra F g m).X,
      invariantMul (invariantMul x y) z = invariantMul x (invariantMul y z) := fun x y z =>
    (cancel_mono (λ_ _).inv).1 (by simp only [← matrixMul_invariant, matrixMul_assoc])
  rw [← hes, ← he.2.1, he.2.2.2] at hx
  rw [he.2.2.2]
  generalize markedProjection ℂ κ F g K M = p at *
  refine (cancel_mono (λ_ _).inv).1 ((eq_zero_of_matrixMul_star h hs ?_).trans zero_comp.symm)
  have e : s _ _ (invariantMul p y ≫ (λ_ _).inv) = _ ≫ (λ_ _).inv :=
    ((Iso.comp_inv_eq _).2 (hmul p y).symm).symm
  beta_reduce at e
  rw [e, hp, matrixMul_invariant, hassoc, ← hassoc p, hi, ← hassoc, ← hcen, hassoc,
    show invariantMul p (invariantMul (s _ _ (y ≫ (λ_ _).inv) ≫ (λ_ _).hom) y) = 0 from hx,
    zero_comp]

/-- **The moduli `*`-algebra is that of the matrices with conjugate transposition**, whose size is
the number of states. -/
theorem exists_algEquiv_star {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    (hM : IsBoundaryMonodromy κ F g m M) (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e)
    (hs : IsGraphStar κ F g m s) (hes : ∀ x, e (invariantStar s x) = star (e x)) {n : ℕ}
    (hn : Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g K) = n) :
    ∃ φ : 𝔸 ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x, φ (star x) = star (φ x) := by
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (labelSpace F g K)
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  obtain ⟨hi, hc, f, hf⟩ := ha.isCornerAlgebra_markedProjection h hκ hM K (LinearEquiv.refl ℂ _)
  obtain ⟨φ, -⟩ := exists_algEquiv_of_isCornerMap he hf
  have hstar : StarModule ℂ 𝔸 := ⟨fun a x => by
    obtain ⟨x, rfl⟩ := he.1 x
    rw [← map_smul, ← hes, ← hes, ← map_smul]
    exact congrArg e ((isStarOperation_of_isGraphStar hs).2.1 a x)⟩
  exact exists_algEquiv_conjTranspose
    (φ.trans (algEquivMatrix (Module.finBasisOfFinrankEq ℂ _ hn))) fun _ =>
      eq_zero_of_star_mul_self (by rw [hκ, Iso.symm_symm_eq]; exact h) hM ⟨hi, hc, e, he⟩ he hs hes

end Star

end FurtherTheory.AGS
