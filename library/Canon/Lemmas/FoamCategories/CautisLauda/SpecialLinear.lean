/-
The categorified quantum group of `sl_m` with the scalars of foams as a 2-category of diagrams.
-/
import Canon.FoamCategories.Sl2.QuantumSl
import Canon.Lemmas.FoamCategories.CautisLauda.GeneralLinear

/-!
# The categorified quantum group of `sl_m` and the diagrams of Cautis and Lauda

Lauda, Queffelec and Rose take the 2-category `U_Q(sl_m)` that Cautis and Lauda present by diagrams
and relations, with the scalars `t (i+1) i = -1` and `1` otherwise.

* `FoamCat.CautisLauda.exists_isIsomorphism_categorifiedSl`: this is the 2-category
  `FoamCat.Sl2.CategorifiedSl`.
-/

open CategoryTheory Bicategory PresentedBicategory KacMoody QuantumGroup FurtherTheory

noncomputable section

namespace FoamCat.CautisLauda

open Sl2 (slRoot slCoroot slQ slScalar)

variable {k : Type} [CommRing k] {m : ℕ}

/-- The matrix `slQ` belongs to the scalars `slScalar`. -/
theorem fits_sl : Fits (slRoot m) (slCoroot m) (slQ k m) (slScalar k m) where
  __ := isSimplyLaced_of_eq fun _ _ => rfl
  scalar_self i := by simp [slScalar]
  scalar_far {i j} hij h0 := by
    change (glCartan m).cartan i j = 0 at h0
    rw [glCartan_apply, if_neg hij] at h0
    have h : ¬((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := fun h => by simp [h] at h0
    rw [slScalar, slScalar, if_neg fun e => h (.inr e), if_neg fun e => h (.inl e)]
  zero i := by simp [slQ]
  far {i j} hij h0 := by
    change (glCartan m).cartan i j = 0 at h0
    rw [glCartan_apply, if_neg hij] at h0
    rw [slQ, if_neg hij, if_neg fun h => by simp [h] at h0]
  near {i j} hij h0 := by
    change (glCartan m).cartan i j ≠ 0 at h0
    rw [glCartan_apply, if_neg hij] at h0
    rw [slQ, if_neg hij, if_pos (by_contra fun h => h0 (if_neg h))]

/-- The grading of the diagrams of `U_Q(sl_m)` with the scalars of Lauda, Queffelec and Rose. -/
instance : Grading (Diagrams k (slRoot m) (slCoroot m) (slScalar k m)) :=
  grading _ (isSimplyLaced_of_eq fun _ _ => rfl)

variable (k m) in
/-- The diagrams of `CategorifiedSl` as diagrams of Cautis and Lauda. -/
def slFunctor : StrictPseudofunctor (Sl2.SlDiagrams k m)
    (Diagrams k (slRoot m) (slCoroot m) (slScalar k m)) :=
  functor fits_sl fun _ _ hij => Sl2.coeff_slQ hij

/-- The 2-functor preserves degrees. -/
theorem slFunctor_map₂_mem_deg {a b : Sl2.SlDiagrams k m} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ Grading.deg f g n) :
    (slFunctor k m).map₂ η ∈ Grading.deg ((slFunctor k m).map f) ((slFunctor k m).map g) n :=
  functor_map₂_mem_deg fits_sl _ (glCartan m) _ (fun _ => rfl) _ hη

/-- The 2-functor is linear on 2-morphisms. -/
theorem slFunctor_map₂_smul_add {a b : Sl2.SlDiagrams k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (slFunctor k m).map₂ (r • η + θ) = r • (slFunctor k m).map₂ η + (slFunctor k m).map₂ θ :=
  functor_map₂_smul_add _ _ r η θ

/-- The 2-functor is additive on 2-morphisms. -/
theorem slFunctor_map₂_add {a b : Sl2.SlDiagrams k m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (slFunctor k m).map₂ (η + θ) = (slFunctor k m).map₂ η + (slFunctor k m).map₂ θ := by
  simpa using slFunctor_map₂_smul_add 1 η θ

/-- The scalars on the 2-morphisms of `CategorifiedSl`. -/
instance (a b : Sl2.CategorifiedSl k m) : Linear k (a ⟶ b) :=
  (Sl2.CategorifiedSl k m).str.linear a b

/-- The scalars on the matrices of diagrams. -/
instance (a b : FormalSums (Shifted (Diagrams k (slRoot m) (slCoroot m) (slScalar k m)))) :
    Linear k (a ⟶ b) :=
  Shifted.formalSumsHomLinear k _ (fun r _ hx => Submodule.smul_mem _ r hx) a b

variable (k m)

/-- **`CategorifiedSl` is the 2-category `U_Q(sl_m)` of the source.** The right side is made of the
diagrams and relations of Cautis and Lauda, with the scalars `t (i+1) i = -1` and `1` otherwise: its
bubbles of degree zero are identities. The 1-morphisms are the formal sums of shifted words, and the
2-morphisms the matrices of diagrams that respect the shifts. The isomorphism is the identity on
weights, words and shifts, and it is linear. -/
theorem exists_isIsomorphism_categorifiedSl : ∃ Φ : StrictPseudofunctor (Sl2.CategorifiedSl k m)
    (FormalSums (Shifted (CautisLauda.Diagrams k (slRoot m) (slCoroot m) (slScalar k m)))),
    Φ.IsIsomorphism ∧ (∀ lam, Φ.obj (FormalSums.of ⟨mk lam⟩) = FormalSums.of ⟨mk lam⟩) ∧
      (∀ {a b : Sl2.CategorifiedSl k m} (f : a ⟶ b), ∃ e : (Φ.map f).ι ≃ f.ι, ∀ i,
        ((Φ.map f).X i).hom.1 = (f.X (e i)).hom.1 ∧
          ((Φ.map f).X i).shift = (f.X (e i)).shift) ∧
      ∀ {a b : Sl2.CategorifiedSl k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ :=
  ⟨strictFormalSums (F := strictShifted (F := slFunctor k m) slFunctor_map₂_mem_deg)
      fun η θ => Subtype.ext (slFunctor_map₂_add η.1 θ.1),
    isIsomorphism_strictFormalSums _ (isIsomorphism_strictShifted _ (isIsomorphism_functor ..)
      slFunctor_map₂_add), fun _ => rfl, fun _ => ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩,
    fun r η θ => funext fun i => funext fun j =>
      Subtype.ext (slFunctor_map₂_smul_add r (η i j).1 (θ i j).1)⟩

end FoamCat.CautisLauda
