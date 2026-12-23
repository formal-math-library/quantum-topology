import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Orthogonality along a conservative functor with universal arrows

Let an exact functor `G` detect zero objects, preserve countable coproducts and have universal
arrows at the objects of a class `P` closed under retracts, starting at objects whose image,
suspended, is again in `P`.  Then an object whose image receives only zero maps from `P` receives
only zero maps from the objects whose image is in `P`: such an object is resolved by the universal
arrows, with a telescope killed by `G`.

## Main results

* `LanglandsSpectral.rightOrthogonal_inverseImage_of_universalArrows`
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated

namespace LanglandsSpectral

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasColimitsOfShape (Discrete (ULift.{w} ℕ)) C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) G]
  (P : ObjectProperty D) [P.IsStableUnderRetracts]

/-- **Orthogonality along a conservative exact functor with universal arrows.** -/
theorem rightOrthogonal_inverseImage_of_universalArrows
    (hcons : ∀ X, IsZero (G.obj X) → IsZero X)
    (huniv : ∀ b, P b → ∃ (N : C) (η : b ⟶ G.obj N), G.IsUniversalArrowTo η ∧
      P ((G.obj N)⟦(1 : ℤ)⟧))
    {M : C} (hM : P.rightOrthogonal (G.obj M)) : (P.inverseImage G).rightOrthogonal M := by
  intro X f hX
  -- one step of the resolution
  have step : ∀ p : {p : Σ N : C, N ⟶ M // P (G.obj p.1)},
      ∃ (q : {p : Σ N : C, N ⟶ M // P (G.obj p.1)}) (s : p.1.1 ⟶ q.1.1),
        G.map s = 0 ∧ s ≫ q.1.2 = p.1.2 := by
    rintro ⟨⟨N, g⟩, hN⟩
    obtain ⟨L, η, hη, hL⟩ := huniv _ hN
    obtain ⟨ε, hε⟩ := (hη N).2 (𝟙 _)
    change η ≫ G.map ε = 𝟙 _ at hε
    obtain ⟨N', s, δ, hT⟩ := distinguished_cocone_triangle ε
    have hεg : ε ≫ g = 0 := (hη M).1 (by
      change η ≫ G.map (ε ≫ g) = η ≫ G.map 0
      rw [G.map_comp, reassoc_of% hε, G.map_zero, comp_zero]
      exact hM _ hN)
    obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₂ _ hT g hεg
    have hs : G.map s = 0 := by
      have h : ε ≫ s = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← Category.id_comp (G.map s), ← hε, Category.assoc, ← G.map_comp, h, G.map_zero,
        comp_zero]
    have hGT := G.map_distinguished _ hT
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₃ _ hGT (𝟙 (G.obj N'))
      (by
        change G.map s ≫ _ = 0
        rw [hs, zero_comp])
    exact ⟨⟨⟨N', g'⟩, P.prop_of_retract ⟨_, r, hr.symm⟩ hL⟩, s, hs, hg'.symm⟩
  choose q s hs hsq using step
  let seq (n : ℕ) : {p : Σ N : C, N ⟶ M // P (G.obj p.1)} := q^[n] ⟨⟨X, f⟩, hX⟩
  have hseq : ∀ n, q (seq n) = seq (n + 1) := fun n =>
    (Function.iterate_succ_apply' q n _).symm
  let N (n : ULift.{w} ℕ) : C := (seq n.down).1.1
  let t (n : ULift.{w} ℕ) : N n ⟶ N ⟨n.down + 1⟩ :=
    s (seq n.down) ≫ eqToHom (congrArg (fun p => p.1.1) (hseq n.down))
  have ht : ∀ n, G.map (t n) = 0 := fun n => by rw [G.map_comp, hs, zero_comp]
  have htg : ∀ n, t n ≫ (seq (n.down + 1)).1.2 = (seq n.down).1.2 := fun n => by
    have key : ∀ {p p' : {p : Σ N : C, N ⟶ M // P (G.obj p.1)}} (e : p = p'),
        eqToHom (congrArg (fun p => p.1.1) e) ≫ p'.1.2 = p.1.2 := by
      rintro p _ rfl
      simp
    change (s (seq n.down) ≫ _) ≫ _ = _
    rw [Category.assoc, key (hseq n.down), hsq]
  -- the telescope
  let d : ∐ N ⟶ ∐ N := 𝟙 _ - Sigma.desc fun n => t n ≫ Sigma.ι N ⟨n.down + 1⟩
  have hd : G.map d = 𝟙 _ := by
    have h : G.map (Sigma.desc fun n => t n ≫ Sigma.ι N ⟨n.down + 1⟩) = 0 := by
      refine Cofan.IsColimit.hom_ext
        (isColimitOfHasCoproductOfPreservesColimit G N) _ _ fun n => ?_
      change G.map (Sigma.ι N n) ≫ _ = G.map (Sigma.ι N n) ≫ _
      rw [← G.map_comp, Sigma.ι_desc, G.map_comp, ht, zero_comp, comp_zero]
    rw [show d = 𝟙 _ - _ from rfl, G.map_sub, G.map_id, h, sub_zero]
  obtain ⟨K, u, v, hT⟩ := distinguished_cocone_triangle d
  have hK : IsZero K := hcons K ((Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hT)).2
    (show IsIso (G.map d) by rw [hd]; infer_instance))
  have : IsIso d := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hK
  have hz : d ≫ Sigma.desc (fun n => (seq n.down).1.2) = 0 := by
    refine Sigma.hom_ext _ _ fun n => ?_
    simp only [d, Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Sigma.ι_desc,
      Sigma.ι_desc_assoc, Category.assoc, comp_zero, sub_eq_zero]
    exact (htg n).symm
  have h0 : Sigma.desc (fun n : ULift.{w} ℕ => (seq n.down).1.2) = 0 :=
    (cancel_epi d).1 (hz.trans comp_zero.symm)
  refine (Sigma.ι_desc (fun n : ULift.{w} ℕ => (seq n.down).1.2) ⟨0⟩).symm.trans ?_
  rw [h0, comp_zero]
  rfl

end LanglandsSpectral
