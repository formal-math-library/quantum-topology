import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Extending a cylinder backwards from its end

A homotopy given on a simplicial subset with all the vertices, towards a map given on the whole
simplicial set, extends to the whole of it as soon as its components at the last vertices of the
new nondegenerate simplices are invertible.  This is `SSet.EdgeExtension.exists_extension` with
the interval as the second factor.

## Main results

* `InfinityCat.exists_cylinder_extension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X E : SSet.{u}} [Quasicategory E]

/-- A homotopy on a simplicial subset with all the vertices, to the restriction of a map on the
whole simplicial set, extends when its components at the last vertices of the new simplices are
invertible. -/
theorem exists_cylinder_extension (A : X.Subcomplex) (hA : ∀ x : X _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ E) (v : X ⟶ E) (hG : ι₁ ≫ G = A.ι ≫ v)
    (hedge : ∀ (n : ℕ) (b : X _⦋n + 1⦌), b ∈ X.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → Nonempty (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (⟨X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
          hA _⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ G))).InvStruct) :
    ∃ H : X ⊗ Δ[1] ⟶ E, (A.ι ▷ Δ[1]) ≫ H = G ∧ ι₁ ≫ H = v := by
  let g : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) ⟶ E :=
    (Subcomplex.unionProd.isPushout Λ[1, 1] A).desc
      (lift (snd Δ[1] (A : SSet.{u})) (fst Δ[1] (A : SSet.{u})) ≫ G)
      (snd _ _ ≫ v) (by
        rw [horn_one_one_ι, whiskerLeft_snd_assoc, ← hG, ← Category.assoc, ← Category.assoc]
        congr 1)
  have hg₁ : Subcomplex.unionProd.ι₁ Λ[1, 1] A ≫ g = _ :=
    (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
  have hg₂ : Subcomplex.unionProd.ι₂ Λ[1, 1] A ≫ g = snd _ _ ≫ v :=
    (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension hA g fun m b hb hbA x hx₀ hx₁ hx => by
    obtain ⟨I⟩ := hedge m b hb hbA
    let w : (A : SSet.{u}) _⦋0⦌ :=
      ⟨X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, hA _⟩
    have hid : x.1.1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := stdSimplex.ext _ _ fun i => by
      fin_cases i
      exacts [hx₀, hx₁]
    have hx' : x = (Subcomplex.unionProd.ι₁ Λ[1, 1] A).app _
        ((lift (𝟙 Δ[1]) (SSet.const w)).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) := by
      refine Subtype.ext (Prod.ext hid ?_)
      rw [hx]
      change X.map _ b = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (X.map _ b)
      rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
      rfl
    refine ⟨I.ofEq ?_⟩
    rw [hx']
    exact (congrArg (fun φ : Δ[1] ⊗ (A : SSet.{u}) ⟶ E => φ.app _
      ((lift (𝟙 Δ[1]) (SSet.const w)).app _ (SSet.yonedaEquiv (𝟙 Δ[1])))) hg₁).symm
  refine ⟨lift (snd X Δ[1]) (fst X Δ[1]) ≫ φ, ?_, ?_⟩
  · have h := congrArg (fun ψ => lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1]) ≫
      Subcomplex.unionProd.ι₁ Λ[1, 1] A ≫ ψ) hφ
    simp only [hg₁] at h
    exact h
  · have h := congrArg (fun ψ => lift (SSet.const hornOneVertex) (𝟙 X) ≫
      Subcomplex.unionProd.ι₂ Λ[1, 1] A ≫ ψ) hφ
    simp only [hg₂, lift_snd_assoc, Category.id_comp] at h
    exact h

end InfinityCat
