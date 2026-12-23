import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# CoCartesian sections from a cone

Let `q : X ⟶ S` be a coCartesian fibration, `g : D ⊗ Z ⟶ S` a family and `H` a homotopy to `g`
from a family `c : Z ⟶ S` that is constant along `D`: a cone with vertex `c`.  Objects of `X` over
`c` give coCartesian sections over `g` by coCartesian transport along the cone, compatibly with the
parameters: the fibre of a family of categories over the vertex maps to the limit over the cone.

## Main results

* `InfinityCat.exists_toSections`: the map, with its transport.
* `InfinityCat.isCoCartesianEdge_toSections`: it preserves coCartesian edges.
* `InfinityCat.exists_composite_over`: coCartesian homotopies compose over a prism of the base.
* `InfinityCat.areNaturallyEquivalentOver_toSections`: transports along one homotopy agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S D Z P : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {g : D ⊗ Z ⟶ S}

/-- Objects over the vertex of a cone give coCartesian sections over it, by transport. -/
theorem exists_toSections (hq : IsCoCartesianFibration q) {c : Z ⟶ S}
    (H : (D ⊗ Z) ⊗ Δ[1] ⟶ S) (H₀ : ι₀ ≫ H = snd D Z ≫ c) (H₁ : ι₁ ≫ H = g) (a : P ⟶ X)
    (π : P ⟶ Z) (ha : a ≫ q = π ≫ c) :
    ∃ (F : P ⟶ (coCartesianSections q g : SSet.{u})) (h : (D ⊗ P) ⊗ Δ[1] ⟶ X),
      F ≫ coCartesianSectionsProj q g = π ∧ familyOf F = ι₁ ≫ h ∧
      h ≫ q = (D ◁ π) ▷ Δ[1] ≫ H ∧ ι₀ ≫ h = snd D P ≫ a ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  obtain ⟨h, hhq, hh₀, hhe⟩ := hq.exists_transport_cylinder (snd D P ≫ a)
    ((D ◁ π) ▷ Δ[1] ≫ H) (by
      rw [Category.assoc, ha, ← whiskerLeft_snd_assoc, ← H₀]
      ext d x
      rfl)
  have := hq.1
  obtain ⟨F, hF, hFp⟩ := exists_hom_coCartesianFamilies (q := q) (g := g) (ι₁ ≫ h) π
    (by
      rw [Category.assoc, hhq, ← H₁]
      ext d x
      rfl)
    fun e y => isCoCartesianEdge_app_end hq.1 h (e, P.σ 0 y) (by
      rw [hh₀]
      change IsCoCartesianEdge q (a.app _ (P.σ 0 y))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hq.1 _) hhe
  exact ⟨F, h, hFp, hF, hhq, hh₀, hhe⟩

/-- The map to coCartesian sections over a cone sends an edge whose object part is coCartesian to
a coCartesian edge. -/
theorem isCoCartesianEdge_toSections [Quasicategory Z] (hq : IsCoCartesianFibration q)
    {a : P ⟶ X} {F : P ⟶ (coCartesianSections q g : SSet.{u})} {h : (D ⊗ P) ⊗ Δ[1] ⟶ X}
    (hF : familyOf F = ι₁ ≫ h) (hh₀ : ι₀ ≫ h = snd D P ≫ a)
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (e : P _⦋1⦌) (he : IsCoCartesianEdge q (a.app _ e)) :
    IsCoCartesianEdge (coCartesianSectionsProj q g) (F.app _ e) := by
  refine (hq.isCoCartesianEdge_familiesProj_iff _).2 fun d => ?_
  have h₁ := isCoCartesianEdge_app_end hq.1 h (D.σ 0 d, e) (by rw [hh₀]; exact he) hhe
  rw [← hF, familyOf, uncurry_eq_familiesMap] at h₁
  exact h₁

/-- Composable homotopies with coCartesian components over two sides of a prism of the base have
a composite over the third side, with coCartesian components. -/
theorem exists_composite_over (hq : InnerFibration q) {K : SSet.{u}} (a b : K ⊗ Δ[1] ⟶ X)
    (hab : ι₁ ≫ a = ι₀ ≫ b) (π : K ⊗ Δ[2] ⟶ S) (h₂ : K ◁ stdSimplex.δ 2 ≫ π = a ≫ q)
    (h₀ : K ◁ stdSimplex.δ 0 ≫ π = b ≫ q)
    (ha : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ b))) :
    ∃ c : K ⊗ Δ[1] ⟶ X, c ≫ q = K ◁ stdSimplex.δ 1 ≫ π ∧ ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ c)) := by
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a b hab π h₂ h₀
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, by rw [Category.assoc, hσq], ?_, ?_, fun x => ?_⟩
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, X.δ i t =
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hq t
      (by rw [face, hσ₂]; exact ha x) (by rw [face, hσ₀]; exact hb x)
    rwa [face] at hlong

/-- **Transports along one homotopy agree.**  Two maps to coCartesian sections over the
parameters whose families are the ends of coCartesian homotopies over one homotopy of the base
with one start are naturally equivalent over the parameters. -/
theorem areNaturallyEquivalentOver_toSections [Quasicategory Z] (hq : IsCoCartesianFibration q)
    {f f' : P ⟶ (coCartesianSections q g : SSet.{u})}
    (hf : f ≫ coCartesianSectionsProj q g = f' ≫ coCartesianSectionsProj q g)
    (h h' : (D ⊗ P) ⊗ Δ[1] ⟶ X) (hF : familyOf f = ι₁ ≫ h) (hF' : familyOf f' = ι₁ ≫ h')
    (hhp : h' ≫ q = h ≫ q) (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (he : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (he' : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h'))) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj q g) f f' := by
  have := hq.1
  have := innerFibration_familiesProj (g := g) hq.1
  obtain ⟨c, c₀, c₁, cq, hc⟩ := hq.exists_invertible_between_ends h h' hhp h₀ he he'
  obtain ⟨t, t₀, t₁, tq, ht⟩ := exists_invertibleTransformation_coCartesianSections hf c
    (c₀.trans hF.symm) (c₁.trans hF'.symm) (by
      rw [cq, reassoc_of% hF.symm]
      exact congrArg (fst _ _ ≫ ·) (uncurry_coCartesianFamilies_comp f)) hc
  exact areNaturallyEquivalentOver_of_transformation t t₀ t₁ tq ht

end InfinityCat
