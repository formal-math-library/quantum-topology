import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.ShiftRightAdjoint

/-!
# The map from the coCartesian section to a section

Let `q : V ⟶ N(P)` be a coCartesian fibration over the nerve of a category with an initial object.
Every section of `q` receives a map over `N(P)` from a section that carries all edges to coCartesian
edges.  Over the pointed finite sets this is the map from the trivial algebra to an algebra (Lurie,
*Higher algebra*, Proposition 3.2.1.8).

## Main results

* `InfinityCat.exists_prism_factor`: factorisation through a homotopy with coCartesian components.
* `InfinityCat.IsCoCartesianFibration.exists_map_to_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A homotopy `a` factors through a homotopy `c` with coCartesian components and the same start as
soon as it does in the base. -/
theorem exists_prism_factor {K X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]
    (hq : InnerFibration q) (c a : K ⊗ Δ[1] ⟶ X)
    (hc : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    (hca : ι₀ ≫ c = ι₀ ≫ a) (π : K ⊗ Δ[2] ⟶ S) (h₂ : K ◁ stdSimplex.δ 2 ≫ π = c ≫ q)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ π = a ≫ q) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 2 ≫ σ = c ∧ K ◁ stdSimplex.δ 1 ≫ σ = a ∧
      σ ≫ q = π := by
  have he : IsCoCartesianEdge ((ihom K).map q) (SSet.yonedaEquiv (MonoidalClosed.curry c)) := by
    refine isCoCartesianEdge_ihom_map hq _ fun k => ?_
    refine cast (congrArg (IsCoCartesianEdge q) ?_) (hc k)
    rw [component_eq_app_σ]
    have h := MonoidalClosed.whiskerLeft_curry_ihom_ev_app K X c
    refine Eq.trans ?_ (congrArg (fun φ : (K ⊗ Δ[1] : SSet.{u}) ⟶ X => φ.app (op ⦋1⦌)
      (K.σ 0 k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) h)
    rw [h]
  obtain ⟨s, hs₂, hs₁, hsq⟩ := he.exists_two_simplex (SSet.yonedaEquiv (MonoidalClosed.curry a))
    (by
      rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 1 0 (by decide),
        Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) hca.symm)
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, h₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, h₁, ihom_map_yonedaEquiv_curry])
  obtain ⟨σ, rfl⟩ : ∃ σ, SSet.yonedaEquiv (MonoidalClosed.curry σ) = s :=
    ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s), by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
  rw [δ_yonedaEquiv_curry] at hs₂ hs₁
  rw [ihom_map_yonedaEquiv_curry] at hsq
  exact ⟨σ, MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₂),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₁),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hsq)⟩

variable {P : Type u} [Category.{0} P] {x₀ : P} {V : SSet.{u}} {q : V ⟶ nerve P}

/-- **Every section receives a map from a section with coCartesian values.** -/
theorem IsCoCartesianFibration.exists_map_to_section (hq : IsCoCartesianFibration q)
    (h₀ : IsInitial x₀) (s : nerve P ⟶ V) (hs : s ≫ q = 𝟙 _) :
    ∃ G : nerve P ⊗ Δ[1] ⟶ V, G ≫ q = fst _ _ ∧
      (∀ e, IsCoCartesianEdge q ((ι₀ ≫ G).app _ e)) ∧ ι₁ ≫ G = s := by
  let H := initialContraction h₀
  have hstart : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve P)) ≫ (β_ _ _).hom ≫ H =
      ι₀ ≫ H := by
    rw [← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  obtain ⟨l, hl, hl₀, hlc⟩ := hq.exists_transport_homotopy (ι₀ ≫ H ≫ s) ((β_ _ _).hom ≫ H) (by
    rw [hstart, Category.assoc, Category.assoc, hs, Category.comp_id])
  have hback : ι₀ ≫ (β_ (nerve P) Δ[1]).hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve P)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨hσ₀, hσ₁, hσ₂, -⟩ := δ_σ_two.{u}
  have hc : ∀ k : (nerve P) _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ l)) := fun k => by
    rw [← Category.assoc]
    refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv (φ ≫ l))) ?_).mp (hlc k)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨σ, h₂, h₁, hσ⟩ := exists_prism_factor hq.1 ((β_ _ _).hom ≫ l) (H ≫ s) hc
    (by rw [← Category.assoc, hback, hl₀]) (_ ◁ stdSimplex.σ 1 ≫ H)
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₂, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc, hl, SymmetricCategory.symmetry_assoc])
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.assoc, hs, Category.comp_id])
  refine ⟨_ ◁ stdSimplex.δ 0 ≫ σ, ?_, fun e => ?_, ?_⟩
  · rw [Category.assoc, hσ, ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀, whiskerLeft_const_comp]
    exact (congrArg (fst _ _ ≫ ·) (ι₁_initialContraction h₀)).trans (Category.comp_id _)
  · have h : ι₀ ≫ nerve P ◁ stdSimplex.δ 0 ≫ σ = ι₁ ≫ (β_ _ _).hom ≫ l := by
      rw [← h₂, ← Category.assoc, ← Category.assoc, ι₀_whiskerLeft_δ, ι₁_whiskerLeft_δ]
      rfl
    rw [h]
    refine isCoCartesianEdge_app_end hq.1 _ e ?_ hc
    have h₀s : ι₀ ≫ H ≫ s = SSet.const (s.app _ (nerveEquiv.symm x₀ : (nerve P) _⦋0⦌)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (ι₀_initialContraction h₀)).trans
        (SSet.const_comp _ _))
    rw [← Category.assoc, hback, hl₀, h₀s, InfinityCat.const_app_edge]
    exact isCoCartesianEdge_σ_zero hq.1 _
  · rw [← Category.assoc, ι₁_whiskerLeft_δ]
    refine (congrArg (· ≫ σ) (ι₁_whiskerLeft_δ 1).symm).trans ?_
    rw [Category.assoc, h₁]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) (ι₁_initialContraction h₀)).trans
      (Category.id_comp s))

end InfinityCat
