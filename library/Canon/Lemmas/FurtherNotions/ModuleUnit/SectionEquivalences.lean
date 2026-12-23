import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Natural equivalences of families of sections

Two families of sections with a property are naturally equivalent when their maps of two
variables are joined by a transformation over the base with invertible components.

## Main results

* `InfinityCat.areNaturallyEquivalent_sectionsWith`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Properties

variable {K E B : SSet.{u}} {π : E ⟶ B} {v : K ⟶ B} {P : Set (((ihom K).obj E) _⦋0⦌)}

/-- A morphism of sections with a property is invertible if it is one of maps. -/
theorem isInvertibleEdge_sections_inf_fullSubcomplex [InnerFibration π]
    {x y : ((sections π v ⊓ fullSubcomplex _ P : ((ihom K).obj E).Subcomplex) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (h : IsInvertibleEdge (Edge.mk' (X := (ihom K).obj E) e.edge.1)) :
    IsInvertibleEdge e := by
  have hover : ((ihom K).map π).app _ (Edge.mk' (X := (ihom K).obj E) e.edge.1).edge =
      ((ihom K).obj B).σ 0 (homVertexEquiv K B v) := by
    refine (congrArg (fun φ : (sections π v : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌) ⟨e.edge.1,
      e.edge.2.1⟩) (fibre_ι_comp ((ihom K).map π) (homVertexEquiv K B v))).trans ?_
    exact const_app_one (A := (sections π v : SSet.{u})) _ _
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge h hover
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_inf_fullSubcomplex e.edge ?_)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁

/-- An invertible transformation gives an invertible morphism of sections with a property. -/
theorem isInvertibleEdge_of_isInvertibleTransformation [InnerFibration π] [Quasicategory E]
    {x y : ((sections π v ⊓ fullSubcomplex _ P : ((ihom K).obj E).Subcomplex) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) {h : K ⊗ Δ[1] ⟶ E} (hh : IsInvertibleTransformation h)
    (he : SSet.yonedaEquiv (MonoidalClosed.curry h) = e.edge.1) : IsInvertibleEdge e := by
  refine isInvertibleEdge_sections_inf_fullSubcomplex e ?_
  have hcur := hh.isInvertibleEdge_curry
  rw [he] at hcur
  obtain ⟨I⟩ := hcur
  exact isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Properties

variable {K E B X : SSet.{u}} {π : E ⟶ B} {m : K ⟶ B} {P : (K ⟶ E) → Prop}

/-- A transformation over the base with invertible components of the maps of two variables gives
a natural equivalence of the families of sections. -/
theorem areNaturallyEquivalent_sectionsWith [Quasicategory E] [InnerFibration π]
    {f g : X ⟶ (sectionsWith π m P : SSet.{u})} (Θ : (K ⊗ X) ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ Θ = MonoidalClosed.uncurry (f ≫ (sectionsWith π m P).ι))
    (h₁ : ι₁ ≫ Θ = MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι))
    (hπ : Θ ≫ π = fst _ _ ≫ fst _ _ ≫ m) (hΘ : IsInvertibleTransformation Θ) :
    AreNaturallyEquivalent f g := by
  let G : K ⊗ (X ⊗ Δ[1]) ⟶ E := (α_ K X Δ[1]).inv ≫ Θ
  have hval : ∀ (j : Fin 2) (x : X _⦋0⦌) (φ : X ⟶ (sectionsWith π m P : SSet.{u})),
      lift (𝟙 (K ⊗ X)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ =
        MonoidalClosed.uncurry (φ ≫ (sectionsWith π m P).ι) →
      P (lift (𝟙 K) (SSet.const
        ((x, stdSimplex.obj₀Equiv.symm j) : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ≫ G) := by
    intro j x φ hφ
    have e : lift (𝟙 K) (SSet.const
        ((x, stdSimplex.obj₀Equiv.symm j) : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ≫ G =
        lift (𝟙 K) (SSet.const x) ≫ MonoidalClosed.uncurry (φ ≫ (sectionsWith π m P).ι) := by
      rw [← hφ, ← Category.assoc, ← Category.assoc (lift (𝟙 K) (SSet.const x))]
      exact congrArg (· ≫ Θ) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    rw [e, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (sectionsWith_vertex (φ.app _ x)).2
  obtain ⟨Φ, hΦ⟩ := exists_hom_sectionsWith (π := π) (m := m) (P := P) G
    (by
      rw [Category.assoc, hπ]
      simp)
    (fun v => by
      obtain ⟨x, t⟩ := v
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases j
      · exact hval 0 x f h₀
      · exact hval 1 x g h₁)
  have hext : ∀ (j : X ⟶ X ⊗ Δ[1]) (φ : X ⟶ (sectionsWith π m P : SSet.{u})),
      K ◁ j ≫ G = MonoidalClosed.uncurry (φ ≫ (sectionsWith π m P).ι) → j ≫ Φ = φ :=
    fun j φ hj => (cancel_mono (sectionsWith π m P).ι).1 (MonoidalClosed.uncurry_injective (by
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hΦ, hj]))
  refine ⟨Φ, hext _ _ ?_, hext _ _ ?_, fun x => ?_⟩
  · rw [← h₀, ← Category.assoc]
    exact congrArg (· ≫ Θ) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · rw [← h₁, ← Category.assoc]
    exact congrArg (· ≫ Θ) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · let hx : K ⊗ Δ[1] ⟶ E := lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ Θ
    refine isInvertibleEdge_of_isInvertibleTransformation (π := π) _ (h := hx) (fun k => ?_) ?_
    · refine isInvertibleEdge_of_edge_eq ?_ (hΘ ((k, x) : (K ⊗ X : SSet.{u}) _⦋0⦌))
      refine congrArg SSet.yonedaEquiv ?_
      simp only [hx, lift_whiskerRight_assoc, comp_lift, comp_const, Category.comp_id]
      refine congrArg (· ≫ Θ) ?_
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    · refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp
        (lift (SSet.const x) (𝟙 Δ[1]) ≫ Φ) (sectionsWith π m P).ι)
      rw [MonoidalClosed.curry_eq_iff, Category.assoc, MonoidalClosed.uncurry_natural_left, hΦ,
        ← Category.assoc]
      exact congrArg (· ≫ Θ) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end InfinityCat
